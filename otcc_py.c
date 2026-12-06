#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef __OTCC_PY__
int *__fopen_r(unsigned char *path) { return (int *)fopen((const char *)path, "rb"); }
int __fgetc(int *f) { return fgetc((FILE *)f); }
void __fclose(int *f) { fclose((FILE *)f); }
#endif

/*
 * otcc_py.c - Self-hosting single-pass C-to-Python compiler (structured output, no IR).
 *
 * Compiles an OTCC/C89 dialect directly into structured, idiomatic Python 3 code
 * (zero label dispatcher, direct Python local variables, typed bytearray+memoryview
 * memory for int8/uint8/int16/uint16/int32/uint32, zero-copy pointer casts,
 * sizeof, _Ptr wrapper for pointer arithmetic p + k, buffered binary stdin/stdout).
 *
 * Self-hosting bootstrap:
 *   gcc -O2 otcc_py.c -o stage0
 *   ./stage0 < otcc_py.c > stage1.py
 *   python3 stage1.py < otcc_py.c > stage2.py
 *   cmp stage1.py stage2.py
 */

/* --- Source, Identifier Pool & Expression Arena --- */
int *src;
int src_pos;
int src_len;
int src_line;

int *pool;
int pool_len;

int *ebuf;
int epos;

int *str_buf;
int str_len;

/* --- Lexer State --- */
/* Token kinds:
   0=EOF, 1=NUM, 2=STR, 3=IDENT,
   10=int, 11=void, 12=if, 13=else, 14=while, 15=for, 16=return, 17=break, 18=continue,
   20=EQ, 21=NE, 22=LE, 23=GE, 24=AND, 25=OR, 26=SHL, 27=SHR,
   28=INC, 29=DEC, 30=ADDEQ, 31=SUBEQ, 32=MULEQ, 33=DIVEQ, 34=MODEQ,
   >=32: single ASCII punctuation
*/
int tok;
int tok_num;
int tok_id;

/* --- Symbol Tables --- */
int *loc_name;
int *loc_ptr;
int n_loc;

int *glb_name;
int *glb_ptr;
int n_glb;

int *fn_name;
int *fn_ret; /* 0=int, 1=void, 2=ptr */
int n_fn;

/* --- Preprocessor State --- */
int *mac_name;
int *mac_val;
int *mac_def;
int n_mac;
int *pp_active;
int pp_sp;

/* --- Modular Compilation State --- */
int out_mode;      /* 0=standalone, 1=--mod (library), 2=--use-rt (main) */
int main_nparams;  /* 0 or 2 (argc, argv) */
int in_hdr_mod;    /* -1 if compiling .c, else pool offset of module name for #include "mod.h" */
int self_mod;      /* -1 or pool offset of current module name (--mod <name>) */
int *ext_name;
int *ext_mod;
int *ext_ptr;
int n_ext;
int *imp_mod;
int n_imp;

/* --- Codegen State --- */
int indent;
int for_id;
int expr_is_ptr;

/* Forward declarations */
int parse_expr();
int parse_assign();
void parse_stmt();
void parse_block();
void next_tok();
void parse_program();

/* --- Pool & Arena Helpers --- */
int pool_eq(int a, int b) {
    int i = 0;
    while (1) {
        if (pool[a + i] != pool[b + i]) return 0;
        if (pool[a + i] == 0) return 1;
        i++;
    }
    return 0;
}

int pool_eq_lit(int a, int c0, int c1, int c2, int c3, int c4, int c5, int c6, int c7) {
    if (pool[a] != c0) return 0;
    if (c0 == 0) return 1;
    if (pool[a + 1] != c1) return 0;
    if (c1 == 0) return 1;
    if (pool[a + 2] != c2) return 0;
    if (c2 == 0) return 1;
    if (pool[a + 3] != c3) return 0;
    if (c3 == 0) return 1;
    if (pool[a + 4] != c4) return 0;
    if (c4 == 0) return 1;
    if (pool[a + 5] != c5) return 0;
    if (c5 == 0) return 1;
    if (pool[a + 6] != c6) return 0;
    if (c6 == 0) return 1;
    if (pool[a + 7] != c7) return 0;
    if (c7 == 0) return 1;
    if (pool[a + 8] != 0) return 0;
    return 1;
}

void ech(int c) {
    ebuf[epos] = c;
    epos++;
}

void eend() {
    ebuf[epos] = 0;
    epos++;
}

void ecopy(int off) {
    int i = 0;
    while (ebuf[off + i] != 0) {
        ebuf[epos] = ebuf[off + i];
        epos++;
        i++;
    }
}

void epool(int off) {
    int i = 0;
    while (pool[off + i] != 0) {
        ebuf[epos] = pool[off + i];
        epos++;
        i++;
    }
}

void e_int(int v) {
    if (v < 0) {
        ech('-');
        v = -v;
    }
    if (v >= 10) e_int(v / 10);
    ech('0' + (v % 10));
}

void e_s2(int c0, int c1) {
    ech(c0);
    if (c1) ech(c1);
}

void e_s4(int c0, int c1, int c2, int c3) {
    ech(c0);
    if (c1) ech(c1);
    if (c2) ech(c2);
    if (c3) ech(c3);
}

void e_s6(int c0, int c1, int c2, int c3, int c4, int c5) {
    ech(c0);
    if (c1) ech(c1);
    if (c2) ech(c2);
    if (c3) ech(c3);
    if (c4) ech(c4);
    if (c5) ech(c5);
}

void print_ebuf(int off) {
    int i = 0;
    while (ebuf[off + i] != 0) {
        putchar(ebuf[off + i]);
        i++;
    }
}

void print_pool(int off) {
    int i = 0;
    while (pool[off + i] != 0) {
        putchar(pool[off + i]);
        i++;
    }
}

int is_py_kw(int off) {
    if (pool_eq_lit(off, 'i', 'n', 0, 0, 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'i', 's', 0, 0, 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'o', 'r', 0, 0, 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'a', 'n', 'd', 0, 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'n', 'o', 't', 0, 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'd', 'e', 'f', 0, 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'd', 'e', 'l', 0, 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'p', 'a', 's', 's', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'f', 'r', 'o', 'm', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'l', 'a', 'm', 'b', 'd', 'a', 0, 0)) return 1;
    if (pool_eq_lit(off, 'g', 'l', 'o', 'b', 'a', 'l', 0, 0)) return 1;
    if (pool_eq_lit(off, 'i', 'm', 'p', 'o', 'r', 't', 0, 0)) return 1;
    if (pool_eq_lit(off, 'a', 's', 0, 0, 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'w', 'i', 't', 'h', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 't', 'r', 'y', 0, 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'c', 'l', 'a', 's', 's', 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'y', 'i', 'e', 'l', 'd', 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'r', 'a', 'i', 's', 'e', 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'N', 'o', 'n', 'e', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'T', 'r', 'u', 'e', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(off, 'F', 'a', 'l', 's', 'e', 0, 0, 0)) return 1;
    return 0;
}

int find_loc(int name_off);
int find_glb(int name_off);

int find_ext(int name_off) {
    int i = 0;
    while (i < n_ext) {
        if (pool_eq(ext_name[i], name_off)) return i;
        i++;
    }
    return -1;
}

void add_ext(int name_off, int mod_off, int is_ptr) {
    if (find_ext(name_off) >= 0) return;
    ext_name[n_ext] = name_off;
    ext_mod[n_ext] = mod_off;
    ext_ptr[n_ext] = is_ptr;
    n_ext++;
}

void ensure_mod_import(int mod_off) {
    int i = 0;
    while (i < n_imp) {
        if (pool_eq(imp_mod[i], mod_off)) return;
        i++;
    }
    imp_mod[n_imp] = mod_off;
    n_imp++;
    printf("import ");
    print_pool(mod_off);
    putchar(10);
}

void e_py_ident(int off) {
    if (find_loc(off) < 0 && find_glb(off) < 0) {
        int ei = find_ext(off);
        if (ei >= 0) {
            epool(ext_mod[ei]);
            ech('.');
        }
    }
    if (is_py_kw(off)) {
        ech('v');
        ech('_');
    }
    epool(off);
}

void print_py_ident(int off) {
    if (find_loc(off) < 0 && find_glb(off) < 0) {
        int ei = find_ext(off);
        if (ei >= 0) {
            print_pool(ext_mod[ei]);
            putchar('.');
        }
    }
    if (is_py_kw(off)) printf("v_");
    print_pool(off);
}

void emit_indent() {
    int i = 0;
    while (i < indent) {
        printf("    ");
        i++;
    }
}

void e_py_string() {
    ech('"');
    int i = 0;
    while (i < str_len) {
        int c = str_buf[i];
        if (c == 10) { ech('\\'); ech('n'); }
        else if (c == 9) { ech('\\'); ech('t'); }
        else if (c == 13) { ech('\\'); ech('r'); }
        else if (c == 0) { ech('\\'); ech('x'); ech('0'); ech('0'); }
        else if (c == '\\') { ech('\\'); ech('\\'); }
        else if (c == '"') { ech('\\'); ech('"'); }
        else ech(c);
        i++;
    }
    ech('"');
}

/* --- Lexer --- */
int is_alpha(int c) {
    if (c >= 'a' && c <= 'z') return 1;
    if (c >= 'A' && c <= 'Z') return 1;
    if (c == '_') return 1;
    return 0;
}

int is_digit(int c) {
    if (c >= '0' && c <= '9') return 1;
    return 0;
}

int is_hex(int c) {
    if (c >= '0' && c <= '9') return 1;
    if (c >= 'a' && c <= 'f') return 1;
    if (c >= 'A' && c <= 'F') return 1;
    return 0;
}

int hex_val(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return c - 'A' + 10;
}

int parse_esc() {
    int c = src[src_pos];
    src_pos++;
    if (c == 'n') return 10;
    if (c == 't') return 9;
    if (c == 'r') return 13;
    if (c == '0') return 0;
    return c;
}

/* --- Preprocessor Helpers --- */
int find_mac(int name_off) {
    int i = 0;
    while (i < n_mac) {
        if (pool_eq(mac_name[i], name_off)) return i;
        i++;
    }
    return -1;
}

int is_mac_def(int name_off) {
    int i = find_mac(name_off);
    if (i >= 0 && mac_def[i]) return 1;
    return 0;
}

void def_mac(int name_off, int val) {
    int i = find_mac(name_off);
    if (i >= 0) {
        mac_val[i] = val;
        mac_def[i] = 1;
        return;
    }
    mac_name[n_mac] = name_off;
    mac_val[n_mac] = val;
    mac_def[n_mac] = 1;
    n_mac++;
}

void undef_mac(int name_off) {
    int i = find_mac(name_off);
    if (i >= 0) mac_def[i] = 0;
}

void pp_skip_hspace() {
    while (src_pos < src_len && (src[src_pos] == ' ' || src[src_pos] == 9)) src_pos++;
}

void pp_skip_line() {
    while (src_pos < src_len && src[src_pos] != 10) src_pos++;
    if (src_pos < src_len) {
        src_line++;
        src_pos++;
    }
}

int pp_read_ident() {
    int start = pool_len;
    while (src_pos < src_len && (is_alpha(src[src_pos]) || is_digit(src[src_pos]))) {
        pool[pool_len] = src[src_pos];
        pool_len++;
        src_pos++;
    }
    pool[pool_len] = 0;
    pool_len++;
    return start;
}

int pp_read_atom() {
    pp_skip_hspace();
    if (src_pos >= src_len || src[src_pos] == 10 || src[src_pos] == 13) return 0;
    int neg = 0;
    if (src[src_pos] == '-') { neg = 1; src_pos++; pp_skip_hspace(); }
    if (src_pos < src_len && is_digit(src[src_pos])) {
        int v = 0;
        if (src[src_pos] == '0' && src_pos + 1 < src_len && (src[src_pos + 1] == 'x' || src[src_pos + 1] == 'X')) {
            src_pos += 2;
            while (src_pos < src_len && is_hex(src[src_pos])) {
                v = v * 16 + hex_val(src[src_pos]);
                src_pos++;
            }
        } else {
            while (src_pos < src_len && is_digit(src[src_pos])) {
                v = v * 10 + (src[src_pos] - '0');
                src_pos++;
            }
        }
        return neg ? -v : v;
    }
    if (src_pos < src_len && is_alpha(src[src_pos])) {
        int id = pp_read_ident();
        int idx = find_mac(id);
        int v = 0;
        if (idx >= 0 && mac_def[idx]) v = mac_val[idx];
        return neg ? -v : v;
    }
    return 0;
}

int pp_eval_if() {
    int lhs = pp_read_atom();
    pp_skip_hspace();
    if (src_pos >= src_len || src[src_pos] == 10 || src[src_pos] == 13) return lhs != 0;
    int c1 = src[src_pos];
    int c2 = 0;
    if (src_pos + 1 < src_len) c2 = src[src_pos + 1];
    if (c1 == '>' && c2 == '=') { src_pos += 2; return lhs >= pp_read_atom(); }
    if (c1 == '<' && c2 == '=') { src_pos += 2; return lhs <= pp_read_atom(); }
    if (c1 == '=' && c2 == '=') { src_pos += 2; return lhs == pp_read_atom(); }
    if (c1 == '!' && c2 == '=') { src_pos += 2; return lhs != pp_read_atom(); }
    if (c1 == '>') { src_pos++; return lhs > pp_read_atom(); }
    if (c1 == '<') { src_pos++; return lhs < pp_read_atom(); }
    return lhs != 0;
}

void handle_pp() {
    src_pos++; /* skip '#' */
    pp_skip_hspace();
    int dir = pp_read_ident();
    int cur_act = (pp_sp == 0 || pp_active[pp_sp - 1]);
    if (pool_eq_lit(dir, 'i', 'f', 'd', 'e', 'f', 0, 0, 0)) {
        pp_skip_hspace();
        int id = pp_read_ident();
        pp_active[pp_sp] = (cur_act && is_mac_def(id)) ? 1 : 0;
        pp_sp++;
    } else if (pool_eq_lit(dir, 'i', 'f', 'n', 'd', 'e', 'f', 0, 0)) {
        pp_skip_hspace();
        int id = pp_read_ident();
        pp_active[pp_sp] = (cur_act && !is_mac_def(id)) ? 1 : 0;
        pp_sp++;
    } else if (pool_eq_lit(dir, 'i', 'f', 0, 0, 0, 0, 0, 0)) {
        int cond = pp_eval_if();
        pp_active[pp_sp] = (cur_act && cond) ? 1 : 0;
        pp_sp++;
    } else if (pool_eq_lit(dir, 'e', 'l', 's', 'e', 0, 0, 0, 0)) {
        if (pp_sp > 0) {
            int parent = (pp_sp > 1) ? pp_active[pp_sp - 2] : 1;
            pp_active[pp_sp - 1] = (parent && !pp_active[pp_sp - 1]) ? 1 : 0;
        }
    } else if (pool_eq_lit(dir, 'e', 'n', 'd', 'i', 'f', 0, 0, 0)) {
        if (pp_sp > 0) pp_sp--;
    } else if (pool_eq_lit(dir, 'd', 'e', 'f', 'i', 'n', 'e', 0, 0)) {
        if (cur_act) {
            pp_skip_hspace();
            int id = pp_read_ident();
            pp_skip_hspace();
            int val = 1;
            if (src_pos < src_len && src[src_pos] != 10 && src[src_pos] != 13 && src[src_pos] != '/') {
                val = pp_read_atom();
            }
            def_mac(id, val);
        }
    } else if (pool_eq_lit(dir, 'u', 'n', 'd', 'e', 'f', 0, 0, 0)) {
        if (cur_act) {
            pp_skip_hspace();
            int id = pp_read_ident();
            undef_mac(id);
        }
    } else if (pool_eq_lit(dir, 'i', 'n', 'c', 'l', 'u', 'd', 'e', 0)) {
        if (cur_act) {
            pp_skip_hspace();
            if (src_pos < src_len && src[src_pos] == '"') {
                src_pos++;
                unsigned char *fname = malloc(256);
                int fl = 0;
                while (src_pos < src_len && src[src_pos] != '"' && fl < 250) {
                    fname[fl] = src[src_pos];
                    fl++;
                    src_pos++;
                }
                fname[fl] = 0;
                if (src_pos < src_len && src[src_pos] == '"') src_pos++;
                pp_skip_line();

                /* Compute module name (strip path and .h/.c extension) */
                int base = 0;
                int k = 0;
                while (k < fl) {
                    if (fname[k] == '/' || fname[k] == '\\') base = k + 1;
                    k++;
                }
                int mod_off = pool_len;
                k = base;
                while (k < fl && fname[k] != '.') {
                    pool[pool_len] = fname[k];
                    pool_len++;
                    k++;
                }
                pool[pool_len] = 0;
                pool_len++;

                int *fp = __fopen_r(fname);
                free(fname);
                if (fp != 0) {
                    int *hbuf = malloc(65536 * 4);
                    int hlen = 0;
                    while (hlen < 65530) {
                        int ch = __fgetc(fp);
                        if (ch < 0) break;
                        hbuf[hlen] = ch;
                        hlen++;
                    }
                    __fclose(fp);
                    if (out_mode == 0) {
                        /* Standalone unity build: splice header into src */
                        int rem = src_len - src_pos;
                        if (src_len + hlen + 2 < 250000) {
                            memmove(src + src_pos + hlen + 1, src + src_pos, rem * 4);
                            memcpy(src + src_pos, hbuf, hlen * 4);
                            src[src_pos + hlen] = 10;
                            src_len = src_len + hlen + 1;
                        }
                    } else {
                        /* Modular mode: parse header declarations as imports */
                        int *s_src = src; int s_pos = src_pos; int s_len = src_len; int s_line = src_line;
                        int s_tok = tok; int s_num = tok_num; int s_id = tok_id;
                        int s_hdr = in_hdr_mod;
                        src = hbuf; src_pos = 0; src_len = hlen; src_line = 1;
                        in_hdr_mod = mod_off;
                        next_tok();
                        parse_program();
                        src = s_src; src_pos = s_pos; src_len = s_len; src_line = s_line;
                        tok = s_tok; tok_num = s_num; tok_id = s_id;
                        in_hdr_mod = s_hdr;
                    }
                    free(hbuf);
                }
                return;
            }
        }
    }
    pp_skip_line();
}

int is_mem_fn(int a) {
    if (pool_eq_lit(a, 'm', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 1;
    if (pool_eq_lit(a, 'c', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 1;
    if (pool_eq_lit(a, 'f', 'r', 'e', 'e', 0, 0, 0, 0)) return 1;
    return 0;
}

int is_bitwidth(int a) {
    if (pool[a] != '_' || pool[a + 1] != '_') return 0;
    if (pool[a + 2] != 'b' || pool[a + 3] != 'i' || pool[a + 4] != 't') return 0;
    if (pool[a + 5] != 'w' || pool[a + 6] != 'i' || pool[a + 7] != 'd') return 0;
    if (pool[a + 8] != 't' || pool[a + 9] != 'h' || pool[a + 10] != 0) return 0;
    return 1;
}

void next_tok() {
    while (1) {
        while (src_pos < src_len && (src[src_pos] == ' ' || src[src_pos] == 9 || src[src_pos] == 13 || src[src_pos] == 10)) {
            if (src[src_pos] == 10) src_line++;
            src_pos++;
        }
        if (src_pos >= src_len) {
            tok = 0;
            return;
        }
        if (src[src_pos] == '#') {
            handle_pp();
            continue;
        }
        if (pp_sp > 0 && !pp_active[pp_sp - 1]) {
            pp_skip_line();
            continue;
        }
        if (src[src_pos] == '/' && src_pos + 1 < src_len && src[src_pos + 1] == '/') {
            while (src_pos < src_len && src[src_pos] != 10) src_pos++;
            continue;
        }
        if (src[src_pos] == '/' && src_pos + 1 < src_len && src[src_pos + 1] == '*') {
            src_pos += 2;
            while (src_pos + 1 < src_len && !(src[src_pos] == '*' && src[src_pos + 1] == '/')) {
                if (src[src_pos] == 10) src_line++;
                src_pos++;
            }
            if (src_pos + 1 < src_len) src_pos += 2;
            continue;
        }
        break;
    }

    int c = src[src_pos];

    /* Number (decimal or 0x hex) */
    if (is_digit(c)) {
        int v = 0;
        if (c == '0' && src_pos + 1 < src_len && (src[src_pos + 1] == 'x' || src[src_pos + 1] == 'X')) {
            src_pos += 2;
            while (src_pos < src_len && is_hex(src[src_pos])) {
                v = v * 16 + hex_val(src[src_pos]);
                src_pos++;
            }
        } else {
            while (src_pos < src_len && is_digit(src[src_pos])) {
                v = v * 10 + (src[src_pos] - '0');
                src_pos++;
            }
        }
        tok = 1;
        tok_num = v;
        return;
    }

    /* Char literal */
    if (c == '\'') {
        src_pos++;
        int v = 0;
        if (src[src_pos] == '\\') {
            src_pos++;
            v = parse_esc();
        } else {
            v = src[src_pos];
            src_pos++;
        }
        if (src[src_pos] == '\'') src_pos++;
        tok = 1;
        tok_num = v;
        return;
    }

    /* String literal */
    if (c == '"') {
        src_pos++;
        str_len = 0;
        while (src_pos < src_len && src[src_pos] != '"') {
            int ch = 0;
            if (src[src_pos] == '\\') {
                src_pos++;
                ch = parse_esc();
            } else {
                ch = src[src_pos];
                src_pos++;
            }
            str_buf[str_len] = ch;
            str_len++;
        }
        if (src[src_pos] == '"') src_pos++;
        tok = 2;
        return;
    }

    /* Identifier or keyword */
    if (is_alpha(c)) {
        int start = pool_len;
        while (src_pos < src_len && (is_alpha(src[src_pos]) || is_digit(src[src_pos]))) {
            pool[pool_len] = src[src_pos];
            pool_len++;
            src_pos++;
        }
        pool[pool_len] = 0;
        pool_len++;
        tok_id = start;

        if (pool_eq_lit(start, 'i', 'n', 't', 0, 0, 0, 0, 0)) { tok = 10; return; }
        if (pool_eq_lit(start, 'v', 'o', 'i', 'd', 0, 0, 0, 0)) { tok = 11; return; }
        if (pool_eq_lit(start, 'i', 'f', 0, 0, 0, 0, 0, 0)) { tok = 12; return; }
        if (pool_eq_lit(start, 'e', 'l', 's', 'e', 0, 0, 0, 0)) { tok = 13; return; }
        if (pool_eq_lit(start, 'w', 'h', 'i', 'l', 'e', 0, 0, 0)) { tok = 14; return; }
        if (pool_eq_lit(start, 'f', 'o', 'r', 0, 0, 0, 0, 0)) { tok = 15; return; }
        if (pool_eq_lit(start, 'r', 'e', 't', 'u', 'r', 'n', 0, 0)) { tok = 16; return; }
        if (pool_eq_lit(start, 'b', 'r', 'e', 'a', 'k', 0, 0, 0)) { tok = 17; return; }
        if (pool_eq_lit(start, 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e')) { tok = 18; return; }
        if (pool_eq_lit(start, 'c', 'h', 'a', 'r', 0, 0, 0, 0)) { tok = 130; return; }
        if (pool_eq_lit(start, 's', 'h', 'o', 'r', 't', 0, 0, 0)) { tok = 131; return; }
        if (pool_eq_lit(start, 'u', 'n', 's', 'i', 'g', 'n', 'e', 'd')) { tok = 132; return; }
        if (pool_eq_lit(start, 's', 'i', 'g', 'n', 'e', 'd', 0, 0)) { tok = 133; return; }
        if (pool_eq_lit(start, 's', 'i', 'z', 'e', 'o', 'f', 0, 0)) { tok = 134; return; }
        if (pool_eq_lit(start, 'e', 'x', 't', 'e', 'r', 'n', 0, 0)) { tok = 135; return; }
        int midx = find_mac(start);
        if (midx >= 0 && mac_def[midx]) {
            tok = 1;
            tok_num = mac_val[midx];
            return;
        }
        tok = 3;
        return;
    }

    /* Two-char operators */
    int c2 = 0;
    if (src_pos + 1 < src_len) c2 = src[src_pos + 1];
    if (c == '=' && c2 == '=') { src_pos += 2; tok = 20; return; }
    if (c == '!' && c2 == '=') { src_pos += 2; tok = 21; return; }
    if (c == '<' && c2 == '=') { src_pos += 2; tok = 22; return; }
    if (c == '>' && c2 == '=') { src_pos += 2; tok = 23; return; }
    if (c == '&' && c2 == '&') { src_pos += 2; tok = 24; return; }
    if (c == '|' && c2 == '|') { src_pos += 2; tok = 25; return; }
    if (c == '<' && c2 == '<') { src_pos += 2; tok = 26; return; }
    if (c == '>' && c2 == '>') { src_pos += 2; tok = 27; return; }
    if (c == '+' && c2 == '+') { src_pos += 2; tok = 28; return; }
    if (c == '-' && c2 == '-') { src_pos += 2; tok = 29; return; }
    if (c == '+' && c2 == '=') { src_pos += 2; tok = 30; return; }
    if (c == '-' && c2 == '=') { src_pos += 2; tok = 31; return; }
    if (c == '*' && c2 == '=') { src_pos += 2; tok = 32; return; }
    if (c == '/' && c2 == '=') { src_pos += 2; tok = 33; return; }
    if (c == '%' && c2 == '=') { src_pos += 2; tok = 34; return; }

    src_pos++;
    tok = c;
}

void expect(int ch) {
    if (tok != ch) {
        printf("# SYNTAX_ERROR expected %d got %d\n", ch, tok);
    }
    next_tok();
}

/* --- Type Helpers --- */
/* Type codes: 1=int, 2=char, 3=unsigned char, 4=short, 5=unsigned short, 6=unsigned int, 7=void */
int is_type_tok(int t) {
    if (t == 10 || t == 11) return 1;
    if (t >= 130 && t <= 133) return 1;
    return 0;
}

int parse_base_type() {
    int is_uns = 0;
    int kind = 0; /* 0=int, 1=char, 2=short, 3=void */
    while (is_type_tok(tok)) {
        if (tok == 132) is_uns = 1;
        else if (tok == 130) kind = 1;
        else if (tok == 131) kind = 2;
        else if (tok == 11) kind = 3;
        next_tok();
    }
    if (kind == 3) return 7;
    if (kind == 1) return is_uns ? 3 : 2;
    if (kind == 2) return is_uns ? 5 : 4;
    return is_uns ? 6 : 1;
}

void e_fmt_tok(int bt) {
    if (bt == 2) { ech('\''); ech('b'); ech('\''); }
    else if (bt == 3) { ech('\''); ech('B'); ech('\''); }
    else if (bt == 4) { ech('\''); ech('h'); ech('\''); }
    else if (bt == 5) { ech('\''); ech('H'); ech('\''); }
    else if (bt == 6) { e_s4('_', 'U', '3', '2'); }
    else { e_s4('_', 'I', '3', '2'); }
}

void print_fmt_tok(int bt) {
    if (bt == 2) printf("'b'");
    else if (bt == 3) printf("'B'");
    else if (bt == 4) printf("'h'");
    else if (bt == 5) printf("'H'");
    else if (bt == 6) printf("_U32");
    else printf("_I32");
}

/* --- Symbol Table Helpers --- */
int find_loc(int name_off) {
    int i = n_loc - 1;
    while (i >= 0) {
        if (pool_eq(loc_name[i], name_off)) return i;
        i--;
    }
    return -1;
}

int find_glb(int name_off) {
    int i = n_glb - 1;
    while (i >= 0) {
        if (pool_eq(glb_name[i], name_off)) return i;
        i--;
    }
    return -1;
}

void add_loc(int name_off, int is_ptr) {
    loc_name[n_loc] = name_off;
    loc_ptr[n_loc] = is_ptr;
    n_loc++;
}

void reg_fn(int name_off, int ret_kind) {
    int i = 0;
    while (i < n_fn) {
        if (pool_eq(fn_name[i], name_off)) {
            fn_ret[i] = ret_kind;
            return;
        }
        i++;
    }
    fn_name[n_fn] = name_off;
    fn_ret[n_fn] = ret_kind;
    n_fn++;
}

int get_fn_ret(int name_off) {
    if (pool_eq_lit(name_off, 'm', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 7;
    if (pool_eq_lit(name_off, 'c', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 7;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 'c', 'p', 'y', 0, 0)) return 7;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 'm', 'o', 'v', 'e', 0)) return 7;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 's', 'e', 't', 0, 0)) return 7;
    if (pool[name_off] == '_' && pool[name_off + 1] == '_' && pool[name_off + 2] == 'f' && pool[name_off + 3] == 'o' && pool[name_off + 4] == 'p' && pool[name_off + 5] == 'e' && pool[name_off + 6] == 'n' && pool[name_off + 7] == '_' && pool[name_off + 8] == 'r' && pool[name_off + 9] == 0) return 7;
    int i = 0;
    while (i < n_fn) {
        if (pool_eq(fn_name[i], name_off)) return fn_ret[i];
        i++;
    }
    return 0;
}

int is_sym_ptr(int name_off) {
    int idx = find_loc(name_off);
    if (idx >= 0) return loc_ptr[idx];
    idx = find_glb(name_off);
    if (idx >= 0) return glb_ptr[idx];
    idx = find_ext(name_off);
    if (idx >= 0) return ext_ptr[idx];
    return 0;
}

int is_builtin_fn(int name_off) {
    if (pool_eq_lit(name_off, 'g', 'e', 't', 'c', 'h', 'a', 'r', 0)) return 1;
    if (pool_eq_lit(name_off, 'p', 'u', 't', 'c', 'h', 'a', 'r', 0)) return 1;
    if (pool_eq_lit(name_off, 'p', 'r', 'i', 'n', 't', 'f', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'm', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'c', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'f', 'r', 'e', 'e', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'e', 'x', 'i', 't', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 'c', 'p', 'y', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 'm', 'o', 'v', 'e', 0)) return 1;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 's', 'e', 't', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'a', 't', 'o', 'i', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(name_off, '_', '_', 'f', 'g', 'e', 't', 'c', 0)) return 1;
    if (pool_eq_lit(name_off, '_', '_', 'f', 'c', 'l', 'o', 's', 'e')) return 1;
    if (pool[name_off] == '_' && pool[name_off + 1] == '_' && pool[name_off + 2] == 'f' && pool[name_off + 3] == 'o' && pool[name_off + 4] == 'p' && pool[name_off + 5] == 'e' && pool[name_off + 6] == 'n' && pool[name_off + 7] == '_' && pool[name_off + 8] == 'r' && pool[name_off + 9] == 0) return 1;
    return 0;
}

/* --- Expression Parser (returns offset of null-terminated Python expr in ebuf) --- */

int parse_primary() {
    if (tok == 1) {
        int s = epos;
        e_int(tok_num);
        eend();
        expr_is_ptr = 0;
        next_tok();
        return s;
    }
    if (tok == 2) {
        int s = epos;
        e_py_string();
        eend();
        expr_is_ptr = 1;
        next_tok();
        return s;
    }
    if (tok == '(') {
        next_tok();
        int inner = parse_expr();
        int ip = expr_is_ptr;
        expect(')');
        int cur = epos;
        ech('(');
        ecopy(inner);
        ech(')');
        eend();
        while (tok == '[') {
            next_tok();
            int idx = parse_expr();
            expect(']');
            int nxt = epos;
            ecopy(cur);
            ech('[');
            ecopy(idx);
            ech(']');
            eend();
            cur = nxt;
            ip = 0;
        }
        expr_is_ptr = ip;
        return cur;
    }
    if (tok == 3) {
        int name = tok_id;
        next_tok();

        /* Function call */
        if (tok == '(') {
            next_tok();
            int *args = malloc(32 * 4);
            int nargs = 0;
            if (tok != ')') {
                while (1) {
                    args[nargs] = parse_assign();
                    nargs++;
                    if (tok == ',') { next_tok(); continue; }
                    break;
                }
            }
            expect(')');
            if (is_bitwidth(name) && nargs == 1) {
                int s = epos;
                ech('('); ech('(');
                ecopy(args[0]);
                e_s6(')', ' ', '&', ' ', '4', '2');
                e_s6('9', '4', '9', '6', '7', '2');
                e_s6('9', '5', ')', '.', 'b', 'i');
                e_s6('t', '_', 'l', 'e', 'n', 'g');
                e_s4('t', 'h', '(', ')');
                eend();
                free(args);
                expr_is_ptr = 0;
                return s;
            }
            int s = epos;
            if (is_builtin_fn(name)) {
                ech('_');
                epool(name);
            } else {
                e_py_ident(name);
            }
            ech('(');
            int i = 0;
            while (i < nargs) {
                if (i > 0) { ech(','); ech(' '); }
                ecopy(args[i]);
                i++;
            }
            if (is_mem_fn(name)) {
                if (nargs > 0) { ech(','); ech(' '); }
                e_int(src_line);
            }
            ech(')');
            eend();
            free(args);
            expr_is_ptr = get_fn_ret(name);
            return s;
        }

        /* Postfix ++ / -- on variable inside expression */
        if (tok == 28 || tok == 29) {
            int is_inc = (tok == 28);
            next_tok();
            int s = epos;
            ech('('); ech('(');
            e_py_ident(name);
            e_s4(' ', ':', '=', ' ');
            e_py_ident(name);
            if (is_inc) e_s6(' ', '+', ' ', '1', ')', ' ');
            else e_s6(' ', '-', ' ', '1', ')', ' ');
            if (is_inc) e_s4('-', ' ', '1', ')');
            else e_s4('+', ' ', '1', ')');
            eend();
            expr_is_ptr = 0;
            return s;
        }

        /* Array indexing a[i] (possibly followed by ++ / --) */
        if (tok == '[') {
            int cur = epos;
            e_py_ident(name);
            eend();
            while (tok == '[') {
                next_tok();
                int idx = parse_expr();
                expect(']');
                /* Check for postfix ++ / -- right after ] */
                if (tok == 28 || tok == 29) {
                    int is_inc = (tok == 28);
                    next_tok();
                    int s = epos;
                    e_s6('_', 'a', 'i', 'n', 'c', '(');
                    ecopy(cur);
                    ech(','); ech(' ');
                    ecopy(idx);
                    ech(','); ech(' ');
                    if (is_inc) ech('1');
                    else { ech('-'); ech('1'); }
                    ech(')');
                    eend();
                    expr_is_ptr = 0;
                    return s;
                }
                int nxt = epos;
                ecopy(cur);
                ech('[');
                ecopy(idx);
                ech(']');
                eend();
                cur = nxt;
            }
            expr_is_ptr = 0;
            return cur;
        }

        /* Plain variable */
        int s = epos;
        e_py_ident(name);
        eend();
        expr_is_ptr = is_sym_ptr(name);
        return s;
    }

    int s = epos;
    ech('0');
    eend();
    expr_is_ptr = 0;
    return s;
}

int parse_unary() {
    if (tok == 134) { /* sizeof */
        next_tok();
        expect('(');
        int sz = 4;
        if (is_type_tok(tok)) {
            int bt = parse_base_type();
            int is_p = 0;
            while (tok == '*') { is_p = 1; next_tok(); }
            if (is_p) sz = 8;
            else if (bt == 2 || bt == 3) sz = 1;
            else if (bt == 4 || bt == 5) sz = 2;
            else sz = 4;
        } else {
            int depth = 0;
            while (tok != 0 && !(depth == 0 && tok == ')')) {
                if (tok == '(') depth++;
                else if (tok == ')') depth--;
                next_tok();
            }
            sz = 4;
        }
        expect(')');
        int s = epos;
        e_int(sz);
        eend();
        expr_is_ptr = 0;
        return s;
    }
    if (tok == '(') {
        int saved_pos = src_pos;
        int saved_line = src_line;
        int saved_pool = pool_len;
        next_tok();
        if (is_type_tok(tok)) {
            int bt = parse_base_type();
            int is_p = 0;
            while (tok == '*') { is_p = 1; next_tok(); }
            expect(')');
            int a = parse_unary();
            int s = epos;
            if (is_p) {
                if (bt >= 1 && bt <= 6) {
                    e_s6('_', 'c', 'a', 's', 't', '(');
                    ecopy(a);
                    ech(','); ech(' ');
                    e_fmt_tok(bt);
                    ech(')');
                } else {
                    ecopy(a);
                }
                eend();
                expr_is_ptr = bt;
                return s;
            }
            if (bt == 3) { /* unsigned char */
                ech('('); ech('('); ecopy(a); e_s6(')', ' ', '&', ' ', '2', '5'); ech('5'); ech(')');
            } else if (bt == 2) { /* signed char */
                e_s4('(', '(', '(', '('); ecopy(a); e_s6(')', ' ', '&', ' ', '2', '5'); e_s6('5', ')', ' ', '^', ' ', '1'); e_s6('2', '8', ')', ' ', '-', ' '); e_s4('1', '2', '8', ')');
            } else if (bt == 5) { /* unsigned short */
                ech('('); ech('('); ecopy(a); e_s6(')', ' ', '&', ' ', '6', '5'); e_s4('5', '3', '5', ')');
            } else if (bt == 4) { /* signed short */
                e_s4('(', '(', '(', '('); ecopy(a); e_s6(')', ' ', '&', ' ', '6', '5'); e_s6('5', '3', '5', ')', ' ', '^'); e_s6(' ', '3', '2', '7', '6', '8'); e_s6(')', ' ', '-', ' ', '3', '2'); e_s4('7', '6', '8', ')');
            } else if (bt == 6) { /* unsigned int */
                e_s4('_', 'u', '3', '2'); ech('('); ecopy(a); ech(')');
            } else if (bt == 1) { /* signed int */
                e_s4('_', 'i', '3', '2'); ech('('); ecopy(a); ech(')');
            } else {
                ecopy(a);
            }
            eend();
            expr_is_ptr = 0;
            return s;
        }
        src_pos = saved_pos;
        src_line = saved_line;
        pool_len = saved_pool;
        tok = '(';
    }
    if (tok == '-') {
        next_tok();
        int a = parse_unary();
        int s = epos;
        ech('('); ech('-');
        ecopy(a);
        ech(')');
        eend();
        expr_is_ptr = 0;
        return s;
    }
    if (tok == '+') {
        next_tok();
        return parse_unary();
    }
    if (tok == '!') {
        next_tok();
        int a = parse_unary();
        int s = epos;
        e_s6('(', '0', ' ', 'i', 'f', ' ');
        ecopy(a);
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        ech('1'); ech(')');
        eend();
        expr_is_ptr = 0;
        return s;
    }
    if (tok == '~') {
        next_tok();
        int a = parse_unary();
        int s = epos;
        ech('('); ech('~');
        ecopy(a);
        ech(')');
        eend();
        expr_is_ptr = 0;
        return s;
    }
    if (tok == '*') {
        next_tok();
        int a = parse_unary();
        int s = epos;
        ech('(');
        ecopy(a);
        e_s4(')', '[', '0', ']');
        eend();
        expr_is_ptr = 0;
        return s;
    }
    if (tok == 28 || tok == 29) {
        int is_inc = (tok == 28);
        next_tok();
        int name = tok_id;
        next_tok();
        int s = epos;
        ech('(');
        e_py_ident(name);
        e_s4(' ', ':', '=', ' ');
        e_py_ident(name);
        if (is_inc) e_s4(' ', '+', ' ', '1');
        else e_s4(' ', '-', ' ', '1');
        ech(')');
        eend();
        expr_is_ptr = 0;
        return s;
    }
    return parse_primary();
}

int parse_mul() {
    int a = parse_unary();
    int lp = expr_is_ptr;
    while (tok == '*' || tok == '/' || tok == '%') {
        int op = tok;
        next_tok();
        int b = parse_unary();
        int s = epos;
        if (op == '*') {
            ech('(');
            ecopy(a);
            e_s4(' ', '*', ' ', 0);
            ecopy(b);
            ech(')');
        } else if (op == '/') {
            e_s6('_', 'c', 'd', 'i', 'v', '(');
            ecopy(a);
            ech(','); ech(' ');
            ecopy(b);
            ech(')');
        } else {
            e_s6('_', 'c', 'm', 'o', 'd', '(');
            ecopy(a);
            ech(','); ech(' ');
            ecopy(b);
            ech(')');
        }
        eend();
        a = s;
        lp = 0;
    }
    expr_is_ptr = lp;
    return a;
}

int parse_add() {
    int a = parse_mul();
    int lp = expr_is_ptr;
    while (tok == '+' || tok == '-') {
        int op = tok;
        next_tok();
        int b = parse_mul();
        int rp = expr_is_ptr;
        int s = epos;
        if (lp && !rp) {
            e_s6('_', 'p', 'a', 'd', 'd', '(');
            ecopy(a);
            ech(','); ech(' ');
            if (op == '-') { ech('-'); ech('('); ecopy(b); ech(')'); }
            else ecopy(b);
            ech(')');
            eend();
            a = s;
        } else {
            ech('(');
            ecopy(a);
            ech(' '); ech(op); ech(' ');
            ecopy(b);
            ech(')');
            eend();
            a = s;
            lp = 0;
        }
    }
    expr_is_ptr = lp;
    return a;
}

int parse_shift() {
    int a = parse_add();
    int lp = expr_is_ptr;
    while (tok == 26 || tok == 27) {
        int op = tok;
        next_tok();
        int b = parse_add();
        int s = epos;
        ech('(');
        ecopy(a);
        if (op == 26) e_s4(' ', '<', '<', ' ');
        else e_s4(' ', '>', '>', ' ');
        ecopy(b);
        ech(')');
        eend();
        a = s;
        lp = 0;
    }
    expr_is_ptr = lp;
    return a;
}

int parse_rel() {
    int a = parse_shift();
    int lp = expr_is_ptr;
    while (tok == '<' || tok == '>' || tok == 22 || tok == 23) {
        int op = tok;
        next_tok();
        int b = parse_shift();
        int s = epos;
        ech('(');
        ecopy(a);
        if (op == '<') e_s4(' ', '<', ' ', 0);
        else if (op == '>') e_s4(' ', '>', ' ', 0);
        else if (op == 22) e_s4(' ', '<', '=', ' ');
        else e_s4(' ', '>', '=', ' ');
        ecopy(b);
        ech(')');
        eend();
        a = s;
        lp = 0;
    }
    expr_is_ptr = lp;
    return a;
}

int parse_eq() {
    int a = parse_rel();
    int lp = expr_is_ptr;
    while (tok == 20 || tok == 21) {
        int op = tok;
        next_tok();
        int b = parse_rel();
        int s = epos;
        ech('(');
        ecopy(a);
        if (op == 20) e_s4(' ', '=', '=', ' ');
        else e_s4(' ', '!', '=', ' ');
        ecopy(b);
        ech(')');
        eend();
        a = s;
        lp = 0;
    }
    expr_is_ptr = lp;
    return a;
}

int parse_bitand() {
    int a = parse_eq();
    int lp = expr_is_ptr;
    while (tok == '&') {
        next_tok();
        int b = parse_eq();
        int s = epos;
        ech('(');
        ecopy(a);
        e_s4(' ', '&', ' ', 0);
        ecopy(b);
        ech(')');
        eend();
        a = s;
        lp = 0;
    }
    expr_is_ptr = lp;
    return a;
}

int parse_bitxor() {
    int a = parse_bitand();
    int lp = expr_is_ptr;
    while (tok == '^') {
        next_tok();
        int b = parse_bitand();
        int s = epos;
        ech('(');
        ecopy(a);
        e_s4(' ', '^', ' ', 0);
        ecopy(b);
        ech(')');
        eend();
        a = s;
        lp = 0;
    }
    expr_is_ptr = lp;
    return a;
}

int parse_bitor() {
    int a = parse_bitxor();
    int lp = expr_is_ptr;
    while (tok == '|') {
        next_tok();
        int b = parse_bitxor();
        int s = epos;
        ech('(');
        ecopy(a);
        e_s4(' ', '|', ' ', 0);
        ecopy(b);
        ech(')');
        eend();
        a = s;
        lp = 0;
    }
    expr_is_ptr = lp;
    return a;
}

int parse_and() {
    int a = parse_bitor();
    int lp = expr_is_ptr;
    while (tok == 24) {
        next_tok();
        int b = parse_bitor();
        int s = epos;
        e_s6('(', '1', ' ', 'i', 'f', ' ');
        ech('(');
        ecopy(a);
        e_s6(' ', 'a', 'n', 'd', ' ', 0);
        ecopy(b);
        ech(')');
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        ech('0'); ech(')');
        eend();
        a = s;
        lp = 0;
    }
    expr_is_ptr = lp;
    return a;
}

int parse_or() {
    int a = parse_and();
    int lp = expr_is_ptr;
    while (tok == 25) {
        next_tok();
        int b = parse_and();
        int s = epos;
        e_s6('(', '1', ' ', 'i', 'f', ' ');
        ech('(');
        ecopy(a);
        e_s4(' ', 'o', 'r', ' ');
        ecopy(b);
        ech(')');
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        ech('0'); ech(')');
        eend();
        a = s;
        lp = 0;
    }
    expr_is_ptr = lp;
    return a;
}

int parse_ternary() {
    int c = parse_or();
    int lp = expr_is_ptr;
    if (tok == '?') {
        next_tok();
        int tv = parse_expr();
        int tp = expr_is_ptr;
        expect(':');
        int fv = parse_ternary();
        int s = epos;
        ech('(');
        ecopy(tv);
        e_s4(' ', 'i', 'f', ' ');
        ecopy(c);
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        ecopy(fv);
        ech(')');
        eend();
        expr_is_ptr = tp;
        return s;
    }
    expr_is_ptr = lp;
    return c;
}

int parse_assign() {
    if (tok == 3) {
        int saved_pos = src_pos;
        int saved_line = src_line;
        int saved_pool = pool_len;
        int name = tok_id;
        next_tok();

        /* Simple or compound assignment to variable inside expression: (x := ...) */
        if (tok == '=' || (tok >= 30 && tok <= 34)) {
            int op = tok;
            next_tok();
            int rhs = parse_assign();
            int s = epos;
            ech('(');
            e_py_ident(name);
            e_s4(' ', ':', '=', ' ');
            int lpk = is_sym_ptr(name);
            if (op == '=') {
                if (lpk >= 1 && lpk <= 6 && expr_is_ptr != lpk) {
                    e_s6('_', 'c', 'a', 's', 't', '(');
                    ecopy(rhs);
                    ech(','); ech(' ');
                    e_fmt_tok(lpk);
                    ech(')');
                } else {
                    ecopy(rhs);
                }
            } else if (op == 30) {
                ech('('); e_py_ident(name); e_s4(' ', '+', ' ', 0); ecopy(rhs); ech(')');
            } else if (op == 31) {
                ech('('); e_py_ident(name); e_s4(' ', '-', ' ', 0); ecopy(rhs); ech(')');
            } else if (op == 32) {
                ech('('); e_py_ident(name); e_s4(' ', '*', ' ', 0); ecopy(rhs); ech(')');
            } else if (op == 33) {
                e_s6('_', 'c', 'd', 'i', 'v', '('); e_py_ident(name); ech(','); ech(' '); ecopy(rhs); ech(')');
            } else {
                e_s6('_', 'c', 'm', 'o', 'd', '('); e_py_ident(name); ech(','); ech(' '); ecopy(rhs); ech(')');
            }
            ech(')');
            eend();
            expr_is_ptr = is_sym_ptr(name);
            return s;
        }

        /* Array element assignment inside expression: _aset(a, i, val) */
        if (tok == '[') {
            int after_br = src_pos;
            int depth = 1;
            int p = src_pos;
            while (p < src_len && depth > 0) {
                if (src[p] == '[') depth++;
                else if (src[p] == ']') depth--;
                p++;
            }
            while (p < src_len && (src[p] == ' ' || src[p] == 9)) p++;
            if (p < src_len && src[p] == '=' && (p + 1 >= src_len || src[p + 1] != '=')) {
                src_pos = after_br;
                next_tok();
                int idx = parse_expr();
                expect(']');
                expect('=');
                int rhs = parse_assign();
                int s = epos;
                e_s6('_', 'a', 's', 'e', 't', '(');
                e_py_ident(name);
                ech(','); ech(' ');
                ecopy(idx);
                ech(','); ech(' ');
                ecopy(rhs);
                ech(')');
                eend();
                expr_is_ptr = 0;
                return s;
            }
        }

        /* Restore lexer */
        src_pos = saved_pos;
        src_line = saved_line;
        pool_len = saved_pool;
        tok = 3;
        tok_id = name;
    }
    return parse_ternary();
}

int parse_expr() {
    return parse_assign();
}

/* --- Statement-level fast emitter (emits clean `x = rhs`, `a[i] = rhs`, `x += 1`) --- */
void emit_expr_stmt_body() {
    if (tok == 3) {
        int saved_pos = src_pos;
        int saved_line = src_line;
        int saved_pool = pool_len;
        int name = tok_id;
        next_tok();

        /* Standalone x++ / x-- */
        if (tok == 28 || tok == 29) {
            int is_inc = (tok == 28);
            next_tok();
            if (tok == ';' || tok == ')') {
                print_py_ident(name);
                if (is_inc) printf(" += 1");
                else printf(" -= 1");
                return;
            }
        }

        /* Standalone x = rhs / x += rhs / etc. */
        if (tok == '=' || (tok >= 30 && tok <= 34)) {
            int op = tok;
            next_tok();
            int rhs = parse_assign();
            print_py_ident(name);
            int lpk = is_sym_ptr(name);
            if (op == '=') {
                if (lpk >= 1 && lpk <= 6 && expr_is_ptr != lpk) {
                    printf(" = _cast("); print_ebuf(rhs); printf(", "); print_fmt_tok(lpk); putchar(')');
                } else {
                    printf(" = "); print_ebuf(rhs);
                }
            }
            else if (op == 30) { printf(" += "); print_ebuf(rhs); }
            else if (op == 31) { printf(" -= "); print_ebuf(rhs); }
            else if (op == 32) { printf(" *= "); print_ebuf(rhs); }
            else if (op == 33) { printf(" = _cdiv("); print_py_ident(name); printf(", "); print_ebuf(rhs); putchar(')'); }
            else { printf(" = _cmod("); print_py_ident(name); printf(", "); print_ebuf(rhs); putchar(')'); }
            return;
        }

        /* Standalone a[idx] = rhs */
        if (tok == '[') {
            int after_br = src_pos;
            int depth = 1;
            int p = src_pos;
            while (p < src_len && depth > 0) {
                if (src[p] == '[') depth++;
                else if (src[p] == ']') depth--;
                p++;
            }
            while (p < src_len && (src[p] == ' ' || src[p] == 9)) p++;
            if (p < src_len && src[p] == '=' && (p + 1 >= src_len || src[p + 1] != '=')) {
                src_pos = after_br;
                next_tok();
                int idx = parse_expr();
                expect(']');
                expect('=');
                int rhs = parse_assign();
                print_py_ident(name);
                putchar('[');
                print_ebuf(idx);
                printf("] = ");
                print_ebuf(rhs);
                return;
            }
        }

        /* Restore lexer */
        src_pos = saved_pos;
        src_line = saved_line;
        pool_len = saved_pool;
        tok = 3;
        tok_id = name;
    }

    int e = parse_expr();
    print_ebuf(e);
}

/* --- Statements --- */
void parse_local_decl() {
    int bt = parse_base_type();
    while (1) {
        int pk = 0;
        while (tok == '*') { pk = bt; next_tok(); }
        int name = tok_id;
        next_tok();
        add_loc(name, pk);
        emit_indent();
        print_py_ident(name);
        if (tok == '=') {
            next_tok();
            int init = parse_assign();
            if (pk >= 1 && pk <= 6 && expr_is_ptr != pk) {
                printf(" = _cast(");
                print_ebuf(init);
                printf(", ");
                print_fmt_tok(pk);
                printf(")\n");
            } else {
                printf(" = ");
                print_ebuf(init);
                putchar(10);
            }
        } else {
            printf(" = 0\n");
        }
        epos = 0;
        if (tok == ',') { next_tok(); continue; }
        break;
    }
    expect(';');
}

void parse_block() {
    expect('{');
    int saved_loc = n_loc;
    int count = 0;
    while (tok != '}' && tok != 0) {
        if (tok == ';') { next_tok(); continue; }
        if (is_type_tok(tok)) parse_local_decl();
        else parse_stmt();
        count++;
    }
    if (count == 0) {
        emit_indent();
        printf("pass\n");
    }
    expect('}');
    n_loc = saved_loc;
}

void parse_stmt_or_block() {
    if (tok == '{') {
        parse_block();
    } else if (tok == ';') {
        next_tok();
        emit_indent();
        printf("pass\n");
    } else {
        parse_stmt();
    }
}

void parse_stmt() {
    epos = 0;
    if (tok == '{') { parse_block(); return; }
    if (tok == ';') { next_tok(); return; }

    if (tok == 12) { /* if / else if / else */
        next_tok();
        expect('(');
        int cond = parse_expr();
        expect(')');
        emit_indent();
        printf("if ");
        print_ebuf(cond);
        printf(":\n");
        epos = 0;
        indent++;
        parse_stmt_or_block();
        indent--;
        while (tok == 13) {
            next_tok();
            if (tok == 12) {
                next_tok();
                expect('(');
                int c2 = parse_expr();
                expect(')');
                emit_indent();
                printf("elif ");
                print_ebuf(c2);
                printf(":\n");
                epos = 0;
                indent++;
                parse_stmt_or_block();
                indent--;
            } else {
                emit_indent();
                printf("else:\n");
                indent++;
                parse_stmt_or_block();
                indent--;
                break;
            }
        }
        return;
    }

    if (tok == 14) { /* while */
        next_tok();
        expect('(');
        int cond = parse_expr();
        expect(')');
        emit_indent();
        printf("while ");
        print_ebuf(cond);
        printf(":\n");
        epos = 0;
        indent++;
        parse_stmt_or_block();
        indent--;
        return;
    }

    if (tok == 15) { /* for (init; cond; step) — step runs even on continue! */
        next_tok();
        expect('(');
        int saved_loc = n_loc;
        if (is_type_tok(tok)) {
            parse_local_decl();
        } else if (tok != ';') {
            emit_indent();
            emit_expr_stmt_body();
            putchar(10);
            epos = 0;
            expect(';');
        } else {
            expect(';');
        }

        int has_cond = 0;
        int cond_off = 0;
        if (tok != ';') {
            has_cond = 1;
            cond_off = parse_expr();
        }
        expect(';');

        /* Copy cond text out before we reset epos */
        int *cond_save = malloc(1024 * 4);
        int clen = 0;
        if (has_cond) {
            while (ebuf[cond_off + clen] != 0) {
                cond_save[clen] = ebuf[cond_off + clen];
                clen++;
            }
            cond_save[clen] = 0;
        }
        epos = 0;

        /* Save lexer position of step expression */
        int step_pos = src_pos;
        int step_line = src_line;
        int step_tok = tok;
        int step_num = tok_num;
        int step_id = tok_id;
        int has_step = (tok != ')');
        int depth = 0;
        while (tok != 0 && !(depth == 0 && tok == ')')) {
            if (tok == '(') depth++;
            else if (tok == ')') depth--;
            next_tok();
        }
        expect(')');

        for_id++;
        int fid = for_id;
        if (has_step) {
            emit_indent();
            printf("_f%d = True\n", fid);
            emit_indent();
            printf("while True:\n");
            indent++;
            emit_indent();
            printf("if _f%d:\n", fid);
            indent++;
            emit_indent();
            printf("_f%d = False\n", fid);
            indent--;
            emit_indent();
            printf("else:\n");
            indent++;
            /* Emit step from saved lexer state */
            int after_pos = src_pos;
            int after_line = src_line;
            int after_tok = tok;
            int after_num = tok_num;
            int after_id = tok_id;
            src_pos = step_pos; src_line = step_line; tok = step_tok; tok_num = step_num; tok_id = step_id;
            emit_indent();
            emit_expr_stmt_body();
            putchar(10);
            epos = 0;
            src_pos = after_pos; src_line = after_line; tok = after_tok; tok_num = after_num; tok_id = after_id;
            indent--;
            if (has_cond) {
                emit_indent();
                printf("if not (");
                int k = 0;
                while (k < clen) { putchar(cond_save[k]); k++; }
                printf("): break\n");
            }
            parse_stmt_or_block();
            indent--;
        } else {
            emit_indent();
            if (has_cond) {
                printf("while ");
                int k = 0;
                while (k < clen) { putchar(cond_save[k]); k++; }
                printf(":\n");
            } else {
                printf("while True:\n");
            }
            indent++;
            parse_stmt_or_block();
            indent--;
        }
        free(cond_save);
        n_loc = saved_loc;
        return;
    }

    if (tok == 16) { /* return */
        next_tok();
        emit_indent();
        if (tok == ';') {
            next_tok();
            printf("return\n");
        } else {
            int v = parse_expr();
            expect(';');
            printf("return ");
            print_ebuf(v);
            putchar(10);
        }
        epos = 0;
        return;
    }

    if (tok == 17) { /* break */
        next_tok();
        expect(';');
        emit_indent();
        printf("break\n");
        return;
    }

    if (tok == 18) { /* continue */
        next_tok();
        expect(';');
        emit_indent();
        printf("continue\n");
        return;
    }

    emit_indent();
    emit_expr_stmt_body();
    putchar(10);
    epos = 0;
    expect(';');
}

/* --- Top Level --- */
void emit_globals_decl(int *pnames, int nparams) {
    int any = 0;
    int i = 0;
    while (i < n_glb) {
        int shadowed = 0;
        int j = 0;
        while (j < nparams) {
            if (pool_eq(glb_name[i], pnames[j])) shadowed = 1;
            j++;
        }
        if (!shadowed) {
            if (!any) {
                emit_indent();
                printf("global ");
                any = 1;
            } else {
                printf(", ");
            }
            print_py_ident(glb_name[i]);
        }
        i++;
    }
    if (any) putchar(10);
}

void parse_program() {
    while (tok != 0) {
        int is_ext = 0;
        if (tok == 135) { is_ext = 1; next_tok(); }
        int bt = parse_base_type();
        int is_ptr = 0;
        while (tok == '*') { is_ptr = bt; next_tok(); }
        int name = tok_id;
        next_tok();

        if (tok == '(') {
            reg_fn(name, is_ptr);
            next_tok();
            int *pnames = malloc(32 * 4);
            int *pptr = malloc(32 * 4);
            int nparams = 0;
            if (tok != ')') {
                while (1) {
                    int pbt = 1;
                    if (is_type_tok(tok)) pbt = parse_base_type();
                    int pp = 0;
                    while (tok == '*') { pp = pbt; next_tok(); }
                    if (tok == 3) {
                        pnames[nparams] = tok_id;
                        pptr[nparams] = pp;
                        nparams++;
                        next_tok();
                    }
                    if (tok == ',') { next_tok(); continue; }
                    break;
                }
            }
            expect(')');

            /* Forward declaration or imported header prototype */
            if (tok == ';') {
                next_tok();
                if (in_hdr_mod >= 0 && (self_mod < 0 || !pool_eq(in_hdr_mod, self_mod))) {
                    printf("from ");
                    print_pool(in_hdr_mod);
                    printf(" import ");
                    print_py_ident(name);
                    putchar(10);
                }
                free(pnames);
                free(pptr);
                continue;
            }

            if (pool_eq_lit(name, 'm', 'a', 'i', 'n', 0, 0, 0, 0)) main_nparams = nparams;
            n_loc = 0;
            printf("def ");
            print_py_ident(name);
            putchar('(');
            int i = 0;
            while (i < nparams) {
                if (i > 0) printf(", ");
                print_py_ident(pnames[i]);
                add_loc(pnames[i], pptr[i]);
                i++;
            }
            printf("):\n");
            indent = 1;
            emit_globals_decl(pnames, nparams);
            free(pnames);
            free(pptr);
            parse_block();
            indent = 0;
            putchar(10);
        } else {
            /* Global or extern variable */
            int init_val = 0;
            if (tok == '=') {
                next_tok();
                if (tok == '-') { next_tok(); init_val = -tok_num; }
                else init_val = tok_num;
                next_tok();
            }
            expect(';');
            if (is_ext && in_hdr_mod >= 0 && (self_mod < 0 || !pool_eq(in_hdr_mod, self_mod))) {
                ensure_mod_import(in_hdr_mod);
                add_ext(name, in_hdr_mod, is_ptr);
            } else if (!is_ext) {
                glb_name[n_glb] = name;
                glb_ptr[n_glb] = is_ptr;
                n_glb++;
                print_py_ident(name);
                printf(" = %d\n", init_val);
            }
        }
    }
}

void emit_runtime() {
    printf("#!/usr/bin/env python3\n");
    printf("import os, sys\n");
    printf("sys.setrecursionlimit(20000)\n");
    printf("_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'\n");
    printf("_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'\n\n");
    printf("_IN = None\n");
    printf("_INLEN = 0\n");
    printf("_IPOS = 0\n");
    printf("_OUT = bytearray()\n");
    printf("_ARGV = [memoryview(bytearray(a.encode('latin1') + b'\\x00')) for a in sys.argv]\n\n");

    printf("_LIVE = {}\n\n");

    printf("class _Ptr:\n");
    printf("    __slots__ = ('b', 'o')\n");
    printf("    def __init__(self, b, o):\n");
    printf("        self.b = b\n");
    printf("        self.o = o\n");
    printf("    def __getitem__(self, i):\n");
    printf("        idx = self.o + i\n");
    printf("        if idx < 0:\n");
    printf("            raise IndexError('[ASan] negative out-of-bounds pointer read')\n");
    printf("        return self.b[idx]\n");
    printf("    def __setitem__(self, i, v):\n");
    printf("        idx = self.o + i\n");
    printf("        if idx < 0:\n");
    printf("            raise IndexError('[ASan] negative out-of-bounds pointer write')\n");
    printf("        self.b[idx] = v\n\n");

    printf("def _padd(p, k):\n");
    printf("    if isinstance(p, _Ptr):\n");
    printf("        return _Ptr(p.b, p.o + k)\n");
    printf("    return _Ptr(p, k)\n\n");

    printf("def _mv_cast(mv, fmt):\n");
    printf("    if mv.format == fmt:\n");
    printf("        return mv\n");
    printf("    if mv.format == 'B' or fmt == 'B':\n");
    printf("        nmv = mv.cast(fmt)\n");
    printf("    else:\n");
    printf("        tmp = mv.cast('B')\n");
    printf("        nmv = tmp.cast(fmt)\n");
    printf("        tmp.release()\n");
    printf("    ent = _LIVE.get(id(mv.obj))\n");
    printf("    if ent is not None:\n");
    printf("        ent[1].append(nmv)\n");
    printf("    return nmv\n\n");

    printf("def _cast(p, fmt):\n");
    printf("    if isinstance(p, _Ptr):\n");
    printf("        mv = p.b\n");
    printf("        bo = p.o * mv.itemsize\n");
    printf("        nmv = _mv_cast(mv, fmt)\n");
    printf("        return _Ptr(nmv, bo // nmv.itemsize)\n");
    printf("    if isinstance(p, memoryview):\n");
    printf("        return _mv_cast(p, fmt)\n");
    printf("    return p\n\n");

    printf("def _u32(v):\n");
    printf("    return v & 4294967295\n\n");

    printf("def _i32(v):\n");
    printf("    return ((v & 4294967295) ^ 2147483648) - 2147483648\n\n");

    printf("def _cdiv(a, b):\n");
    printf("    if a >= 0 and b > 0:\n");
    printf("        return a // b\n");
    printf("    q = a // b\n");
    printf("    return q + 1 if q < 0 and a %% b else q\n\n");

    printf("def _cmod(a, b):\n");
    printf("    if a >= 0 and b > 0:\n");
    printf("        return a %% b\n");
    printf("    r = a %% b\n");
    printf("    return r - b if r and ((a < 0) != (b < 0)) else r\n\n");

    printf("def _aset(a, i, v):\n");
    printf("    a[i] = v\n");
    printf("    return v\n\n");

    printf("def _ainc(a, i, d):\n");
    printf("    old = a[i]\n");
    printf("    a[i] = old + d\n");
    printf("    return old\n\n");

    printf("def _malloc(n, _ln=0):\n");
    printf("    sz = (n + 3) & ~3 if n > 0 else 0\n");
    printf("    buf = bytearray(sz)\n");
    printf("    mv = memoryview(buf).cast(_I32)\n");
    printf("    _LIVE[id(buf)] = [buf, [mv], n if n > 0 else 0, _ln]\n");
    printf("    return mv\n\n");

    printf("def _calloc(n, sz, _ln=0):\n");
    printf("    return _malloc(n * sz, _ln)\n\n");

    printf("def _free(p, _ln=0):\n");
    printf("    if p == 0 or p is None:\n");
    printf("        return\n");
    printf("    if isinstance(p, _Ptr):\n");
    printf("        if p.o != 0:\n");
    printf("            raise RuntimeError(f'[ASan] invalid free of interior pointer (offset {p.o}) at C line {_ln}')\n");
    printf("        mv = p.b\n");
    printf("    elif isinstance(p, memoryview):\n");
    printf("        mv = p\n");
    printf("    else:\n");
    printf("        raise RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')\n");
    printf("    try:\n");
    printf("        bid = id(mv.obj)\n");
    printf("    except ValueError:\n");
    printf("        raise RuntimeError(f'[ASan] double free detected at C line {_ln}')\n");
    printf("    ent = _LIVE.pop(bid, None)\n");
    printf("    if ent is None:\n");
    printf("        raise RuntimeError(f'[ASan] double or invalid free detected at C line {_ln}')\n");
    printf("    for v in ent[1]:\n");
    printf("        v.release()\n\n");

    printf("def _check_leaks():\n");
    printf("    if not _LIVE or os.environ.get('OTCC_LSAN') == '0':\n");
    printf("        return\n");
    printf("    items = list(_LIVE.values())\n");
    printf("    tot = sum(e[2] for e in items)\n");
    printf("    parts = [f'line {e[3]} ({e[2]} B)' for e in items[:16]]\n");
    printf("    if len(items) > 16:\n");
    printf("        parts.append(f'... +{len(items) - 16} more')\n");
    printf("    sys.stderr.write(f'[ASan/LSan] leaked {len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\\n')\n\n");

    printf("def _bview(p):\n");
    printf("    if isinstance(p, _Ptr):\n");
    printf("        mv = p.b\n");
    printf("        bo = p.o * mv.itemsize\n");
    printf("        if mv.format == 'B':\n");
    printf("            return mv, bo, False\n");
    printf("        return mv.cast('B'), bo, True\n");
    printf("    if p.format == 'B':\n");
    printf("        return p, 0, False\n");
    printf("    return p.cast('B'), 0, True\n\n");

    printf("def _memcpy(dst, src, n):\n");
    printf("    if n > 0:\n");
    printf("        db, do, dr = _bview(dst)\n");
    printf("        sb, so, sr = _bview(src)\n");
    printf("        db[do:do + n] = sb[so:so + n]\n");
    printf("        if dr: db.release()\n");
    printf("        if sr: sb.release()\n");
    printf("    return dst\n\n");

    printf("def _memmove(dst, src, n):\n");
    printf("    if n > 0:\n");
    printf("        db, do, dr = _bview(dst)\n");
    printf("        sb, so, sr = _bview(src)\n");
    printf("        db[do:do + n] = bytes(sb[so:so + n])\n");
    printf("        if dr: db.release()\n");
    printf("        if sr: sb.release()\n");
    printf("    return dst\n\n");

    printf("def _memset(dst, c, n):\n");
    printf("    if n > 0:\n");
    printf("        db, do, dr = _bview(dst)\n");
    printf("        db[do:do + n] = bytes([c & 255]) * n\n");
    printf("        if dr: db.release()\n");
    printf("    return dst\n\n");

    printf("def _getchar():\n");
    printf("    global _IN, _INLEN, _IPOS\n");
    printf("    if _IN is None:\n");
    printf("        _IN = sys.stdin.buffer.read()\n");
    printf("        _INLEN = len(_IN)\n");
    printf("    if _IPOS >= _INLEN:\n");
    printf("        return -1\n");
    printf("    c = _IN[_IPOS]\n");
    printf("    _IPOS += 1\n");
    printf("    return c\n\n");

    printf("def _atoi(p):\n");
    printf("    i = 0\n");
    printf("    while p[i] in (32, 9, 10, 13): i += 1\n");
    printf("    s = 1\n");
    printf("    if p[i] == 45: s = -1; i += 1\n");
    printf("    elif p[i] == 43: i += 1\n");
    printf("    v = 0\n");
    printf("    while 48 <= p[i] <= 57:\n");
    printf("        v = v * 10 + (p[i] - 48)\n");
    printf("        i += 1\n");
    printf("    return s * v\n\n");

    printf("def ___fopen_r(p):\n");
    printf("    bs = bytearray()\n");
    printf("    i = 0\n");
    printf("    while p[i] != 0:\n");
    printf("        bs.append(p[i])\n");
    printf("        i += 1\n");
    printf("    try:\n");
    printf("        return open(bs.decode('latin1'), 'rb')\n");
    printf("    except OSError:\n");
    printf("        return 0\n\n");

    printf("def ___fgetc(f):\n");
    printf("    b = f.read(1)\n");
    printf("    return b[0] if b else -1\n\n");

    printf("def ___fclose(f):\n");
    printf("    f.close()\n\n");

    printf("def _putchar(c):\n");
    printf("    _OUT.append(c & 255)\n");
    printf("    return c & 255\n\n");

    printf("def _printf(fmt, *args):\n");
    printf("    ai = 0\n");
    printf("    i = 0\n");
    printf("    n = len(fmt)\n");
    printf("    out = []\n");
    printf("    while i < n:\n");
    printf("        if fmt[i] == '%%' and i + 1 < n:\n");
    printf("            c = fmt[i + 1]\n");
    printf("            if c == '%%':\n");
    printf("                out.append('%%')\n");
    printf("                i += 2\n");
    printf("                continue\n");
    printf("            if c == 'd' or c == 'i':\n");
    printf("                out.append(str(int(args[ai])))\n");
    printf("                ai += 1\n");
    printf("                i += 2\n");
    printf("                continue\n");
    printf("            if c == 's':\n");
    printf("                out.append(str(args[ai]))\n");
    printf("                ai += 1\n");
    printf("                i += 2\n");
    printf("                continue\n");
    printf("            if c == 'c':\n");
    printf("                out.append(chr(int(args[ai]) & 255))\n");
    printf("                ai += 1\n");
    printf("                i += 2\n");
    printf("                continue\n");
    printf("        out.append(fmt[i])\n");
    printf("        i += 1\n");
    printf("    data = ''.join(out).encode('latin1')\n");
    printf("    _OUT.extend(data)\n");
    printf("    return len(data)\n\n");

    printf("def _exit(code):\n");
    printf("    sys.stdout.buffer.write(_OUT)\n");
    printf("    _check_leaks()\n");
    printf("    sys.exit(int(code))\n\n");
    printf("__all__ = ['_I32','_U32','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_u32','_i32','_cdiv','_cmod','_aset','_ainc','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_printf','_exit']\n\n");
}

int main(int argc, char **argv) {
    out_mode = 0;
    main_nparams = 0;
    in_hdr_mod = -1;
    self_mod = -1;
    if (argc >= 2 && argv[1][0] == '-' && argv[1][1] == '-') {
        if (argv[1][2] == 'e') {
            emit_runtime();
            return 0;
        }
        if (argv[1][2] == 'm') out_mode = 1;
        if (argv[1][2] == 'u') out_mode = 2;
    }
    src = malloc(250000 * 4);
    pool = malloc(250000 * 4);
    ebuf = malloc(250000 * 4);
    str_buf = malloc(16384 * 4);
    loc_name = malloc(512 * 4);
    loc_ptr = malloc(512 * 4);
    glb_name = malloc(512 * 4);
    glb_ptr = malloc(512 * 4);
    fn_name = malloc(512 * 4);
    fn_ret = malloc(512 * 4);
    mac_name = malloc(256 * 4);
    mac_val = malloc(256 * 4);
    mac_def = malloc(256 * 4);
    n_mac = 0;
    pp_active = malloc(64 * 4);
    pp_sp = 0;
    ext_name = malloc(256 * 4);
    ext_mod = malloc(256 * 4);
    ext_ptr = malloc(256 * 4);
    n_ext = 0;
    imp_mod = malloc(64 * 4);
    n_imp = 0;
    if (out_mode == 1 && argc >= 3) {
        self_mod = pool_len;
        int ai = 0;
        while (argv[2][ai] != 0) {
            pool[pool_len] = argv[2][ai];
            pool_len++;
            ai++;
        }
        pool[pool_len] = 0;
        pool_len++;
    }

    /* Predefined dialect macros: __OTCC_PY__ = 4, __OTCC_PY_VERSION__ = 400 */
    int m1 = pool_len;
    pool[pool_len++] = '_'; pool[pool_len++] = '_'; pool[pool_len++] = 'O'; pool[pool_len++] = 'T';
    pool[pool_len++] = 'C'; pool[pool_len++] = 'C'; pool[pool_len++] = '_'; pool[pool_len++] = 'P';
    pool[pool_len++] = 'Y'; pool[pool_len++] = '_'; pool[pool_len++] = '_'; pool[pool_len++] = 0;
    def_mac(m1, 6);

    int m2 = pool_len;
    pool[pool_len++] = '_'; pool[pool_len++] = '_'; pool[pool_len++] = 'O'; pool[pool_len++] = 'T';
    pool[pool_len++] = 'C'; pool[pool_len++] = 'C'; pool[pool_len++] = '_'; pool[pool_len++] = 'P';
    pool[pool_len++] = 'Y'; pool[pool_len++] = '_'; pool[pool_len++] = 'V'; pool[pool_len++] = 'E';
    pool[pool_len++] = 'R'; pool[pool_len++] = 'S'; pool[pool_len++] = 'I'; pool[pool_len++] = 'O';
    pool[pool_len++] = 'N'; pool[pool_len++] = '_'; pool[pool_len++] = '_'; pool[pool_len++] = 0;
    def_mac(m2, 600);

    src_len = 0;
    while (1) {
        int ch = getchar();
        if (ch < 0) break;
        src[src_len] = ch;
        src_len++;
    }
    src_pos = 0;
    src_line = 1;
    if (src_len >= 3 && src[0] == 239 && src[1] == 187 && src[2] == 191) {
        src_pos = 3;
    }

    if (out_mode == 0) {
        emit_runtime();
    } else {
        printf("#!/usr/bin/env python3\n");
        printf("import sys\n");
        printf("from otcc_rt import *\n\n");
    }
    next_tok();
    parse_program();

    if (out_mode != 1) {
        printf("if __name__ == '__main__':\n");
        if (main_nparams == 2) printf("    _rc = main(len(_ARGV), _ARGV)\n");
        else printf("    _rc = main()\n");
        printf("    sys.stdout.buffer.write(_OUT)\n");
        printf("    _check_leaks()\n");
        printf("    if isinstance(_rc, int) and _rc != 0:\n");
        printf("        sys.exit(_rc)\n");
    }
    free(src); free(pool); free(ebuf); free(str_buf);
    free(loc_name); free(loc_ptr); free(glb_name); free(glb_ptr);
    free(fn_name); free(fn_ret);
    free(mac_name); free(mac_val); free(mac_def); free(pp_active);
    free(ext_name); free(ext_mod); free(ext_ptr); free(imp_mod);
    return 0;
}
