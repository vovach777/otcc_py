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
 *   ./stage0 < otcc_py.c > otcc_py.py
 *   python3 otcc_py.py < otcc_py.c > stage2.py
 *   cmp otcc_py.py stage2.py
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
int tok_is_uns;
int tok_num_str;

/* --- Symbol Tables --- */
int *loc_name;
int *loc_ptr;
int *loc_bt;
int *loc_arr;
int *loc_esc;
int n_loc;

int *glb_name;
int *glb_ptr;
int *glb_bt;
int *glb_arr;
int *glb_file;
int *glb_line;
int *glb_stat;
int *glb_written;
int n_glb;

int *fn_name;
int *fn_ret; /* 0=int, 1=void, 2=ptr */
int *fn_def; /* 0=proto, 1=defined, 2=imported */
int *fn_file;
int *fn_line;
int *fn_stat;
int *fn_called;
int *fn_cfile;
int *fn_cline;
int n_fn;

/* --- Include Paths & Unsequenced Side-Effects State --- */
int *inc_dirs;
int n_inc;
int opt_werror;
int opt_pedantic;
int *eu_calls;
int n_eu_calls;
int *eu_mod;
int n_eu_mod;
int *eu_read;
int n_eu_read;

/* --- Escape Analysis State --- */
int *esc_name;
int n_esc;
int *nn_loc_name;
int n_nn_loc;
int fn_has_stack;
int fn_end_pos;
int loop_depth;
int outer_loop_start;

/* --- Preprocessor State --- */
int *mac_name;
int *mac_val;
int *mac_def;
int n_mac;
int *pp_active;
int pp_sp;
int pp_allow_undef;
int pp_err;
int pp_report_err;
int pp_eval_live;

/* --- Modular Compilation State --- */
int out_mode;      /* 0=standalone, 1=--mod (library), 2=--use-rt (main) */
int main_nparams;  /* 0 or 2 (argc, argv) */
int in_hdr_mod;    /* -1 if compiling .c, else pool offset of module name for #include "mod.h" */
int self_mod;      /* -1 or pool offset of current module name (--mod <name>) */
int *ext_name;
int *ext_mod;
int *ext_ptr;
int *ext_bt;
int n_ext;
int *imp_mod;
int n_imp;

/* --- Diagnostics & Line Map State --- */
int cur_file;
int err_count;
int out_line;
int *lmap_py;
int *lmap_c;
int n_lmap;

/* --- Codegen State --- */
int indent;
int for_id;
int expr_is_ptr;
int expr_is_u32;
int expr_sz;
int expr_prec;
int expr_nonneg;
int expr_is_var;
int in_sizeof;
int opt_trap;
int opt_linebuf;
int opt_strip;
int opt_no_asan;
int opt_indent;
int opt_compact;
unsigned char *out_buf;
int out_len;
int cur_fn_idx;
int *fn_out_s;
int *fn_out_e;
int *fn_live;
int *cg_from;
int *cg_to;
int n_cg;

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
        if (v == -2147483647 - 1) {
            ech('2'); ech('1'); ech('4'); ech('7'); ech('4');
            ech('8'); ech('3'); ech('6'); ech('4'); ech('8');
            return;
        }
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

void o_ch(int c) {
    if (opt_compact) {
        out_buf[out_len] = (unsigned char)c;
        out_len++;
    } else {
        putchar(c);
    }
}

void o_str(char *s) {
    int i = 0;
    while (s[i] != 0) {
        o_ch(s[i] & 255);
        i++;
    }
}

void o_int(int v) {
    if (v < 0) {
        o_ch('-');
        if (v == -2147483647 - 1) { o_str("2147483648"); return; }
        v = -v;
    }
    if (v >= 10) o_int(v / 10);
    o_ch('0' + (v % 10));
}

void print_ebuf(int off) {
    int i = 0;
    while (ebuf[off + i] != 0) {
        o_ch(ebuf[off + i]);
        i++;
    }
}

void print_pool(int off) {
    int i = 0;
    while (pool[off + i] != 0) {
        o_ch(pool[off + i]);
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

void nl() {
    if (opt_compact) {
        if (out_len > 0 && out_buf[out_len - 1] != 10) o_ch(10);
    } else {
        putchar(10);
        out_line++;
    }
}

void rec_line(int c_ln) {
    if (n_lmap < 32760 && (n_lmap == 0 || lmap_c[n_lmap - 1] != c_ln)) {
        lmap_py[n_lmap] = out_line + 1;
        lmap_c[n_lmap] = c_ln;
        n_lmap++;
    }
}

void err_str(int off) {
    int i = off;
    while (pool[i] != 0) {
        fprintf(stderr, "%c", pool[i]);
        i++;
    }
}

void err_loc() {
    err_str(cur_file);
    fprintf(stderr, ":%d: error: ", src_line);
}

void warn_loc() {
    err_str(cur_file);
    if (opt_werror) {
        fprintf(stderr, ":%d: error: ", src_line);
        err_count++;
    } else {
        fprintf(stderr, ":%d: warning: ", src_line);
    }
}

void eu_reset() {
    n_eu_calls = 0;
    n_eu_mod = 0;
    n_eu_read = 0;
}

int eu_has(int *arr, int n, int name_off) {
    int i = 0;
    while (i < n) {
        if (pool_eq(arr[i], name_off)) return 1;
        i++;
    }
    return 0;
}

void eu_note_read(int name_off) {
    if (in_sizeof) return;
    if (eu_has(eu_mod, n_eu_mod, name_off)) {
        warn_loc();
        fprintf(stderr, "unsequenced modification and access to '");
        err_str(name_off);
        fprintf(stderr, "'\n");
    }
    if (n_eu_read < 120 && !eu_has(eu_read, n_eu_read, name_off)) {
        eu_read[n_eu_read++] = name_off;
    }
}

void eu_note_mod(int name_off) {
    if (in_sizeof) return;
    if (eu_has(eu_mod, n_eu_mod, name_off) || eu_has(eu_read, n_eu_read, name_off)) {
        warn_loc();
        fprintf(stderr, "unsequenced modification and access to '");
        err_str(name_off);
        fprintf(stderr, "'\n");
    }
    if (n_eu_mod < 120 && !eu_has(eu_mod, n_eu_mod, name_off)) {
        eu_mod[n_eu_mod++] = name_off;
    }
}

void err_tok_name(int t) {
    if (t == 0) fprintf(stderr, "EOF");
    else if (t == 1) fprintf(stderr, "number");
    else if (t == 2) fprintf(stderr, "string");
    else if (t == 3) { fprintf(stderr, "'"); err_str(tok_id); fprintf(stderr, "'"); }
    else if (t == 10) fprintf(stderr, "'int'");
    else if (t == 11) fprintf(stderr, "'void'");
    else if (t == 12) fprintf(stderr, "'if'");
    else if (t == 13) fprintf(stderr, "'else'");
    else if (t == 14) fprintf(stderr, "'while'");
    else if (t == 15) fprintf(stderr, "'for'");
    else if (t == 16) fprintf(stderr, "'return'");
    else if (t == 17) fprintf(stderr, "'break'");
    else if (t == 18) fprintf(stderr, "'continue'");
    else if (t == 130) fprintf(stderr, "'char'");
    else if (t == 131) fprintf(stderr, "'short'");
    else if (t == 132) fprintf(stderr, "'unsigned'");
    else if (t == 133) fprintf(stderr, "'signed'");
    else if (t == 134) fprintf(stderr, "'sizeof'");
    else if (t == 135) fprintf(stderr, "'extern'");
    else if (t == 136) fprintf(stderr, "'static'");
    else if (t == 137) fprintf(stderr, "'const'");
    else if (t == 138) fprintf(stderr, "'long'");
    else if (t >= 32 && t < 127) fprintf(stderr, "'%c'", t);
    else fprintf(stderr, "token(%d)", t);
}

void add_ext(int name_off, int mod_off, int is_ptr, int bt) {
    if (find_ext(name_off) >= 0) return;
    ext_name[n_ext] = name_off;
    ext_mod[n_ext] = mod_off;
    ext_ptr[n_ext] = is_ptr;
    ext_bt[n_ext] = bt;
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
    o_str("import ");
    print_pool(mod_off);
    nl();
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
            o_ch('.');
        }
    }
    if (is_py_kw(off)) o_str("v_");
    print_pool(off);
}

void emit_indent() {
    int n = indent * opt_indent;
    int i = 0;
    while (i < n) {
        o_ch(' ');
        i++;
    }
}

void ecopy_p(int off, int prec, int min_prec) {
    if (prec < min_prec) {
        ech('(');
        ecopy(off);
        ech(')');
    } else {
        ecopy(off);
    }
}

int str_is_plain_ascii() {
    int i = 0;
    while (i < str_len) {
        int c = str_buf[i] & 255;
        if (c == 0 || c >= 128) return 0;
        i++;
    }
    return 1;
}

void e_py_str_body() {
    ech('"');
    int i = 0;
    while (i < str_len) {
        int c = str_buf[i] & 255;
        if (c == 10) { ech('\\'); ech('n'); }
        else if (c == 9) { ech('\\'); ech('t'); }
        else if (c == 13) { ech('\\'); ech('r'); }
        else if (c == '\\') { ech('\\'); ech('\\'); }
        else if (c == '"') { ech('\\'); ech('"'); }
        else if (c < 32 || c >= 127) {
            int hi = (c >> 4) & 15;
            int lo = c & 15;
            ech('\\'); ech('x');
            ech(hi < 10 ? ('0' + hi) : ('a' + hi - 10));
            ech(lo < 10 ? ('0' + lo) : ('a' + lo - 10));
        } else {
            ech(c);
        }
        i++;
    }
    ech('"');
}

void e_py_string() {
    e_s6('_', 's', 't', 'r', '(', 'b');
    e_py_str_body();
    ech(')');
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
    if (c == 'x') {
        int v = 0;
        while (src_pos < src_len && is_hex(src[src_pos])) {
            v = v * 16 + hex_val(src[src_pos]);
            src_pos++;
        }
        return v & 255;
    }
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

void pp_fail(char *msg) {
    if (pp_err) return;
    pp_err = 1;
    if (pp_report_err) {
        err_loc();
        fprintf(stderr, "%s\n", msg);
        err_count++;
    }
}

void pp_skip_hws() {
    while (src_pos < src_len) {
        int c = src[src_pos];
        if (c == ' ' || c == 9) {
            src_pos++;
            continue;
        }
        if (c == '\\' && src_pos + 1 < src_len && src[src_pos + 1] == 10) {
            src_pos += 2;
            src_line++;
            continue;
        }
        if (c == '\\' && src_pos + 2 < src_len && src[src_pos + 1] == 13 && src[src_pos + 2] == 10) {
            src_pos += 3;
            src_line++;
            continue;
        }
        if (c == '/' && src_pos + 1 < src_len && src[src_pos + 1] == '*') {
            src_pos += 2;
            while (src_pos + 1 < src_len && !(src[src_pos] == '*' && src[src_pos + 1] == '/')) {
                if (src[src_pos] == 10) src_line++;
                src_pos++;
            }
            if (src_pos + 1 < src_len) {
                src_pos += 2;
            } else {
                src_pos = src_len;
                pp_fail("unterminated comment in preprocessor directive");
                return;
            }
            continue;
        }
        break;
    }
}

int pp_at_eol() {
    if (src_pos >= src_len) return 1;
    int c = src[src_pos];
    if (c == 10 || c == 13) return 1;
    if (c == '/' && src_pos + 1 < src_len && src[src_pos + 1] == '/') return 1;
    return 0;
}

int pp_e_tern();

int pp_e_prim() {
    pp_skip_hws();
    if (pp_err) return 0;
    if (pp_at_eol()) {
        pp_fail("unexpected end of preprocessor expression");
        return 0;
    }
    int c = src[src_pos];
    if (c == '(') {
        src_pos++;
        int v = pp_e_tern();
        if (pp_err) return 0;
        pp_skip_hws();
        if (pp_at_eol() || src[src_pos] != ')') {
            pp_fail("expected ')' in preprocessor expression");
            return 0;
        }
        src_pos++;
        return v;
    }
    if (c == '\'') {
        src_pos++;
        if (pp_at_eol()) {
            pp_fail("unterminated character literal in preprocessor expression");
            return 0;
        }
        int v = 0;
        if (src[src_pos] == '\\') {
            src_pos++;
            if (pp_at_eol()) {
                pp_fail("unterminated escape in character literal");
                return 0;
            }
            v = parse_esc();
        } else {
            v = src[src_pos];
            src_pos++;
        }
        if (src_pos >= src_len || src[src_pos] != '\'') {
            pp_fail("invalid character literal in preprocessor expression");
            return 0;
        }
        src_pos++;
        if (v >= 128 && v < 256) v = v - 256;
        return v;
    }
    if (is_digit(c)) {
        int v = 0;
        if (c == '0' && src_pos + 1 < src_len && (src[src_pos + 1] == 'x' || src[src_pos + 1] == 'X')) {
            src_pos += 2;
            if (src_pos >= src_len || !is_hex(src[src_pos])) {
                pp_fail("invalid hex literal in preprocessor expression");
                return 0;
            }
            while (src_pos < src_len && is_hex(src[src_pos])) {
                v = v * 16 + hex_val(src[src_pos]);
                src_pos++;
            }
        } else if (c == '0') {
            while (src_pos < src_len && src[src_pos] >= '0' && src[src_pos] <= '7') {
                v = v * 8 + (src[src_pos] - '0');
                src_pos++;
            }
            if (src_pos < src_len && (src[src_pos] == '8' || src[src_pos] == '9')) {
                pp_fail("invalid octal literal in preprocessor expression");
                return 0;
            }
        } else {
            while (src_pos < src_len && is_digit(src[src_pos])) {
                v = v * 10 + (src[src_pos] - '0');
                src_pos++;
            }
        }
        int u_cnt = 0;
        int l_cnt = 0;
        while (src_pos < src_len && (src[src_pos] == 'u' || src[src_pos] == 'U' || src[src_pos] == 'l' || src[src_pos] == 'L')) {
            if (src[src_pos] == 'u' || src[src_pos] == 'U') u_cnt++;
            else l_cnt++;
            src_pos++;
        }
        if (u_cnt > 1 || l_cnt >= 2) {
            pp_fail("unsupported integer literal suffix in preprocessor expression");
            return 0;
        }
        if (src_pos < src_len && (is_alpha(src[src_pos]) || is_digit(src[src_pos]) || src[src_pos] == '.')) {
            pp_fail("invalid number literal in preprocessor expression");
            return 0;
        }
        return v;
    }
    if (is_alpha(c)) {
        int spl = pool_len;
        int id = pp_read_ident();
        if (pp_allow_undef && pool_eq_lit(id, 'd', 'e', 'f', 'i', 'n', 'e', 'd', 0)) {
            pool_len = spl;
            pp_skip_hws();
            int has_p = 0;
            if (!pp_at_eol() && src[src_pos] == '(') {
                has_p = 1;
                src_pos++;
                pp_skip_hws();
            }
            if (pp_at_eol() || !is_alpha(src[src_pos])) {
                pp_fail("expected macro name after 'defined'");
                return 0;
            }
            int mid = pp_read_ident();
            int res = is_mac_def(mid);
            pool_len = spl;
            if (has_p) {
                pp_skip_hws();
                if (pp_at_eol() || src[src_pos] != ')') {
                    pp_fail("expected ')' after defined(NAME)");
                    return 0;
                }
                src_pos++;
            }
            return res;
        }
        int idx = find_mac(id);
        if (idx >= 0 && mac_def[idx]) {
            int val = mac_val[idx];
            pool_len = spl;
            return val;
        }
        if (pp_allow_undef) {
            pool_len = spl;
            return 0;
        }
        if (!pp_err) {
            pp_err = 1;
            if (pp_report_err) {
                err_loc();
                fprintf(stderr, "undefined macro '");
                err_str(id);
                fprintf(stderr, "' in #define expression\n");
                err_count++;
            }
        }
        pool_len = spl;
        return 0;
    }
    pp_fail("unexpected token in preprocessor expression");
    return 0;
}

int pp_e_un() {
    pp_skip_hws();
    if (pp_err) return 0;
    if (pp_at_eol()) {
        pp_fail("unexpected end of preprocessor expression");
        return 0;
    }
    int c = src[src_pos];
    if (c == '-') { src_pos++; return -pp_e_un(); }
    if (c == '+') { src_pos++; return pp_e_un(); }
    if (c == '~') { src_pos++; return ~pp_e_un(); }
    if (c == '!') { src_pos++; return pp_e_un() ? 0 : 1; }
    return pp_e_prim();
}

int pp_e_mul() {
    int v = pp_e_un();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        if (c == '*' || c == '/' || c == '%') {
            src_pos++;
            int r = pp_e_un();
            if (pp_err) return 0;
            if (c == '*') {
                v = v * r;
            } else {
                if (r == 0) {
                    if (pp_eval_live) {
                        pp_fail("division by zero in preprocessor expression");
                        return 0;
                    }
                    v = 0;
                } else if (v == -2147483647 - 1 && r == -1) {
                    v = (c == '/') ? v : 0;
                } else {
                    v = (c == '/') ? (v / r) : (v % r);
                }
            }
        } else {
            break;
        }
    }
    return v;
}

int pp_e_add() {
    int v = pp_e_mul();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        if (c == '+' || c == '-') {
            src_pos++;
            int r = pp_e_mul();
            if (pp_err) return 0;
            v = (c == '+') ? (v + r) : (v - r);
        } else {
            break;
        }
    }
    return v;
}

int pp_e_shift() {
    int v = pp_e_add();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '<' && c2 == '<') {
            src_pos += 2;
            int r = pp_e_add();
            if (pp_err) return 0;
            v = v << r;
        } else if (c == '>' && c2 == '>') {
            src_pos += 2;
            int r = pp_e_add();
            if (pp_err) return 0;
            v = v >> r;
        } else {
            break;
        }
    }
    return v;
}

int pp_e_rel() {
    int v = pp_e_shift();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '<' && c2 == '=') {
            src_pos += 2;
            v = (v <= pp_e_shift()) ? 1 : 0;
        } else if (c == '>' && c2 == '=') {
            src_pos += 2;
            v = (v >= pp_e_shift()) ? 1 : 0;
        } else if (c == '<' && c2 != '<') {
            src_pos++;
            v = (v < pp_e_shift()) ? 1 : 0;
        } else if (c == '>' && c2 != '>') {
            src_pos++;
            v = (v > pp_e_shift()) ? 1 : 0;
        } else {
            break;
        }
    }
    return v;
}

int pp_e_eq() {
    int v = pp_e_rel();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '=' && c2 == '=') {
            src_pos += 2;
            v = (v == pp_e_rel()) ? 1 : 0;
        } else if (c == '!' && c2 == '=') {
            src_pos += 2;
            v = (v != pp_e_rel()) ? 1 : 0;
        } else {
            break;
        }
    }
    return v;
}

int pp_e_band() {
    int v = pp_e_eq();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '&' && c2 != '&') {
            src_pos++;
            v = v & pp_e_eq();
        } else {
            break;
        }
    }
    return v;
}

int pp_e_bxor() {
    int v = pp_e_band();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        if (src[src_pos] == '^') {
            src_pos++;
            v = v ^ pp_e_band();
        } else {
            break;
        }
    }
    return v;
}

int pp_e_bor() {
    int v = pp_e_bxor();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '|' && c2 != '|') {
            src_pos++;
            v = v | pp_e_bxor();
        } else {
            break;
        }
    }
    return v;
}

int pp_e_land() {
    int v = pp_e_bor();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '&' && c2 == '&') {
            src_pos += 2;
            int saved = pp_eval_live;
            if (!v) pp_eval_live = 0;
            int r = pp_e_bor();
            pp_eval_live = saved;
            v = (v && r) ? 1 : 0;
        } else {
            break;
        }
    }
    return v;
}

int pp_e_lor() {
    int v = pp_e_land();
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '|' && c2 == '|') {
            src_pos += 2;
            int saved = pp_eval_live;
            if (v) pp_eval_live = 0;
            int r = pp_e_land();
            pp_eval_live = saved;
            v = (v || r) ? 1 : 0;
        } else {
            break;
        }
    }
    return v;
}

int pp_e_tern() {
    int v = pp_e_lor();
    if (pp_err) return 0;
    pp_skip_hws();
    if (!pp_at_eol() && src[src_pos] == '?') {
        src_pos++;
        int saved = pp_eval_live;
        if (!v) pp_eval_live = 0;
        int t = pp_e_tern();
        pp_eval_live = saved;
        if (pp_err) return 0;
        pp_skip_hws();
        if (pp_at_eol() || src[src_pos] != ':') {
            pp_fail("expected ':' in ternary preprocessor expression");
            return 0;
        }
        src_pos++;
        if (v) pp_eval_live = 0;
        int f = pp_e_tern();
        pp_eval_live = saved;
        return v ? t : f;
    }
    return v;
}

int pp_eval_if() {
    pp_allow_undef = 1;
    pp_err = 0;
    pp_report_err = 1;
    pp_eval_live = 1;
    int v = pp_e_tern();
    if (!pp_err) {
        pp_skip_hws();
        if (!pp_at_eol()) {
            pp_fail("unexpected trailing tokens in #if expression");
        }
    }
    return v != 0;
}

int pp_eval_def_body(int id, int report) {
    pp_allow_undef = 0;
    pp_err = 0;
    pp_report_err = report;
    pp_eval_live = 1;
    pp_skip_hws();
    if (pp_at_eol()) {
        pp_fail("empty preprocessor expression");
        return 0;
    }
    int val = 0;
    if (src[src_pos] == '(') {
        val = pp_e_prim();
    } else {
        val = pp_e_un();
    }
    if (!pp_err) {
        pp_skip_hws();
        if (!pp_at_eol()) {
            pp_err = 1;
            if (report) {
                err_loc();
                fprintf(stderr, "unparenthesized expression in #define '");
                err_str(id);
                fprintf(stderr, "' (wrap in (...) or unsupported macro body)\n");
                err_count++;
            }
            return 0;
        }
    }
    return val;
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
        int cond = 0;
        if (cur_act) cond = pp_eval_if();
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
            if (pp_at_eol() || !is_alpha(src[src_pos])) {
                err_loc();
                fprintf(stderr, "expected macro name after '#define'\n");
                err_count++;
            } else {
                int id = pp_read_ident();
                if (src_pos < src_len && src[src_pos] == '(') {
                    err_loc();
                    fprintf(stderr, "function-like macro '");
                    err_str(id);
                    fprintf(stderr, "' is not supported\n");
                    err_count++;
                } else {
                    pp_err = 0;
                    pp_report_err = 1;
                    pp_skip_hws();
                    if (!pp_err) {
                        if (pp_at_eol()) {
                            def_mac(id, 1);
                        } else {
                            int val = pp_eval_def_body(id, 1);
                            if (!pp_err) def_mac(id, val);
                        }
                    }
                }
            }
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
                int inc_line = src_line;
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

                int hfile_off = pool_len;
                k = 0;
                while (k < fl) {
                    pool[pool_len] = fname[k];
                    pool_len++;
                    k++;
                }
                pool[pool_len] = 0;
                pool_len++;

                /* Search order: dir of cur_file, then cwd/fname, then -I dirs */
                int *fp = 0;
                unsigned char *pbuf = malloc(512);
                int last_sl = -1;
                k = 0;
                while (pool[cur_file + k] != 0) {
                    if (pool[cur_file + k] == '/' || pool[cur_file + k] == '\\') last_sl = k;
                    k++;
                }
                if (last_sl >= 0 && fname[0] != '/') {
                    int pl = 0;
                    k = 0;
                    while (k <= last_sl && pl < 250) { pbuf[pl++] = pool[cur_file + k]; k++; }
                    k = 0;
                    while (k < fl && pl < 500) { pbuf[pl++] = fname[k++]; }
                    pbuf[pl] = 0;
                    fp = __fopen_r(pbuf);
                }
                if (fp == 0) {
                    fp = __fopen_r(fname);
                }
                int ii = 0;
                while (fp == 0 && ii < n_inc) {
                    int pl = 0;
                    int d = inc_dirs[ii];
                    while (pool[d] != 0 && pl < 250) { pbuf[pl++] = pool[d++]; }
                    if (pl > 0 && pbuf[pl - 1] != '/') pbuf[pl++] = '/';
                    k = 0;
                    while (k < fl && pl < 500) { pbuf[pl++] = fname[k++]; }
                    pbuf[pl] = 0;
                    fp = __fopen_r(pbuf);
                    ii++;
                }
                free(pbuf);
                free(fname);
                if (fp == 0) {
                    err_str(cur_file);
                    fprintf(stderr, ":%d: error: cannot open include file '", inc_line);
                    err_str(hfile_off);
                    fprintf(stderr, "'\n");
                    exit(1);
                }
                int *hbuf = malloc(131072 * 4);
                int hlen = 0;
                while (hlen < 131060) {
                    int ch = __fgetc(fp);
                    if (ch < 0) break;
                    hbuf[hlen] = ch;
                    hlen++;
                }
                __fclose(fp);
                int *s_src = src; int s_pos = src_pos; int s_len = src_len; int s_line = src_line;
                int s_tok = tok; int s_num = tok_num; int s_id = tok_id;
                int s_uns = tok_is_uns; int s_nstr = tok_num_str;
                int s_hdr = in_hdr_mod; int s_cfile = cur_file;
                src = hbuf; src_pos = 0; src_len = hlen; src_line = 1;
                if (out_mode != 0) in_hdr_mod = mod_off;
                cur_file = hfile_off;
                next_tok();
                parse_program();
                src = s_src; src_pos = s_pos; src_len = s_len; src_line = s_line;
                tok = s_tok; tok_num = s_num; tok_id = s_id;
                tok_is_uns = s_uns; tok_num_str = s_nstr;
                in_hdr_mod = s_hdr; cur_file = s_cfile;
                free(hbuf);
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

    /* Number (decimal or 0x hex) with optional u/U/l/L suffix */
    if (is_digit(c)) {
        int v = 0;
        int nstart = pool_len;
        if (c == '0' && src_pos + 1 < src_len && (src[src_pos + 1] == 'x' || src[src_pos + 1] == 'X')) {
            pool[pool_len++] = '0';
            pool[pool_len++] = 'x';
            src_pos += 2;
            while (src_pos < src_len && is_hex(src[src_pos])) {
                pool[pool_len++] = src[src_pos];
                if (v < 134217728) v = v * 16 + hex_val(src[src_pos]);
                src_pos++;
            }
        } else {
            while (src_pos < src_len && is_digit(src[src_pos])) {
                pool[pool_len++] = src[src_pos];
                if (v < 214748364) v = v * 10 + (src[src_pos] - '0');
                src_pos++;
            }
        }
        pool[pool_len++] = 0;
        int is_u = 0;
        int l_cnt = 0;
        while (src_pos < src_len && (src[src_pos] == 'u' || src[src_pos] == 'U' || src[src_pos] == 'l' || src[src_pos] == 'L')) {
            if (src[src_pos] == 'u' || src[src_pos] == 'U') is_u = 1;
            else l_cnt++;
            src_pos++;
        }
        if (l_cnt >= 2) {
            err_loc();
            fprintf(stderr, "long long literal suffix is not supported\n");
            err_count++;
        }
        tok = 1;
        tok_num = v;
        tok_is_uns = is_u;
        tok_num_str = nstart;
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
        if (v >= 128 && v < 256) v = v - 256;
        tok = 1;
        tok_num = v;
        tok_is_uns = 0;
        tok_num_str = -1;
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
        if (pool_eq_lit(start, 's', 't', 'a', 't', 'i', 'c', 0, 0)) { tok = 136; return; }
        if (pool_eq_lit(start, 'c', 'o', 'n', 's', 't', 0, 0, 0)) { tok = 137; return; }
        if (pool_eq_lit(start, 'l', 'o', 'n', 'g', 0, 0, 0, 0)) { tok = 138; return; }
        int midx = find_mac(start);
        if (midx >= 0 && mac_def[midx]) {
            tok = 1;
            tok_num = mac_val[midx];
            tok_is_uns = 0;
            tok_num_str = -1;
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
    int c3 = 0;
    if (src_pos + 2 < src_len) c3 = src[src_pos + 2];
    if (c == '<' && c2 == '<' && c3 == '=') { src_pos += 3; tok = 35; return; }
    if (c == '>' && c2 == '>' && c3 == '=') { src_pos += 3; tok = 36; return; }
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
        err_loc();
        fprintf(stderr, "expected ");
        err_tok_name(ch);
        fprintf(stderr, ", got ");
        err_tok_name(tok);
        fprintf(stderr, "\n");
        exit(1);
    }
    next_tok();
}

/* --- Type Helpers --- */
/* Type codes: 1=int, 2=char, 3=unsigned char, 4=short, 5=unsigned short, 6=unsigned int, 7=void */
int is_type_tok(int t) {
    if (t == 10 || t == 11) return 1;
    if (t >= 130 && t <= 133) return 1;
    if (t == 136 || t == 137 || t == 138) return 1;
    return 0;
}

int bt_size(int bt) {
    if (bt == 2 || bt == 3) return 1;
    if (bt == 4 || bt == 5) return 2;
    return 4;
}

int parse_base_type() {
    int is_uns = 0;
    int kind = 0; /* 0=int, 1=char, 2=short, 3=void */
    int l_cnt = 0;
    while (is_type_tok(tok)) {
        if (tok == 132) is_uns = 1;
        else if (tok == 130) kind = 1;
        else if (tok == 131) kind = 2;
        else if (tok == 11) kind = 3;
        else if (tok == 138) l_cnt++;
        next_tok();
    }
    if (l_cnt >= 2) {
        err_loc();
        fprintf(stderr, "long long is not supported (long is 4 bytes)\n");
        err_count++;
    }
    if (kind == 3) return 7;
    if (kind == 1) return is_uns ? 3 : 2;
    if (kind == 2) return is_uns ? 5 : 4;
    return is_uns ? 6 : 1;
}

void check_unsigned_scalar(int name, int bt, int pk, int arr_n) {
    if (pk == 0 && arr_n == 0 && (bt == 3 || bt == 5 || bt == 6)) {
        err_loc();
        fprintf(stderr, "unsigned scalar '");
        err_str(name);
        fprintf(stderr, "' is not supported; use unsigned pointer/array or explicit cast\n");
        err_count++;
    }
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
    if (bt == 2) o_str("'b'");
    else if (bt == 3) o_str("'B'");
    else if (bt == 4) o_str("'h'");
    else if (bt == 5) o_str("'H'");
    else if (bt == 6) o_str("_U32");
    else o_str("_I32");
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

void add_loc(int name_off, int is_ptr, int bt, int arr_n, int is_esc) {
    loc_name[n_loc] = name_off;
    loc_ptr[n_loc] = is_ptr;
    loc_bt[n_loc] = bt;
    loc_arr[n_loc] = arr_n;
    loc_esc[n_loc] = is_esc;
    n_loc++;
}

int is_esc_name(int name_off) {
    int i = 0;
    while (i < n_esc) {
        if (pool_eq(esc_name[i], name_off)) return 1;
        i++;
    }
    return 0;
}

int is_loc_esc(int name_off) {
    int idx = find_loc(name_off);
    if (idx >= 0) return loc_esc[idx];
    return 0;
}

int get_sym_bt(int name_off) {
    int idx = find_loc(name_off);
    if (idx >= 0) return loc_bt[idx];
    idx = find_glb(name_off);
    if (idx >= 0) return glb_bt[idx];
    idx = find_ext(name_off);
    if (idx >= 0) return ext_bt[idx];
    return 1;
}

int get_sym_arr(int name_off) {
    int idx = find_loc(name_off);
    if (idx >= 0) return loc_arr[idx];
    idx = find_glb(name_off);
    if (idx >= 0) return glb_arr[idx];
    return 0;
}

void scan_fn_body() {
    n_esc = 0;
    fn_has_stack = 0;
    int gi = 0;
    while (gi < n_glb) { glb_written[gi] = 0; gi++; }
    int *floc = malloc(256 * 4);
    int n_floc = 0;
    int p = src_pos;
    int depth = 1;
    int prev_ch = '{';
    int after_type = 0;
    int prev_incdec = 0;
    while (p < src_len && depth > 0) {
        int c = src[p];
        if (c == ' ' || c == 9 || c == 10 || c == 13) { p++; continue; }
        if (c == '/' && p + 1 < src_len && src[p + 1] == '/') {
            p += 2;
            while (p < src_len && src[p] != 10) p++;
            continue;
        }
        if (c == '/' && p + 1 < src_len && src[p + 1] == '*') {
            p += 2;
            while (p + 1 < src_len && !(src[p] == '*' && src[p + 1] == '/')) p++;
            if (p + 1 < src_len) p += 2;
            continue;
        }
        if (c == '"' || c == '\'') {
            int q = c;
            p++;
            while (p < src_len && src[p] != q) {
                if (src[p] == '\\' && p + 1 < src_len) p += 2;
                else p++;
            }
            if (p < src_len) p++;
            prev_ch = q;
            prev_incdec = 0;
            continue;
        }
        if ((c == '+' && p + 1 < src_len && src[p + 1] == '+') ||
            (c == '-' && p + 1 < src_len && src[p + 1] == '-')) {
            p += 2;
            prev_ch = c;
            prev_incdec = 1;
            continue;
        }
        if (c == '{') { depth++; prev_ch = c; after_type = 0; prev_incdec = 0; p++; continue; }
        if (c == '}') { depth--; prev_ch = c; after_type = 0; prev_incdec = 0; p++; continue; }
        if (c == ';' || c == '(' || c == ')' || c == '=') {
            prev_ch = c; after_type = 0; prev_incdec = 0; p++; continue;
        }
        if (c == '[') {
            if (after_type) fn_has_stack = 1;
            prev_ch = c; prev_incdec = 0; p++; continue;
        }
        if (c == '&') {
            prev_incdec = 0;
            if (p + 1 < src_len && src[p + 1] == '&') {
                p += 2; prev_ch = '&'; continue;
            }
            int is_unary_amp = 1;
            if (is_alpha(prev_ch) || is_digit(prev_ch) || prev_ch == ')' || prev_ch == ']') is_unary_amp = 0;
            p++;
            if (is_unary_amp) {
                while (p < src_len && (src[p] == ' ' || src[p] == 9)) p++;
                if (p < src_len && is_alpha(src[p])) {
                    int id_s = pool_len;
                    while (p < src_len && (is_alpha(src[p]) || is_digit(src[p]))) {
                        pool[pool_len++] = src[p++];
                    }
                    pool[pool_len++] = 0;
                    int q = p;
                    while (q < src_len && (src[q] == ' ' || src[q] == 9)) q++;
                    if (q >= src_len || src[q] != '[') {
                        if (!is_esc_name(id_s) && n_esc < 120) {
                            esc_name[n_esc++] = id_s;
                            fn_has_stack = 1;
                        }
                    }
                    prev_ch = 'a';
                    continue;
                }
            }
            prev_ch = '&';
            continue;
        }
        if (is_alpha(c)) {
            int saved_pl = pool_len;
            while (p < src_len && (is_alpha(src[p]) || is_digit(src[p]))) {
                pool[pool_len++] = src[p++];
            }
            pool[pool_len++] = 0;
            int is_tk = (pool_eq_lit(saved_pl, 'i', 'n', 't', 0, 0, 0, 0, 0) ||
                pool_eq_lit(saved_pl, 'c', 'h', 'a', 'r', 0, 0, 0, 0) ||
                pool_eq_lit(saved_pl, 's', 'h', 'o', 'r', 't', 0, 0, 0) ||
                pool_eq_lit(saved_pl, 'l', 'o', 'n', 'g', 0, 0, 0, 0) ||
                pool_eq_lit(saved_pl, 'u', 'n', 's', 'i', 'g', 'n', 'e', 'd') ||
                pool_eq_lit(saved_pl, 's', 'i', 'g', 'n', 'e', 'd', 0, 0) ||
                pool_eq_lit(saved_pl, 'c', 'o', 'n', 's', 't', 0, 0, 0) ||
                pool_eq_lit(saved_pl, 's', 't', 'a', 't', 'i', 'c', 0, 0));
            if (is_tk) {
                after_type = 1;
                pool_len = saved_pl;
            } else if (after_type) {
                int q = p;
                while (q < src_len && (src[q] == ' ' || src[q] == 9)) q++;
                if (q < src_len && src[q] != ')' && n_floc < 256) {
                    floc[n_floc++] = saved_pl;
                } else {
                    pool_len = saved_pl;
                }
            } else {
                int gidx = find_glb(saved_pl);
                if (gidx >= 0 && glb_arr[gidx] == 0) {
                    int is_fl = 0;
                    int fi = 0;
                    while (fi < n_floc) {
                        if (pool_eq(floc[fi], saved_pl)) { is_fl = 1; break; }
                        fi++;
                    }
                    if (!is_fl) {
                        int wr = prev_incdec;
                        int q = p;
                        while (q < src_len && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
                        if (!wr && q < src_len) {
                            int nc = src[q];
                            int nc2 = (q + 1 < src_len) ? src[q + 1] : 0;
                            int nc3 = (q + 2 < src_len) ? src[q + 2] : 0;
                            if (nc == '=' && nc2 != '=') wr = 1;
                            else if ((nc == '+' && nc2 == '+') || (nc == '-' && nc2 == '-')) wr = 1;
                            else if ((nc == '+' || nc == '-' || nc == '*' || nc == '/' || nc == '%' || nc == '&' || nc == '|' || nc == '^') && nc2 == '=') wr = 1;
                            else if (((nc == '<' && nc2 == '<') || (nc == '>' && nc2 == '>')) && nc3 == '=') wr = 1;
                        }
                        if (wr) glb_written[gidx] = 1;
                    }
                }
                pool_len = saved_pl;
            }
            prev_ch = 'a';
            prev_incdec = 0;
            continue;
        }
        prev_ch = c;
        prev_incdec = 0;
        p++;
    }
    fn_end_pos = p;
    free(floc);
}

int is_nn_loc(int name_off) {
    int i = 0;
    while (i < n_nn_loc) {
        if (pool_eq(nn_loc_name[i], name_off)) return 1;
        i++;
    }
    return 0;
}

/* Check if src[q..end] (up to ; , )) is a nonneg decimal int literal or nonneg macro */
int is_nonneg_atom(int q, int p_end) {
    while (q < p_end && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
    if (q >= p_end) return 0;
    if (is_digit(src[q])) {
        while (q < p_end && is_digit(src[q])) q++;
        while (q < p_end && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
        if (q < p_end && (src[q] == ';' || src[q] == ',' || src[q] == ')')) return 1;
        return 0;
    }
    if (is_alpha(src[q])) {
        int spl = pool_len;
        while (q < p_end && (is_alpha(src[q]) || is_digit(src[q]))) pool[pool_len++] = src[q++];
        pool[pool_len++] = 0;
        int mi = find_mac(spl);
        int ok = (mi >= 0 && mac_def[mi] && mac_val[mi] >= 0) ? 1 : 0;
        pool_len = spl;
        if (!ok) return 0;
        while (q < p_end && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
        if (q < p_end && (src[q] == ';' || src[q] == ',' || src[q] == ')')) return 1;
    }
    return 0;
}

/* Check if src[q..end] is either a nonneg atom OR `vname + <nonneg_atom>` */
int is_nonneg_rhs(int q, int p_end, int vname) {
    if (is_nonneg_atom(q, p_end)) return 1;
    while (q < p_end && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
    if (q < p_end && is_alpha(src[q])) {
        int spl = pool_len;
        while (q < p_end && (is_alpha(src[q]) || is_digit(src[q]))) pool[pool_len++] = src[q++];
        pool[pool_len++] = 0;
        int same = pool_eq(spl, vname);
        pool_len = spl;
        if (!same) return 0;
        while (q < p_end && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
        if (q < p_end && src[q] == '+' && (q + 1 >= p_end || src[q + 1] != '+')) {
            return is_nonneg_atom(q + 1, p_end);
        }
    }
    return 0;
}

void scan_fn_nonneg(int *pnames, int nparams) {
    n_nn_loc = 0;
    int *cname = malloc(128 * 4);
    int *cok = malloc(128 * 4);
    int nc = 0;
    int p = src_pos;
    int p_end = fn_end_pos;
    int in_int_decl = 0;
    int prev_dec = 0;
    while (p < p_end) {
        int c = src[p];
        if (c == ' ' || c == 9 || c == 10 || c == 13) { p++; continue; }
        if (c == '/' && p + 1 < p_end && src[p + 1] == '/') {
            p += 2; while (p < p_end && src[p] != 10) p++; continue;
        }
        if (c == '/' && p + 1 < p_end && src[p + 1] == '*') {
            p += 2; while (p + 1 < p_end && !(src[p] == '*' && src[p + 1] == '/')) p++;
            if (p + 1 < p_end) p += 2;
            continue;
        }
        if (c == '"' || c == '\'') {
            int q = c; p++;
            while (p < p_end && src[p] != q) {
                if (src[p] == '\\' && p + 1 < p_end) p += 2; else p++;
            }
            if (p < p_end) p++;
            prev_dec = 0; continue;
        }
        if (c == '+' && p + 1 < p_end && src[p + 1] == '+') {
            p += 2; prev_dec = 0; continue;
        }
        if (c == '-' && p + 1 < p_end && src[p + 1] == '-') {
            p += 2; prev_dec = 1; continue;
        }
        if (c == ';' || c == '{' || c == '}' || c == '(' || c == ')') {
            in_int_decl = 0; prev_dec = 0; p++; continue;
        }
        if (c == '*') {
            in_int_decl = 0; prev_dec = 0; p++; continue;
        }
        if (is_alpha(c)) {
            int spl = pool_len;
            while (p < p_end && (is_alpha(src[p]) || is_digit(src[p]))) pool[pool_len++] = src[p++];
            pool[pool_len++] = 0;
            if (pool_eq_lit(spl, 'i', 'n', 't', 0, 0, 0, 0, 0)) {
                pool_len = spl;
                int q = p;
                while (q < p_end && (src[q] == ' ' || src[q] == 9)) q++;
                if (q < p_end && src[q] != ')' && src[q] != '*') in_int_decl = 1;
                prev_dec = 0; continue;
            }
            if (pool_eq_lit(spl, 'c', 'h', 'a', 'r', 0, 0, 0, 0) ||
                pool_eq_lit(spl, 's', 'h', 'o', 'r', 't', 0, 0, 0) ||
                pool_eq_lit(spl, 'l', 'o', 'n', 'g', 0, 0, 0, 0) ||
                pool_eq_lit(spl, 'u', 'n', 's', 'i', 'g', 'n', 'e', 'd') ||
                pool_eq_lit(spl, 's', 'i', 'g', 'n', 'e', 'd', 0, 0) ||
                pool_eq_lit(spl, 'v', 'o', 'i', 'd', 0, 0, 0, 0) ||
                pool_eq_lit(spl, 'c', 'o', 'n', 's', 't', 0, 0, 0) ||
                pool_eq_lit(spl, 's', 't', 'a', 't', 'i', 'c', 0, 0)) {
                pool_len = spl;
                in_int_decl = 0; prev_dec = 0; continue;
            }
            if (in_int_decl) {
                int q = p;
                while (q < p_end && (src[q] == ' ' || src[q] == 9)) q++;
                int is_p = 0;
                int pi = 0;
                while (pi < nparams) { if (pool_eq(pnames[pi], spl)) is_p = 1; pi++; }
                int dup = -1;
                int ci = 0;
                while (ci < nc) { if (pool_eq(cname[ci], spl)) dup = ci; ci++; }
                if (!is_p && !is_esc_name(spl) && (q >= p_end || src[q] != '[')) {
                    int ok_init = 1;
                    if (q < p_end && src[q] == '=' && (q + 1 >= p_end || src[q + 1] != '=')) {
                        ok_init = is_nonneg_atom(q + 1, p_end);
                    }
                    if (dup >= 0) {
                        if (!ok_init) cok[dup] = 0;
                        pool_len = spl;
                    } else if (nc < 128) {
                        cname[nc] = spl;
                        cok[nc] = ok_init;
                        nc++;
                    } else {
                        pool_len = spl;
                    }
                } else {
                    if (dup >= 0) cok[dup] = 0;
                    pool_len = spl;
                }
                /* If initialized with '=', skip RHS before next ',' or ';' */
                if (q < p_end && src[q] == '=') {
                    in_int_decl = 0;
                }
                prev_dec = 0; continue;
            }
            int ci = 0;
            while (ci < nc) {
                if (cok[ci] && pool_eq(cname[ci], spl)) {
                    if (prev_dec) { cok[ci] = 0; break; }
                    int q = p;
                    while (q < p_end && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
                    if (q < p_end) {
                        int nc1 = src[q];
                        int nc2 = (q + 1 < p_end) ? src[q + 1] : 0;
                        int nc3 = (q + 2 < p_end) ? src[q + 2] : 0;
                        if (nc1 == '-' && nc2 == '-') cok[ci] = 0;
                        else if (nc1 == '+' && nc2 == '+') { /* ok */ }
                        else if (nc1 == '+' && nc2 == '=') {
                            if (!is_nonneg_atom(q + 2, p_end)) cok[ci] = 0;
                        } else if (nc1 == '=' && nc2 != '=') {
                            if (!is_nonneg_rhs(q + 1, p_end, cname[ci])) cok[ci] = 0;
                        } else if ((nc1 == '-' || nc1 == '*' || nc1 == '/' || nc1 == '%' || nc1 == '&' || nc1 == '|' || nc1 == '^') && nc2 == '=') {
                            cok[ci] = 0;
                        } else if (((nc1 == '<' && nc2 == '<') || (nc1 == '>' && nc2 == '>')) && nc3 == '=') {
                            cok[ci] = 0;
                        }
                    }
                    break;
                }
                ci++;
            }
            pool_len = spl;
            prev_dec = 0; continue;
        }
        prev_dec = 0; p++;
    }
    int ci = 0;
    while (ci < nc) {
        if (cok[ci] && !is_esc_name(cname[ci]) && n_nn_loc < 128) {
            nn_loc_name[n_nn_loc++] = cname[ci];
        }
        ci++;
    }
    free(cname);
    free(cok);
}

int find_fn(int name_off) {
    int i = 0;
    while (i < n_fn) {
        if (pool_eq(fn_name[i], name_off)) return i;
        i++;
    }
    return -1;
}

int reg_fn(int name_off, int ret_kind, int def_kind, int is_stat, int dline) {
    int i = find_fn(name_off);
    if (i >= 0) {
        fn_ret[i] = ret_kind;
        if (def_kind == 1) {
            if (fn_def[i] == 1) {
                err_str(cur_file);
                fprintf(stderr, ":%d: error: redefinition of '", dline);
                err_str(name_off);
                fprintf(stderr, "'\n");
                err_str(fn_file[i]);
                fprintf(stderr, ":%d: note: previous definition is here\n", fn_line[i]);
                err_count++;
            } else {
                fn_def[i] = 1;
                fn_file[i] = cur_file;
                fn_line[i] = dline;
                fn_stat[i] = is_stat;
            }
        } else if (def_kind == 2 && fn_def[i] == 0) {
            fn_def[i] = 2;
        }
        return i;
    }
    fn_name[n_fn] = name_off;
    fn_ret[n_fn] = ret_kind;
    fn_def[n_fn] = def_kind;
    fn_file[n_fn] = cur_file;
    fn_line[n_fn] = dline;
    fn_stat[n_fn] = is_stat;
    fn_called[n_fn] = 0;
    fn_cfile[n_fn] = cur_file;
    fn_cline[n_fn] = dline;
    n_fn++;
    return n_fn - 1;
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
    if (pool_eq_lit(name_off, 'f', 'p', 'r', 'i', 'n', 't', 'f', 0)) return 1;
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
        if (tok_num_str >= 0) epool(tok_num_str);
        else e_int(tok_num);
        eend();
        expr_is_ptr = 0;
        expr_is_u32 = tok_is_uns;
        expr_sz = 4;
        expr_prec = (tok_num_str < 0 && tok_num < 0) ? 12 : 100;
        expr_nonneg = (tok_num_str >= 0 || tok_num >= 0) ? 1 : 0;
        expr_is_var = 0;
        next_tok();
        return s;
    }
    if (tok == 2) {
        int s = epos;
        e_py_string();
        eend();
        expr_is_ptr = 2;
        expr_is_u32 = 0;
        expr_sz = str_len + 1;
        expr_prec = 100;
        expr_nonneg = 0;
        expr_is_var = 0;
        next_tok();
        return s;
    }
    if (tok == '(') {
        next_tok();
        int cur = parse_expr();
        int ip = expr_is_ptr;
        int iu = expr_is_u32;
        int isz = expr_sz;
        int iprec = expr_prec;
        int inn = expr_nonneg;
        int ivar = expr_is_var;
        expect(')');
        while (tok == '[') {
            next_tok();
            int idx = parse_expr();
            int idx_nn = expr_nonneg;
            expect(']');
            int nxt = epos;
            if (!opt_no_asan && !idx_nn) {
                e_s4('_', 'r', 'd', '(');
                ecopy(cur);
                ech(','); ech(' ');
                ecopy(idx);
                ech(')');
            } else {
                ecopy_p(cur, iprec, 100);
                ech('[');
                ecopy(idx);
                ech(']');
            }
            eend();
            cur = nxt;
            iprec = 100;
            isz = (ip >= 1 && ip <= 6) ? bt_size(ip) : 4;
            iu = (ip == 6) ? 1 : 0;
            inn = (ip == 3 || ip == 5 || ip == 6) ? 1 : 0;
            ivar = 0;
            ip = 0;
        }
        expr_is_ptr = ip;
        expr_is_u32 = iu;
        expr_sz = isz;
        expr_prec = iprec;
        expr_nonneg = inn;
        expr_is_var = ivar;
        return cur;
    }
    if (tok == 3) {
        int name = tok_id;
        next_tok();

        /* Function call */
        if (tok == '(') {
            int call_line = src_line;
            int prev_calls = n_eu_calls;
            next_tok();
            int *args = malloc(32 * 4);
            int *arg_precs = malloc(32 * 4);
            int nargs = 0;
            int is_pf = pool_eq_lit(name, 'p', 'r', 'i', 'n', 't', 'f', 0, 0);
            int is_fpf = pool_eq_lit(name, 'f', 'p', 'r', 'i', 'n', 't', 'f', 0);
            if (tok != ')') {
                while (1) {
                    if (((is_pf && nargs == 0) || (is_fpf && nargs == 1)) && tok == 2 && str_is_plain_ascii()) {
                        int q = src_pos;
                        while (q < src_len && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
                        if (q < src_len && (src[q] == ',' || src[q] == ')')) {
                            int ps = epos;
                            e_py_str_body();
                            eend();
                            args[nargs] = ps;
                            arg_precs[nargs] = 100;
                            nargs++;
                            next_tok();
                            if (tok == ',') { next_tok(); continue; }
                            break;
                        }
                    }
                    args[nargs] = parse_assign();
                    arg_precs[nargs] = expr_prec;
                    nargs++;
                    if (tok == ',') { next_tok(); continue; }
                    break;
                }
            }
            expect(')');
            if (!in_sizeof && !is_bitwidth(name)) {
                int fidx = find_fn(name);
                if (fidx >= 0 && !fn_called[fidx]) {
                    fn_called[fidx] = 1;
                    fn_cfile[fidx] = cur_file;
                    fn_cline[fidx] = call_line;
                }
                if (opt_compact && fidx >= 0 && cur_fn_idx >= 0 && n_cg < 8192) {
                    cg_from[n_cg] = cur_fn_idx;
                    cg_to[n_cg] = fidx;
                    n_cg++;
                }
                if (opt_pedantic && eu_has(eu_calls, prev_calls, name)) {
                    warn_loc();
                    fprintf(stderr, "unsequenced side effects: '");
                    err_str(name);
                    fprintf(stderr, "' called twice; evaluation order is unspecified in C\n");
                }
                if (n_eu_calls < 120) eu_calls[n_eu_calls++] = name;
            }
            if (is_bitwidth(name) && nargs == 1) {
                int s = epos;
                ech('(');
                ecopy_p(args[0], arg_precs[0], 8);
                e_s6(' ', '&', ' ', '4', '2', '9');
                e_s6('4', '9', '6', '7', '2', '9');
                e_s6('5', ')', '.', 'b', 'i', 't');
                e_s6('_', 'l', 'e', 'n', 'g', 't');
                e_s4('h', '(', ')', 0);
                eend();
                free(args);
                free(arg_precs);
                expr_is_ptr = 0;
                expr_is_u32 = 0;
                expr_sz = 4;
                expr_prec = 100;
                expr_nonneg = 1;
                expr_is_var = 0;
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
            if (is_mem_fn(name) && !opt_no_asan) {
                if (nargs > 0) { ech(','); ech(' '); }
                e_int(src_line);
            }
            ech(')');
            eend();
            free(args);
            free(arg_precs);
            expr_is_ptr = get_fn_ret(name);
            expr_is_u32 = 0;
            expr_sz = expr_is_ptr ? 8 : 4;
            expr_prec = 100;
            expr_nonneg = 0;
            expr_is_var = 0;
            return s;
        }

        /* Postfix ++ / -- on variable inside expression */
        if (tok == 28 || tok == 29) {
            int is_inc = (tok == 28);
            eu_note_mod(name);
            next_tok();
            int s = epos;
            int do_t = (opt_trap && is_sym_ptr(name) == 0) ? 1 : 0;
            if (is_loc_esc(name)) {
                e_s6('_', 'a', 'i', 'n', 'c', '(');
                e_py_ident(name);
                e_s4(',', ' ', '0', ',');
                ech(' ');
                if (is_inc) ech('1');
                else { ech('-'); ech('1'); }
                ech(')');
            } else if (do_t) {
                ech('('); ech('(');
                e_py_ident(name);
                e_s4(' ', ':', '=', ' ');
                e_s6('_', 'c', 'h', 'k', '3', '2'); ech('(');
                e_py_ident(name);
                if (is_inc) e_s6(' ', '+', ' ', '1', ')', ')');
                else e_s6(' ', '-', ' ', '1', ')', ')');
                if (is_inc) e_s6(' ', '-', ' ', '1', ')', 0);
                else e_s6(' ', '+', ' ', '1', ')', 0);
            } else {
                ech('('); ech('(');
                e_py_ident(name);
                e_s4(' ', ':', '=', ' ');
                e_py_ident(name);
                if (is_inc) e_s6(' ', '+', ' ', '1', ')', ' ');
                else e_s6(' ', '-', ' ', '1', ')', ' ');
                if (is_inc) e_s4('-', ' ', '1', ')');
                else e_s4('+', ' ', '1', ')');
            }
            eend();
            expr_is_ptr = 0;
            expr_is_u32 = 0;
            expr_sz = 4;
            expr_prec = 100;
            expr_nonneg = 0;
            expr_is_var = 0;
            return s;
        }

        /* Array indexing a[i] (possibly followed by ++ / --) */
        if (tok == '[') {
            int apk = is_sym_ptr(name);
            int cur = epos;
            e_py_ident(name);
            eend();
            int depth = 0;
            while (tok == '[') {
                next_tok();
                int idx = parse_expr();
                int idx_nn = expr_nonneg;
                int idx_var = expr_is_var;
                expect(']');
                depth++;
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
                    expr_is_u32 = (depth == 1 && apk == 6) ? 1 : 0;
                    expr_sz = (depth == 1 && apk >= 1 && apk <= 6) ? bt_size(apk) : 4;
                    expr_prec = 100;
                    expr_nonneg = (depth == 1 && (apk == 3 || apk == 5 || apk == 6)) ? 1 : 0;
                    expr_is_var = 0;
                    return s;
                }
                int nxt = epos;
                if (!opt_no_asan && !idx_nn) {
                    if (depth == 1) {
                        ecopy(cur);
                        ech('[');
                        if (idx_var) {
                            ecopy(idx);
                            e_s6(' ', 'i', 'f', ' ', 0, 0);
                            ecopy(idx);
                            e_s6(' ', '>', '=', ' ', '0', ' ');
                            e_s6('e', 'l', 's', 'e', ' ', '_');
                            e_s4('n', 'e', 'g', '(');
                            ecopy(cur);
                            ech(','); ech(' ');
                            ecopy(idx);
                            ech(')');
                        } else {
                            e_s6('_', 'i', '0', ' ', 'i', 'f');
                            e_s6(' ', '(', '_', 'i', '0', ' ');
                            e_s4(':', '=', ' ', 0);
                            ecopy(idx);
                            e_s6(')', ' ', '>', '=', ' ', '0');
                            e_s6(' ', 'e', 'l', 's', 'e', ' ');
                            e_s6('_', 'n', 'e', 'g', '(', 0);
                            ecopy(cur);
                            e_s6(',', ' ', '_', 'i', '0', ')');
                        }
                        ech(']');
                    } else {
                        e_s4('_', 'r', 'd', '(');
                        ecopy(cur);
                        ech(','); ech(' ');
                        ecopy(idx);
                        ech(')');
                    }
                } else {
                    ecopy(cur);
                    ech('[');
                    ecopy(idx);
                    ech(']');
                }
                eend();
                cur = nxt;
            }
            expr_is_ptr = 0;
            expr_is_u32 = (depth == 1 && apk == 6) ? 1 : 0;
            expr_sz = (depth == 1 && apk >= 1 && apk <= 6) ? bt_size(apk) : 4;
            expr_prec = 100;
            expr_nonneg = (depth == 1 && (apk == 3 || apk == 5 || apk == 6)) ? 1 : 0;
            expr_is_var = 0;
            return cur;
        }

        /* Plain variable */
        eu_note_read(name);
        int s = epos;
        int lesc = is_loc_esc(name);
        if (lesc) {
            e_py_ident(name);
            ech('['); ech('0'); ech(']');
        } else {
            e_py_ident(name);
        }
        eend();
        int spk = is_sym_ptr(name);
        int sarr = get_sym_arr(name);
        int sbt = get_sym_bt(name);
        expr_is_ptr = spk;
        expr_is_u32 = 0;
        if (sarr > 0) expr_sz = sarr * bt_size(sbt);
        else if (spk > 0) expr_sz = 8;
        else expr_sz = bt_size(sbt);
        expr_prec = 100;
        expr_is_var = (!lesc && spk == 0) ? 1 : 0;
        expr_nonneg = (!lesc && spk == 0 && find_loc(name) >= 0 && is_nn_loc(name)) ? 1 : 0;
        return s;
    }

    err_loc();
    fprintf(stderr, "unexpected ");
    err_tok_name(tok);
    fprintf(stderr, " in expression\n");
    exit(1);
    return 0;
}

int parse_unary() {
    if (tok == 134) { /* sizeof (type-name) | sizeof unary-expression (C89 3.3.3) */
        next_tok();
        int sz = 4;
        if (tok == '(') {
            int saved_pos = src_pos;
            int saved_line = src_line;
            int saved_pool = pool_len;
            int saved_uns = tok_is_uns;
            int saved_nstr = tok_num_str;
            next_tok();
            if (is_type_tok(tok)) {
                int bt = parse_base_type();
                int is_p = 0;
                while (tok == '*') { is_p = 1; next_tok(); if (tok == 137) next_tok(); }
                expect(')');
                if (is_p) sz = 8;
                else sz = bt_size(bt);
            } else {
                src_pos = saved_pos;
                src_line = saved_line;
                pool_len = saved_pool;
                tok_is_uns = saved_uns;
                tok_num_str = saved_nstr;
                tok = '(';
                int saved_epos = epos;
                in_sizeof++;
                parse_unary();
                sz = expr_sz;
                in_sizeof--;
                epos = saved_epos;
            }
        } else {
            int saved_epos = epos;
            in_sizeof++;
            parse_unary();
            sz = expr_sz;
            in_sizeof--;
            epos = saved_epos;
        }
        int s = epos;
        e_int(sz);
        eend();
        expr_is_ptr = 0;
        expr_is_u32 = 0;
        expr_sz = 4;
        expr_prec = 100;
        expr_nonneg = 1;
        expr_is_var = 0;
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
            while (tok == '*') { is_p = 1; next_tok(); if (tok == 137) next_tok(); }
            expect(')');
            int a = parse_unary();
            int aprec = expr_prec;
            int ann = expr_nonneg;
            int s = epos;
            if (is_p) {
                if (bt >= 1 && bt <= 6) {
                    e_s6('_', 'c', 'a', 's', 't', '(');
                    ecopy(a);
                    ech(','); ech(' ');
                    e_fmt_tok(bt);
                    ech(')');
                    expr_prec = 100;
                } else {
                    ecopy(a);
                    expr_prec = aprec;
                }
                eend();
                expr_is_ptr = bt;
                expr_is_u32 = 0;
                expr_sz = 8;
                expr_nonneg = 0;
                return s;
            }
            if (bt == 3) { /* unsigned char */
                ecopy_p(a, aprec, 8); e_s6(' ', '&', ' ', '2', '5', '5');
                expr_is_u32 = 0; expr_sz = 1; expr_prec = 8; expr_nonneg = 1;
            } else if (bt == 2) { /* signed char */
                ech('('); ecopy_p(a, aprec, 8); e_s6(' ', '&', ' ', '2', '5', '5'); e_s6(' ', '^', ' ', '1', '2', '8'); e_s6(')', ' ', '-', ' ', '1', '2'); ech('8');
                expr_is_u32 = 0; expr_sz = 1; expr_prec = 10; expr_nonneg = 0;
            } else if (bt == 5) { /* unsigned short */
                ecopy_p(a, aprec, 8); e_s6(' ', '&', ' ', '6', '5', '5'); e_s4('3', '5', 0, 0);
                expr_is_u32 = 0; expr_sz = 2; expr_prec = 8; expr_nonneg = 1;
            } else if (bt == 4) { /* signed short */
                ech('('); ecopy_p(a, aprec, 8); e_s6(' ', '&', ' ', '6', '5', '5'); e_s6('3', '5', ' ', '^', ' ', '3'); e_s6('2', '7', '6', '8', ')', ' '); e_s6('-', ' ', '3', '2', '7', '6'); ech('8');
                expr_is_u32 = 0; expr_sz = 2; expr_prec = 10; expr_nonneg = 0;
            } else if (bt == 6) { /* unsigned int */
                e_s4('_', 'u', '3', '2'); ech('('); ecopy(a); ech(')');
                expr_is_u32 = 1; expr_sz = 4; expr_prec = 100; expr_nonneg = 1;
            } else if (bt == 1) { /* signed int */
                e_s4('_', 'i', '3', '2'); ech('('); ecopy(a); ech(')');
                expr_is_u32 = 0; expr_sz = 4; expr_prec = 100; expr_nonneg = 0;
            } else {
                ecopy(a);
                expr_is_u32 = 0; expr_sz = 4; expr_prec = aprec; expr_nonneg = ann;
            }
            eend();
            expr_is_ptr = 0;
            expr_is_var = 0;
            return s;
        }
        src_pos = saved_pos;
        src_line = saved_line;
        pool_len = saved_pool;
        tok = '(';
    }
    if (tok == '&') {
        next_tok();
        if (tok == 3) {
            int name = tok_id;
            next_tok();
            if (tok == '[') {
                next_tok();
                int idx = parse_expr();
                expect(']');
                int s = epos;
                e_s6('_', 'p', 'a', 'd', 'd', '(');
                e_py_ident(name);
                ech(','); ech(' ');
                ecopy(idx);
                ech(')');
                eend();
                expr_is_ptr = is_sym_ptr(name);
                if (expr_is_ptr == 0) expr_is_ptr = get_sym_bt(name);
                expr_is_u32 = 0;
                expr_sz = 8;
                expr_prec = 100;
                return s;
            }
            int s = epos;
            e_py_ident(name);
            eend();
            expr_is_ptr = get_sym_bt(name);
            expr_is_u32 = 0;
            expr_sz = 8;
            expr_prec = 100;
            return s;
        }
        if (tok == '*') {
            next_tok();
            int a = parse_unary();
            expr_sz = 8;
            expr_is_u32 = 0;
            return a;
        }
        err_loc();
        fprintf(stderr, "unsupported operand to unary '&'\n");
        exit(1);
    }
    if (tok == '-') {
        next_tok();
        int a = parse_unary();
        int au = expr_is_u32;
        int aprec = expr_prec;
        int s = epos;
        if (au) {
            e_s4('_', 'u', '3', '2'); ech('('); ech('-'); ecopy_p(a, aprec, 13); ech(')');
            expr_prec = 100;
        } else if (opt_trap) {
            e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); ech('-'); ecopy_p(a, aprec, 13); ech(')');
            expr_prec = 100;
        } else {
            ech('-'); ecopy_p(a, aprec, 13);
            expr_prec = 12;
        }
        eend();
        expr_is_ptr = 0;
        expr_is_u32 = au;
        expr_sz = 4;
        expr_nonneg = au;
        expr_is_var = 0;
        return s;
    }
    if (tok == '+') {
        next_tok();
        return parse_unary();
    }
    if (tok == '!') {
        next_tok();
        int a = parse_unary();
        int aprec = expr_prec;
        int s = epos;
        e_s6('0', ' ', 'i', 'f', ' ', 0);
        ecopy_p(a, aprec, 2);
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        ech('1');
        eend();
        expr_is_ptr = 0;
        expr_is_u32 = 0;
        expr_sz = 4;
        expr_prec = 1;
        expr_nonneg = 1;
        expr_is_var = 0;
        return s;
    }
    if (tok == '~') {
        next_tok();
        int a = parse_unary();
        int au = expr_is_u32;
        int aprec = expr_prec;
        int s = epos;
        if (au) {
            e_s4('_', 'u', '3', '2'); ech('('); ech('~'); ecopy_p(a, aprec, 13); ech(')');
            expr_prec = 100;
        } else {
            ech('~'); ecopy_p(a, aprec, 13);
            expr_prec = 12;
        }
        eend();
        expr_is_ptr = 0;
        expr_is_u32 = au;
        expr_sz = 4;
        expr_nonneg = au;
        expr_is_var = 0;
        return s;
    }
    if (tok == '*') {
        next_tok();
        int a = parse_unary();
        int ap = expr_is_ptr;
        int aprec = expr_prec;
        int s = epos;
        ecopy_p(a, aprec, 100);
        ech('['); ech('0'); ech(']');
        eend();
        expr_is_ptr = 0;
        expr_is_u32 = (ap == 6) ? 1 : 0;
        expr_sz = (ap >= 1 && ap <= 6) ? bt_size(ap) : 4;
        expr_prec = 100;
        expr_nonneg = (ap == 3 || ap == 5 || ap == 6) ? 1 : 0;
        expr_is_var = 0;
        return s;
    }
    if (tok == 28 || tok == 29) {
        int is_inc = (tok == 28);
        next_tok();
        int name = tok_id;
        eu_note_mod(name);
        next_tok();
        int s = epos;
        if (is_loc_esc(name)) {
            ech('(');
            e_s6('_', 'a', 'i', 'n', 'c', '(');
            e_py_ident(name);
            e_s4(',', ' ', '0', ',');
            ech(' ');
            if (is_inc) e_s4('1', ')', ' ', '+');
            else e_s6('-', '1', ')', ' ', '-', ' ');
            if (is_inc) { ech(' '); ech('1'); }
            else ech('1');
            ech(')');
        } else if (opt_trap && is_sym_ptr(name) == 0) {
            ech('(');
            e_py_ident(name);
            e_s4(' ', ':', '=', ' ');
            e_s6('_', 'c', 'h', 'k', '3', '2'); ech('(');
            e_py_ident(name);
            if (is_inc) e_s4(' ', '+', ' ', '1');
            else e_s4(' ', '-', ' ', '1');
            ech(')'); ech(')');
        } else {
            ech('(');
            e_py_ident(name);
            e_s4(' ', ':', '=', ' ');
            e_py_ident(name);
            if (is_inc) e_s4(' ', '+', ' ', '1');
            else e_s4(' ', '-', ' ', '1');
            ech(')');
        }
        eend();
        expr_is_ptr = 0;
        expr_is_u32 = 0;
        expr_sz = 4;
        expr_prec = 100;
        expr_nonneg = 0;
        expr_is_var = 0;
        return s;
    }
    return parse_primary();
}

int parse_mul() {
    int a = parse_unary();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    while (tok == '*' || tok == '/' || tok == '%') {
        int op = tok;
        next_tok();
        int b = parse_unary();
        int ru = expr_is_u32;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int is_u = (lu || ru) ? 1 : 0;
        int s = epos;
        if (op == '*') {
            if (is_u) { e_s4('_', 'u', '3', '2'); ech('('); }
            else if (opt_trap) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
            ecopy_p(a, lprec, 11);
            e_s4(' ', '*', ' ', 0);
            ecopy_p(b, rprec, 12);
            if (is_u || opt_trap) { ech(')'); lprec = 100; }
            else lprec = 11;
        } else if (op == '/') {
            if (opt_trap && !is_u) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
            e_s6('_', 'c', 'd', 'i', 'v', '(');
            if (is_u && !lu) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(a); ech(')'); }
            else ecopy(a);
            ech(','); ech(' ');
            if (is_u && !ru) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(b); ech(')'); }
            else ecopy(b);
            ech(')');
            if (opt_trap && !is_u) ech(')');
            lprec = 100;
        } else {
            e_s6('_', 'c', 'm', 'o', 'd', '(');
            if (is_u && !lu) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(a); ech(')'); }
            else ecopy(a);
            ech(','); ech(' ');
            if (is_u && !ru) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(b); ech(')'); }
            else ecopy(b);
            ech(')');
            lprec = 100;
        }
        eend();
        a = s;
        lp = 0;
        lu = is_u;
        lsz = 4;
        lnn = (is_u || (lnn && rnn)) ? 1 : 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    return a;
}

int parse_add() {
    int a = parse_mul();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    while (tok == '+' || tok == '-') {
        int op = tok;
        next_tok();
        int b = parse_mul();
        int rp = expr_is_ptr;
        int ru = expr_is_u32;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int s = epos;
        if (lp && !rp) {
            e_s6('_', 'p', 'a', 'd', 'd', '(');
            ecopy(a);
            ech(','); ech(' ');
            if (op == '-') { ech('-'); ecopy_p(b, rprec, 13); }
            else ecopy(b);
            ech(')');
            eend();
            a = s;
            lu = 0;
            lsz = 8;
            lprec = 100;
            lnn = 0;
        } else {
            int is_u = (lu || ru) ? 1 : 0;
            if (is_u) { e_s4('_', 'u', '3', '2'); ech('('); }
            else if (opt_trap) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
            ecopy_p(a, lprec, 10);
            ech(' '); ech(op); ech(' ');
            ecopy_p(b, rprec, 11);
            if (is_u || opt_trap) { ech(')'); lprec = 100; }
            else lprec = 10;
            eend();
            a = s;
            lp = 0;
            lu = is_u;
            lsz = 4;
            lnn = (is_u || (op == '+' && lnn && rnn)) ? 1 : 0;
        expr_is_var = 0;
        }
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    return a;
}

int parse_shift() {
    int a = parse_add();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    while (tok == 26 || tok == 27) {
        int op = tok;
        next_tok();
        int b = parse_add();
        int rprec = expr_prec;
        int s = epos;
        if (!lu && opt_trap) {
            if (op == 26) e_s6('_', 's', 'h', 'l', '3', '2');
            else e_s6('_', 's', 'h', 'r', '3', '2');
            ech('(');
            ecopy(a);
            ech(','); ech(' ');
            ecopy(b);
            ech(')');
            lprec = 100;
        } else {
            int wrap_u = (op == 26 && lu) ? 1 : 0;
            if (wrap_u) { e_s4('_', 'u', '3', '2'); ech('('); }
            ecopy_p(a, lprec, 9);
            if (op == 26) e_s4(' ', '<', '<', ' ');
            else e_s4(' ', '>', '>', ' ');
            ecopy_p(b, rprec, 10);
            if (wrap_u) { ech(')'); lprec = 100; }
            else lprec = 9;
        }
        eend();
        a = s;
        lp = 0;
        lsz = 4;
        lnn = (lu || lnn) ? 1 : 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    return a;
}

int parse_rel() {
    int a = parse_shift();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    while (tok == '<' || tok == '>' || tok == 22 || tok == 23) {
        int op = tok;
        next_tok();
        int b = parse_shift();
        int ru = expr_is_u32;
        int rprec = expr_prec;
        if (!in_sizeof && lu != ru) {
            err_loc();
            fprintf(stderr, "mixed signed/unsigned comparison; cast both sides explicitly\n");
            err_count++;
        }
        int s = epos;
        ecopy_p(a, lprec, 6);
        if (op == '<') e_s4(' ', '<', ' ', 0);
        else if (op == '>') e_s4(' ', '>', ' ', 0);
        else if (op == 22) e_s4(' ', '<', '=', ' ');
        else e_s4(' ', '>', '=', ' ');
        ecopy_p(b, rprec, 6);
        eend();
        a = s;
        lp = 0;
        lu = 0;
        lsz = 4;
        lprec = 5;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    if (lprec == 5) { expr_nonneg = 1; expr_is_var = 0; }
    return a;
}

int parse_eq() {
    int a = parse_rel();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    while (tok == 20 || tok == 21) {
        int op = tok;
        next_tok();
        int b = parse_rel();
        int ru = expr_is_u32;
        int rprec = expr_prec;
        if (!in_sizeof && lu != ru) {
            err_loc();
            fprintf(stderr, "mixed signed/unsigned comparison; cast both sides explicitly\n");
            err_count++;
        }
        int s = epos;
        ecopy_p(a, lprec, 6);
        if (op == 20) e_s4(' ', '=', '=', ' ');
        else e_s4(' ', '!', '=', ' ');
        ecopy_p(b, rprec, 6);
        eend();
        a = s;
        lp = 0;
        lu = 0;
        lsz = 4;
        lprec = 5;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    if (lprec == 5) { expr_nonneg = 1; expr_is_var = 0; }
    return a;
}

int parse_bitand() {
    int a = parse_eq();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    while (tok == '&') {
        next_tok();
        int b = parse_eq();
        int ru = expr_is_u32;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int is_u = (lu || ru) ? 1 : 0;
        int s = epos;
        if (is_u && !lu) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(a); ech(')'); }
        else ecopy_p(a, lprec, 8);
        e_s4(' ', '&', ' ', 0);
        if (is_u && !ru) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(b); ech(')'); }
        else ecopy_p(b, rprec, 9);
        eend();
        a = s;
        lp = 0;
        lu = is_u;
        lsz = 4;
        lprec = 8;
        lnn = (is_u || lnn || rnn) ? 1 : 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    return a;
}

int parse_bitxor() {
    int a = parse_bitand();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    while (tok == '^') {
        next_tok();
        int b = parse_bitand();
        int ru = expr_is_u32;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int is_u = (lu || ru) ? 1 : 0;
        int s = epos;
        if (is_u && !lu) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(a); ech(')'); }
        else ecopy_p(a, lprec, 7);
        e_s4(' ', '^', ' ', 0);
        if (is_u && !ru) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(b); ech(')'); }
        else ecopy_p(b, rprec, 8);
        eend();
        a = s;
        lp = 0;
        lu = is_u;
        lsz = 4;
        lprec = 7;
        lnn = (is_u || (lnn && rnn)) ? 1 : 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    return a;
}

int parse_bitor() {
    int a = parse_bitxor();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    while (tok == '|') {
        next_tok();
        int b = parse_bitxor();
        int ru = expr_is_u32;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int is_u = (lu || ru) ? 1 : 0;
        int s = epos;
        if (is_u && !lu) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(a); ech(')'); }
        else ecopy_p(a, lprec, 6);
        e_s4(' ', '|', ' ', 0);
        if (is_u && !ru) { e_s4('_', 'u', '3', '2'); ech('('); ecopy(b); ech(')'); }
        else ecopy_p(b, rprec, 7);
        eend();
        a = s;
        lp = 0;
        lu = is_u;
        lsz = 4;
        lprec = 6;
        lnn = (is_u || (lnn && rnn)) ? 1 : 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    return a;
}

int parse_and() {
    int a = parse_bitor();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    while (tok == 24) {
        next_tok();
        eu_reset();
        int b = parse_bitor();
        int rprec = expr_prec;
        int s = epos;
        e_s6('1', ' ', 'i', 'f', ' ', 0);
        ecopy_p(a, lprec, 3);
        e_s6(' ', 'a', 'n', 'd', ' ', 0);
        ecopy_p(b, rprec, 4);
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        ech('0');
        eend();
        a = s;
        lp = 0;
        lu = 0;
        lsz = 4;
        lprec = 1;
        lnn = 1;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    return a;
}

int parse_or() {
    int a = parse_and();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    while (tok == 25) {
        next_tok();
        eu_reset();
        int b = parse_and();
        int rprec = expr_prec;
        int s = epos;
        e_s6('1', ' ', 'i', 'f', ' ', 0);
        ecopy_p(a, lprec, 2);
        e_s4(' ', 'o', 'r', ' ');
        ecopy_p(b, rprec, 3);
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        ech('0');
        eend();
        a = s;
        lp = 0;
        lu = 0;
        lsz = 4;
        lprec = 1;
        lnn = 1;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    return a;
}

int parse_ternary() {
    int c = parse_or();
    int lp = expr_is_ptr;
    int lu = expr_is_u32;
    int lsz = expr_sz;
    int cprec = expr_prec;
    int cnn = expr_nonneg;
    if (tok == '?') {
        next_tok();
        eu_reset();
        int tv = parse_expr();
        int tp = expr_is_ptr;
        int tu = expr_is_u32;
        int tsz = expr_sz;
        int tprec = expr_prec;
        int tnn = expr_nonneg;
        expect(':');
        eu_reset();
        int fv = parse_ternary();
        int fu = expr_is_u32;
        int fprec = expr_prec;
        int fnn = expr_nonneg;
        int s = epos;
        ecopy_p(tv, tprec, 2);
        e_s4(' ', 'i', 'f', ' ');
        ecopy_p(c, cprec, 2);
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        ecopy_p(fv, fprec, 1);
        eend();
        expr_is_ptr = tp;
        expr_is_u32 = (tu || fu) ? 1 : 0;
        expr_sz = tsz;
        expr_prec = 1;
        expr_nonneg = (tnn && fnn) ? 1 : 0;
        expr_is_var = 0;
        return s;
    }
    expr_is_ptr = lp;
    expr_is_u32 = lu;
    expr_sz = lsz;
    expr_prec = cprec;
    expr_nonneg = cnn;
    return c;
}

int parse_assign() {
    if (tok == '*') {
        int saved_pos = src_pos;
        int saved_line = src_line;
        int saved_pool = pool_len;
        int saved_epos = epos;
        next_tok();
        int lhs = parse_unary();
        if (tok == '=') {
            next_tok();
            int rhs = parse_assign();
            int s = epos;
            e_s6('_', 'a', 's', 'e', 't', '(');
            ecopy(lhs);
            e_s4(',', ' ', '0', ',');
            ech(' ');
            ecopy(rhs);
            ech(')');
            eend();
            expr_is_ptr = 0;
            expr_is_u32 = 0;
            expr_sz = 4;
            expr_prec = 100;
            expr_nonneg = 0;
            expr_is_var = 0;
            return s;
        }
        src_pos = saved_pos;
        src_line = saved_line;
        pool_len = saved_pool;
        epos = saved_epos;
        tok = '*';
    }
    if (tok == 3) {
        int saved_pos = src_pos;
        int saved_line = src_line;
        int saved_pool = pool_len;
        int name = tok_id;
        next_tok();

        /* Simple or compound assignment to variable inside expression: (x := ...) */
        if (tok == '=' || (tok >= 30 && tok <= 36)) {
            int op = tok;
            next_tok();
            int rhs = parse_assign();
            if (!in_sizeof && eu_has(eu_mod, n_eu_mod, name)) {
                warn_loc();
                fprintf(stderr, "unsequenced modification and access to '");
                err_str(name);
                fprintf(stderr, "'\n");
            }
            if (n_eu_mod < 120 && !eu_has(eu_mod, n_eu_mod, name)) eu_mod[n_eu_mod++] = name;
            int ru = expr_is_u32;
            int rprec = expr_prec;
            int lpk = is_sym_ptr(name);
            int lesc = is_loc_esc(name);
            int do_t = (opt_trap && lpk == 0) ? 1 : 0;
            int s = epos;
            if (lesc) {
                e_s6('_', 'a', 's', 'e', 't', '(');
                e_py_ident(name);
                e_s4(',', ' ', '0', ',');
                ech(' ');
                if (op == '=') {
                    if (lpk == 0 && ru) { e_s4('_', 'i', '3', '2'); ech('('); ecopy(rhs); ech(')'); }
                    else ecopy(rhs);
                } else if (op == 30) {
                    if (do_t) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                    e_py_ident(name); e_s6('[', '0', ']', ' ', '+', ' '); ecopy_p(rhs, rprec, 11);
                    if (do_t) ech(')');
                } else if (op == 31) {
                    if (do_t) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                    e_py_ident(name); e_s6('[', '0', ']', ' ', '-', ' '); ecopy_p(rhs, rprec, 11);
                    if (do_t) ech(')');
                } else if (op == 32) {
                    if (do_t) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                    e_py_ident(name); e_s6('[', '0', ']', ' ', '*', ' '); ecopy_p(rhs, rprec, 12);
                    if (do_t) ech(')');
                } else if (op == 33) {
                    if (do_t) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                    e_s6('_', 'c', 'd', 'i', 'v', '('); e_py_ident(name); e_s4('[', '0', ']', ','); ech(' '); ecopy(rhs); ech(')');
                    if (do_t) ech(')');
                } else if (op == 34) {
                    e_s6('_', 'c', 'm', 'o', 'd', '('); e_py_ident(name); e_s4('[', '0', ']', ','); ech(' '); ecopy(rhs); ech(')');
                } else if (op == 35) {
                    if (do_t) {
                        e_s6('_', 's', 'h', 'l', '3', '2'); ech('(');
                        e_py_ident(name); e_s4('[', '0', ']', ','); ech(' '); ecopy(rhs); ech(')');
                    } else {
                        e_py_ident(name); e_s4('[', '0', ']', ' '); e_s4('<', '<', ' ', 0); ecopy_p(rhs, rprec, 10);
                    }
                } else {
                    if (do_t) {
                        e_s6('_', 's', 'h', 'r', '3', '2'); ech('(');
                        e_py_ident(name); e_s4('[', '0', ']', ','); ech(' '); ecopy(rhs); ech(')');
                    } else {
                        e_py_ident(name); e_s4('[', '0', ']', ' '); e_s4('>', '>', ' ', 0); ecopy_p(rhs, rprec, 10);
                    }
                }
                ech(')');
            } else {
                ech('(');
                e_py_ident(name);
                e_s4(' ', ':', '=', ' ');
                if (op == '=') {
                    if (lpk >= 1 && lpk <= 6 && expr_is_ptr != lpk) {
                        e_s6('_', 'c', 'a', 's', 't', '(');
                        ecopy(rhs);
                        ech(','); ech(' ');
                        e_fmt_tok(lpk);
                        ech(')');
                    } else if (lpk == 0 && get_sym_bt(name) == 2) {
                        e_s4('_', 'i', '8', '('); ecopy(rhs); ech(')');
                    } else if (lpk == 0 && ru) {
                        e_s4('_', 'i', '3', '2'); ech('('); ecopy(rhs); ech(')');
                    } else {
                        ecopy(rhs);
                    }
                } else if (op == 30) {
                    if (do_t) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                    e_py_ident(name); e_s4(' ', '+', ' ', 0); ecopy_p(rhs, rprec, 11);
                    if (do_t) ech(')');
                } else if (op == 31) {
                    if (do_t) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                    e_py_ident(name); e_s4(' ', '-', ' ', 0); ecopy_p(rhs, rprec, 11);
                    if (do_t) ech(')');
                } else if (op == 32) {
                    if (do_t) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                    e_py_ident(name); e_s4(' ', '*', ' ', 0); ecopy_p(rhs, rprec, 12);
                    if (do_t) ech(')');
                } else if (op == 33) {
                    if (do_t) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                    e_s6('_', 'c', 'd', 'i', 'v', '('); e_py_ident(name); ech(','); ech(' '); ecopy(rhs); ech(')');
                    if (do_t) ech(')');
                } else if (op == 34) {
                    e_s6('_', 'c', 'm', 'o', 'd', '('); e_py_ident(name); ech(','); ech(' '); ecopy(rhs); ech(')');
                } else if (op == 35) {
                    if (do_t) {
                        e_s6('_', 's', 'h', 'l', '3', '2'); ech('(');
                        e_py_ident(name); ech(','); ech(' '); ecopy(rhs); ech(')');
                    } else {
                        e_py_ident(name); e_s4(' ', '<', '<', ' '); ecopy_p(rhs, rprec, 10);
                    }
                } else {
                    if (do_t) {
                        e_s6('_', 's', 'h', 'r', '3', '2'); ech('(');
                        e_py_ident(name); ech(','); ech(' '); ecopy(rhs); ech(')');
                    } else {
                        e_py_ident(name); e_s4(' ', '>', '>', ' '); ecopy_p(rhs, rprec, 10);
                    }
                }
                ech(')');
            }
            eend();
            expr_is_ptr = lpk;
            expr_is_u32 = 0;
            expr_sz = lpk ? 8 : bt_size(get_sym_bt(name));
            expr_prec = 100;
            expr_nonneg = 0;
            expr_is_var = 0;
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
                expr_prec = 100;
                expr_nonneg = 0;
                expr_is_var = 0;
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
    if (tok == '*') {
        int saved_pos = src_pos;
        int saved_line = src_line;
        int saved_pool = pool_len;
        int saved_epos = epos;
        next_tok();
        int lhs = parse_unary();
        int lprec = expr_prec;
        if (tok == '=') {
            next_tok();
            int rhs = parse_assign();
            if (lprec < 100) { o_ch('('); print_ebuf(lhs); o_ch(')'); }
            else print_ebuf(lhs);
            o_str("[0] = "); print_ebuf(rhs);
            return;
        }
        src_pos = saved_pos;
        src_line = saved_line;
        pool_len = saved_pool;
        epos = saved_epos;
        tok = '*';
    }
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
                int lesc = is_loc_esc(name);
                int do_t = (opt_trap && is_sym_ptr(name) == 0) ? 1 : 0;
                print_py_ident(name);
                if (lesc) o_str("[0]");
                if (do_t) {
                    o_str(" = _chk32(");
                    print_py_ident(name);
                    if (lesc) o_str("[0]");
                    if (is_inc) o_str(" + 1)");
                    else o_str(" - 1)");
                } else {
                    if (is_inc) o_str(" += 1");
                    else o_str(" -= 1");
                }
                return;
            }
        }

        /* Standalone x = rhs / x += rhs / etc. */
        if (tok == '=' || (tok >= 30 && tok <= 36)) {
            int op = tok;
            next_tok();
            int rhs = parse_assign();
            if (!in_sizeof && eu_has(eu_mod, n_eu_mod, name)) {
                warn_loc();
                fprintf(stderr, "unsequenced modification and access to '");
                err_str(name);
                fprintf(stderr, "'\n");
            }
            int ru = expr_is_u32;
            int lesc = is_loc_esc(name);
            print_py_ident(name);
            if (lesc) o_str("[0]");
            int lpk = is_sym_ptr(name);
            int do_t = (opt_trap && lpk == 0) ? 1 : 0;
            if (op == '=') {
                if (lpk >= 1 && lpk <= 6 && expr_is_ptr != lpk) {
                    o_str(" = _cast("); print_ebuf(rhs); o_str(", "); print_fmt_tok(lpk); o_ch(')');
                } else if (lpk == 0 && get_sym_bt(name) == 2) {
                    o_str(" = _i8("); print_ebuf(rhs); o_ch(')');
                } else if (lpk == 0 && ru) {
                    o_str(" = _i32("); print_ebuf(rhs); o_ch(')');
                } else {
                    o_str(" = "); print_ebuf(rhs);
                }
            }
            else if (op == 30) {
                if (do_t) { o_str(" = _chk32("); print_py_ident(name); if (lesc) o_str("[0]"); o_str(" + "); print_ebuf(rhs); o_ch(')'); }
                else { o_str(" += "); print_ebuf(rhs); }
            }
            else if (op == 31) {
                if (do_t) { o_str(" = _chk32("); print_py_ident(name); if (lesc) o_str("[0]"); o_str(" - "); print_ebuf(rhs); o_ch(')'); }
                else { o_str(" -= "); print_ebuf(rhs); }
            }
            else if (op == 32) {
                if (do_t) { o_str(" = _chk32("); print_py_ident(name); if (lesc) o_str("[0]"); o_str(" * "); print_ebuf(rhs); o_ch(')'); }
                else { o_str(" *= "); print_ebuf(rhs); }
            }
            else if (op == 33) {
                if (do_t) o_str(" = _chk32(_cdiv("); else o_str(" = _cdiv(");
                print_py_ident(name); if (lesc) o_str("[0]"); o_str(", "); print_ebuf(rhs); o_ch(')');
                if (do_t) o_ch(')');
            }
            else if (op == 34) {
                o_str(" = _cmod("); print_py_ident(name); if (lesc) o_str("[0]"); o_str(", "); print_ebuf(rhs); o_ch(')');
            }
            else if (op == 35) {
                if (do_t) { o_str(" = _shl32("); print_py_ident(name); if (lesc) o_str("[0]"); o_str(", "); print_ebuf(rhs); o_ch(')'); }
                else { o_str(" <<= "); print_ebuf(rhs); }
            }
            else {
                if (do_t) { o_str(" = _shr32("); print_py_ident(name); if (lesc) o_str("[0]"); o_str(", "); print_ebuf(rhs); o_ch(')'); }
                else { o_str(" >>= "); print_ebuf(rhs); }
            }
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
                int idx_nn = expr_nonneg;
                int idx_var = expr_is_var;
                expect(']');
                expect('=');
                int rhs = parse_assign();
                print_py_ident(name);
                o_ch('[');
                if (!opt_no_asan && !idx_nn) {
                    if (idx_var) {
                        print_ebuf(idx);
                        o_str(" if ");
                        print_ebuf(idx);
                        o_str(" >= 0 else _neg(");
                        print_py_ident(name);
                        o_str(", ");
                        print_ebuf(idx);
                        o_ch(')');
                    } else {
                        o_str("_i0 if (_i0 := ");
                        print_ebuf(idx);
                        o_str(") >= 0 else _neg(");
                        print_py_ident(name);
                        o_str(", _i0)");
                    }
                } else {
                    print_ebuf(idx);
                }
                o_str("] = ");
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
    int decl_line = src_line;
    int bt = parse_base_type();
    while (1) {
        int pk = 0;
        while (tok == '*') { pk = bt; next_tok(); if (tok == 137) next_tok(); }
        if (tok != 3) expect(3);
        int name = tok_id;
        next_tok();
        int arr_n = 0;
        if (tok == '[') {
            next_tok();
            if (tok != 1) expect(1);
            arr_n = tok_num;
            next_tok();
            expect(']');
            pk = bt;
        }
        check_unsigned_scalar(name, bt, pk, arr_n);
        int is_esc = (pk == 0 && arr_n == 0 && is_esc_name(name)) ? 1 : 0;
        add_loc(name, pk, bt, arr_n, is_esc);
        rec_line(decl_line);
        emit_indent();
        print_py_ident(name);
        if (arr_n > 0) {
            o_str(" = _arr("); o_int(arr_n); o_str(", ");
            print_fmt_tok(bt);
            if (!opt_no_asan) {
                o_str("); _stk.append(");
                print_py_ident(name);
                o_ch(')');
            } else {
                o_ch(')');
            }
            nl();
        } else if (is_esc) {
            if (tok == '=') {
                next_tok();
                int init = parse_assign();
                int iu = expr_is_u32;
                o_str(" = _slot(");
                print_fmt_tok(bt);
                o_str(", ");
                if (iu) { o_str("_i32("); print_ebuf(init); o_ch(')'); }
                else print_ebuf(init);
                if (!opt_no_asan) {
                    o_str("); _stk.append(");
                    print_py_ident(name);
                    o_ch(')');
                } else {
                    o_ch(')');
                }
                nl();
            } else {
                o_str(" = _slot(");
                print_fmt_tok(bt);
                if (!opt_no_asan) {
                    o_str(", 0); _stk.append(");
                    print_py_ident(name);
                    o_ch(')');
                } else {
                    o_str(", 0)");
                }
                nl();
            }
        } else if (tok == '=') {
            next_tok();
            eu_reset();
            int init = parse_assign();
            int iu = expr_is_u32;
            if (pk >= 1 && pk <= 6 && expr_is_ptr != pk) {
                o_str(" = _cast(");
                print_ebuf(init);
                o_str(", ");
                print_fmt_tok(pk);
                o_ch(')');
                nl();
            } else if (pk == 0 && bt == 2) {
                o_str(" = _i8(");
                print_ebuf(init);
                o_ch(')');
                nl();
            } else if (pk == 0 && iu) {
                o_str(" = _i32(");
                print_ebuf(init);
                o_ch(')');
                nl();
            } else {
                o_str(" = ");
                print_ebuf(init);
                nl();
            }
        } else {
            o_str(" = 0");
            nl();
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
        o_str("pass");
        nl();
    }
    expect('}');
    n_loc = saved_loc;
}

int loop_body_has_continue() {
    if (tok == 18 || tok == 12 || tok == 14 || tok == 15) return 1;
    if (tok != '{') return 0;
    int p = src_pos;
    int depth = 1;
    while (p < src_len && depth > 0) {
        int c = src[p];
        if (c == ' ' || c == 9 || c == 10 || c == 13) { p++; continue; }
        if (c == '/' && p + 1 < src_len && src[p + 1] == '/') {
            p += 2;
            while (p < src_len && src[p] != 10) p++;
            continue;
        }
        if (c == '/' && p + 1 < src_len && src[p + 1] == '*') {
            p += 2;
            while (p + 1 < src_len && !(src[p] == '*' && src[p + 1] == '/')) p++;
            if (p + 1 < src_len) p += 2;
            continue;
        }
        if (c == '"' || c == '\'') {
            int q = c;
            p++;
            while (p < src_len && src[p] != q) {
                if (src[p] == '\\' && p + 1 < src_len) p += 2;
                else p++;
            }
            if (p < src_len) p++;
            continue;
        }
        if (c == '{') { depth++; p++; continue; }
        if (c == '}') { depth--; p++; continue; }
        if (is_alpha(c)) {
            int saved_pl = pool_len;
            while (p < src_len && (is_alpha(src[p]) || is_digit(src[p]))) {
                pool[pool_len++] = src[p++];
            }
            pool[pool_len++] = 0;
            int is_cont = pool_eq_lit(saved_pl, 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e');
            pool_len = saved_pl;
            if (is_cont) return 1;
            continue;
        }
        p++;
    }
    return 0;
}

int find_stmt_end(int start_p, int first_tok) {
    if (first_tok == '{') {
        int p = start_p;
        int depth = 1;
        while (p < src_len && depth > 0) {
            int c = src[p];
            if (c == '/' && p + 1 < src_len && src[p + 1] == '/') {
                p += 2; while (p < src_len && src[p] != 10) p++; continue;
            }
            if (c == '/' && p + 1 < src_len && src[p + 1] == '*') {
                p += 2; while (p + 1 < src_len && !(src[p] == '*' && src[p + 1] == '/')) p++;
                if (p + 1 < src_len) p += 2;
                continue;
            }
            if (c == '"' || c == '\'') {
                int q = c; p++;
                while (p < src_len && src[p] != q) {
                    if (src[p] == '\\' && p + 1 < src_len) p += 2; else p++;
                }
                if (p < src_len) p++;
                continue;
            }
            if (c == '{') depth++;
            else if (c == '}') depth--;
            p++;
        }
        return (depth == 0) ? p : -1;
    }
    if (first_tok == 12 || first_tok == 14 || first_tok == 15) return -1;
    int p = start_p;
    int pdepth = 0;
    while (p < src_len) {
        int c = src[p];
        if (c == '/' && p + 1 < src_len && src[p + 1] == '/') {
            p += 2; while (p < src_len && src[p] != 10) p++; continue;
        }
        if (c == '/' && p + 1 < src_len && src[p + 1] == '*') {
            p += 2; while (p + 1 < src_len && !(src[p] == '*' && src[p + 1] == '/')) p++;
            if (p + 1 < src_len) p += 2;
                continue;
        }
        if (c == '"' || c == '\'') {
            int q = c; p++;
            while (p < src_len && src[p] != q) {
                if (src[p] == '\\' && p + 1 < src_len) p += 2; else p++;
            }
            if (p < src_len) p++;
                continue;
        }
        if (c == '(') pdepth++;
        else if (c == ')') pdepth--;
        else if (c == ';' && pdepth == 0) return p + 1;
        else if (c == '{' || c == '}') return -1;
        p++;
    }
    return -1;
}

int scan_var_modified(int p_start, int p_end, int v1, int v2) {
    int p = p_start;
    int prev_ch = '{';
    int prev_incdec = 0;
    while (p < p_end) {
        int c = src[p];
        if (c == ' ' || c == 9 || c == 10 || c == 13) { p++; continue; }
        if (c == '/' && p + 1 < p_end && src[p + 1] == '/') {
            p += 2; while (p < p_end && src[p] != 10) p++; continue;
        }
        if (c == '/' && p + 1 < p_end && src[p + 1] == '*') {
            p += 2; while (p + 1 < p_end && !(src[p] == '*' && src[p + 1] == '/')) p++;
            if (p + 1 < p_end) p += 2;
            continue;
        }
        if (c == '"' || c == '\'') {
            int q = c; p++;
            while (p < p_end && src[p] != q) {
                if (src[p] == '\\' && p + 1 < p_end) p += 2; else p++;
            }
            if (p < p_end) p++;
            prev_ch = q; prev_incdec = 0; continue;
        }
        if ((c == '+' && p + 1 < p_end && src[p + 1] == '+') ||
            (c == '-' && p + 1 < p_end && src[p + 1] == '-')) {
            p += 2; prev_ch = c; prev_incdec = 1; continue;
        }
        if (c == '&') {
            prev_incdec = 0;
            if (p + 1 < p_end && src[p + 1] == '&') { p += 2; prev_ch = '&'; continue; }
            int is_u = !(is_alpha(prev_ch) || is_digit(prev_ch) || prev_ch == ')' || prev_ch == ']');
            p++;
            if (is_u) {
                while (p < p_end && (src[p] == ' ' || src[p] == 9)) p++;
                if (p < p_end && is_alpha(src[p])) {
                    int spl = pool_len;
                    while (p < p_end && (is_alpha(src[p]) || is_digit(src[p]))) pool[pool_len++] = src[p++];
                    pool[pool_len++] = 0;
                    int hit = pool_eq(spl, v1) || (v2 >= 0 && pool_eq(spl, v2));
                    pool_len = spl;
                    if (hit) return 1;
                    prev_ch = 'a'; continue;
                }
            }
            prev_ch = '&'; continue;
        }
        if (is_alpha(c)) {
            int spl = pool_len;
            while (p < p_end && (is_alpha(src[p]) || is_digit(src[p]))) pool[pool_len++] = src[p++];
            pool[pool_len++] = 0;
            int hit = pool_eq(spl, v1) || (v2 >= 0 && pool_eq(spl, v2));
            pool_len = spl;
            if (hit) {
                if (prev_incdec) return 1;
                int q = p;
                while (q < p_end && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
                if (q < p_end) {
                    int nc = src[q];
                    int nc2 = (q + 1 < p_end) ? src[q + 1] : 0;
                    int nc3 = (q + 2 < p_end) ? src[q + 2] : 0;
                    if (nc == '=' && nc2 != '=') return 1;
                    if ((nc == '+' && nc2 == '+') || (nc == '-' && nc2 == '-')) return 1;
                    if ((nc == '+' || nc == '-' || nc == '*' || nc == '/' || nc == '%' || nc == '&' || nc == '|' || nc == '^') && nc2 == '=') return 1;
                    if (((nc == '<' && nc2 == '<') || (nc == '>' && nc2 == '>')) && nc3 == '=') return 1;
                }
            }
            prev_ch = 'a'; prev_incdec = 0; continue;
        }
        prev_ch = c; prev_incdec = 0; p++;
    }
    return 0;
}

int var_dead_in_range(int p_start, int p_end, int vname) {
    int p = p_start;
    int depth = 0;
    int uncond = 1;
    int in_for_init = 0;
    while (p < p_end) {
        int c = src[p];
        if (c == ' ' || c == 9 || c == 10 || c == 13) { p++; continue; }
        if (c == '/' && p + 1 < p_end && src[p + 1] == '/') {
            p += 2; while (p < p_end && src[p] != 10) p++; continue;
        }
        if (c == '/' && p + 1 < p_end && src[p + 1] == '*') {
            p += 2; while (p + 1 < p_end && !(src[p] == '*' && src[p + 1] == '/')) p++;
            if (p + 1 < p_end) p += 2;
            continue;
        }
        if (c == '"' || c == '\'') {
            int q = c; p++;
            while (p < p_end && src[p] != q) {
                if (src[p] == '\\' && p + 1 < p_end) p += 2; else p++;
            }
            if (p < p_end) p++;
            continue;
        }
        if (c == '{') { depth++; uncond = 0; in_for_init = 0; p++; continue; }
        if (c == '}') { depth--; uncond = 0; in_for_init = 0; p++; continue; }
        if (c == ';') { in_for_init = 0; p++; continue; }
        if (is_alpha(c)) {
            int spl = pool_len;
            while (p < p_end && (is_alpha(src[p]) || is_digit(src[p]))) pool[pool_len++] = src[p++];
            pool[pool_len++] = 0;
            if (depth == 0 && uncond && pool_eq_lit(spl, 'f', 'o', 'r', 0, 0, 0, 0, 0)) {
                pool_len = spl;
                int q = p;
                while (q < p_end && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
                if (q < p_end && src[q] == '(') {
                    p = q + 1;
                    in_for_init = 1;
                    continue;
                }
                uncond = 0;
                continue;
            }
            if (pool_eq_lit(spl, 'i', 'f', 0, 0, 0, 0, 0, 0) ||
                pool_eq_lit(spl, 'e', 'l', 's', 'e', 0, 0, 0, 0) ||
                pool_eq_lit(spl, 'w', 'h', 'i', 'l', 'e', 0, 0, 0) ||
                pool_eq_lit(spl, 'r', 'e', 't', 'u', 'r', 'n', 0, 0) ||
                pool_eq_lit(spl, 'b', 'r', 'e', 'a', 'k', 0, 0, 0) ||
                pool_eq_lit(spl, 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e')) {
                pool_len = spl;
                uncond = 0;
                in_for_init = 0;
                continue;
            }
            int hit = pool_eq(spl, vname);
            pool_len = spl;
            if (hit) {
                if (depth == 0 && uncond) {
                    int q = p;
                    while (q < p_end && (src[q] == ' ' || src[q] == 9 || src[q] == 10 || src[q] == 13)) q++;
                    if (q < p_end && src[q] == '=' && (q + 1 >= p_end || src[q + 1] != '=')) {
                        /* Check RHS up to ';' does not mention vname */
                        int r = q + 1;
                        int rhs_ok = 1;
                        while (r < p_end && src[r] != ';') {
                            if (is_alpha(src[r])) {
                                int rpl = pool_len;
                                while (r < p_end && (is_alpha(src[r]) || is_digit(src[r]))) pool[pool_len++] = src[r++];
                                pool[pool_len++] = 0;
                                if (pool_eq(rpl, vname)) rhs_ok = 0;
                                pool_len = rpl;
                                if (!rhs_ok) break;
                                continue;
                            }
                            if (src[r] == '{' || src[r] == '}') { rhs_ok = 0; break; }
                            r++;
                        }
                        if (rhs_ok) return 1;
                    }
                }
                return 0;
            }
            if (in_for_init) { uncond = 0; in_for_init = 0; }
            continue;
        }
        p++;
    }
    return 1;
}

void parse_stmt_or_block() {
    if (tok == '{') {
        parse_block();
    } else if (tok == ';') {
        next_tok();
        emit_indent();
        o_str("pass");
        nl();
    } else {
        parse_stmt();
    }
}

void parse_stmt() {
    epos = 0;
    eu_reset();
    if (tok == '{') { parse_block(); return; }
    if (tok == ';') { next_tok(); return; }
    int st_line = src_line;

    if (tok == 12) { /* if / else if / else */
        next_tok();
        expect('(');
        int cond = parse_expr();
        expect(')');
        rec_line(st_line);
        emit_indent();
        o_str("if ");
        print_ebuf(cond);
        o_ch(':'); nl();
        epos = 0;
        indent++;
        parse_stmt_or_block();
        indent--;
        while (tok == 13) {
            int el_line = src_line;
            next_tok();
            if (tok == 12) {
                next_tok();
                expect('(');
                eu_reset();
                int c2 = parse_expr();
                expect(')');
                rec_line(el_line);
                emit_indent();
                o_str("elif ");
                print_ebuf(c2);
                o_ch(':'); nl();
                epos = 0;
                indent++;
                parse_stmt_or_block();
                indent--;
            } else {
                emit_indent();
                o_str("else:"); nl();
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
        rec_line(st_line);
        emit_indent();
        o_str("while ");
        print_ebuf(cond);
        o_ch(':'); nl();
        epos = 0;
        int saved_ols = outer_loop_start;
        if (loop_depth == 0) outer_loop_start = src_pos;
        loop_depth++;
        indent++;
        parse_stmt_or_block();
        indent--;
        loop_depth--;
        outer_loop_start = saved_ols;
        return;
    }

    if (tok == 15) { /* for (init; cond; step) */
        int for_start_pos = src_pos;
        next_tok();
        expect('(');
        int saved_loc = n_loc;

        /* Try safe `for i in range(...)` when !opt_trap */
        if (!opt_trap) {
            int sp_pos = src_pos; int sp_line = src_line; int sp_tok = tok;
            int sp_num = tok_num; int sp_id = tok_id; int sp_uns = tok_is_uns;
            int sp_nstr = tok_num_str; int sp_pl = pool_len;
            int ok_r = 1;
            int decl_in_for = 0;
            if (tok == 10) { decl_in_for = 1; next_tok(); }
            int r_var = -1;
            if (tok == 3) {
                r_var = tok_id;
                if (decl_in_for) {
                    if (is_esc_name(r_var)) ok_r = 0;
                } else {
                    if (find_loc(r_var) < 0 || is_loc_esc(r_var) || is_sym_ptr(r_var) != 0 || get_sym_bt(r_var) != 1) ok_r = 0;
                }
                next_tok();
            } else ok_r = 0;
            if (ok_r && tok == '=') next_tok(); else ok_r = 0;
            int st_is_id = 0; int st_num = 0; int st_id = -1;
            if (ok_r) {
                if (tok == 1 && !tok_is_uns) { st_num = tok_num; next_tok(); }
                else if (tok == 3 && is_sym_ptr(tok_id) == 0 && !is_loc_esc(tok_id) && !pool_eq(tok_id, r_var)) { st_is_id = 1; st_id = tok_id; next_tok(); }
                else ok_r = 0;
            }
            if (ok_r && tok == ';') next_tok(); else ok_r = 0;
            if (ok_r && tok == 3 && pool_eq(tok_id, r_var)) next_tok(); else ok_r = 0;
            if (ok_r && tok == '<') next_tok(); else ok_r = 0;
            int bd_is_id = 0; int bd_num = 0; int bd_id = -1;
            if (ok_r) {
                if (tok == 1 && !tok_is_uns) { bd_num = tok_num; next_tok(); }
                else if (tok == 3 && is_sym_ptr(tok_id) == 0 && !is_loc_esc(tok_id) && !pool_eq(tok_id, r_var)) { bd_is_id = 1; bd_id = tok_id; next_tok(); }
                else ok_r = 0;
            }
            if (ok_r && tok == ';') next_tok(); else ok_r = 0;
            if (ok_r) {
                if (tok == 28) {
                    next_tok();
                    if (tok == 3 && pool_eq(tok_id, r_var)) next_tok(); else ok_r = 0;
                } else if (tok == 3 && pool_eq(tok_id, r_var)) {
                    next_tok();
                    if (tok == 28) { next_tok(); }
                    else if (tok == 30) {
                        next_tok();
                        if (tok == 1 && !tok_is_uns && tok_num == 1) next_tok(); else ok_r = 0;
                    } else if (tok == '=') {
                        next_tok();
                        if (tok == 3 && pool_eq(tok_id, r_var)) next_tok(); else ok_r = 0;
                        if (ok_r && tok == '+') next_tok(); else ok_r = 0;
                        if (ok_r && tok == 1 && !tok_is_uns && tok_num == 1) next_tok(); else ok_r = 0;
                    } else ok_r = 0;
                } else ok_r = 0;
            }
            if (ok_r && tok == ')') next_tok(); else ok_r = 0;
            if (ok_r) {
                int body_end = find_stmt_end(src_pos, tok);
                if (body_end < 0) ok_r = 0;
                if (ok_r && scan_var_modified(src_pos, body_end, r_var, bd_is_id ? bd_id : -1)) ok_r = 0;
                if (ok_r && !decl_in_for) {
                    if (!var_dead_in_range(body_end, fn_end_pos, r_var)) ok_r = 0;
                    if (ok_r && loop_depth > 0 && !var_dead_in_range(outer_loop_start, for_start_pos, r_var)) ok_r = 0;
                }
            }
            if (ok_r) {
                if (decl_in_for) add_loc(r_var, 0, 1, 0, 0);
                rec_line(st_line);
                emit_indent();
                o_str("for ");
                print_py_ident(r_var);
                o_str(" in range(");
                if (!st_is_id && st_num == 0) {
                    if (bd_is_id) print_py_ident(bd_id);
                    else o_int(bd_num);
                } else {
                    if (st_is_id) print_py_ident(st_id);
                    else o_int(st_num);
                    o_str(", ");
                    if (bd_is_id) print_py_ident(bd_id);
                    else o_int(bd_num);
                }
                o_str("):"); nl();
                int saved_ols = outer_loop_start;
                if (loop_depth == 0) outer_loop_start = src_pos;
                loop_depth++;
                indent++;
                parse_stmt_or_block();
                indent--;
                loop_depth--;
                outer_loop_start = saved_ols;
                n_loc = saved_loc;
                return;
            }
            src_pos = sp_pos; src_line = sp_line; tok = sp_tok;
            tok_num = sp_num; tok_id = sp_id; tok_is_uns = sp_uns;
            tok_num_str = sp_nstr; pool_len = sp_pl;
        }
        if (is_type_tok(tok)) {
            parse_local_decl();
        } else if (tok != ';') {
            rec_line(src_line);
            emit_indent();
            emit_expr_stmt_body();
            nl();
            epos = 0;
            expect(';');
        } else {
            expect(';');
        }

        int has_cond = 0;
        int cond_off = 0;
        int cond_line = src_line;
        if (tok != ';') {
            has_cond = 1;
            eu_reset();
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
        int step_uns = tok_is_uns;
        int step_nstr = tok_num_str;
        int has_step = (tok != ')');
        int depth = 0;
        while (tok != 0 && !(depth == 0 && tok == ')')) {
            if (tok == '(') depth++;
            else if (tok == ')') depth--;
            next_tok();
        }
        expect(')');

        int has_cont = has_step ? loop_body_has_continue() : 0;
        if (has_step && has_cont) {
            for_id++;
            int fid = for_id;
            emit_indent();
            o_str("_f"); o_int(fid); o_str(" = True"); nl();
            emit_indent();
            o_str("while True:"); nl();
            indent++;
            emit_indent();
            o_str("if _f"); o_int(fid); o_ch(':'); nl();
            indent++;
            emit_indent();
            o_str("_f"); o_int(fid); o_str(" = False"); nl();
            indent--;
            emit_indent();
            o_str("else:"); nl();
            indent++;
            /* Emit step from saved lexer state */
            int after_pos = src_pos;
            int after_line = src_line;
            int after_tok = tok;
            int after_num = tok_num;
            int after_id = tok_id;
            int after_uns = tok_is_uns;
            int after_nstr = tok_num_str;
            src_pos = step_pos; src_line = step_line; tok = step_tok; tok_num = step_num; tok_id = step_id;
            tok_is_uns = step_uns; tok_num_str = step_nstr;
            rec_line(step_line);
            eu_reset();
            emit_indent();
            emit_expr_stmt_body();
            nl();
            epos = 0;
            src_pos = after_pos; src_line = after_line; tok = after_tok; tok_num = after_num; tok_id = after_id;
            tok_is_uns = after_uns; tok_num_str = after_nstr;
            indent--;
            if (has_cond) {
                rec_line(cond_line);
                emit_indent();
                o_str("if not (");
                int k = 0;
                while (k < clen) { o_ch(cond_save[k]); k++; }
                o_str("): break"); nl();
            }
            int saved_ols1 = outer_loop_start;
            if (loop_depth == 0) outer_loop_start = src_pos;
            loop_depth++;
            parse_stmt_or_block();
            loop_depth--;
            outer_loop_start = saved_ols1;
            indent--;
        } else if (has_step) {
            rec_line(cond_line);
            emit_indent();
            if (has_cond) {
                o_str("while ");
                int k = 0;
                while (k < clen) { o_ch(cond_save[k]); k++; }
                o_ch(':'); nl();
            } else {
                o_str("while True:"); nl();
            }
            int saved_ols2 = outer_loop_start;
            if (loop_depth == 0) outer_loop_start = src_pos;
            loop_depth++;
            indent++;
            parse_stmt_or_block();
            loop_depth--;
            outer_loop_start = saved_ols2;
            /* Emit step at end of loop body */
            int after_pos = src_pos;
            int after_line = src_line;
            int after_tok = tok;
            int after_num = tok_num;
            int after_id = tok_id;
            int after_uns = tok_is_uns;
            int after_nstr = tok_num_str;
            src_pos = step_pos; src_line = step_line; tok = step_tok; tok_num = step_num; tok_id = step_id;
            tok_is_uns = step_uns; tok_num_str = step_nstr;
            rec_line(step_line);
            eu_reset();
            emit_indent();
            emit_expr_stmt_body();
            nl();
            epos = 0;
            src_pos = after_pos; src_line = after_line; tok = after_tok; tok_num = after_num; tok_id = after_id;
            tok_is_uns = after_uns; tok_num_str = after_nstr;
            indent--;
        } else {
            rec_line(cond_line);
            emit_indent();
            if (has_cond) {
                o_str("while ");
                int k = 0;
                while (k < clen) { o_ch(cond_save[k]); k++; }
                o_ch(':'); nl();
            } else {
                o_str("while True:"); nl();
            }
            int saved_ols3 = outer_loop_start;
            if (loop_depth == 0) outer_loop_start = src_pos;
            loop_depth++;
            indent++;
            parse_stmt_or_block();
            indent--;
            loop_depth--;
            outer_loop_start = saved_ols3;
        }
        free(cond_save);
        n_loc = saved_loc;
        return;
    }

    if (tok == 16) { /* return */
        next_tok();
        rec_line(st_line);
        emit_indent();
        if (tok == ';') {
            next_tok();
            o_str("return"); nl();
        } else {
            int v = parse_expr();
            expect(';');
            o_str("return ");
            print_ebuf(v);
            nl();
        }
        epos = 0;
        return;
    }

    if (tok == 17) { /* break */
        next_tok();
        expect(';');
        rec_line(st_line);
        emit_indent();
        o_str("break"); nl();
        return;
    }

    if (tok == 18) { /* continue */
        next_tok();
        expect(';');
        rec_line(st_line);
        emit_indent();
        o_str("continue"); nl();
        return;
    }

    rec_line(st_line);
    emit_indent();
    emit_expr_stmt_body();
    nl();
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
        if (!shadowed && glb_written[i]) {
            if (!any) {
                emit_indent();
                o_str("global ");
                any = 1;
            } else {
                o_str(", ");
            }
            print_py_ident(glb_name[i]);
        }
        i++;
    }
    if (any) nl();
}

void parse_program() {
    while (tok != 0) {
        int is_ext = 0;
        int is_stat = 0;
        while (tok == 135 || tok == 136) {
            if (tok == 135) is_ext = 1;
            if (tok == 136) is_stat = 1;
            next_tok();
        }
        int decl_line = src_line;
        if (!is_type_tok(tok)) {
            err_loc();
            fprintf(stderr, "expected type at top level, got ");
            err_tok_name(tok);
            fprintf(stderr, "\n");
            exit(1);
        }
        int bt = parse_base_type();
        int is_ptr = 0;
        while (tok == '*') { is_ptr = bt; next_tok(); if (tok == 137) next_tok(); }
        if (tok != 3) expect(3);
        int name = tok_id;
        next_tok();

        if (tok == '(') {
            next_tok();
            int *pnames = malloc(32 * 4);
            int *pptr = malloc(32 * 4);
            int *pbt_arr = malloc(32 * 4);
            int nparams = 0;
            if (tok != ')') {
                while (1) {
                    int pbt = 1;
                    if (is_type_tok(tok)) pbt = parse_base_type();
                    int pp = 0;
                    while (tok == '*') { pp = pbt; next_tok(); if (tok == 137) next_tok(); }
                    if (tok == 3) {
                        check_unsigned_scalar(tok_id, pbt, pp, 0);
                        pnames[nparams] = tok_id;
                        pptr[nparams] = pp;
                        pbt_arr[nparams] = pbt;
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
                    reg_fn(name, is_ptr, 2, 0, decl_line);
                    ensure_mod_import(in_hdr_mod);
                    print_py_ident(name);
                    o_str(" = _link(");
                    print_pool(in_hdr_mod);
                    o_str(", '");
                    print_py_ident(name);
                    o_str("', '");
                    print_pool(cur_file);
                    o_str("', "); o_int(decl_line); o_ch(')');
                    nl();
                } else {
                    reg_fn(name, is_ptr, 0, is_stat, decl_line);
                }
                free(pnames);
                free(pptr);
                free(pbt_arr);
                continue;
            }

            int this_fi = reg_fn(name, is_ptr, 1, is_stat, decl_line);
            cur_fn_idx = this_fi;
            if (opt_compact) fn_out_s[this_fi] = out_len;
            if (pool_eq_lit(name, 'm', 'a', 'i', 'n', 0, 0, 0, 0)) main_nparams = nparams;
            n_loc = 0;
            if (tok == '{') { scan_fn_body(); scan_fn_nonneg(pnames, nparams); }
            else { n_esc = 0; n_nn_loc = 0; fn_has_stack = 0; }
            int has_stk = fn_has_stack;
            rec_line(src_line);
            o_str("def ");
            print_py_ident(name);
            o_ch('(');
            int i = 0;
            while (i < nparams) {
                if (i > 0) o_str(", ");
                print_py_ident(pnames[i]);
                int pesc = (pptr[i] == 0 && is_esc_name(pnames[i])) ? 1 : 0;
                add_loc(pnames[i], pptr[i], pbt_arr[i], 0, pesc);
                i++;
            }
            o_str("):"); nl();
            indent = 1;
            emit_globals_decl(pnames, nparams);
            int use_stk = (has_stk && !opt_no_asan) ? 1 : 0;
            if (use_stk) {
                emit_indent();
                o_str("_stk = []"); nl();
                emit_indent();
                o_str("try:"); nl();
                indent++;
            }
            if (has_stk) {
                i = 0;
                while (i < nparams) {
                    if (pptr[i] == 0 && is_esc_name(pnames[i])) {
                        emit_indent();
                        print_py_ident(pnames[i]);
                        o_str(" = _slot(");
                        print_fmt_tok(pbt_arr[i]);
                        o_str(", ");
                        print_py_ident(pnames[i]);
                        if (use_stk) {
                            o_str("); _stk.append(");
                            print_py_ident(pnames[i]);
                            o_ch(')'); nl();
                        } else {
                            o_ch(')'); nl();
                        }
                    }
                    i++;
                }
            }
            free(pnames);
            free(pptr);
            free(pbt_arr);
            parse_block();
            if (use_stk) {
                indent--;
                emit_indent();
                o_str("finally:"); nl();
                indent++;
                emit_indent();
                o_str("for _v in _stk: _v.release()"); nl();
                indent--;
            }
            indent = 0;
            nl();
            if (opt_compact) fn_out_e[this_fi] = out_len;
            cur_fn_idx = -1;
        } else {
            /* Global or extern variable (or global array) */
            int arr_n = 0;
            if (tok == '[') {
                next_tok();
                if (tok != 1) expect(1);
                arr_n = tok_num;
                next_tok();
                expect(']');
                is_ptr = bt;
            }
            check_unsigned_scalar(name, bt, is_ptr, arr_n);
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
                o_str("_link(");
                print_pool(in_hdr_mod);
                o_str(", '");
                print_py_ident(name);
                o_str("', '");
                print_pool(cur_file);
                o_str("', "); o_int(decl_line); o_ch(')');
                nl();
                add_ext(name, in_hdr_mod, is_ptr, bt);
            } else if (!is_ext) {
                int gidx = find_glb(name);
                if (gidx >= 0) {
                    err_str(cur_file);
                    fprintf(stderr, ":%d: error: redefinition of '", decl_line);
                    err_str(name);
                    fprintf(stderr, "'\n");
                    err_str(glb_file[gidx]);
                    fprintf(stderr, ":%d: note: previous definition is here\n", glb_line[gidx]);
                    err_count++;
                } else {
                    glb_name[n_glb] = name;
                    glb_ptr[n_glb] = is_ptr;
                    glb_bt[n_glb] = bt;
                    glb_arr[n_glb] = arr_n;
                    glb_file[n_glb] = cur_file;
                    glb_line[n_glb] = decl_line;
                    glb_stat[n_glb] = is_stat;
                    n_glb++;
                    print_py_ident(name);
                    if (arr_n > 0) {
                        o_str(" = _arr("); o_int(arr_n); o_str(", ");
                        print_fmt_tok(bt);
                        o_ch(')'); nl();
                    } else {
                        o_str(" = "); o_int(init_val); nl();
                    }
                }
            }
        }
    }
}

void emit_runtime() {
    printf("#!/usr/bin/env python3\n");
    printf("import bisect, os, sys\n");
    printf("sys.setrecursionlimit(20000)\n");
    printf("_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'\n");
    printf("_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'\n");
    printf("_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, _I32: 4, _U32: 4}\n");
    printf("stdout = 1\n");
    printf("stderr = 2\n\n");
    printf("_IN = b''\n");
    printf("_INLEN = 0\n");
    printf("_IPOS = 0\n");
    printf("_OUT = bytearray()\n");
    printf("_LINEBUF = -1\n");
    printf("_ARGV = [memoryview(bytearray(os.fsencode(a) + b'\\x00')).cast('b') for a in sys.argv]\n\n");

    printf("def _str(b):\n");
    printf("    return memoryview(b + b'\\x00').cast('b')\n\n");

    printf("def _i8(v):\n");
    printf("    return ((v & 255) ^ 128) - 128\n\n");

    printf("_ASAN = %d\n", opt_no_asan ? 0 : 1);
    if (!opt_no_asan) {
        printf("_LIVE = {}\n\n");
    } else {
        printf("\n");
    }

    printf("class _Ptr:\n");
    printf("    __slots__ = ('b', 'o')\n");
    printf("    def __init__(self, b, o):\n");
    printf("        self.b = b\n");
    printf("        self.o = o\n");
    if (!opt_no_asan) {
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

        printf("def _neg(p, i):\n");
        printf("    if isinstance(p, _Ptr):\n");
        printf("        return i\n");
        printf("    raise IndexError('[ASan] negative out-of-bounds memory access')\n\n");

        printf("def _rd(p, i):\n");
        printf("    if i < 0 and not isinstance(p, _Ptr):\n");
        printf("        raise IndexError('[ASan] negative out-of-bounds pointer read')\n");
        printf("    return p[i]\n\n");
    } else {
        printf("    def __getitem__(self, i):\n");
        printf("        return self.b[self.o + i]\n");
        printf("    def __setitem__(self, i, v):\n");
        printf("        self.b[self.o + i] = v\n\n");
    }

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
    if (!opt_no_asan) {
        printf("    ent = _LIVE.get(id(mv.obj))\n");
        printf("    if ent is not None:\n");
        printf("        ent[1].append(nmv)\n");
    }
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

    printf("def _chk32(v):\n");
    printf("    if v < -2147483648 or v > 2147483647:\n");
    printf("        raise OverflowError('signed integer overflow')\n");
    printf("    return v\n\n");

    printf("def _shl32(a, b):\n");
    printf("    if b < 0 or b >= 32:\n");
    printf("        raise OverflowError('shift exponent out of range')\n");
    printf("    if a < 0:\n");
    printf("        raise OverflowError('left shift of negative value')\n");
    printf("    v = a << b\n");
    printf("    if v < -2147483648 or v > 2147483647:\n");
    printf("        raise OverflowError('signed integer overflow')\n");
    printf("    return v\n\n");

    printf("def _shr32(a, b):\n");
    printf("    if b < 0 or b >= 32:\n");
    printf("        raise OverflowError('shift exponent out of range')\n");
    printf("    return a >> b\n\n");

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
    if (!opt_no_asan) {
        printf("    if i < 0 and not isinstance(a, _Ptr):\n");
        printf("        raise IndexError('[ASan] negative out-of-bounds pointer write')\n");
    }
    printf("    a[i] = v\n");
    printf("    return v\n\n");

    printf("def _ainc(a, i, d):\n");
    if (!opt_no_asan) {
        printf("    if i < 0 and not isinstance(a, _Ptr):\n");
        printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n");
    }
    printf("    old = a[i]\n");
    printf("    a[i] = old + d\n");
    printf("    return old\n\n");

    printf("def _arr(n, fmt):\n");
    printf("    return memoryview(bytearray(n * _FMTSZ[fmt])).cast(fmt)\n\n");

    printf("def _slot(fmt, v=0):\n");
    printf("    mv = _arr(1, fmt)\n");
    printf("    mv[0] = v\n");
    printf("    return mv\n\n");

    if (!opt_no_asan) {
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
    } else {
        printf("def _malloc(n, _ln=0):\n");
        printf("    return memoryview(bytearray((n + 3) & ~3 if n > 0 else 0)).cast(_I32)\n\n");

        printf("def _calloc(n, sz, _ln=0):\n");
        printf("    return _malloc(n * sz)\n\n");

        printf("def _free(p, _ln=0):\n");
        printf("    pass\n\n");
    }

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
    printf("    if _IPOS >= _INLEN:\n");
    printf("        if _LINEBUF == 1 and _OUT:\n");
    printf("            _flush_out()\n");
    printf("        b = sys.stdin.buffer\n");
    printf("        _IN = b.read1(65536) if hasattr(b, 'read1') else b.read(65536)\n");
    printf("        _INLEN = len(_IN)\n");
    printf("        _IPOS = 0\n");
    printf("        if _INLEN == 0:\n");
    printf("            return -1\n");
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
    printf("        bs.append(p[i] & 255)\n");
    printf("        i += 1\n");
    printf("    try:\n");
    printf("        return open(bytes(bs), 'rb')\n");
    printf("    except OSError:\n");
    printf("        return 0\n\n");

    printf("def ___fgetc(f):\n");
    printf("    b = f.read(1)\n");
    printf("    return b[0] if b else -1\n\n");

    printf("def ___fclose(f):\n");
    printf("    f.close()\n\n");

    printf("def _linebuf_on():\n");
    printf("    global _LINEBUF\n");
    printf("    _LINEBUF = 1\n\n");

    printf("def _flush_out():\n");
    printf("    if _OUT:\n");
    printf("        try:\n");
    printf("            sys.stdout.buffer.write(_OUT)\n");
    printf("            sys.stdout.buffer.flush()\n");
    printf("        except BrokenPipeError:\n");
    printf("            del _OUT[:]\n");
    printf("            try:\n");
    printf("                fd = sys.stdout.fileno()\n");
    printf("                dn = os.open(os.devnull, os.O_WRONLY)\n");
    printf("                os.dup2(dn, fd)\n");
    printf("                os.close(dn)\n");
    printf("            except Exception:\n");
    printf("                pass\n");
    printf("            sys.exit(141)\n");
    printf("        del _OUT[:]\n\n");

    printf("def _putchar(c):\n");
    printf("    b = c & 255\n");
    printf("    _OUT.append(b)\n");
    printf("    if (_LINEBUF == 1 and b == 10) or len(_OUT) >= 65536:\n");
    printf("        _flush_out()\n");
    printf("    return b\n\n");

    printf("def _cstr(x):\n");
    printf("    if isinstance(x, str):\n");
    printf("        return x\n");
    printf("    bs = bytearray()\n");
    printf("    i = 0\n");
    printf("    while x[i] != 0:\n");
    printf("        bs.append(x[i] & 255)\n");
    printf("        i += 1\n");
    printf("    return bs.decode('latin1')\n\n");

    printf("def _fmt_c(fmt, args):\n");
    printf("    if not isinstance(fmt, str):\n");
    printf("        fmt = _cstr(fmt)\n");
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
    printf("            if c == 'u':\n");
    printf("                out.append(str(int(args[ai]) & 4294967295))\n");
    printf("                ai += 1\n");
    printf("                i += 2\n");
    printf("                continue\n");
    printf("            if c == 'x':\n");
    printf("                out.append(format(int(args[ai]) & 4294967295, 'x'))\n");
    printf("                ai += 1\n");
    printf("                i += 2\n");
    printf("                continue\n");
    printf("            if c == 's':\n");
    printf("                out.append(_cstr(args[ai]))\n");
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
    printf("    return ''.join(out).encode('latin1')\n\n");

    printf("def _printf(fmt, *args):\n");
    printf("    data = _fmt_c(fmt, args)\n");
    printf("    _OUT.extend(data)\n");
    printf("    if (_LINEBUF == 1 and 10 in data) or len(_OUT) >= 65536:\n");
    printf("        _flush_out()\n");
    printf("    return len(data)\n\n");

    printf("def _fprintf(stream, fmt, *args):\n");
    printf("    data = _fmt_c(fmt, args)\n");
    printf("    if stream == 2:\n");
    printf("        sys.stderr.buffer.write(data)\n");
    printf("        sys.stderr.buffer.flush()\n");
    printf("    else:\n");
    printf("        _OUT.extend(data)\n");
    printf("        if (_LINEBUF == 1 and 10 in data) or len(_OUT) >= 65536:\n");
    printf("            _flush_out()\n");
    printf("    return len(data)\n\n");

    printf("def _exit(code):\n");
    printf("    _flush_out()\n");
    if (!opt_no_asan) {
        printf("    if int(code) == 0:\n");
        printf("        _check_leaks()\n");
    }
    printf("    sys.exit(int(code))\n\n");

    printf("def _link(mod, name, cfile, cline):\n");
    printf("    ex = getattr(mod, '_EXPORTS', None)\n");
    printf("    if (ex is not None and name not in ex) or not hasattr(mod, name):\n");
    printf("        sys.stderr.write(f\"{cfile}:{cline}: link error: undefined reference to '{name}'\\n\")\n");
    printf("        sys.exit(1)\n");
    printf("    return getattr(mod, name)\n\n");

    printf("def _run_main(fn, nparams):\n");
    printf("    global _LINEBUF\n");
    printf("    if _LINEBUF < 0:\n");
    printf("        _LINEBUF = 1 if (hasattr(sys.stdout, 'isatty') and sys.stdout.isatty()) else 0\n");
    printf("    try:\n");
    printf("        rc = fn(len(_ARGV), _ARGV) if nparams == 2 else fn()\n");
    printf("    except BaseException as e:\n");
    printf("        if isinstance(e, SystemExit):\n");
    printf("            raise\n");
    printf("        if isinstance(e, KeyboardInterrupt):\n");
    printf("            if _LINEBUF == 1:\n");
    printf("                _flush_out()\n");
    printf("            sys.exit(130)\n");
    printf("        tb = e.__traceback__\n");
    printf("        frames = []\n");
    printf("        while tb is not None:\n");
    printf("            frames.append((tb.tb_frame, tb.tb_lineno))\n");
    printf("            tb = tb.tb_next\n");
    printf("        cfile = '<unknown>'\n");
    printf("        cline = 0\n");
    printf("        cfunc = '<module>'\n");
    printf("        for fr, ln in reversed(frames):\n");
    printf("            g = fr.f_globals\n");
    printf("            if '_CFILE' in g and '_LMAP' in g and '_LBASE' in g and ln > g['_LBASE']:\n");
    printf("                cfile = g['_CFILE']\n");
    printf("                cfunc = fr.f_code.co_name\n");
    printf("                lmap = g['_LMAP']\n");
    printf("                rel = ln - g['_LBASE']\n");
    printf("                if lmap:\n");
    printf("                    idx = bisect.bisect_right(lmap, (rel, 1000000000)) - 1\n");
    printf("                    if idx >= 0:\n");
    printf("                        cline = lmap[idx][1]\n");
    printf("                break\n");
    printf("        if isinstance(e, IndexError):\n");
    printf("            msg = str(e) if '[ASan]' in str(e) else f'out-of-bounds memory access ({e})'\n");
    printf("        elif isinstance(e, ValueError):\n");
    printf("            if 'released' in str(e).lower():\n");
    printf("                msg = f'use-after-free ({e})'\n");
    printf("            else:\n");
    printf("                msg = f'value out of range for typed memory ({e})'\n");
    printf("        elif isinstance(e, ZeroDivisionError):\n");
    printf("            msg = 'integer division by zero'\n");
    printf("        elif isinstance(e, OverflowError):\n");
    printf("            msg = str(e)\n");
    printf("        else:\n");
    printf("            msg = str(e)\n");
    printf("        sys.stderr.write(f'{cfile}:{cline}: in {cfunc}(): runtime error: {msg}\\n')\n");
    printf("        sys.exit(1)\n");
    printf("    _flush_out()\n");
    printf("    if isinstance(rc, int) and rc != 0:\n");
    printf("        sys.exit(rc)\n");
    if (!opt_no_asan) {
        printf("    _check_leaks()\n\n");
        printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_neg','_rd','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n");
    } else {
        printf("\n");
        printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_Ptr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n");
    }
}


int is_pos_dead(int pos) {
    int i = 0;
    while (i < n_fn) {
        if (fn_out_s[i] >= 0 && !fn_live[i]) {
            if (pos >= fn_out_s[i] && pos < fn_out_e[i]) return fn_out_e[i];
        }
        i++;
    }
    return -1;
}

int obuf_has_live(char *sym) {
    int slen = 0;
    while (sym[slen] != 0) slen++;
    int p = 0;
    while (p < out_len) {
        int skip = is_pos_dead(p);
        if (skip >= 0) { p = skip; continue; }
        if (p + slen <= out_len) {
            int ok = 1;
            if (p > 0 && (is_alpha(out_buf[p - 1]) || is_digit(out_buf[p - 1]))) ok = 0;
            if (ok && p + slen < out_len && (is_alpha(out_buf[p + slen]) || is_digit(out_buf[p + slen]))) ok = 0;
            if (ok) {
                int k = 0;
                while (k < slen) {
                    if ((out_buf[p + k] & 255) != (sym[k] & 255)) { ok = 0; break; }
                    k++;
                }
                if (ok) return 1;
            }
        }
        p++;
    }
    return 0;
}

void dump_live_obuf() {
    int p = 0;
    while (p < out_len) {
        int skip = is_pos_dead(p);
        if (skip >= 0) { p = skip; continue; }
        putchar(out_buf[p] & 255);
        p++;
    }
}

void compute_fn_live() {
    int i = 0;
    while (i < n_fn) { fn_live[i] = 0; i++; }
    i = 0;
    while (i < n_fn) {
        if (out_mode == 1) {
            if (fn_def[i] == 1 && !fn_stat[i]) fn_live[i] = 1;
        } else {
            if (fn_def[i] == 1 && pool_eq_lit(fn_name[i], 'm', 'a', 'i', 'n', 0, 0, 0, 0)) fn_live[i] = 1;
        }
        i++;
    }
    int changed = 1;
    while (changed) {
        changed = 0;
        int e = 0;
        while (e < n_cg) {
            int a = cg_from[e];
            int b = cg_to[e];
            if (fn_live[a] && !fn_live[b]) {
                fn_live[b] = 1;
                changed = 1;
            }
            e++;
        }
    }
}

int emit_compact_runtime() {
    int u_str = obuf_has_live("_str");
    int u_i8 = obuf_has_live("_i8");
    int u_ptr = (obuf_has_live("_Ptr") || obuf_has_live("_padd")) ? 1 : 0;
    int u_cast = obuf_has_live("_cast");
    int u_u32 = obuf_has_live("_u32");
    int u_i32 = obuf_has_live("_i32");
    int u_cdiv = obuf_has_live("_cdiv");
    int u_cmod = obuf_has_live("_cmod");
    int u_aset = obuf_has_live("_aset");
    int u_ainc = obuf_has_live("_ainc");
    int u_arr = obuf_has_live("_arr");
    int u_slot = obuf_has_live("_slot");
    int u_malloc = obuf_has_live("_malloc");
    int u_calloc = obuf_has_live("_calloc");
    int u_free = obuf_has_live("_free");
    int u_memcpy = obuf_has_live("_memcpy");
    int u_memmove = obuf_has_live("_memmove");
    int u_memset = obuf_has_live("_memset");
    int u_getchar = obuf_has_live("_getchar");
    int u_atoi = obuf_has_live("_atoi");
    int u_fopen = obuf_has_live("___fopen_r");
    int u_fgetc = obuf_has_live("___fgetc");
    int u_fclose = obuf_has_live("___fclose");
    int u_putchar = obuf_has_live("_putchar");
    int u_printf = obuf_has_live("_printf");
    int u_fprintf = obuf_has_live("_fprintf");
    int u_exit = obuf_has_live("_exit");
    int u_argv = (obuf_has_live("_ARGV") || main_nparams == 2) ? 1 : 0;
    int u_stdout = obuf_has_live("stdout");
    int u_stderr = obuf_has_live("stderr");

    int u_mv_cast = 0;
    int u_bview = 0;
    int u_cstr = 0;
    int u_fmt_c = 0;
    int u_out = 0;
    int u_fmtsz = 0;
    int u_i32f = 0;

    if (u_calloc) u_malloc = 1;
    if (u_slot) u_arr = 1;
    if (u_cast) { u_mv_cast = 1; u_ptr = 1; }
    if (u_memcpy || u_memmove || u_memset) { u_bview = 1; u_ptr = 1; }
    if (u_printf || u_fprintf) { u_fmt_c = 1; u_cstr = 1; u_out = 1; }
    if (u_putchar || u_exit || opt_linebuf) u_out = 1;
    if (u_arr) u_fmtsz = 1;
    if (u_fmtsz || u_malloc || obuf_has_live("_I32") || obuf_has_live("_U32")) u_i32f = 1;

    printf("#!/usr/bin/env python3\n");
    if (u_out || u_argv) printf("import os,sys\n");
    else printf("import sys\n");
    printf("sys.setrecursionlimit(20000)\n");
    if (u_i32f) {
        printf("_I32='i' if memoryview(bytearray(4)).cast('i').itemsize==4 else 'l'\n");
        printf("_U32='I' if memoryview(bytearray(4)).cast('I').itemsize==4 else 'L'\n");
    }
    if (u_fmtsz) printf("_FMTSZ={'b':1,'B':1,'h':2,'H':2,_I32:4,_U32:4}\n");
    if (u_stdout) printf("stdout=1\n");
    if (u_stderr) printf("stderr=2\n");
    if (u_getchar) printf("_IN=b''\n_INLEN=0\n_IPOS=0\n");
    if (u_out) printf("_OUT=bytearray()\n_LINEBUF=-1\n");
    if (u_argv) printf("_ARGV=[memoryview(bytearray(os.fsencode(a)+b'\\x00')).cast('b') for a in sys.argv]\n");
    if (u_str) printf("def _str(b):return memoryview(b+b'\\x00').cast('b')\n");
    if (u_i8) printf("def _i8(v):return((v&255)^128)-128\n");
    if (u_ptr) {
        printf("class _Ptr:\n __slots__=('b','o')\n def __init__(s,b,o):s.b=b;s.o=o\n def __getitem__(s,i):return s.b[s.o+i]\n def __setitem__(s,i,v):s.b[s.o+i]=v\n");
        printf("def _padd(p,k):return _Ptr(p.b,p.o+k) if isinstance(p,_Ptr) else _Ptr(p,k)\n");
    }
    if (u_mv_cast) {
        printf("def _mv_cast(m,f):\n if m.format==f:return m\n if m.format=='B' or f=='B':return m.cast(f)\n t=m.cast('B');r=t.cast(f);t.release();return r\n");
    }
    if (u_cast) {
        printf("def _cast(p,f):\n if isinstance(p,_Ptr):m=p.b;n=_mv_cast(m,f);return _Ptr(n,p.o*m.itemsize//n.itemsize)\n return _mv_cast(p,f) if isinstance(p,memoryview) else p\n");
    }
    if (u_u32) printf("def _u32(v):return v&4294967295\n");
    if (u_i32) printf("def _i32(v):return((v&4294967295)^2147483648)-2147483648\n");
    if (u_cdiv) printf("def _cdiv(a,b):\n if a>=0 and b>0:return a//b\n q=a//b;return q+1 if q<0 and a%%b else q\n");
    if (u_cmod) printf("def _cmod(a,b):\n if a>=0 and b>0:return a%%b\n r=a%%b;return r-b if r and((a<0)!=(b<0)) else r\n");
    if (u_aset) printf("def _aset(a,i,v):a[i]=v;return v\n");
    if (u_ainc) printf("def _ainc(a,i,d):o=a[i];a[i]=o+d;return o\n");
    if (u_arr) printf("def _arr(n,f):return memoryview(bytearray(n*_FMTSZ[f])).cast(f)\n");
    if (u_slot) printf("def _slot(f,v=0):m=_arr(1,f);m[0]=v;return m\n");
    if (u_malloc) printf("def _malloc(n):return memoryview(bytearray((n+3)&~3 if n>0 else 0)).cast(_I32)\n");
    if (u_calloc) printf("def _calloc(n,s):return _malloc(n*s)\n");
    if (u_free) printf("def _free(p):pass\n");
    if (u_bview) {
        printf("def _bview(p):\n if isinstance(p,_Ptr):m=p.b;o=p.o*m.itemsize;return(m,o,0) if m.format=='B' else(m.cast('B'),o,1)\n return(p,0,0) if p.format=='B' else(p.cast('B'),0,1)\n");
    }
    if (u_memcpy) printf("def _memcpy(d,s,n):\n if n>0:\n  db,do,dr=_bview(d);sb,so,sr=_bview(s);db[do:do+n]=sb[so:so+n]\n  if dr:db.release()\n  if sr:sb.release()\n return d\n");
    if (u_memmove) printf("def _memmove(d,s,n):\n if n>0:\n  db,do,dr=_bview(d);sb,so,sr=_bview(s);db[do:do+n]=bytes(sb[so:so+n])\n  if dr:db.release()\n  if sr:sb.release()\n return d\n");
    if (u_memset) printf("def _memset(d,c,n):\n if n>0:\n  db,do,dr=_bview(d);db[do:do+n]=bytes([c&255])*n\n  if dr:db.release()\n return d\n");
    if (u_out) {
        printf("def _flush_out():\n if _OUT:\n  try:sys.stdout.buffer.write(_OUT);sys.stdout.buffer.flush()\n  except BrokenPipeError:\n   del _OUT[:]\n   try:fd=sys.stdout.fileno();dn=os.open(os.devnull,os.O_WRONLY);os.dup2(dn,fd);os.close(dn)\n   except Exception:pass\n   sys.exit(141)\n  del _OUT[:]\n");
    }
    if (u_getchar) {
        printf("def _getchar():\n global _IN,_INLEN,_IPOS\n if _IPOS>=_INLEN:\n");
        if (u_out) printf("  if _LINEBUF==1 and _OUT:_flush_out()\n");
        printf("  b=sys.stdin.buffer;_IN=b.read1(65536) if hasattr(b,'read1') else b.read(65536);_INLEN=len(_IN);_IPOS=0\n  if _INLEN==0:return -1\n c=_IN[_IPOS];_IPOS+=1;return c\n");
    }
    if (u_atoi) printf("def _atoi(p):\n i=0\n while p[i] in(32,9,10,13):i+=1\n s=1\n if p[i]==45:s=-1;i+=1\n elif p[i]==43:i+=1\n v=0\n while 48<=p[i]<=57:v=v*10+p[i]-48;i+=1\n return s*v\n");
    if (u_fopen) printf("def ___fopen_r(p):\n b=bytearray();i=0\n while p[i]:b.append(p[i]&255);i+=1\n try:return open(bytes(b),'rb')\n except OSError:return 0\n");
    if (u_fgetc) printf("def ___fgetc(f):b=f.read(1);return b[0] if b else -1\n");
    if (u_fclose) printf("def ___fclose(f):f.close()\n");
    if (u_putchar) printf("def _putchar(c):\n b=c&255;_OUT.append(b)\n if(_LINEBUF==1 and b==10)or len(_OUT)>=65536:_flush_out()\n return b\n");
    if (u_cstr) printf("def _cstr(x):\n if isinstance(x,str):return x\n b=bytearray();i=0\n while x[i]:b.append(x[i]&255);i+=1\n return b.decode('latin1')\n");
    if (u_fmt_c) {
        printf("def _fmt_c(f,a):\n if not isinstance(f,str):f=_cstr(f)\n ai=0;i=0;n=len(f);o=[]\n while i<n:\n  if f[i]=='%%' and i+1<n:\n   c=f[i+1]\n   if c=='%%':o.append('%%');i+=2;continue\n   if c in('d','i'):o.append(str(int(a[ai])));ai+=1;i+=2;continue\n   if c=='u':o.append(str(int(a[ai])&4294967295));ai+=1;i+=2;continue\n   if c=='x':o.append(format(int(a[ai])&4294967295,'x'));ai+=1;i+=2;continue\n   if c=='s':o.append(_cstr(a[ai]));ai+=1;i+=2;continue\n   if c=='c':o.append(chr(int(a[ai])&255));ai+=1;i+=2;continue\n  o.append(f[i]);i+=1\n return''.join(o).encode('latin1')\n");
    }
    if (u_printf) printf("def _printf(f,*a):\n d=_fmt_c(f,a);_OUT.extend(d)\n if(_LINEBUF==1 and 10 in d)or len(_OUT)>=65536:_flush_out()\n return len(d)\n");
    if (u_fprintf) printf("def _fprintf(s,f,*a):\n d=_fmt_c(f,a)\n if s==2:sys.stderr.buffer.write(d);sys.stderr.buffer.flush()\n else:\n  _OUT.extend(d)\n  if(_LINEBUF==1 and 10 in d)or len(_OUT)>=65536:_flush_out()\n return len(d)\n");
    if (u_exit) printf("def _exit(c):_flush_out();sys.exit(int(c))\n");
    return u_out;
}

int main(int argc, char **argv) {
    out_mode = 0;
    main_nparams = 0;
    in_hdr_mod = -1;
    self_mod = -1;
    err_count = 0;
    in_sizeof = 0;
    opt_trap = 0;
    opt_linebuf = 0;
    opt_strip = 0;
    loop_depth = 0;
    outer_loop_start = 0;
    opt_werror = 0;
    opt_pedantic = 0;

    opt_no_asan = 0;
    opt_indent = 4;
    opt_compact = 0;
    cur_fn_idx = -1;
    out_len = 0;
    n_cg = 0;
    if (argc >= 2 && argv[1][0] == '-' && argv[1][1] == '-' && argv[1][2] == 'e') {
        int ei = 2;
        while (ei < argc) {
            if (argv[ei][0] == '-' && argv[ei][1] == '-' && argv[ei][2] == 'n') opt_no_asan = 1;
            ei++;
        }
        emit_runtime();
        return 0;
    }

    src = malloc(250000 * 4);
    pool = malloc(250000 * 4);
    ebuf = malloc(250000 * 4);
    str_buf = malloc(16384 * 4);
    loc_name = malloc(512 * 4);
    loc_ptr = malloc(512 * 4);
    loc_bt = malloc(512 * 4);
    loc_arr = malloc(512 * 4);
    loc_esc = malloc(512 * 4);
    glb_name = malloc(512 * 4);
    glb_ptr = malloc(512 * 4);
    glb_bt = malloc(512 * 4);
    glb_arr = malloc(512 * 4);
    glb_file = malloc(512 * 4);
    glb_line = malloc(512 * 4);
    glb_stat = malloc(512 * 4);
    glb_written = malloc(512 * 4);
    fn_name = malloc(512 * 4);
    fn_ret = malloc(512 * 4);
    fn_def = malloc(512 * 4);
    fn_file = malloc(512 * 4);
    fn_line = malloc(512 * 4);
    fn_stat = malloc(512 * 4);
    fn_called = malloc(512 * 4);
    fn_cfile = malloc(512 * 4);
    fn_cline = malloc(512 * 4);
    esc_name = malloc(128 * 4);
    n_esc = 0;
    nn_loc_name = malloc(128 * 4);
    n_nn_loc = 0;
    mac_name = malloc(256 * 4);
    mac_val = malloc(256 * 4);
    mac_def = malloc(256 * 4);
    n_mac = 0;
    pp_active = malloc(64 * 4);
    pp_sp = 0;
    ext_name = malloc(256 * 4);
    ext_mod = malloc(256 * 4);
    ext_ptr = malloc(256 * 4);
    ext_bt = malloc(256 * 4);
    n_ext = 0;
    imp_mod = malloc(64 * 4);
    n_imp = 0;
    lmap_py = malloc(32768 * 4);
    lmap_c = malloc(32768 * 4);
    n_lmap = 0;
    inc_dirs = malloc(64 * 4);
    n_inc = 0;
    eu_calls = malloc(128 * 4);
    eu_mod = malloc(128 * 4);
    eu_read = malloc(128 * 4);
    eu_reset();

    /* Predefined dialect macros: __OTCC_PY__ = 8, __OTCC_PY_VERSION__ = 890, EOF = -1 */
    int m1 = pool_len;
    pool[pool_len++] = '_'; pool[pool_len++] = '_'; pool[pool_len++] = 'O'; pool[pool_len++] = 'T';
    pool[pool_len++] = 'C'; pool[pool_len++] = 'C'; pool[pool_len++] = '_'; pool[pool_len++] = 'P';
    pool[pool_len++] = 'Y'; pool[pool_len++] = '_'; pool[pool_len++] = '_'; pool[pool_len++] = 0;
    def_mac(m1, 8);

    int m2 = pool_len;
    pool[pool_len++] = '_'; pool[pool_len++] = '_'; pool[pool_len++] = 'O'; pool[pool_len++] = 'T';
    pool[pool_len++] = 'C'; pool[pool_len++] = 'C'; pool[pool_len++] = '_'; pool[pool_len++] = 'P';
    pool[pool_len++] = 'Y'; pool[pool_len++] = '_'; pool[pool_len++] = 'V'; pool[pool_len++] = 'E';
    pool[pool_len++] = 'R'; pool[pool_len++] = 'S'; pool[pool_len++] = 'I'; pool[pool_len++] = 'O';
    pool[pool_len++] = 'N'; pool[pool_len++] = '_'; pool[pool_len++] = '_'; pool[pool_len++] = 0;
    def_mac(m2, 890);

    int m3 = pool_len;
    pool[pool_len++] = 'E'; pool[pool_len++] = 'O'; pool[pool_len++] = 'F'; pool[pool_len++] = 0;
    def_mac(m3, -1);

    int arg_src_idx = -1;
    int arg_file_idx = -1;
    int arg_mod_idx = -1;
    int ai = 1;
    while (ai < argc) {
        if (argv[ai][0] == '-' && argv[ai][1] == '-') {
            if (argv[ai][2] == 'm') {
                out_mode = 1;
                if (ai + 1 < argc) { ai++; arg_mod_idx = ai; }
            } else if (argv[ai][2] == 'u') {
                out_mode = 2;
            } else if (argv[ai][2] == 's' && argv[ai][3] == 'r') {
                if (ai + 1 < argc) { ai++; arg_src_idx = ai; }
            } else if (argv[ai][2] == 's' && argv[ai][3] == 't') {
                opt_strip = 1;
            } else if (argv[ai][2] == 't') {
                opt_trap = 1;
            } else if (argv[ai][2] == 'W') {
                opt_werror = 1;
            } else if (argv[ai][2] == 'p') {
                opt_pedantic = 1;
            } else if (argv[ai][2] == 'l') {
                opt_linebuf = 1;   /* --line-buffered: stdout flushed at each newline */
            } else if (argv[ai][2] == 'c' && argv[ai][3] == 'o') {
                opt_compact = 1;
            } else if (argv[ai][2] == 'n' && argv[ai][3] == 'o' && argv[ai][4] == '-' && argv[ai][5] == 'a') {
                opt_no_asan = 1;
            } else if (argv[ai][2] == 'i' && argv[ai][3] == 'n' && argv[ai][4] == 'd' && argv[ai][5] == 'e' && argv[ai][6] == 'n' && argv[ai][7] == 't' && argv[ai][8] == '=') {
                int iv = 0;
                int k = 9;
                if (argv[ai][k] < '0' || argv[ai][k] > '9') {
                    fprintf(stderr, "error: invalid --indent value '%s'\n", argv[ai]);
                    return 1;
                }
                while (argv[ai][k] >= '0' && argv[ai][k] <= '9') {
                    iv = iv * 10 + (argv[ai][k] - '0');
                    k++;
                }
                if (argv[ai][k] != 0 || iv < 1) {
                    fprintf(stderr, "error: --indent must be >= 1\n");
                    return 1;
                }
                opt_indent = iv;
            } else {
                fprintf(stderr, "error: unknown option '%s'\n", argv[ai]);
                return 1;
            }
        } else if (argv[ai][0] == '-' && argv[ai][1] != 0) {
            int opt = argv[ai][1];
            if (opt == 'D' || opt == 'U' || opt == 'I') {
                int arg_i = ai;
                int off = 2;
                if (argv[ai][2] == 0) {
                    if (ai + 1 >= argc) {
                        fprintf(stderr, "error: missing argument after '-%c'\n", opt);
                        return 1;
                    }
                    ai++;
                    arg_i = ai;
                    off = 0;
                }
                if (opt == 'I') {
                    if (n_inc < 60) {
                        int ds = pool_len;
                        while (argv[arg_i][off] != 0) pool[pool_len++] = argv[arg_i][off++];
                        pool[pool_len++] = 0;
                        inc_dirs[n_inc++] = ds;
                    }
                } else if (opt == 'U') {
                    int ns = pool_len;
                    while (argv[arg_i][off] != 0) pool[pool_len++] = argv[arg_i][off++];
                    pool[pool_len++] = 0;
                    undef_mac(ns);
                } else {
                    int ns = pool_len;
                    int nlen = 0;
                    int bad_name = 0;
                    while (argv[arg_i][off] != 0 && argv[arg_i][off] != '=') {
                        int ch = argv[arg_i][off] & 255;
                        if (nlen == 0 && !is_alpha(ch)) bad_name = 1;
                        if (nlen > 0 && !is_alpha(ch) && !is_digit(ch)) bad_name = 1;
                        pool[pool_len++] = ch;
                        nlen++;
                        off++;
                    }
                    pool[pool_len++] = 0;
                    if (nlen == 0 || bad_name) {
                        fprintf(stderr, "error: invalid -D macro name '%s'\n", argv[arg_i]);
                        return 1;
                    }
                    int val = 1;
                    if (argv[arg_i][off] == '=') {
                        off++;
                        src_len = 0;
                        while (argv[arg_i][off] != 0) {
                            src[src_len++] = argv[arg_i][off] & 255;
                            off++;
                        }
                        src_pos = 0;
                        src_line = 1;
                        val = pp_eval_def_body(ns, 0);
                        if (pp_err) {
                            fprintf(stderr, "error: invalid -D expression '%s'\n", argv[arg_i]);
                            return 1;
                        }
                    }
                    def_mac(ns, val);
                }
            } else {
                fprintf(stderr, "error: unknown option '%s'\n", argv[ai]);
                return 1;
            }
        } else {
            arg_file_idx = ai;
        }
        ai++;
    }

    if (arg_mod_idx >= 0) {
        self_mod = pool_len;
        int k = 0;
        while (argv[arg_mod_idx][k] != 0) {
            pool[pool_len++] = argv[arg_mod_idx][k++];
        }
        pool[pool_len++] = 0;
    }

    /* Set cur_file from --src, positional file, --mod <name>.c, or <stdin> */
    cur_file = pool_len;
    if (arg_src_idx >= 0) {
        int k = 0;
        while (argv[arg_src_idx][k] != 0) pool[pool_len++] = argv[arg_src_idx][k++];
        pool[pool_len++] = 0;
    } else if (arg_file_idx >= 0) {
        int k = 0;
        while (argv[arg_file_idx][k] != 0) pool[pool_len++] = argv[arg_file_idx][k++];
        pool[pool_len++] = 0;
    } else if (self_mod >= 0) {
        int k = self_mod;
        while (pool[k] != 0) pool[pool_len++] = pool[k++];
        pool[pool_len++] = '.'; pool[pool_len++] = 'c'; pool[pool_len++] = 0;
    } else {
        pool[pool_len++] = '<'; pool[pool_len++] = 's'; pool[pool_len++] = 't';
        pool[pool_len++] = 'd'; pool[pool_len++] = 'i'; pool[pool_len++] = 'n';
        pool[pool_len++] = '>'; pool[pool_len++] = 0;
    }



    src_len = 0;
    if (arg_file_idx >= 0) {
        int *fp = __fopen_r((unsigned char *)argv[arg_file_idx]);
        if (fp == 0) {
            fprintf(stderr, "error: cannot open input file\n");
            return 1;
        }
        while (1) {
            int ch = __fgetc(fp);
            if (ch < 0) break;
            src[src_len++] = ch;
        }
        __fclose(fp);
    } else {
        while (1) {
            int ch = getchar();
            if (ch < 0) break;
            src[src_len++] = ch;
        }
    }
    src_pos = 0;
    src_line = 1;
    if (src_len >= 3 && src[0] == 239 && src[1] == 187 && src[2] == 191) {
        src_pos = 3;
    }

    if (opt_compact) {
        opt_strip = 1;
        opt_no_asan = 1;
        opt_trap = 0;
        opt_indent = 1;
        out_buf = malloc(1024 * 1024);
        fn_out_s = malloc(512 * 4);
        fn_out_e = malloc(512 * 4);
        fn_live = malloc(512 * 4);
        cg_from = malloc(8192 * 4);
        cg_to = malloc(8192 * 4);
        int ci = 0;
        while (ci < 512) { fn_out_s[ci] = -1; fn_out_e[ci] = -1; fn_live[ci] = 0; ci++; }
    } else {
        if (out_mode == 0) {
            emit_runtime();
        } else {
            printf("#!/usr/bin/env python3\n");
            printf("import sys\n");
            printf("from otcc_rt import *\n");
            printf("if _ASAN != %d:\n", opt_no_asan ? 0 : 1);
            printf("    raise RuntimeError('otcc_rt.py ASan mode mismatch; rebuild otcc_rt.py with matching --no-asan')\n\n");
        }
        printf("_CFILE = '");
        print_pool(cur_file);
        printf("'\n");
        printf("_LBASE = sys._getframe().f_lineno\n");
    }
    out_line = 0;
    n_lmap = 0;

    next_tok();
    parse_program();

    /* Check for declared-but-undefined functions that were called */
    int fi = 0;
    while (fi < n_fn) {
        if (fn_def[fi] == 0 && fn_called[fi]) {
            err_str(fn_cfile[fi]);
            fprintf(stderr, ":%d: error: undefined reference to '", fn_cline[fi]);
            err_str(fn_name[fi]);
            fprintf(stderr, "'\n");
            err_count++;
        }
        fi++;
    }

    if (err_count == 0) {
        if (opt_compact) {
            compute_fn_live();
            int c_uout = 0;
            if (out_mode == 0) {
                c_uout = emit_compact_runtime();
            } else {
                printf("#!/usr/bin/env python3\nimport sys\nfrom otcc_rt import *\n");
                c_uout = 1;
            }
            dump_live_obuf();
            if (out_mode == 1) {
                int saved_c = opt_compact;
                opt_compact = 0;
                printf("_EXPORTS=frozenset([");
                int first_ex = 1;
                fi = 0;
                while (fi < n_fn) {
                    if (fn_def[fi] == 1 && !fn_stat[fi]) {
                        if (!first_ex) putchar(',');
                        putchar('\''); print_py_ident(fn_name[fi]); putchar('\'');
                        first_ex = 0;
                    }
                    fi++;
                }
                int gi = 0;
                while (gi < n_glb) {
                    if (!glb_stat[gi]) {
                        if (!first_ex) putchar(',');
                        putchar('\''); print_py_ident(glb_name[gi]); putchar('\'');
                        first_ex = 0;
                    }
                    gi++;
                }
                printf("])\n");
                opt_compact = saved_c;
            } else {
                printf("if __name__=='__main__':\n");
                if (out_mode == 2) {
                    if (opt_linebuf) printf(" _linebuf_on()\n");
                    printf(" _run_main(main,%d)\n", main_nparams);
                } else {
                    if (c_uout) {
                        if (opt_linebuf) printf(" _LINEBUF=1\n");
                        else printf(" _LINEBUF=1 if hasattr(sys.stdout,'isatty') and sys.stdout.isatty() else 0\n");
                    }
                    printf(" try:\n");
                    if (main_nparams == 2) printf("  _r=main(len(_ARGV),_ARGV)\n");
                    else printf("  _r=main()\n");
                    if (c_uout) printf(" except KeyboardInterrupt:\n  if _LINEBUF==1:_flush_out()\n  sys.exit(130)\n _flush_out()\n");
                    else printf(" except KeyboardInterrupt:sys.exit(130)\n");
                    printf(" if isinstance(_r,int) and _r:sys.exit(_r)\n");
                }
            }
        } else {
            if (!opt_strip) {
                printf("_LMAP = [");
                int li = 0;
                while (li < n_lmap) {
                    if (li > 0) putchar(',');
                    printf("(%d,%d)", lmap_py[li], lmap_c[li]);
                    li++;
                }
                printf("]\n");
            }

            if (out_mode == 1) {
                printf("_EXPORTS = frozenset([");
                int first_ex = 1;
                fi = 0;
                while (fi < n_fn) {
                    if (fn_def[fi] == 1 && !fn_stat[fi]) {
                        if (!first_ex) putchar(',');
                        putchar('\''); print_py_ident(fn_name[fi]); putchar('\'');
                        first_ex = 0;
                    }
                    fi++;
                }
                int gi = 0;
                while (gi < n_glb) {
                    if (!glb_stat[gi]) {
                        if (!first_ex) putchar(',');
                        putchar('\''); print_py_ident(glb_name[gi]); putchar('\'');
                        first_ex = 0;
                    }
                    gi++;
                }
                printf("])\n");
            }

            if (out_mode != 1) {
                printf("if __name__ == '__main__':\n");
                if (opt_linebuf) printf("    _linebuf_on()\n");
                printf("    _run_main(main, %d)\n", main_nparams);
            }
        }
    }
    if (opt_compact) { free(out_buf); free(fn_out_s); free(fn_out_e); free(fn_live); free(cg_from); free(cg_to); }
    free(src); free(pool); free(ebuf); free(str_buf);
    free(loc_name); free(loc_ptr); free(loc_bt); free(loc_arr); free(loc_esc);
    free(glb_name); free(glb_ptr); free(glb_bt); free(glb_arr); free(glb_file); free(glb_line); free(glb_stat); free(glb_written);
    free(fn_name); free(fn_ret); free(fn_def); free(fn_file); free(fn_line); free(fn_stat);
    free(fn_called); free(fn_cfile); free(fn_cline); free(esc_name); free(nn_loc_name);
    free(mac_name); free(mac_val); free(mac_def); free(pp_active);
    free(ext_name); free(ext_mod); free(ext_ptr); free(ext_bt); free(imp_mod);
    free(lmap_py); free(lmap_c); free(inc_dirs); free(eu_calls); free(eu_mod); free(eu_read);
    if (err_count > 0) return 1;
    return 0;
}
