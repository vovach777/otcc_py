#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef __OTCC_PY__
#include <unistd.h>
#include <sys/wait.h>
int *__fopen_r(unsigned char *path) { return (int *)fopen((const char *)path, "rb"); }
int __fgetc(int *f) { return fgetc((FILE *)f); }
void __fclose(int *f) { fclose((FILE *)f); }
int __out_to(unsigned char *path) {
    fflush(stdout);
    return freopen((const char *)path, "wb", stdout) != NULL ? 1 : 0;
}
static int _otcc_saved_fd1 = -1;
static char _otcc_tmp_path[128];
int __run_bg(void) {
    fflush(stdout);
    _otcc_saved_fd1 = dup(1);
    if (_otcc_saved_fd1 < 0) return 0;
    snprintf(_otcc_tmp_path, sizeof(_otcc_tmp_path), "/tmp/otcc_run_%d.py", (int)getpid());
    return freopen(_otcc_tmp_path, "wb", stdout) != NULL ? 1 : 0;
}
int __run_go(int argc, char **argv, int first_arg, int do_exec) {
    int i, n, st;
    char **av;
    pid_t pid;
    fflush(stdout);
    if (_otcc_saved_fd1 >= 0) {
        dup2(_otcc_saved_fd1, 1);
        close(_otcc_saved_fd1);
        _otcc_saved_fd1 = -1;
    }
    if (!do_exec) {
        unlink(_otcc_tmp_path);
        return 1;
    }
    n = (first_arg >= 0 && first_arg <= argc) ? (argc - first_arg) : 0;
    av = (char **)malloc((size_t)(n + 3) * sizeof(char *));
    if (!av) { unlink(_otcc_tmp_path); return 1; }
    av[0] = "python3";
    av[1] = _otcc_tmp_path;
    for (i = 0; i < n; i++) av[2 + i] = argv[first_arg + i];
    av[2 + n] = NULL;
    pid = fork();
    if (pid == 0) {
        execvp("python3", av);
        _exit(127);
    }
    free(av);
    st = 0;
    if (pid > 0) waitpid(pid, &st, 0);
    unlink(_otcc_tmp_path);
    if (pid <= 0) return 1;
    return WIFEXITED(st) ? WEXITSTATUS(st) : 1;
}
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
int src_cap;
int src_line;

int *pool;
int pool_len;
int pool_cap;

int *ebuf;
int epos;
int ebuf_cap;

int *str_buf;
int str_len;
int str_cap;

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
int *loc_parr;
int *loc_dim;
int *loc_pta;
int *loc_esc;
int *loc_py;
int *loc_has_rng;
int *loc_rlo;
int *loc_rhi;
int n_loc;
int loc_cap;
int *ssa_loc_name;
int n_ssa_loc;
int ssa_loc_cap;
int *seen_loc;
int n_seen_loc;
int seen_loc_cap;
int loc_uid;
int stat_loc_uid;
int last_decl_stat;
int block_depth;
unsigned char *sl_buf;
int sl_len;
int sl_cap;

int *glb_name;
int *glb_hnext;
int *glb_hhead;
int *fn_hnext;
int *fn_hhead;
int *id_hhead;
int *id_hnext;
int *id_off;
int *id_len;
int *id_tok;
int *id_mac;
int *ch_cls;
int *scan_hhead;
int *ca_e;
int *ca_prec;
int *ca_bt;
int *ca_ptr;
int *ca_c;
int *ca_cv;
int *ca_hr;
int *ca_rlo;
int *ca_rhi;
int *ca_nn;
int *ca_var;
int ca_sp;
int ca_cap;
int n_id;
int id_cap;
int *glb_ptr;
int *glb_bt;
int *glb_arr;
int *glb_parr;
int *glb_dim;
int *glb_pta;
int *glb_file;
int *glb_line;
int *glb_stat;
int *glb_written;
int *glb_esc;
int *gesc_name;
int n_gesc;
int gesc_cap;
int n_glb;
int glb_cap;

int *fn_name;
int *fn_ret; /* 0=scalar/void, else pointer target bt */
int *fn_ret_bt; /* scalar return bt (1..7 or _BitInt code) */
int *fn_def; /* 0=proto, 1=defined, 2=imported */
int *fn_file;
int *fn_line;
int *fn_stat;
int *fn_called;
int *fn_cfile;
int *fn_cline;
int *fn_is_inl;
int *fn_inl_pos;
int *fn_inl_end;
int *fn_inl_np;
int *fn_inl_pbase;
int *fn_inl_busy;
int *fn_has_rng;
int *fn_rlo;
int *fn_rhi;
int *fn_is_empty;
int *td_name;
int *td_bt;
int *td_ptr;
int *td_dim;
int *td_pta;
int n_td;
int td_cap;
int last_td_ptr;
int last_td_dim;
int last_td_pta;

/* --- Dimension Chain Arena (TinyCC-style type chain for multi-dim arrays & ptr-to-array) --- */
int *dim_len;
int *dim_stride;
int *dim_next;
int n_dim;
int dim_cap;
int *iv_buf;
int iv_len;
int iv_cap;
int stmt_elided;
int n_fn;
int fn_cap;
int cur_fn_ret_seen;
int cur_fn_ret_ok;
int cur_fn_rlo;
int cur_fn_rhi;

/* --- User Inline Function Token & Substitution Buffers --- */
int opt_no_inline;
int opt_float_eval_double;
int has_float;
int has_fp;
int has_heap;
int inc_stdint;
int inc_inttypes;
int *f32_lit_off;
int n_f32_lit;
int f32_lit_cap;
int *inl_tok;
int *inl_num;
int *inl_id;
int *inl_uns;
int *inl_nstr;
int *inl_line;
int inl_len;
int inl_cap;
int *inl_pname;
int *inl_pptr;
int *inl_pbt;
int *inl_pdim;
int *inl_ppta;
int inl_plen;
int inl_pcap;
int inl_sp;
int *inl_pos_st;
int *inl_end_st;
int *inl_sbase_st;
int *inl_np_st;
int inl_uid;
int *sub_name;
int *sub_ebuf;
int *sub_first;
int *sub_prec;
int *sub_bt;
int *sub_ptr;
int *sub_dim;
int *sub_pta;
int *sub_nn;
int *sub_c;
int *sub_cv;
int *sub_hr;
int *sub_rlo;
int *sub_rhi;
int sub_len;
int sub_cap;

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
int esc_cap;
int *nn_loc_name;
int n_nn_loc;
int nn_loc_cap;
int fn_has_stack;
int fn_has_parr;
int *sw_st;
int *sw_has_c;
int sw_sp;
int sw_inner_loop;
int sw_uid;
int fn_end_pos;
int loop_depth;
int outer_loop_start;

/* --- Preprocessor & Input-Stack State --- */
int *mac_name;
int *mac_body;
int *mac_blen;
int *mac_def;
int *mac_busy;
int n_mac;
int mac_cap;
int *pp_active;
int *pp_taken;
int pp_sp;
int pp_allow_undef;
int pp_err;
int pp_report_err;
int pp_eval_live;
int pp_uns;

int cur_in_pool;
int cur_mac;
int *in_is_pool;
int *in_pos;
int *in_end;
int *in_mac;
int in_sp;

/* --- Per-Function Token Buffer (for lexer-driven scouts & rollbacks) --- */
int ft_mode;
int *ft_tok;
int *ft_num;
int *ft_id;
int *ft_uns;
int *ft_nstr;
int *ft_line;
int n_ft;
int ft_cap;
int ft_pos;
int *ft_sbuf;
int ft_slen;
int ft_scap;

int *if_exp_buf;
int if_exp_len;
int if_exp_cap;

/* --- Modular Compilation State --- */
int out_mode;      /* 0=standalone, 1=--mod/--obj (object/library), 2=--use-rt (main) */
int obj_mode;      /* 1=--obj: pure C object mode (symbol-based linking, no header->mod magic) */
int opt_use_libpy; /* --use-libpy: dynamically import shared LibPy */
int main_nparams;  /* 0 or 2 (argc, argv) */
int in_hdr_mod;    /* -1 if compiling .c, else pool offset of module name for #include "mod.h" */
int self_mod;      /* -1 or pool offset of current module name (--mod <name>) */
int *ext_name;
int *ext_mod;
int *ext_ptr;
int *ext_bt;
int n_ext;
int ext_cap;
int *imp_mod;
int n_imp;

/* --- Diagnostics & Line Map State --- */
int cur_file;
int err_count;
int out_line;
int *lmap_py;
int *lmap_c;
int n_lmap;
int lmap_cap;

/* --- Codegen State --- */
int indent;
int for_id;
int expr_is_ptr;
int expr_dim;
int expr_pta;
int expr_bt;
int expr_is_const;
int expr_cval;
int expr_has_rng;
int expr_lo;
int expr_hi;
int expr_dirty;
int expr_dmul;
int expr_sz;
int expr_prec;
int expr_nonneg;
int expr_is_var;
int cur_fn_ret_bt;
int cur_fn_ret_ptr;
int in_sizeof;
int opt_trap;
int opt_linebuf;
int opt_strip;
int opt_no_asan;
int opt_heap_mb;
int opt_stack_mb;
int opt_mem_reserve_mb;
int opt_indent;
int opt_compact;
unsigned char *out_buf;
int out_len;
int out_cap;
int cur_fn_idx;
int *fn_out_s;
int *fn_out_e;
int *fn_live;
int *dead_to;
int dead_ready;
int *cg_from;
int *cg_to;
int n_cg;
int cg_cap;

/* Forward declarations */
int parse_expr();
int pc_bor();
int parse_assign();
void parse_stmt();
void parse_block();
void next_tok();
void parse_program();

/* --- Dynamic Buffer Growth Helpers --- */
int *grow_i32(int *old, int old_n, int new_cap) {
    if (new_cap <= 0 || new_cap > 268435456) {
        fprintf(stderr, "error: compiler buffer overflow\n");
        exit(1);
    }
    int *nb = malloc(new_cap * 4);
    if (old_n > 0) memcpy(nb, old, old_n * 4);
    free(old);
    return nb;
}

unsigned char *grow_u8(unsigned char *old, int old_n, int new_cap) {
    if (new_cap <= 0 || new_cap > 268435456) {
        fprintf(stderr, "error: compiler buffer overflow\n");
        exit(1);
    }
    unsigned char *nb = malloc(new_cap);
    if (old_n > 0) memcpy(nb, old, old_n);
    free(old);
    return nb;
}

void src_push(int ch) {
    if (src_len >= src_cap) {
        src_cap = src_cap * 2;
        src = grow_i32(src, src_len, src_cap);
    }
    src[src_len++] = ch;
}

void pool_push(int ch) {
    if (pool_len >= pool_cap) {
        pool_cap = pool_cap * 2;
        pool = grow_i32(pool, pool_len, pool_cap);
    }
    pool[pool_len++] = ch;
}

void str_push(int ch) {
    if (str_len >= str_cap) {
        str_cap = str_cap * 2;
        str_buf = grow_i32(str_buf, str_len, str_cap);
    }
    str_buf[str_len++] = ch;
}

/* --- Pool & Arena Helpers --- */
int pool_eq(int a, int b) {
    if (a == b) return 1;
    int i = 0;
    while (1) {
        if (pool[a + i] != pool[b + i]) return 0;
        if (pool[a + i] == 0) return 1;
        i++;
    }
    return 0;
}

int id_bucket(int off) {
    return ((off * 31) ^ (off >> 4)) & 4095;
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

int c_kw_tok(int start) {
    int c = pool[start];
    if (c == 'i') {
        if (pool_eq_lit(start, 'i', 'n', 't', 0, 0, 0, 0, 0)) return 10;
        if (pool_eq_lit(start, 'i', 'f', 0, 0, 0, 0, 0, 0)) return 12;
        if (pool_eq_lit(start, 'i', 'n', 'l', 'i', 'n', 'e', 0, 0)) return 140;
        return 3;
    }
    if (c == 'e') {
        if (pool_eq_lit(start, 'e', 'l', 's', 'e', 0, 0, 0, 0)) return 13;
        if (pool_eq_lit(start, 'e', 'x', 't', 'e', 'r', 'n', 0, 0)) return 135;
        return 3;
    }
    if (c == 'c') {
        if (pool_eq_lit(start, 'c', 'h', 'a', 'r', 0, 0, 0, 0)) return 130;
        if (pool_eq_lit(start, 'c', 'o', 'n', 's', 't', 0, 0, 0)) return 137;
        if (pool_eq_lit(start, 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e')) return 18;
        if (pool_eq_lit(start, 'c', 'a', 's', 'e', 0, 0, 0, 0)) return 145;
        return 3;
    }
    if (c == 'd') {
        if (pool_eq_lit(start, 'd', 'o', 0, 0, 0, 0, 0, 0)) return 19;
        if (pool_eq_lit(start, 'd', 'e', 'f', 'a', 'u', 'l', 't', 0)) return 146;
        if (pool_eq_lit(start, 'd', 'o', 'u', 'b', 'l', 'e', 0, 0)) return 148;
        return 3;
    }
    if (c == 's') {
        if (pool_eq_lit(start, 's', 'h', 'o', 'r', 't', 0, 0, 0)) return 131;
        if (pool_eq_lit(start, 's', 'i', 'g', 'n', 'e', 'd', 0, 0)) return 133;
        if (pool_eq_lit(start, 's', 'i', 'z', 'e', 'o', 'f', 0, 0)) return 134;
        if (pool_eq_lit(start, 's', 't', 'a', 't', 'i', 'c', 0, 0)) return 136;
        if (pool_eq_lit(start, 's', 'w', 'i', 't', 'c', 'h', 0, 0)) return 144;
        return 3;
    }
    if (c == 'v') { if (pool_eq_lit(start, 'v', 'o', 'i', 'd', 0, 0, 0, 0)) return 11; return 3; }
    if (c == 'w') { if (pool_eq_lit(start, 'w', 'h', 'i', 'l', 'e', 0, 0, 0)) return 14; return 3; }
    if (c == 'f') {
        if (pool_eq_lit(start, 'f', 'o', 'r', 0, 0, 0, 0, 0)) return 15;
        if (pool_eq_lit(start, 'f', 'l', 'o', 'a', 't', 0, 0, 0)) return 147;
        return 3;
    }
    if (c == 'r') { if (pool_eq_lit(start, 'r', 'e', 't', 'u', 'r', 'n', 0, 0)) return 16; return 3; }
    if (c == 'b') { if (pool_eq_lit(start, 'b', 'r', 'e', 'a', 'k', 0, 0, 0)) return 17; return 3; }
    if (c == 'u') { if (pool_eq_lit(start, 'u', 'n', 's', 'i', 'g', 'n', 'e', 'd')) return 132; return 3; }
    if (c == 'l') { if (pool_eq_lit(start, 'l', 'o', 'n', 'g', 0, 0, 0, 0)) return 138; return 3; }
    if (c == 't') { if (pool_eq_lit(start, 't', 'y', 'p', 'e', 'd', 'e', 'f', 0)) return 141; return 3; }
    if (c == '_') { if (pool_eq_lit(start, '_', 'B', 'i', 't', 'I', 'n', 't', 0)) return 139; return 3; }
    return 3;
}

int intern_id(int start, int h, int len) {
    int c0 = pool[start];
    int i = id_hhead[h];
    while (i >= 0) {
        if (id_len[i] == len && pool[id_off[i]] == c0 && pool_eq(id_off[i], start)) {
            pool_len = start;
            return i;
        }
        i = id_hnext[i];
    }
    if (n_id >= id_cap) {
        id_cap = id_cap * 2;
        id_hnext = grow_i32(id_hnext, n_id, id_cap);
        id_off = grow_i32(id_off, n_id, id_cap);
        id_len = grow_i32(id_len, n_id, id_cap);
        id_tok = grow_i32(id_tok, n_id, id_cap);
        id_mac = grow_i32(id_mac, n_id, id_cap);
    }
    int idx = n_id++;
    id_off[idx] = start;
    id_len[idx] = len;
    id_tok[idx] = c_kw_tok(start);
    id_mac[idx] = -1;
    id_hnext[idx] = id_hhead[h];
    id_hhead[h] = idx;
    return idx;
}

int intern_existing(int off) {
    int h = 0;
    int k = 0;
    while (pool[off + k] != 0) {
        h = (h * 31 + pool[off + k]) & 4095;
        k++;
    }
    int c0 = pool[off];
    int i = id_hhead[h];
    while (i >= 0) {
        if (id_len[i] == k && pool[id_off[i]] == c0 && pool_eq(id_off[i], off)) return i;
        i = id_hnext[i];
    }
    if (n_id >= id_cap) {
        id_cap = id_cap * 2;
        id_hnext = grow_i32(id_hnext, n_id, id_cap);
        id_off = grow_i32(id_off, n_id, id_cap);
        id_len = grow_i32(id_len, n_id, id_cap);
        id_tok = grow_i32(id_tok, n_id, id_cap);
        id_mac = grow_i32(id_mac, n_id, id_cap);
    }
    int idx = n_id++;
    id_off[idx] = off;
    id_len[idx] = k;
    id_tok[idx] = c_kw_tok(off);
    id_mac[idx] = -1;
    id_hnext[idx] = id_hhead[h];
    id_hhead[h] = idx;
    return idx;
}

void ech(int c) {
    if (epos >= ebuf_cap) {
        ebuf_cap = ebuf_cap * 2;
        ebuf = grow_i32(ebuf, epos, ebuf_cap);
    }
    ebuf[epos] = c;
    epos++;
}

void eend() {
    ech(0);
}

void ecopy(int off) {
    int i = 0;
    while (ebuf[off + i] != 0) {
        if (epos >= ebuf_cap) { ebuf_cap = ebuf_cap * 2; ebuf = grow_i32(ebuf, epos, ebuf_cap); }
        ebuf[epos++] = ebuf[off + i];
        i++;
    }
}

void epool(int off) {
    int i = 0;
    while (pool[off + i] != 0) {
        if (epos >= ebuf_cap) { ebuf_cap = ebuf_cap * 2; ebuf = grow_i32(ebuf, epos, ebuf_cap); }
        ebuf[epos++] = pool[off + i];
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
        if (out_len >= out_cap) {
            out_cap = out_cap * 2;
            out_buf = grow_u8(out_buf, out_len, out_cap);
        }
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
    int c = pool[off];
    /* Python keywords / names the generated code relies on; dispatch on the first
       character so most identifiers return after one comparison. */
    if (c == '_') return 1;
    if (c == 'v') return pool[off + 1] == '_';
    if (c == 'F') return (pool_eq_lit(off, 'F', 'a', 'l', 's', 'e', 0, 0, 0)) ? 1 : 0;
    if (c == 'N') return (pool_eq_lit(off, 'N', 'o', 'n', 'e', 0, 0, 0, 0)) ? 1 : 0;
    if (c == 'T') return (pool_eq_lit(off, 'T', 'r', 'u', 'e', 0, 0, 0, 0)) ? 1 : 0;
    if (c == 'a') return (pool_eq_lit(off, 'a', 's', 0, 0, 0, 0, 0, 0) || pool_eq_lit(off, 'a', 'n', 'd', 0, 0, 0, 0, 0) || pool_eq_lit(off, 'a', 's', 's', 'e', 'r', 't', 0, 0) || pool_eq_lit(off, 'a', 's', 'y', 'n', 'c', 0, 0, 0) || pool_eq_lit(off, 'a', 'w', 'a', 'i', 't', 0, 0, 0)) ? 1 : 0;
    if (c == 'c') return (pool_eq_lit(off, 'c', 'l', 'a', 's', 's', 0, 0, 0)) ? 1 : 0;
    if (c == 'd') return (pool_eq_lit(off, 'd', 'e', 'f', 0, 0, 0, 0, 0) || pool_eq_lit(off, 'd', 'e', 'l', 0, 0, 0, 0, 0)) ? 1 : 0;
    if (c == 'e') return (pool_eq_lit(off, 'e', 'l', 'i', 'f', 0, 0, 0, 0) || pool_eq_lit(off, 'e', 'x', 'c', 'e', 'p', 't', 0, 0)) ? 1 : 0;
    if (c == 'f') return (pool_eq_lit(off, 'f', 'r', 'o', 'm', 0, 0, 0, 0) || pool_eq_lit(off, 'f', 'i', 'n', 'a', 'l', 'l', 'y', 0)) ? 1 : 0;
    if (c == 'g') return (pool_eq_lit(off, 'g', 'l', 'o', 'b', 'a', 'l', 's', 0) || pool_eq_lit(off, 'g', 'l', 'o', 'b', 'a', 'l', 0, 0)) ? 1 : 0;
    if (c == 'i') return (pool_eq_lit(off, 'i', 'n', 0, 0, 0, 0, 0, 0) || pool_eq_lit(off, 'i', 's', 0, 0, 0, 0, 0, 0) || pool_eq_lit(off, 'i', 'm', 'p', 'o', 'r', 't', 0, 0)) ? 1 : 0;
    if (c == 'l') return (pool_eq_lit(off, 'l', 'a', 'm', 'b', 'd', 'a', 0, 0)) ? 1 : 0;
    if (c == 'n') return (pool_eq_lit(off, 'n', 'o', 't', 0, 0, 0, 0, 0) || pool_eq_lit(off, 'n', 'o', 'n', 'l', 'o', 'c', 'a', 'l')) ? 1 : 0;
    if (c == 'o') return (pool_eq_lit(off, 'o', 'r', 0, 0, 0, 0, 0, 0)) ? 1 : 0;
    if (c == 'p') return (pool_eq_lit(off, 'p', 'a', 's', 's', 0, 0, 0, 0)) ? 1 : 0;
    if (c == 'r') return (pool_eq_lit(off, 'r', 'a', 'n', 'g', 'e', 0, 0, 0) || pool_eq_lit(off, 'r', 'a', 'i', 's', 'e', 0, 0, 0)) ? 1 : 0;
    if (c == 't') return (pool_eq_lit(off, 't', 'r', 'y', 0, 0, 0, 0, 0)) ? 1 : 0;
    if (c == 'w') return (pool_eq_lit(off, 'w', 'i', 't', 'h', 0, 0, 0, 0)) ? 1 : 0;
    if (c == 'y') return (pool_eq_lit(off, 'y', 'i', 'e', 'l', 'd', 0, 0, 0)) ? 1 : 0;
    return 0;
}

int find_loc(int name_off);
int find_glb(int name_off);
int find_fn(int name_off);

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
    if (n_lmap == 0 || lmap_c[n_lmap - 1] != c_ln) {
        if (n_lmap >= lmap_cap) {
            lmap_cap = lmap_cap * 2;
            lmap_py = grow_i32(lmap_py, n_lmap, lmap_cap);
            lmap_c = grow_i32(lmap_c, n_lmap, lmap_cap);
        }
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
    else if (t == 19) fprintf(stderr, "'do'");
    else if (t == 144) fprintf(stderr, "'switch'");
    else if (t == 145) fprintf(stderr, "'case'");
    else if (t == 146) fprintf(stderr, "'default'");
    else if (t == 147) fprintf(stderr, "'float'");
    else if (t == 148) fprintf(stderr, "'double'");
    else if (t == 130) fprintf(stderr, "'char'");
    else if (t == 131) fprintf(stderr, "'short'");
    else if (t == 132) fprintf(stderr, "'unsigned'");
    else if (t == 133) fprintf(stderr, "'signed'");
    else if (t == 134) fprintf(stderr, "'sizeof'");
    else if (t == 135) fprintf(stderr, "'extern'");
    else if (t == 136) fprintf(stderr, "'static'");
    else if (t == 137) fprintf(stderr, "'const'");
    else if (t == 138) fprintf(stderr, "'long'");
    else if (t == 139) fprintf(stderr, "'_BitInt'");
    else if (t >= 32 && t < 127) fprintf(stderr, "'%c'", t);
    else fprintf(stderr, "token(%d)", t);
}

void add_ext(int name_off, int mod_off, int is_ptr, int bt) {
    if (find_ext(name_off) >= 0) return;
    if (n_ext >= ext_cap) {
        ext_cap = ext_cap * 2;
        ext_name = grow_i32(ext_name, n_ext, ext_cap);
        ext_mod = grow_i32(ext_mod, n_ext, ext_cap);
        ext_ptr = grow_i32(ext_ptr, n_ext, ext_cap);
        ext_bt = grow_i32(ext_bt, n_ext, ext_cap);
    }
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
    if (n_imp >= 64) {
        err_loc();
        fprintf(stderr, "too many imported modules (limit 64)\n");
        exit(1);
    }
    imp_mod[n_imp] = mod_off;
    n_imp++;
    o_str("import ");
    print_pool(mod_off);
    nl();
}

void e_raw_py_ident(int off) {
    if (is_py_kw(off)) {
        ech('v');
        ech('_');
    } else if (pool[off] == '_') {
        fprintf(stderr, "internal compiler error: unescaped user identifier\n");
        exit(1);
    }
    epool(off);
}

void e_py_ident(int off) {
    int li = find_loc(off);
    if (inl_sp > 0) {
        if (li >= 0 && loc_py[li] < 0) {
            e_s6('g', 'l', 'o', 'b', 'a', 'l');
            e_s6('s', '(', ')', '[', '\'', 0);
            e_raw_py_ident(off);
            ech('\''); ech(']');
            return;
        }
        if (find_glb(off) < 0) {
            int ei = find_ext(off);
            if (ei >= 0 && ext_mod[ei] >= 0) {
                epool(ext_mod[ei]);
                ech('.');
            }
        }
        e_raw_py_ident(off);
        return;
    }
    if (li >= 0) {
        if (loc_py[li] >= 0) {
            epool(loc_py[li]);
            return;
        }
        e_raw_py_ident(off);
        return;
    }
    if (find_glb(off) < 0) {
        int ei = find_ext(off);
        if (ei >= 0 && ext_mod[ei] >= 0) {
            epool(ext_mod[ei]);
            ech('.');
        }
    }
    e_raw_py_ident(off);
}

void print_py_ident(int off) {
    int li = find_loc(off);
    if (li >= 0) {
        if (loc_py[li] >= 0) {
            print_pool(loc_py[li]);
            return;
        }
        if (is_py_kw(off)) o_str("v_");
        print_pool(off);
        return;
    }
    if (find_glb(off) < 0) {
        int ei = find_ext(off);
        if (ei >= 0 && ext_mod[ei] >= 0) {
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

static inline int in_ch(int p) {
    return cur_in_pool ? pool[p] : src[p];
}

int parse_esc() {
    int c = in_ch(src_pos);
    src_pos++;
    if (c == 'n') return 10;
    if (c == 't') return 9;
    if (c == 'r') return 13;
    if (c == 'a') return 7;
    if (c == 'b') return 8;
    if (c == 'f') return 12;
    if (c == 'v') return 11;
    if (c >= '0' && c <= '7') {
        int v = c - '0';
        int k = 0;
        while (k < 2 && src_pos < src_len && in_ch(src_pos) >= '0' && in_ch(src_pos) <= '7') {
            v = v * 8 + (in_ch(src_pos) - '0');
            src_pos++;
            k++;
        }
        return v & 255;
    }
    if (c == 'x') {
        int v = 0;
        while (src_pos < src_len && is_hex(in_ch(src_pos))) {
            v = v * 16 + hex_val(in_ch(src_pos));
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

void def_mac_text(int name_off, int body_off, int body_len) {
    int i = find_mac(name_off);
    if (i >= 0) {
        mac_body[i] = body_off;
        mac_blen[i] = body_len;
        mac_def[i] = 1;
        return;
    }
    if (n_mac >= mac_cap) {
        mac_cap = mac_cap * 2;
        mac_name = grow_i32(mac_name, n_mac, mac_cap);
        mac_body = grow_i32(mac_body, n_mac, mac_cap);
        mac_blen = grow_i32(mac_blen, n_mac, mac_cap);
        mac_def = grow_i32(mac_def, n_mac, mac_cap);
        mac_busy = grow_i32(mac_busy, n_mac, mac_cap);
    }
    int mid = intern_existing(name_off);
    id_mac[mid] = n_mac;
    mac_name[n_mac] = id_off[mid];
    mac_body[n_mac] = body_off;
    mac_blen[n_mac] = body_len;
    mac_def[n_mac] = 1;
    mac_busy[n_mac] = 0;
    n_mac++;
}

void def_mac_cstr(char *name, char *body) {
    int ns = pool_len;
    int i = 0;
    while (name[i] != 0) { pool_push(name[i] & 255); i++; }
    pool_push(0);
    int bs = pool_len;
    int bl = 0;
    while (body[bl] != 0) { pool_push(body[bl] & 255); bl++; }
    pool_push(0);
    def_mac_text(ns, bs, bl);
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
        pool_push(src[src_pos]);
        src_pos++;
    }
    pool_push(0);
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
        pp_uns = 0;
        return v;
    }
    if (is_digit(c)) {
        int v = 0;
        int is_hex_lit = 0;
        int hi_bit = 0;
        if (c == '0' && src_pos + 1 < src_len && (src[src_pos + 1] == 'x' || src[src_pos + 1] == 'X')) {
            is_hex_lit = 1;
            src_pos += 2;
            if (src_pos >= src_len || !is_hex(src[src_pos])) {
                pp_fail("invalid hex literal in preprocessor expression");
                return 0;
            }
            while (src_pos < src_len && is_hex(src[src_pos])) {
                int d = hex_val(src[src_pos]);
                v = (int)(((unsigned int)v << 4) | (unsigned int)d);
                src_pos++;
            }
            if ((unsigned int)v >= 0x80000000u) hi_bit = 1;
        } else if (c == '0') {
            is_hex_lit = 1;
            while (src_pos < src_len && src[src_pos] >= '0' && src[src_pos] <= '7') {
                int d = src[src_pos] - '0';
                v = (int)(((unsigned int)v << 3) | (unsigned int)d);
                src_pos++;
            }
            if (src_pos < src_len && (src[src_pos] == '8' || src[src_pos] == '9')) {
                pp_fail("invalid octal literal in preprocessor expression");
                return 0;
            }
            if ((unsigned int)v >= 0x80000000u) hi_bit = 1;
        } else {
            while (src_pos < src_len && is_digit(src[src_pos])) {
                int d = src[src_pos] - '0';
                v = (int)((unsigned int)v * 10u + (unsigned int)d);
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
        if (u_cnt > 1 || l_cnt > 2) {
            pp_fail("unsupported integer literal suffix in preprocessor expression");
            return 0;
        }
        if (src_pos < src_len && (is_alpha(src[src_pos]) || is_digit(src[src_pos]) || src[src_pos] == '.')) {
            pp_fail("invalid number literal in preprocessor expression");
            return 0;
        }
        pp_uns = (u_cnt > 0 || (is_hex_lit && hi_bit)) ? 1 : 0;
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
            pp_uns = 0;
            return res;
        }
        pool_len = spl;
        pp_uns = 0;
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
    if (c == '-') {
        src_pos++;
        int v = pp_e_un();
        if (pp_uns) return (int)(0u - (unsigned int)v);
        return -v;
    }
    if (c == '+') { src_pos++; return pp_e_un(); }
    if (c == '~') { src_pos++; return ~pp_e_un(); }
    if (c == '!') { src_pos++; int v = pp_e_un(); pp_uns = 0; return v ? 0 : 1; }
    return pp_e_prim();
}

int pp_e_mul() {
    int v = pp_e_un();
    int vu = pp_uns;
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        if (c == '*' || c == '/' || c == '%') {
            src_pos++;
            int r = pp_e_un();
            int ru = pp_uns;
            if (pp_err) return 0;
            int u = (vu || ru) ? 1 : 0;
            if (c == '*') {
                if (u) v = (int)((unsigned int)v * (unsigned int)r);
                else v = v * r;
            } else {
                if (r == 0) {
                    if (pp_eval_live) {
                        pp_fail("division by zero in preprocessor expression");
                        return 0;
                    }
                    v = 0;
                } else if (u) {
                    v = (c == '/') ? (int)((unsigned int)v / (unsigned int)r) : (int)((unsigned int)v % (unsigned int)r);
                } else if (v == -2147483647 - 1 && r == -1) {
                    v = (c == '/') ? v : 0;
                } else {
                    v = (c == '/') ? (v / r) : (v % r);
                }
            }
            vu = u;
        } else {
            break;
        }
    }
    pp_uns = vu;
    return v;
}

int pp_e_add() {
    int v = pp_e_mul();
    int vu = pp_uns;
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        if (c == '+' || c == '-') {
            src_pos++;
            int r = pp_e_mul();
            int ru = pp_uns;
            if (pp_err) return 0;
            int u = (vu || ru) ? 1 : 0;
            if (u) {
                v = (c == '+') ? (int)((unsigned int)v + (unsigned int)r) : (int)((unsigned int)v - (unsigned int)r);
            } else {
                v = (c == '+') ? (v + r) : (v - r);
            }
            vu = u;
        } else {
            break;
        }
    }
    pp_uns = vu;
    return v;
}

int pp_e_shift() {
    int v = pp_e_add();
    int vu = pp_uns;
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '<' && c2 == '<') {
            src_pos += 2;
            int r = pp_e_add();
            if (pp_err) return 0;
            if (vu) v = (int)((unsigned int)v << r);
            else v = v << r;
        } else if (c == '>' && c2 == '>') {
            src_pos += 2;
            int r = pp_e_add();
            if (pp_err) return 0;
            if (vu) v = (int)((unsigned int)v >> r);
            else v = v >> r;
        } else {
            break;
        }
    }
    pp_uns = vu;
    return v;
}

int pp_e_rel() {
    int v = pp_e_shift();
    int vu = pp_uns;
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        int op = 0;
        if (c == '<' && c2 == '=') { src_pos += 2; op = 1; }
        else if (c == '>' && c2 == '=') { src_pos += 2; op = 2; }
        else if (c == '<' && c2 != '<') { src_pos++; op = 3; }
        else if (c == '>' && c2 != '>') { src_pos++; op = 4; }
        else break;
        int r = pp_e_shift();
        int u = (vu || pp_uns) ? 1 : 0;
        if (u) {
            if (op == 1) v = ((unsigned int)v <= (unsigned int)r) ? 1 : 0;
            else if (op == 2) v = ((unsigned int)v >= (unsigned int)r) ? 1 : 0;
            else if (op == 3) v = ((unsigned int)v < (unsigned int)r) ? 1 : 0;
            else v = ((unsigned int)v > (unsigned int)r) ? 1 : 0;
        } else {
            if (op == 1) v = (v <= r) ? 1 : 0;
            else if (op == 2) v = (v >= r) ? 1 : 0;
            else if (op == 3) v = (v < r) ? 1 : 0;
            else v = (v > r) ? 1 : 0;
        }
        vu = 0;
    }
    pp_uns = vu;
    return v;
}

int pp_e_eq() {
    int v = pp_e_rel();
    int vu = pp_uns;
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '=' && c2 == '=') {
            src_pos += 2;
            int r = pp_e_rel();
            v = ((unsigned int)v == (unsigned int)r) ? 1 : 0;
            vu = 0;
        } else if (c == '!' && c2 == '=') {
            src_pos += 2;
            int r = pp_e_rel();
            v = ((unsigned int)v != (unsigned int)r) ? 1 : 0;
            vu = 0;
        } else {
            break;
        }
    }
    pp_uns = vu;
    return v;
}

int pp_e_band() {
    int v = pp_e_eq();
    int vu = pp_uns;
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '&' && c2 != '&') {
            src_pos++;
            int r = pp_e_eq();
            vu = (vu || pp_uns) ? 1 : 0;
            v = v & r;
        } else {
            break;
        }
    }
    pp_uns = vu;
    return v;
}

int pp_e_bxor() {
    int v = pp_e_band();
    int vu = pp_uns;
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        if (src[src_pos] == '^') {
            src_pos++;
            int r = pp_e_band();
            vu = (vu || pp_uns) ? 1 : 0;
            v = v ^ r;
        } else {
            break;
        }
    }
    pp_uns = vu;
    return v;
}

int pp_e_bor() {
    int v = pp_e_bxor();
    int vu = pp_uns;
    while (!pp_err) {
        pp_skip_hws();
        if (pp_at_eol()) break;
        int c = src[src_pos];
        int c2 = (src_pos + 1 < src_len) ? src[src_pos + 1] : 0;
        if (c == '|' && c2 != '|') {
            src_pos++;
            int r = pp_e_bxor();
            vu = (vu || pp_uns) ? 1 : 0;
            v = v | r;
        } else {
            break;
        }
    }
    pp_uns = vu;
    return v;
}

int pp_e_land() {
    int v = pp_e_bor();
    int vu = pp_uns;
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
            vu = 0;
        } else {
            break;
        }
    }
    pp_uns = vu;
    return v;
}

int pp_e_lor() {
    int v = pp_e_land();
    int vu = pp_uns;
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
            vu = 0;
        } else {
            break;
        }
    }
    pp_uns = vu;
    return v;
}

int pp_e_tern() {
    int v = pp_e_lor();
    int vu = pp_uns;
    if (pp_err) return 0;
    pp_skip_hws();
    if (!pp_at_eol() && src[src_pos] == '?') {
        src_pos++;
        int saved = pp_eval_live;
        if (!v) pp_eval_live = 0;
        int t = pp_e_tern();
        int tu = pp_uns;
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
        int fu = pp_uns;
        pp_eval_live = saved;
        pp_uns = (tu || fu) ? 1 : 0;
        return v ? t : f;
    }
    pp_uns = vu;
    return v;
}

void if_exp_push(int ch) {
    if (if_exp_len >= if_exp_cap) {
        if_exp_cap = if_exp_cap * 2;
        if_exp_buf = grow_i32(if_exp_buf, if_exp_len, if_exp_cap);
    }
    if_exp_buf[if_exp_len++] = ch;
}

void pp_expand_buf(int is_pool, int *buf, int start, int end) {
    int i = start;
    while (i < end) {
        int c = is_pool ? pool[i] : buf[i];
        if (c == '\'' || c == '"') {
            int q = c;
            if_exp_push(c);
            i++;
            while (i < end) {
                int ch = is_pool ? pool[i] : buf[i];
                i++;
                if_exp_push(ch);
                if (ch == '\\' && i < end) {
                    int ch2 = is_pool ? pool[i] : buf[i];
                    i++;
                    if_exp_push(ch2);
                } else if (ch == q) {
                    break;
                }
            }
            continue;
        }
        if (is_alpha(c)) {
            int spl = pool_len;
            int is = i;
            while (i < end) {
                int ch = is_pool ? pool[i] : buf[i];
                if (!is_alpha(ch) && !is_digit(ch)) break;
                pool_push(ch);
                i++;
            }
            pool_push(0);
            if (pool_eq_lit(spl, 'd', 'e', 'f', 'i', 'n', 'e', 'd', 0)) {
                pool_len = spl;
                int k = is;
                while (k < i) { if_exp_push(is_pool ? pool[k] : buf[k]); k++; }
                while (i < end) {
                    int ch = is_pool ? pool[i] : buf[i];
                    if (ch != ' ' && ch != 9) break;
                    if_exp_push(ch);
                    i++;
                }
                if (i < end && (is_pool ? pool[i] : buf[i]) == '(') {
                    if_exp_push('(');
                    i++;
                    while (i < end) {
                        int ch = is_pool ? pool[i] : buf[i];
                        if (ch != ' ' && ch != 9) break;
                        if_exp_push(ch);
                        i++;
                    }
                }
                while (i < end) {
                    int ch = is_pool ? pool[i] : buf[i];
                    if (!is_alpha(ch) && !is_digit(ch)) break;
                    if_exp_push(ch);
                    i++;
                }
                continue;
            }
            int midx = find_mac(spl);
            pool_len = spl;
            if (midx >= 0 && mac_def[midx] && !mac_busy[midx]) {
                mac_busy[midx] = 1;
                if (if_exp_len > 0) if_exp_push(' ');
                pp_expand_buf(1, buf, mac_body[midx], mac_body[midx] + mac_blen[midx]);
                if_exp_push(' ');
                mac_busy[midx] = 0;
            } else {
                int k = is;
                while (k < i) { if_exp_push(is_pool ? pool[k] : buf[k]); k++; }
            }
            continue;
        }
        if_exp_push(c);
        i++;
    }
}

int pp_eval_if() {
    int rcap = 4096;
    int *if_raw = malloc(rcap * 4);
    int rlen = 0;
    pp_err = 0;
    pp_report_err = 1;
    pp_skip_hws();
    while (!pp_err && !pp_at_eol()) {
        int c = src[src_pos];
        if (c == '\\' && src_pos + 1 < src_len && src[src_pos + 1] == 10) {
            src_pos += 2; src_line++; continue;
        }
        if (c == '\\' && src_pos + 2 < src_len && src[src_pos + 1] == 13 && src[src_pos + 2] == 10) {
            src_pos += 3; src_line++; continue;
        }
        if (c == '/' && src_pos + 1 < src_len && src[src_pos + 1] == '*') {
            src_pos += 2;
            while (src_pos + 1 < src_len && !(src[src_pos] == '*' && src[src_pos + 1] == '/')) {
                if (src[src_pos] == 10) src_line++;
                src_pos++;
            }
            if (src_pos + 1 < src_len) {
                src_pos += 2;
                if (rlen >= rcap) { rcap = rcap * 2; if_raw = grow_i32(if_raw, rlen, rcap); }
                if_raw[rlen++] = ' ';
            } else {
                src_pos = src_len;
                pp_fail("unterminated comment in #if");
            }
            continue;
        }
        if (c == '\'' || c == '"') {
            int q = c;
            if (rlen >= rcap) { rcap = rcap * 2; if_raw = grow_i32(if_raw, rlen, rcap); }
            if_raw[rlen++] = c; src_pos++;
            while (src_pos < src_len && src[src_pos] != 10 && src[src_pos] != 13) {
                int ch = src[src_pos++];
                if (rlen >= rcap) { rcap = rcap * 2; if_raw = grow_i32(if_raw, rlen, rcap); }
                if_raw[rlen++] = ch;
                if (ch == '\\' && src_pos < src_len && src[src_pos] != 10) {
                    if (rlen >= rcap) { rcap = rcap * 2; if_raw = grow_i32(if_raw, rlen, rcap); }
                    if_raw[rlen++] = src[src_pos++];
                } else if (ch == q) {
                    break;
                }
            }
            continue;
        }
        if (rlen >= rcap) { rcap = rcap * 2; if_raw = grow_i32(if_raw, rlen, rcap); }
        if_raw[rlen++] = c;
        src_pos++;
    }
    if_exp_cap = 16384;
    if_exp_buf = malloc(if_exp_cap * 4);
    if_exp_len = 0;
    if (!pp_err) {
        pp_expand_buf(0, if_raw, 0, rlen);
    }
    int *s_src = src; int s_pos = src_pos; int s_len = src_len; int s_cip = cur_in_pool;
    src = if_exp_buf; src_pos = 0; src_len = if_exp_len; cur_in_pool = 0;
    pp_allow_undef = 1;
    pp_eval_live = 1;
    pp_uns = 0;
    int v = 0;
    if (!pp_err) {
        v = pp_e_tern();
        if (!pp_err) {
            pp_skip_hws();
            if (!pp_at_eol()) {
                pp_fail("unexpected trailing tokens in #if expression");
            }
        }
    }
    src = s_src; src_pos = s_pos; src_len = s_len; cur_in_pool = s_cip;
    free(if_raw);
    free(if_exp_buf);
    if_exp_buf = 0;
    return v != 0;
}

void add_td(int name_off, int bt, int ptr);

int pool_eq_cstr(int a, char *b) {
    int i = 0;
    while (b[i] != 0) {
        if (pool[a + i] != (b[i] & 255)) return 0;
        i++;
    }
    return (pool[a + i] == 0) ? 1 : 0;
}

void add_td_cstr(char *nm, int bt) {
    int noff = pool_len;
    int i = 0;
    while (nm[i] != 0) { pool_push(nm[i] & 255); i++; }
    pool_push(0);
    add_td(id_off[intern_existing(noff)], bt, 0);
}

void load_stdint_h() {
    if (inc_stdint) return;
    inc_stdint = 1;
    add_td_cstr("int8_t", 2);        add_td_cstr("int_least8_t", 2);
    add_td_cstr("uint8_t", 3);       add_td_cstr("uint_least8_t", 3);
    add_td_cstr("int16_t", 4);       add_td_cstr("int_least16_t", 4);
    add_td_cstr("uint16_t", 5);      add_td_cstr("uint_least16_t", 5);
    add_td_cstr("int32_t", 1);       add_td_cstr("int_least32_t", 1);
    add_td_cstr("uint32_t", 6);      add_td_cstr("uint_least32_t", 6);
    add_td_cstr("int64_t", 1064);    add_td_cstr("int_least64_t", 1064);
    add_td_cstr("int_fast64_t", 1064); add_td_cstr("intmax_t", 1064);
    add_td_cstr("uint64_t", 2064);   add_td_cstr("uint_least64_t", 2064);
    add_td_cstr("uint_fast64_t", 2064); add_td_cstr("uintmax_t", 2064);
    add_td_cstr("int_fast8_t", 1031);  add_td_cstr("int_fast16_t", 1031);
    add_td_cstr("uint_fast8_t", 2030); add_td_cstr("uint_fast16_t", 2030);
    add_td_cstr("int_fast32_t", 1061);
    add_td_cstr("uint_fast32_t", 2060);
    add_td_cstr("intptr_t", 1064);
    add_td_cstr("uintptr_t", 2064);

    def_mac_cstr("INT8_MIN", "(-128)");
    def_mac_cstr("INT8_MAX", "127");
    def_mac_cstr("UINT8_MAX", "255");
    def_mac_cstr("INT16_MIN", "(-32768)");
    def_mac_cstr("INT16_MAX", "32767");
    def_mac_cstr("UINT16_MAX", "65535");
    def_mac_cstr("INT32_MIN", "(-2147483647-1)");
    def_mac_cstr("INT32_MAX", "2147483647");
    def_mac_cstr("UINT32_MAX", "4294967295u");
    def_mac_cstr("INT64_MIN", "(-9223372036854775807wb-1wb)");
    def_mac_cstr("INT64_MAX", "9223372036854775807wb");
    def_mac_cstr("UINT64_MAX", "18446744073709551615uwb");

    def_mac_cstr("INT_LEAST8_MIN", "(-128)");
    def_mac_cstr("INT_LEAST8_MAX", "127");
    def_mac_cstr("UINT_LEAST8_MAX", "255");
    def_mac_cstr("INT_LEAST16_MIN", "(-32768)");
    def_mac_cstr("INT_LEAST16_MAX", "32767");
    def_mac_cstr("UINT_LEAST16_MAX", "65535");
    def_mac_cstr("INT_LEAST32_MIN", "(-2147483647-1)");
    def_mac_cstr("INT_LEAST32_MAX", "2147483647");
    def_mac_cstr("UINT_LEAST32_MAX", "4294967295u");
    def_mac_cstr("INT_LEAST64_MIN", "(-9223372036854775807wb-1wb)");
    def_mac_cstr("INT_LEAST64_MAX", "9223372036854775807wb");
    def_mac_cstr("UINT_LEAST64_MAX", "18446744073709551615uwb");

    def_mac_cstr("INT_FAST8_MIN", "(-1073741823-1)");
    def_mac_cstr("INT_FAST8_MAX", "1073741823");
    def_mac_cstr("UINT_FAST8_MAX", "1073741823u");
    def_mac_cstr("INT_FAST16_MIN", "(-1073741823-1)");
    def_mac_cstr("INT_FAST16_MAX", "1073741823");
    def_mac_cstr("UINT_FAST16_MAX", "1073741823u");
    def_mac_cstr("INT_FAST32_MIN", "(-1152921504606846975wb-1wb)");
    def_mac_cstr("INT_FAST32_MAX", "1152921504606846975wb");
    def_mac_cstr("UINT_FAST32_MAX", "1152921504606846975uwb");
    def_mac_cstr("INT_FAST64_MIN", "(-9223372036854775807wb-1wb)");
    def_mac_cstr("INT_FAST64_MAX", "9223372036854775807wb");
    def_mac_cstr("UINT_FAST64_MAX", "18446744073709551615uwb");

    def_mac_cstr("INTMAX_MIN", "(-9223372036854775807wb-1wb)");
    def_mac_cstr("INTMAX_MAX", "9223372036854775807wb");
    def_mac_cstr("UINTMAX_MAX", "18446744073709551615uwb");
    def_mac_cstr("INTPTR_MIN", "(-9223372036854775807wb-1wb)");
    def_mac_cstr("INTPTR_MAX", "9223372036854775807wb");
    def_mac_cstr("UINTPTR_MAX", "18446744073709551615uwb");
    def_mac_cstr("SIZE_MAX", "18446744073709551615uwb");
}

void def_pri_one(int conv, char *suf, char *lenmod) {
    int noff = pool_len;
    pool_push('P'); pool_push('R'); pool_push('I'); pool_push(conv);
    int i = 0;
    while (suf[i] != 0) { pool_push(suf[i] & 255); i++; }
    pool_push(0);
    int boff = pool_len;
    pool_push('"');
    i = 0;
    while (lenmod[i] != 0) { pool_push(lenmod[i] & 255); i++; }
    pool_push(conv);
    pool_push('"');
    int blen = pool_len - boff;
    pool_push(0);
    def_mac_text(noff, boff, blen);
}

void load_inttypes_h() {
    load_stdint_h();
    if (inc_inttypes) return;
    inc_inttypes = 1;
    char *convs = "diuxXo";
    int ci = 0;
    while (convs[ci] != 0) {
        int c = convs[ci] & 255;
        def_pri_one(c, "8", "hh");
        def_pri_one(c, "LEAST8", "hh");
        def_pri_one(c, "16", "h");
        def_pri_one(c, "LEAST16", "h");
        def_pri_one(c, "32", "");
        def_pri_one(c, "LEAST32", "");
        def_pri_one(c, "FAST8", "");
        def_pri_one(c, "FAST16", "");
        def_pri_one(c, "64", "ll");
        def_pri_one(c, "LEAST64", "ll");
        def_pri_one(c, "FAST32", "ll");
        def_pri_one(c, "FAST64", "ll");
        def_pri_one(c, "MAX", "ll");
        def_pri_one(c, "PTR", "ll");
        ci++;
    }
}

void handle_pp() {
    src_pos++; /* skip '#' */
    pp_skip_hspace();
    int dir = pp_read_ident();
    int cur_act = (pp_sp == 0 || pp_active[pp_sp - 1]);
    if (pool_eq_lit(dir, 'i', 'f', 'd', 'e', 'f', 0, 0, 0)) {
        pp_skip_hspace();
        int id = pp_read_ident();
        int a = (cur_act && is_mac_def(id)) ? 1 : 0;
        if (pp_sp >= 64) {
            err_loc();
            fprintf(stderr, "#if nesting too deep (limit 64)\n");
            exit(1);
        }
        pp_active[pp_sp] = a;
        pp_taken[pp_sp] = a;
        pp_sp++;
    } else if (pool_eq_lit(dir, 'i', 'f', 'n', 'd', 'e', 'f', 0, 0)) {
        pp_skip_hspace();
        int id = pp_read_ident();
        int a = (cur_act && !is_mac_def(id)) ? 1 : 0;
        if (pp_sp >= 64) {
            err_loc();
            fprintf(stderr, "#if nesting too deep (limit 64)\n");
            exit(1);
        }
        pp_active[pp_sp] = a;
        pp_taken[pp_sp] = a;
        pp_sp++;
    } else if (pool_eq_lit(dir, 'i', 'f', 0, 0, 0, 0, 0, 0)) {
        int cond = 0;
        if (cur_act) cond = pp_eval_if();
        int a = (cur_act && cond) ? 1 : 0;
        if (pp_sp >= 64) {
            err_loc();
            fprintf(stderr, "#if nesting too deep (limit 64)\n");
            exit(1);
        }
        pp_active[pp_sp] = a;
        pp_taken[pp_sp] = a;
        pp_sp++;
    } else if (pool_eq_lit(dir, 'e', 'l', 'i', 'f', 0, 0, 0, 0)) {
        if (pp_sp > 0) {
            int parent = (pp_sp > 1) ? pp_active[pp_sp - 2] : 1;
            if (parent && !pp_taken[pp_sp - 1]) {
                int cond = pp_eval_if();
                pp_active[pp_sp - 1] = cond ? 1 : 0;
                if (cond) pp_taken[pp_sp - 1] = 1;
            } else {
                pp_active[pp_sp - 1] = 0;
            }
        }
    } else if (pool_eq_lit(dir, 'e', 'l', 's', 'e', 0, 0, 0, 0)) {
        if (pp_sp > 0) {
            int parent = (pp_sp > 1) ? pp_active[pp_sp - 2] : 1;
            pp_active[pp_sp - 1] = (parent && !pp_taken[pp_sp - 1]) ? 1 : 0;
            pp_taken[pp_sp - 1] = 1;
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
                    int bs = pool_len;
                    while (!pp_err && !pp_at_eol()) {
                        int c = src[src_pos];
                        if (c == '\\' && src_pos + 1 < src_len && src[src_pos + 1] == 10) {
                            src_pos += 2; src_line++; continue;
                        }
                        if (c == '\\' && src_pos + 2 < src_len && src[src_pos + 1] == 13 && src[src_pos + 2] == 10) {
                            src_pos += 3; src_line++; continue;
                        }
                        if (c == '/' && src_pos + 1 < src_len && src[src_pos + 1] == '*') {
                            src_pos += 2;
                            while (src_pos + 1 < src_len && !(src[src_pos] == '*' && src[src_pos + 1] == '/')) {
                                if (src[src_pos] == 10) src_line++;
                                src_pos++;
                            }
                            if (src_pos + 1 < src_len) { src_pos += 2; pool_push(' '); }
                            else { src_pos = src_len; pp_fail("unterminated comment in #define"); }
                            continue;
                        }
                        if (c == '\'' || c == '"') {
                            int q = c;
                            pool_push(c); src_pos++;
                            while (src_pos < src_len && src[src_pos] != 10 && src[src_pos] != 13) {
                                int ch = src[src_pos++];
                                pool_push(ch);
                                if (ch == '\\' && src_pos < src_len && src[src_pos] != 10) {
                                    pool_push(src[src_pos++]);
                                } else if (ch == q) {
                                    break;
                                }
                            }
                            continue;
                        }
                        pool_push(c);
                        src_pos++;
                    }
                    while (pool_len > bs && (pool[pool_len - 1] == ' ' || pool[pool_len - 1] == 9)) pool_len--;
                    int bl = pool_len - bs;
                    pool_push(0);
                    if (!pp_err) def_mac_text(id, bs, bl);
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
                    pool_push(fname[k]);
                    k++;
                }
                pool_push(0);

                int hfile_off = pool_len;
                k = 0;
                while (k < fl) {
                    pool_push(fname[k]);
                    k++;
                }
                pool_push(0);

                /* Search order: dir of cur_file, then cwd/fname, then -I dirs */
                int *fp = 0;
                unsigned char *pbuf = malloc(512);
                int last_sl = -1;
                k = 0;
                while (pool[cur_file + k] != 0) {
                    if (pool[cur_file + k] == '/' || pool[cur_file + k] == '\\') last_sl = k;
                    k++;
                }
                int opened_path_off = hfile_off;
                if (last_sl >= 0 && fname[0] != '/') {
                    int pl = 0;
                    k = 0;
                    while (k <= last_sl && pl < 250) { pbuf[pl++] = pool[cur_file + k]; k++; }
                    k = 0;
                    while (k < fl && pl < 500) { pbuf[pl++] = fname[k++]; }
                    pbuf[pl] = 0;
                    fp = __fopen_r(pbuf);
                    if (fp != 0) {
                        opened_path_off = pool_len;
                        k = 0;
                        while (pbuf[k] != 0) { pool_push(pbuf[k]); k++; }
                        pool_push(0);
                    }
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
                    if (fp != 0) {
                        opened_path_off = pool_len;
                        k = 0;
                        while (pbuf[k] != 0) { pool_push(pbuf[k]); k++; }
                        pool_push(0);
                    }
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
                int hcap = 65536;
                int *hbuf = malloc(hcap * 4);
                int hlen = 0;
                while (1) {
                    int ch = __fgetc(fp);
                    if (ch < 0) break;
                    if (hlen >= hcap) {
                        hcap = hcap * 2;
                        hbuf = grow_i32(hbuf, hlen, hcap);
                    }
                    hbuf[hlen] = ch;
                    hlen++;
                }
                __fclose(fp);
                int *s_src = src; int s_pos = src_pos; int s_len = src_len; int s_line = src_line;
                int s_tok = tok; int s_num = tok_num; int s_id = tok_id;
                int s_uns = tok_is_uns; int s_nstr = tok_num_str;
                int s_hdr = in_hdr_mod; int s_cfile = cur_file;
                src = hbuf; src_pos = 0; src_len = hlen; src_line = 1;
                if (out_mode != 0 && !obj_mode) in_hdr_mod = mod_off;
                cur_file = opened_path_off;
                next_tok();
                parse_program();
                src = s_src; src_pos = s_pos; src_len = s_len; src_line = s_line;
                tok = s_tok; tok_num = s_num; tok_id = s_id;
                tok_is_uns = s_uns; tok_num_str = s_nstr;
                in_hdr_mod = s_hdr; cur_file = s_cfile;
                free(hbuf);
                return;
            } else if (src_pos < src_len && src[src_pos] == '<') {
                src_pos++;
                int hstart = pool_len;
                while (src_pos < src_len && src[src_pos] != '>' && src[src_pos] != 10) {
                    pool_push(src[src_pos]);
                    src_pos++;
                }
                pool_push(0);
                if (src_pos < src_len && src[src_pos] == '>') src_pos++;
                pp_skip_line();
                if (pool_eq_cstr(hstart, "stdint.h")) {
                    load_stdint_h();
                } else if (pool_eq_cstr(hstart, "inttypes.h")) {
                    load_inttypes_h();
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
    if (pool_eq_lit(a, 'r', 'e', 'a', 'l', 'l', 'o', 'c', 0)) return 1;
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

void ft_load(int idx) {
    if (idx < 0 || idx >= n_ft) {
        tok = 0; tok_num = 0; tok_id = 0; tok_is_uns = 0; tok_num_str = -1;
        return;
    }
    tok = ft_tok[idx];
    src_line = ft_line[idx];
    if (tok == 2) {
        int off = ft_id[idx];
        str_len = ft_num[idx];
        while (str_cap < str_len) {
            str_cap = str_cap * 2;
            str_buf = grow_i32(str_buf, 0, str_cap);
        }
        int k = 0;
        while (k < str_len) { str_buf[k] = ft_sbuf[off + k]; k++; }
        tok_num = 0;
        tok_id = 0;
        tok_is_uns = 0;
        tok_num_str = -1;
    } else {
        tok_num = ft_num[idx];
        tok_id = ft_id[idx];
        tok_is_uns = ft_uns[idx];
        tok_num_str = ft_nstr[idx];
    }
}

void inl_load(int idx) {
    tok = inl_tok[idx];
    tok_num = inl_num[idx];
    tok_id = inl_id[idx];
    tok_is_uns = inl_uns[idx];
    tok_num_str = inl_nstr[idx];
    src_line = inl_line[idx];
}

void ft_restore(int pos) {
    ft_pos = pos;
    if (pos > 0 && pos <= n_ft) ft_load(pos - 1);
    else { tok = 0; tok_num = 0; tok_id = 0; tok_is_uns = 0; tok_num_str = -1; }
}

int cur_tok_pos() {
    if (inl_sp > 0) return inl_pos_st[inl_sp - 1];
    return ft_pos;
}

int cur_tok_end() {
    if (inl_sp > 0) return inl_end_st[inl_sp - 1];
    return n_ft;
}

int tok_at(int p) {
    if (inl_sp > 0) return inl_tok[p];
    return ft_tok[p];
}

void tok_restore(int pos) {
    if (inl_sp > 0) {
        inl_pos_st[inl_sp - 1] = pos;
        inl_load(pos - 1);
    } else {
        ft_restore(pos);
    }
}

int is_assign_op(int t) {
    return (t == '=' || (t >= 30 && t <= 36) || (t >= 141 && t <= 143)) ? 1 : 0;
}

void next_tok() {
    if (inl_sp > 0) {
        int ip = inl_pos_st[inl_sp - 1];
        if (ip < inl_end_st[inl_sp - 1]) {
            inl_load(ip);
            inl_pos_st[inl_sp - 1] = ip + 1;
        } else {
            tok = ';';
        }
        return;
    }
    if (ft_mode) {
        if (ft_pos < n_ft) {
            int fi = ft_pos++;
            tok = ft_tok[fi];
            src_line = ft_line[fi];
            if (tok != 2) {
                tok_num = ft_num[fi];
                tok_id = ft_id[fi];
                tok_is_uns = ft_uns[fi];
                tok_num_str = ft_nstr[fi];
                return;
            }
            ft_load(fi);
        } else {
            tok = 0;
        }
        return;
    }
    while (1) {
        while (1) {
            while (src_pos < src_len) {
                int wc = in_ch(src_pos);
                if (ch_cls[wc & 255] != 1) break;
                if (wc == 10 && in_sp == 0) src_line++;
                src_pos++;
            }
            if (src_pos >= src_len) {
                if (in_sp > 0) {
                    mac_busy[cur_mac] = 0;
                    in_sp--;
                    cur_in_pool = in_is_pool[in_sp];
                    src_pos = in_pos[in_sp];
                    src_len = in_end[in_sp];
                    cur_mac = in_mac[in_sp];
                    continue;
                }
                tok = 0;
                return;
            }
            if (in_sp == 0 && src[src_pos] == '#') {
                handle_pp();
                continue;
            }
            if (in_sp == 0 && pp_sp > 0 && !pp_active[pp_sp - 1]) {
                pp_skip_line();
                continue;
            }
            if (in_ch(src_pos) == '/' && src_pos + 1 < src_len && in_ch(src_pos + 1) == '/') {
                while (src_pos < src_len && in_ch(src_pos) != 10) src_pos++;
                continue;
            }
            if (in_ch(src_pos) == '/' && src_pos + 1 < src_len && in_ch(src_pos + 1) == '*') {
                src_pos += 2;
                while (src_pos + 1 < src_len && !(in_ch(src_pos) == '*' && in_ch(src_pos + 1) == '/')) {
                    if (in_ch(src_pos) == 10 && in_sp == 0) src_line++;
                    src_pos++;
                }
                if (src_pos + 1 < src_len) src_pos += 2;
                continue;
            }
            break;
        }

        int c = in_ch(src_pos);

        /* Number (decimal, 0x hex, 0 octal, or floating-point) */
        if (ch_cls[c & 255] == 2 || (c == '.' && src_pos + 1 < src_len && ch_cls[in_ch(src_pos + 1) & 255] == 2)) {
            int v = 0;
            int nstart = pool_len;
            int is_fp_lit = 0;
            if (c == '.') {
                is_fp_lit = 1;
            } else if (!(c == '0' && src_pos + 1 < src_len && (in_ch(src_pos + 1) == 'x' || in_ch(src_pos + 1) == 'X'))) {
                int sp = src_pos;
                while (sp < src_len && ch_cls[in_ch(sp) & 255] == 2) sp++;
                if (sp < src_len && (in_ch(sp) == '.' || in_ch(sp) == 'e' || in_ch(sp) == 'E')) is_fp_lit = 1;
            }
            if (is_fp_lit) {
                while (src_pos < src_len && ch_cls[in_ch(src_pos) & 255] == 2) {
                    pool_push(in_ch(src_pos));
                    src_pos++;
                }
                if (src_pos < src_len && in_ch(src_pos) == '.') {
                    pool_push('.');
                    src_pos++;
                    while (src_pos < src_len && ch_cls[in_ch(src_pos) & 255] == 2) {
                        pool_push(in_ch(src_pos));
                        src_pos++;
                    }
                }
                if (src_pos < src_len && (in_ch(src_pos) == 'e' || in_ch(src_pos) == 'E')) {
                    pool_push(in_ch(src_pos));
                    src_pos++;
                    if (src_pos < src_len && (in_ch(src_pos) == '+' || in_ch(src_pos) == '-')) {
                        pool_push(in_ch(src_pos));
                        src_pos++;
                    }
                    while (src_pos < src_len && ch_cls[in_ch(src_pos) & 255] == 2) {
                        pool_push(in_ch(src_pos));
                        src_pos++;
                    }
                }
                pool_push(0);
                int is_f_suf = 0;
                if (src_pos < src_len) {
                    int fc = in_ch(src_pos);
                    if (fc == 'f' || fc == 'F') { is_f_suf = 1; src_pos++; }
                    else if (fc == 'l' || fc == 'L') { src_pos++; }
                }
                tok = 4;
                tok_num = 0;
                tok_is_uns = is_f_suf;
                tok_num_str = nstart;
                return;
            }
            int v_ovf = 0;
            unsigned int hi64 = 0u;
            unsigned int lo64 = 0u;
            int ovf64 = 0;
            int is_hex_oct = 0;
            if (c == '0' && src_pos + 1 < src_len && (in_ch(src_pos + 1) == 'x' || in_ch(src_pos + 1) == 'X')) {
                is_hex_oct = 1;
                pool_push('0');
                pool_push('x');
                src_pos += 2;
                while (src_pos < src_len && is_hex(in_ch(src_pos))) {
                    int hd = hex_val(in_ch(src_pos));
                    pool_push(in_ch(src_pos));
                    if (v < 134217728) v = v * 16 + hd;
                    else v_ovf = 1;
                    if (hi64 >= 0x10000000u) ovf64 = 1;
                    hi64 = (hi64 << 4) | (lo64 >> 28);
                    lo64 = (lo64 << 4) | (unsigned int)hd;
                    src_pos++;
                }
            } else if (c == '0' && src_pos + 1 < src_len && in_ch(src_pos + 1) >= '0' && in_ch(src_pos + 1) <= '7') {
                is_hex_oct = 1;
                pool_push('0');
                pool_push('o');
                src_pos++;
                while (src_pos < src_len && in_ch(src_pos) >= '0' && in_ch(src_pos) <= '7') {
                    int od = in_ch(src_pos) - '0';
                    pool_push(in_ch(src_pos));
                    if (v < 268435456) v = v * 8 + od;
                    else v_ovf = 1;
                    if (hi64 >= 0x20000000u) ovf64 = 1;
                    hi64 = (hi64 << 3) | (lo64 >> 29);
                    lo64 = (lo64 << 3) | (unsigned int)od;
                    src_pos++;
                }
            } else {
                while (src_pos < src_len) {
                    int dc = in_ch(src_pos);
                    if (ch_cls[dc & 255] != 2) break;
                    int dd = dc - '0';
                    pool_push(dc);
                    if (v < 214748364) v = v * 10 + dd;
                    else v_ovf = 1;
                    unsigned int t0 = (lo64 & 65535u) * 10u + (unsigned int)dd;
                    unsigned int t1 = (lo64 >> 16) * 10u + (t0 >> 16);
                    unsigned int cry = t1 >> 16;
                    if (hi64 > 429496729u || (hi64 == 429496729u && cry > 5u)) ovf64 = 1;
                    hi64 = hi64 * 10u + cry;
                    lo64 = ((t1 & 65535u) << 16) | (t0 & 65535u);
                    src_pos++;
                }
            }
            if (v_ovf) v = 214748364;
            pool_push(0);
            int is_u = 0;
            int l_cnt = 0;
            int is_wb = 0;
            while (src_pos < src_len) {
                int sc = in_ch(src_pos);
                if (sc == 'u' || sc == 'U') { is_u = 1; src_pos++; }
                else if (sc == 'l' || sc == 'L') { l_cnt++; src_pos++; }
                else if ((sc == 'w' || sc == 'W') && src_pos + 1 < src_len && (in_ch(src_pos + 1) == 'b' || in_ch(src_pos + 1) == 'B')) {
                    is_wb = 1; src_pos += 2;
                } else break;
            }
            if (l_cnt > 2) {
                err_loc();
                fprintf(stderr, "too many 'l' suffixes in integer literal\n");
                err_count++;
            }
            tok = 1;
            tok_num = v;
            if (is_wb) {
                int bw = 0;
                if (v_ovf) {
                    bw = 64;
                } else {
                    int tv = v;
                    while (tv > 0) { bw++; tv = tv >> 1; }
                    if (is_u) { if (bw < 1) bw = 1; }
                    else { bw++; if (bw < 2) bw = 2; }
                    if (bw > 64) bw = 64;
                }
                tok_is_uns = (is_u ? 2000 : 1000) + bw;
            } else {
                int fits_i32 = (!ovf64 && hi64 == 0u && lo64 <= 0x7fffffffu) ? 1 : 0;
                int fits_u32 = (!ovf64 && hi64 == 0u) ? 1 : 0;
                int fits_i64 = (!ovf64 && hi64 <= 0x7fffffffu) ? 1 : 0;
                if (l_cnt > 0) {
                    if (is_u) tok_is_uns = 2064;
                    else tok_is_uns = fits_i64 ? 1064 : 2064;
                } else if (is_u) {
                    tok_is_uns = fits_u32 ? 1 : 2064;
                } else if (is_hex_oct) {
                    if (fits_i32) tok_is_uns = 0;
                    else if (fits_u32) tok_is_uns = 1;
                    else if (fits_i64) tok_is_uns = 1064;
                    else tok_is_uns = 2064;
                } else {
                    if (fits_i32) tok_is_uns = 0;
                    else if (fits_i64) tok_is_uns = 1064;
                    else tok_is_uns = 2064;
                }
            }
            tok_num_str = nstart;
            return;
        }

        /* Char literal */
        if (c == '\'') {
            src_pos++;
            int v = 0;
            if (in_ch(src_pos) == '\\') {
                src_pos++;
                v = parse_esc();
            } else {
                v = in_ch(src_pos);
                src_pos++;
            }
            if (src_pos < src_len && in_ch(src_pos) == '\'') src_pos++;
            if (v >= 128 && v < 256) v = v - 256;
            tok = 1;
            tok_num = v;
            tok_is_uns = 0;
            tok_num_str = -1;
            return;
        }

        /* String literal (phase-2 line splicing & phase-6 adjacent literal concatenation) */
        if (c == '"') {
            src_pos++;
            str_len = 0;
            while (1) {
                while (src_pos < src_len && in_ch(src_pos) != '"') {
                    int ch = 0;
                    if (in_ch(src_pos) == '\\') {
                        if (src_pos + 1 < src_len && in_ch(src_pos + 1) == 10) {
                            src_pos += 2;
                            if (in_sp == 0) src_line++;
                            continue;
                        }
                        if (src_pos + 2 < src_len && in_ch(src_pos + 1) == 13 && in_ch(src_pos + 2) == 10) {
                            src_pos += 3;
                            if (in_sp == 0) src_line++;
                            continue;
                        }
                        src_pos++;
                        ch = parse_esc();
                    } else {
                        ch = in_ch(src_pos);
                        if (ch == 10 && in_sp == 0) src_line++;
                        src_pos++;
                    }
                    str_push(ch);
                }
                if (src_pos < src_len && in_ch(src_pos) == '"') src_pos++;
                while (1) {
                    while (src_pos < src_len) {
                        int wc = in_ch(src_pos);
                        if (ch_cls[wc & 255] != 1) break;
                        if (wc == 10 && in_sp == 0) src_line++;
                        src_pos++;
                    }
                    if (src_pos >= src_len && in_sp > 0) {
                        mac_busy[cur_mac] = 0;
                        in_sp--;
                        cur_in_pool = in_is_pool[in_sp];
                        src_pos = in_pos[in_sp];
                        src_len = in_end[in_sp];
                        cur_mac = in_mac[in_sp];
                        continue;
                    }
                    if (src_pos + 1 < src_len && in_ch(src_pos) == '/' && in_ch(src_pos + 1) == '/') {
                        while (src_pos < src_len && in_ch(src_pos) != 10) src_pos++;
                        continue;
                    }
                    if (src_pos + 1 < src_len && in_ch(src_pos) == '/' && in_ch(src_pos + 1) == '*') {
                        src_pos += 2;
                        while (src_pos + 1 < src_len && !(in_ch(src_pos) == '*' && in_ch(src_pos + 1) == '/')) {
                            if (in_ch(src_pos) == 10 && in_sp == 0) src_line++;
                            src_pos++;
                        }
                        if (src_pos + 1 < src_len) src_pos += 2;
                        continue;
                    }
                    break;
                }
                if (src_pos < src_len && in_ch(src_pos) == '"') {
                    src_pos++;
                    continue;
                }
                if (src_pos < src_len && ch_cls[in_ch(src_pos) & 255] == 3 && in_sp < 32) {
                    int sp0 = src_pos;
                    int st0 = pool_len;
                    int h0 = 0;
                    while (src_pos < src_len) {
                        int mch = in_ch(src_pos);
                        if (ch_cls[mch & 255] < 2) break;
                        pool_push(mch);
                        h0 = (h0 * 31 + mch) & 4095;
                        src_pos++;
                    }
                    int ml0 = pool_len - st0;
                    pool_push(0);
                    int ii = id_hhead[h0];
                    int mfound = -1;
                    while (ii >= 0) {
                        if (id_len[ii] == ml0 && pool[id_off[ii]] == pool[st0] && pool_eq(id_off[ii], st0)) {
                            int midx = id_mac[ii];
                            if (midx >= 0 && mac_def[midx] && !mac_busy[midx]) {
                                int bp = mac_body[midx];
                                int be = bp + mac_blen[midx];
                                while (bp < be && (pool[bp] == ' ' || pool[bp] == 9)) bp++;
                                if (bp < be && pool[bp] == '"') { mfound = midx; break; }
                            }
                            break;
                        }
                        ii = id_hnext[ii];
                    }
                    pool_len = st0;
                    if (mfound >= 0) {
                        in_is_pool[in_sp] = cur_in_pool;
                        in_pos[in_sp] = src_pos;
                        in_end[in_sp] = src_len;
                        in_mac[in_sp] = cur_mac;
                        in_sp++;
                        mac_busy[mfound] = 1;
                        cur_in_pool = 1;
                        src_pos = mac_body[mfound];
                        src_len = src_pos + mac_blen[mfound];
                        cur_mac = mfound;
                        while (src_pos < src_len && (pool[src_pos] == ' ' || pool[src_pos] == 9)) src_pos++;
                        src_pos++; /* skip opening '"' */
                        continue;
                    }
                    src_pos = sp0;
                }
                break;
            }
            tok = 2;
            return;
        }

        /* Identifier, macro, or keyword */
        if (ch_cls[c & 255] == 3) {
            int start = pool_len;
            int h = 0;
            while (src_pos < src_len) {
                int ch = in_ch(src_pos);
                if (ch_cls[ch & 255] < 2) break;
                if (pool_len >= pool_cap) { pool_cap = pool_cap * 2; pool = grow_i32(pool, pool_len, pool_cap); }
                pool[pool_len++] = ch;
                h = (h * 31 + ch) & 4095;
                src_pos++;
            }
            int ilen = pool_len - start;
            if (src_pos < src_len && in_ch(src_pos) == '"') {
                if ((ilen == 1 && (c == 'U' || c == 'u' || c == 'L')) || (ilen == 2 && c == 'u' && pool[start + 1] == '8')) {
                    pool_len = start;
                    err_loc();
                    fprintf(stderr, "wide/UTF string literal prefix is not supported\n");
                    err_count++;
                    src_pos++;
                    while (src_pos < src_len && in_ch(src_pos) != '"') {
                        if (in_ch(src_pos) == '\\' && src_pos + 1 < src_len) src_pos += 2;
                        else { if (in_ch(src_pos) == 10 && in_sp == 0) src_line++; src_pos++; }
                    }
                    if (src_pos < src_len) src_pos++;
                    str_len = 0;
                    tok = 2;
                    return;
                }
            }
            if (pool_len >= pool_cap) { pool_cap = pool_cap * 2; pool = grow_i32(pool, pool_len, pool_cap); }
            pool[pool_len++] = 0;
            int id = intern_id(start, h, ilen);
            int ioff = id_off[id];

            /* Bellard-style on-the-fly object-like macro expansion */
            int midx = id_mac[id];
            if (midx >= 0 && mac_def[midx] && !mac_busy[midx]) {
                if (in_sp >= 32) {
                    err_loc();
                    fprintf(stderr, "macro expansion nesting too deep\n");
                    err_count++;
                    tok = 0;
                    return;
                }
                in_is_pool[in_sp] = cur_in_pool;
                in_pos[in_sp] = src_pos;
                in_end[in_sp] = src_len;
                in_mac[in_sp] = cur_mac;
                in_sp++;
                mac_busy[midx] = 1;
                cur_in_pool = 1;
                src_pos = mac_body[midx];
                src_len = mac_body[midx] + mac_blen[midx];
                cur_mac = midx;
                continue;
            }

            tok_id = ioff;
            tok = id_tok[id];
            return;
        }

        /* Two/three-char operators */
        int c2 = 0;
        if (src_pos + 1 < src_len) c2 = in_ch(src_pos + 1);
        if (c == '=' && c2 == '=') { src_pos += 2; tok = 20; return; }
        if (c == '!' && c2 == '=') { src_pos += 2; tok = 21; return; }
        if (c == '<' && c2 == '=') { src_pos += 2; tok = 22; return; }
        if (c == '>' && c2 == '=') { src_pos += 2; tok = 23; return; }
        if (c == '&' && c2 == '&') { src_pos += 2; tok = 24; return; }
        if (c == '|' && c2 == '|') { src_pos += 2; tok = 25; return; }
        int c3 = 0;
        if (src_pos + 2 < src_len) c3 = in_ch(src_pos + 2);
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
        if (c == '&' && c2 == '=') { src_pos += 2; tok = 141; return; }
        if (c == '|' && c2 == '=') { src_pos += 2; tok = 142; return; }
        if (c == '^' && c2 == '=') { src_pos += 2; tok = 143; return; }

        src_pos++;
        tok = c;
        return;
    }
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

/* --- Type Helpers: Unified (sign, N) Integer Model --- */
/* Standard type codes: 1=int, 2=char, 3=unsigned char, 4=short, 5=unsigned short, 6=unsigned int, 7=void
   C23 _BitInt(N): 1000+N = signed _BitInt(N) (N=2..64), 2000+N = unsigned _BitInt(N) (N=1..64) */
int find_td(int name_off) {
    int i = n_td - 1;
    while (i >= 0) {
        if (td_name[i] == name_off) return (td_bt[i] < 0) ? -1 : i;
        i--;
    }
    return -1;
}

void add_td(int name_off, int bt, int ptr) {
    if (n_td >= td_cap) {
        td_cap = td_cap * 2;
        td_name = grow_i32(td_name, n_td, td_cap);
        td_bt = grow_i32(td_bt, n_td, td_cap);
        td_ptr = grow_i32(td_ptr, n_td, td_cap);
        td_dim = grow_i32(td_dim, n_td, td_cap);
        td_pta = grow_i32(td_pta, n_td, td_cap);
    }
    td_name[n_td] = name_off;
    td_bt[n_td] = bt;
    td_ptr[n_td] = ptr;
    td_dim[n_td] = 0;
    td_pta[n_td] = 0;
    n_td++;
}

int dim_new(int len, int next_id) {
    if (n_dim >= dim_cap) {
        dim_cap = dim_cap * 2;
        dim_len = grow_i32(dim_len, n_dim, dim_cap);
        dim_stride = grow_i32(dim_stride, n_dim, dim_cap);
        dim_next = grow_i32(dim_next, n_dim, dim_cap);
    }
    int id = n_dim++;
    dim_len[id] = len;
    dim_stride[id] = (next_id > 0) ? (dim_len[next_id] * dim_stride[next_id]) : 1;
    dim_next[id] = next_id;
    return id;
}

int dim_total(int d) {
    if (d <= 0) return 1;
    return dim_len[d] * dim_stride[d];
}

int dim_build(int *dims, int start_i, int nd) {
    int d = 0;
    int i = nd - 1;
    while (i >= start_i) {
        d = dim_new(dims[i], d);
        i--;
    }
    return d;
}

int ptr_elem_stride(int d, int pta) {
    if (d <= 0) return 1;
    if (pta != 0) return dim_total(d);
    return dim_stride[d];
}

void e_mul_stride(int idx_e, int idx_prec, int stride) {
    if (stride <= 1) {
        ecopy_p(idx_e, idx_prec, 11);
    } else {
        ecopy_p(idx_e, idx_prec, 12);
        e_s4(' ', '*', ' ', 0);
        e_int(stride);
    }
}

void o_mul_stride(int idx_e, int idx_prec, int stride) {
    if (stride <= 1) {
        if (idx_prec < 11) { o_ch('('); print_ebuf(idx_e); o_ch(')'); }
        else print_ebuf(idx_e);
    } else {
        if (idx_prec < 12) { o_ch('('); print_ebuf(idx_e); o_ch(')'); }
        else print_ebuf(idx_e);
        o_str(" * ");
        o_int(stride);
    }
}

void iv_push(int v) {
    if (iv_len >= iv_cap) {
        iv_cap = iv_cap * 2;
        iv_buf = grow_i32(iv_buf, iv_len, iv_cap);
    }
    iv_buf[iv_len++] = v;
}

int is_type_tok(int t) {
    if (t == 10 || t == 11) return 1;
    if (t >= 130 && t <= 133) return 1;
    if (t == 136 || t == 137 || t == 138 || t == 139) return 1;
    if (t == 147 || t == 148) return 1;
    return 0;
}

int is_type_start() {
    if (is_type_tok(tok)) return 1;
    if (tok == 3 && find_td(tok_id) >= 0) return 1;
    return 0;
}

int bt_is_fp(int bt) {
    return (bt == 8 || bt == 9) ? 1 : 0;
}

int bt_is_bitint(int bt) {
    return (bt >= 1000) ? 1 : 0;
}

int bt_is_uns(int bt) {
    if (bt >= 2000) return 1;
    if (bt == 3 || bt == 5 || bt == 6) return 1;
    return 0;
}

int bt_bits(int bt) {
    if (bt >= 2000) return bt - 2000;
    if (bt >= 1000) return bt - 1000;
    if (bt == 2 || bt == 3) return 8;
    if (bt == 4 || bt == 5) return 16;
    if (bt == 7) return 0;
    if (bt == 9) return 64;
    return 32;
}

int bt_size(int bt) {
    if (bt == 8) return 4;
    if (bt == 9) return 8;
    int n = bt_bits(bt);
    if (n == 0) return 4;
    if (n <= 8) return 1;
    if (n <= 16) return 2;
    if (n <= 32) return 4;
    return 8;
}

int bt_make_bi(int is_uns, int n) {
    return (is_uns ? 2000 : 1000) + n;
}

int ptr_bt(int p) {
    return (p == 0) ? 0 : (p & 4095);
}

int ptr_depth(int p) {
    return (p == 0) ? 0 : ((p >> 12) + 1);
}

int ptr_add_star(int p, int bt) {
    return (p == 0) ? bt : (p + 4096);
}

int ptr_deref(int p) {
    return (p >= 4096) ? (p - 4096) : 0;
}

int ptr_elem_bytes(int p, int dim, int pta) {
    int esz = (ptr_depth(p) > 1) ? 8 : ((ptr_bt(p) == 7) ? 1 : bt_size(ptr_bt(p)));
    if (dim > 0) {
        int st = ptr_elem_stride(dim, pta);
        return st * esz;
    }
    return esz;
}

int bt_rw_ch(int pk, int bt) {
    if (pk >= 4096) return 'q';
    int eb = (pk != 0) ? (pk & 4095) : bt;
    if (eb == 2) return 'b';
    if (eb == 3) return 'B';
    if (eb == 4) return 'h';
    if (eb == 5) return 'H';
    if (eb == 6) return 'I';
    if (eb == 8) return 'f';
    if (eb == 9) return 'F';
    if (eb >= 1000) {
        int n = bt_bits(eb);
        int u = bt_is_uns(eb);
        if (n <= 8) return u ? 'B' : 'b';
        if (n <= 16) return u ? 'H' : 'h';
        if (n <= 32) return u ? 'I' : 'i';
        return u ? 'Q' : 'q';
    }
    return 'i';
}

void e_addr_add(int base_e, int base_prec, int idx_e, int idx_prec, int step) {
    if (idx_e < 0) {
        ecopy(base_e);
        return;
    }
    ecopy_p(base_e, base_prec, 10);
    e_s4(' ', '+', ' ', 0);
    e_mul_stride(idx_e, idx_prec, step);
}

void o_addr_add(int base_e, int base_prec, int idx_e, int idx_prec, int step) {
    if (idx_e < 0) {
        print_ebuf(base_e);
        return;
    }
    if (base_prec < 10) { o_ch('('); print_ebuf(base_e); o_ch(')'); }
    else print_ebuf(base_e);
    o_str(" + ");
    o_mul_stride(idx_e, idx_prec, step);
}

int rw_ch_shift(int ch) {
    if (ch == 'b' || ch == 'B') return 0;
    if (ch == 'h' || ch == 'H') return 1;
    if (ch == 'q' || ch == 'Q' || ch == 'F') return 3;
    return 2;
}

int rw_ch_size(int ch) {
    if (ch == 'b' || ch == 'B') return 1;
    if (ch == 'h' || ch == 'H') return 2;
    if (ch == 'q' || ch == 'Q' || ch == 'F') return 8;
    return 4;
}

void e_vname(int ch) {
    ech('_'); ech('V');
    if (ch == 'F') ech('d');
    else ech(ch);
}

void o_vname(int ch) {
    o_ch('_'); o_ch('V');
    if (ch == 'F') o_ch('d');
    else o_ch(ch);
}

void e_rd_esc(int name, int ch) {
    if (!opt_no_asan) {
        ech('_'); ech('r'); ech(ch); ech('('); e_py_ident(name); ech(')');
        return;
    }
    if (ch == 'B') {
        ech('_'); ech('M'); ech('['); e_py_ident(name); ech(']');
        return;
    }
    if (ch == 'b') {
        e_s6('_', 'V', 'b', '[', '0', ']'); ech('['); e_py_ident(name); ech(']');
        return;
    }
    e_vname(ch); e_s4('[', '0', ']', '['); e_py_ident(name);
    e_s4(' ', '>', '>', ' '); e_int(rw_ch_shift(ch)); ech(']');
}

void e_rd_addr(int addr_e, int pk, int bt) {
    int ch = bt_rw_ch(pk, bt);
    if (opt_no_asan) {
        if (ch == 'B') {
            ech('_'); ech('M'); ech('['); ecopy(addr_e); ech(']');
            return;
        }
        if (ch == 'b') {
            e_s6('_', 'V', 'b', '[', '0', ']'); ech('['); ecopy(addr_e); ech(']');
            return;
        }
    }
    ech('_'); ech('r'); ech(ch); ech('(');
    ecopy(addr_e);
    ech(')');
}

void e_rd_view(int base_e, int base_prec, int base_var, int base_aligned, int idx_e, int idx_prec, int step, int pk, int bt) {
    int ch = bt_rw_ch(pk, bt);
    if (!opt_no_asan) {
        ech('_'); ech('r'); ech(ch); ech('(');
        e_addr_add(base_e, base_prec, idx_e, idx_prec, step);
        ech(')');
        return;
    }
    if (ch == 'B') {
        ech('_'); ech('M'); ech('[');
        e_addr_add(base_e, base_prec, idx_e, idx_prec, step);
        ech(']');
        return;
    }
    if (ch == 'b') {
        e_s6('_', 'V', 'b', '[', '0', ']'); ech('[');
        e_addr_add(base_e, base_prec, idx_e, idx_prec, step);
        ech(']');
        return;
    }
    int sz = rw_ch_size(ch);
    int sh = rw_ch_shift(ch);
    int mask = sz - 1;
    if (base_aligned && (idx_e < 0 || step == sz)) {
        e_vname(ch); e_s4('[', '0', ']', '[');
        if (idx_e < 0) {
            ecopy_p(base_e, base_prec, 10); e_s4(' ', '>', '>', ' '); e_int(sh);
        } else {
            ech('('); ecopy_p(base_e, base_prec, 10); e_s4(' ', '>', '>', ' '); e_int(sh);
            e_s4(')', ' ', '+', ' '); ecopy_p(idx_e, idx_prec, 10);
        }
        ech(']');
        return;
    }
    if (base_aligned && (step & mask) == 0) {
        e_vname(ch); e_s4('[', '0', ']', '[');
        ech('('); e_addr_add(base_e, base_prec, idx_e, idx_prec, step);
        ech(')'); e_s4(' ', '>', '>', ' '); e_int(sh); ech(']');
        return;
    }
    (void)base_var;
    ech('_'); ech('u'); ech(ch == 'F' ? 'd' : ch); e_s4('(', '_', 'M', ','); ech(' ');
    e_addr_add(base_e, base_prec, idx_e, idx_prec, step);
    e_s4(')', '[', '0', ']');
}

void e_wr_addr(int addr_e, int val_e, int pk, int bt) {
    int ch = bt_rw_ch(pk, bt);
    ech('_'); ech('w'); ech(ch); ech('(');
    ecopy(addr_e);
    ech(','); ech(' ');
    ecopy(val_e);
    ech(')');
}

int f32_intern(int lit_off) {
    int i = 0;
    while (i < n_f32_lit) {
        if (pool_eq(f32_lit_off[i], lit_off)) return i;
        i++;
    }
    if (n_f32_lit >= f32_lit_cap) {
        f32_lit_cap = f32_lit_cap * 2;
        f32_lit_off = grow_i32(f32_lit_off, n_f32_lit, f32_lit_cap);
    }
    int idx = n_f32_lit++;
    f32_lit_off[idx] = lit_off;
    return idx;
}

int f32_intern_cstr(char *s) {
    int start = pool_len;
    int i = 0;
    while (s[i] != 0) { pool_push(s[i] & 255); i++; }
    pool_push(0);
    int idx = f32_intern(start);
    if (f32_lit_off[idx] != start) pool_len = start;
    return idx;
}

void e_f32_const_id(int lit_off) {
    if (opt_float_eval_double) {
        epool(lit_off);
        return;
    }
    if (cur_fn_idx >= 0) {
        int id = f32_intern(lit_off);
        ech('_'); ech('F'); e_int(id);
    } else {
        e_s4('_', 'f', '3', '2'); ech('('); epool(lit_off); ech(')');
    }
}

void o_f32_zero() {
    o_str("0.0");
}

void e_f32_one() {
    e_s4('1', '.', '0', 0);
}

/* C23 6.3.1.1: integer promotions apply to standard types < int, NOT to _BitInt or float/double */
int bt_promote(int bt) {
    if (bt_is_fp(bt)) return bt;
    if (!bt_is_bitint(bt) && bt != 7 && bt_bits(bt) < 32) return 1;
    return bt;
}

/* C23 6.3.1.8: usual arithmetic conversions for float/double and (sign, N) */
int bt_uac(int a, int b) {
    if (a == 9 || b == 9) return 9;
    if (a == 8 || b == 8) return 8;
    a = bt_promote(a);
    b = bt_promote(b);
    if (a == b) return a;
    int na = bt_bits(a);
    int nb = bt_bits(b);
    int ua = bt_is_uns(a);
    int ub = bt_is_uns(b);
    int ba = bt_is_bitint(a);
    if (ua == ub) {
        if (na > nb) return a;
        if (nb > na) return b;
        return (!ba) ? a : b;
    }
    int u_t = ua ? a : b;
    int s_t = ua ? b : a;
    int nu = bt_bits(u_t);
    int ns = bt_bits(s_t);
    int bu = bt_is_bitint(u_t);
    int bs = bt_is_bitint(s_t);
    if (nu > ns || (nu == ns && (!bu || bs))) return u_t;
    if (ns > nu) return s_t;
    /* ns == nu and s_t is standard int while u_t is unsigned _BitInt(32) -> unsigned int */
    return 6;
}

int needs_conv(int src_bt, int dst_bt) {
    if (src_bt == dst_bt) return 0;
    if (bt_is_fp(src_bt) || bt_is_fp(dst_bt)) return 1;
    int sn = bt_bits(src_bt);
    int su = bt_is_uns(src_bt);
    int dn = bt_bits(dst_bt);
    int du = bt_is_uns(dst_bt);
    if (du) {
        if (su && sn <= dn) return 0;
        return 1;
    }
    if (!su && sn <= dn) return 0;
    if (su && sn < dn) return 0;
    return 1;
}

/* Safe 30-bit interval bounds [-1073741824, 1073741823] (zero signed overflow UB in 32-bit C stage0) */
int rng_safe(int x) {
    return (x >= -1073741824 && x <= 1073741823) ? 1 : 0;
}

int bt_has_safe_rng(int bt) {
    if (bt_is_fp(bt)) return 0;
    return (bt != 0 && bt != 7 && bt_bits(bt) <= 30) ? 1 : 0;
}

int bt_rng_lo(int bt) {
    if (bt_is_uns(bt)) return 0;
    int n = bt_bits(bt);
    if (n <= 30) return -(1 << (n - 1));
    return -1073741824;
}

int bt_rng_hi(int bt) {
    int n = bt_bits(bt);
    if (bt_is_uns(bt)) {
        if (n == 30) return 1073741823;
        if (n < 30) return (1 << n) - 1;
        return 1073741823;
    }
    if (n <= 30) return (1 << (n - 1)) - 1;
    return 1073741823;
}

int rng_fits_bt(int lo, int hi, int dst_bt) {
    if (dst_bt == 0 || dst_bt == 7) return 1;
    int dn = bt_bits(dst_bt);
    if (bt_is_uns(dst_bt)) {
        if (lo < 0) return 0;
        if (dn >= 30) return 1;
        return (hi < (1 << dn)) ? 1 : 0;
    }
    if (dn >= 31) return 1;
    int lim = 1 << (dn - 1);
    return (lo >= -lim && hi < lim) ? 1 : 0;
}

int c_asr(int x, int k) {
    if (k <= 0) return x;
    if (x >= 0) return x >> k;
    return -((-x - 1) >> k) - 1;
}

int safe_add_ok(int a, int b) {
    if (b > 0 && a > 1073741823 - b) return 0;
    if (b < 0 && a < -1073741824 - b) return 0;
    return 1;
}

int safe_sub_ok(int a, int b) {
    if (b < 0 && a > 1073741823 + b) return 0;
    if (b > 0 && a < -1073741824 + b) return 0;
    return 1;
}

int rng_mul_ok(int la, int ha, int lb, int hb) {
    if (la < -32767 || ha > 32767 || lb < -32767 || hb > 32767) return 0;
    return 1;
}

int rng_bitor_hi(int m) {
    int p = 1;
    while (p <= m && p < 536870912) p = p * 2;
    if (p <= m) return 1073741823;
    return p - 1;
}

void set_expr_bt_rng(int bt) {
    if (bt_has_safe_rng(bt)) {
        expr_has_rng = 1;
        expr_lo = bt_rng_lo(bt);
        expr_hi = bt_rng_hi(bt);
    } else {
        expr_has_rng = 0;
        expr_lo = 0;
        expr_hi = 0;
    }
}

void e_hex_u32(int v, int pad8) {
    int started = pad8;
    int sh = 28;
    while (sh >= 0) {
        int d = (int)(((unsigned int)v >> sh) & 15u);
        if (d != 0 || started || sh == 0) {
            ech(d < 10 ? ('0' + d) : ('a' + d - 10));
            started = 1;
        }
        sh -= 4;
    }
}

void o_hex_u32(int v, int pad8) {
    int started = pad8;
    int sh = 28;
    while (sh >= 0) {
        int d = (int)(((unsigned int)v >> sh) & 15u);
        if (d != 0 || started || sh == 0) {
            o_ch(d < 10 ? ('0' + d) : ('a' + d - 10));
            started = 1;
        }
        sh -= 4;
    }
}

void e_mask(int n) {
    if (n == 8) { ech('2'); ech('5'); ech('5'); return; }
    if (n == 16) { e_s6('6', '5', '5', '3', '5', 0); return; }
    ech('0'); ech('x');
    if (n <= 32) {
        int m = (n == 32) ? (int)0xffffffffu : (int)((1u << n) - 1u);
        e_hex_u32(m, 0);
    } else {
        int hi = (n == 64) ? (int)0xffffffffu : (int)((1u << (n - 32)) - 1u);
        e_hex_u32(hi, 0);
        e_hex_u32((int)0xffffffffu, 1);
    }
}

void o_mask(int n) {
    if (n == 8) { o_str("255"); return; }
    if (n == 16) { o_str("65535"); return; }
    o_str("0x");
    if (n <= 32) {
        int m = (n == 32) ? (int)0xffffffffu : (int)((1u << n) - 1u);
        o_hex_u32(m, 0);
    } else {
        int hi = (n == 64) ? (int)0xffffffffu : (int)((1u << (n - 32)) - 1u);
        o_hex_u32(hi, 0);
        o_hex_u32((int)0xffffffffu, 1);
    }
}

void e_signbit(int n) {
    if (n == 8) { ech('1'); ech('2'); ech('8'); return; }
    if (n == 16) { e_s6('3', '2', '7', '6', '8', 0); return; }
    ech('0'); ech('x');
    if (n <= 32) {
        int sb = (int)(1u << (n - 1));
        e_hex_u32(sb, 0);
    } else {
        int hi = (int)(1u << (n - 33));
        e_hex_u32(hi, 0);
        e_hex_u32(0, 1);
    }
}

void o_signbit(int n) {
    if (n == 8) { o_str("128"); return; }
    if (n == 16) { o_str("32768"); return; }
    o_str("0x");
    if (n <= 32) {
        int sb = (int)(1u << (n - 1));
        o_hex_u32(sb, 0);
    } else {
        int hi = (int)(1u << (n - 33));
        o_hex_u32(hi, 0);
        o_hex_u32(0, 1);
    }
}

/* Emit wrapped expression in ebuf, updating expr_prec (inline vs --no-inline) */
void e_wrap_bt(int a, int aprec, int dst_bt) {
    int n = bt_bits(dst_bt);
    if (bt_is_uns(dst_bt)) {
        if (dst_bt == 6) {
            e_s4('_', 'u', '3', '2'); ech('('); ecopy(a); ech(')');
            expr_prec = 100;
        } else if (opt_no_inline) {
            e_s4('_', 'w', 'u', '('); ecopy(a); ech(','); ech(' '); e_mask(n); ech(')');
            expr_prec = 100;
        } else {
            ecopy_p(a, aprec, 8);
            e_s4(' ', '&', ' ', 0);
            e_mask(n);
            expr_prec = 8;
        }
    } else {
        if (dst_bt == 1) {
            e_s4('_', 'i', '3', '2'); ech('('); ecopy(a); ech(')');
            expr_prec = 100;
        } else if (dst_bt == 2 && opt_no_inline) {
            e_s4('_', 'i', '8', '('); ecopy(a); ech(')');
            expr_prec = 100;
        } else if (opt_no_inline) {
            e_s4('_', 'w', 's', '('); ecopy(a); ech(','); ech(' '); e_mask(n);
            ech(','); ech(' '); e_signbit(n); ech(')');
            expr_prec = 100;
        } else {
            ech('(');
            ecopy_p(a, aprec, 8);
            e_s4(' ', '&', ' ', 0);
            e_mask(n);
            e_s4(' ', '^', ' ', 0);
            e_signbit(n);
            e_s4(')', ' ', '-', ' ');
            e_signbit(n);
            expr_prec = 10;
        }
    }
}

void o_wrap_bt(int a, int aprec, int dst_bt) {
    int n = bt_bits(dst_bt);
    if (bt_is_uns(dst_bt)) {
        if (dst_bt == 6) {
            o_str("_u32("); print_ebuf(a); o_ch(')');
        } else if (opt_no_inline) {
            o_str("_wu("); print_ebuf(a); o_str(", "); o_mask(n); o_ch(')');
        } else {
            if (aprec < 8) { o_ch('('); print_ebuf(a); o_ch(')'); }
            else print_ebuf(a);
            o_str(" & "); o_mask(n);
        }
    } else {
        if (dst_bt == 1) {
            o_str("_i32("); print_ebuf(a); o_ch(')');
        } else if (dst_bt == 2) {
            o_str("_i8("); print_ebuf(a); o_ch(')');
        } else if (opt_no_inline) {
            o_str("_ws("); print_ebuf(a); o_str(", "); o_mask(n); o_str(", "); o_signbit(n); o_ch(')');
        } else {
            o_ch('(');
            if (aprec < 8) { o_ch('('); print_ebuf(a); o_ch(')'); }
            else print_ebuf(a);
            o_str(" & "); o_mask(n);
            o_str(" ^ "); o_signbit(n);
            o_str(") - "); o_signbit(n);
        }
    }
}

/* Materialize a dirty unsigned (u, N) expression into [0, 2^N) */
int e_mat(int e, int prec, int bt, int dirty) {
    if (!dirty) {
        expr_prec = prec;
        return e;
    }
    int s = epos;
    e_wrap_bt(e, prec, bt);
    eend();
    return s;
}

int e_mat_cur(int e) {
    if (!expr_dirty) return e;
    int s = e_mat(e, expr_prec, expr_bt, 1);
    expr_dirty = 0;
    expr_dmul = 0;
    if (!expr_has_rng && bt_has_safe_rng(expr_bt)) set_expr_bt_rng(expr_bt);
    else if (expr_has_rng && !rng_fits_bt(expr_lo, expr_hi, expr_bt)) set_expr_bt_rng(expr_bt);
    return s;
}

/* Emit expression converted to dst_bt in ebuf (handles dirty unsigned & [lo, hi] range elimination) */
int e_conv_to(int e, int prec, int src_bt, int src_dirty, int src_hr, int src_lo, int src_hi, int dst_bt) {
    if (dst_bt == 0 || dst_bt == 7) {
        int r = e_mat(e, prec, src_bt, src_dirty);
        return r;
    }
    if (bt_is_fp(src_bt) || bt_is_fp(dst_bt)) {
        if (src_dirty) { e = e_mat(e, prec, src_bt, 1); prec = expr_prec; }
        if (src_bt == dst_bt) { expr_prec = prec; return e; }
        if (dst_bt == 8) {
            has_float = 1; has_fp = 1;
            if (opt_float_eval_double) {
                if (src_bt == 9) { expr_prec = prec; return e; }
                int s = epos;
                e_s6('_', 'f', 'l', 'o', 'a', 't'); e_s4('_', 't', '(', 0);
                ecopy(e); ech(')'); eend();
                expr_prec = 100;
                return s;
            }
            int s = epos;
            e_s4('_', 'f', '3', '2'); ech('(');
            ecopy(e); ech(')'); eend();
            expr_prec = 100;
            return s;
        }
        if (dst_bt == 9) {
            has_fp = 1;
            if (src_bt == 8) { expr_prec = prec; return e; }
            int s = epos;
            e_s6('_', 'f', 'l', 'o', 'a', 't'); e_s4('_', 't', '(', 0);
            ecopy(e); ech(')'); eend();
            expr_prec = 100;
            return s;
        }
        int ti = epos;
        e_s4('_', 'i', 'n', 't'); ech('('); ecopy(e); ech(')'); eend();
        if (dst_bt == 1 && !opt_trap) { expr_prec = 100; return ti; }
        int s = epos;
        if (dst_bt == 1 && opt_trap) {
            e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); ecopy(ti); ech(')');
        } else {
            e_wrap_bt(ti, 100, dst_bt);
        }
        eend();
        expr_prec = 100;
        return s;
    }
    if (src_dirty) {
        int dn_ = bt_bits(dst_bt); int sn_ = bt_bits(src_bt);
        if (dn_ <= sn_) {
            int s = epos;
            e_wrap_bt(e, prec, dst_bt);
            eend();
            return s;
        }
        e = e_mat(e, prec, src_bt, 1);
        prec = expr_prec;
        src_dirty = 0;
        if (bt_has_safe_rng(src_bt)) { src_hr = 1; src_lo = bt_rng_lo(src_bt); src_hi = bt_rng_hi(src_bt); }
        else src_hr = 0;
    }
    if (needs_conv(src_bt, dst_bt) && !(src_hr && rng_fits_bt(src_lo, src_hi, dst_bt))) {
        int s = epos;
        e_wrap_bt(e, prec, dst_bt);
        eend();
        return s;
    }
    expr_prec = prec;
    return e;
}

void o_conv_to(int e, int prec, int src_bt, int src_dirty, int src_hr, int src_lo, int src_hi, int dst_bt) {
    if (dst_bt == 0 || dst_bt == 7) {
        if (src_dirty) o_wrap_bt(e, prec, src_bt);
        else print_ebuf(e);
        return;
    }
    if (bt_is_fp(src_bt) || bt_is_fp(dst_bt)) {
        int ce = e_conv_to(e, prec, src_bt, src_dirty, src_hr, src_lo, src_hi, dst_bt);
        print_ebuf(ce);
        return;
    }
    if (src_dirty) {
        int dn_ = bt_bits(dst_bt); int sn_ = bt_bits(src_bt);
        if (dn_ <= sn_) {
            o_wrap_bt(e, prec, dst_bt);
            return;
        }
        e = e_mat(e, prec, src_bt, 1);
        prec = expr_prec;
        if (bt_has_safe_rng(src_bt)) { src_hr = 1; src_lo = bt_rng_lo(src_bt); src_hi = bt_rng_hi(src_bt); }
        else src_hr = 0;
    }
    if (needs_conv(src_bt, dst_bt) && !(src_hr && rng_fits_bt(src_lo, src_hi, dst_bt))) {
        o_wrap_bt(e, prec, dst_bt);
    } else {
        print_ebuf(e);
    }
}

void o_wr_view_stmt(int base_e, int base_prec, int base_var, int base_aligned, int idx_e, int idx_prec, int step, int pk, int dpk, int rhs, int rprec, int rbt, int rdir, int rhr, int rlo, int rhi) {
    int ch = bt_rw_ch(pk, 1);
    if (!opt_no_asan) {
        o_ch('_'); o_ch('w'); o_ch(ch); o_ch('(');
        o_addr_add(base_e, base_prec, idx_e, idx_prec, step);
        o_str(", ");
        if (dpk != 0) { rhs = e_mat(rhs, rprec, rbt, rdir); print_ebuf(rhs); }
        else o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk));
        o_ch(')');
        return;
    }
    if (ch == 'B' || ch == 'b') {
        if (ch == 'B') o_str("_M[");
        else o_str("_Vb[0][");
        o_addr_add(base_e, base_prec, idx_e, idx_prec, step);
        o_str("] = ");
        if (dpk != 0) { rhs = e_mat(rhs, rprec, rbt, rdir); print_ebuf(rhs); }
        else o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk));
        return;
    }
    int sz = rw_ch_size(ch);
    int sh = rw_ch_shift(ch);
    int mask = sz - 1;
    int need_mask64 = (ch == 'Q' || (ch == 'q' && dpk == 0)) ? 1 : 0;
    int wch = need_mask64 ? 'Q' : ch;
    if (base_aligned && (idx_e < 0 || step == sz || (step & mask) == 0)) {
        o_vname(wch); o_str("[0][");
        if (idx_e < 0) {
            if (base_prec < 10) { o_ch('('); print_ebuf(base_e); o_ch(')'); }
            else print_ebuf(base_e);
            o_str(" >> "); o_int(sh);
        } else if (step == sz) {
            o_ch('(');
            if (base_prec < 10) { o_ch('('); print_ebuf(base_e); o_ch(')'); }
            else print_ebuf(base_e);
            o_str(" >> "); o_int(sh); o_str(") + ");
            if (idx_prec < 10) { o_ch('('); print_ebuf(idx_e); o_ch(')'); }
            else print_ebuf(idx_e);
        } else {
            o_ch('('); o_addr_add(base_e, base_prec, idx_e, idx_prec, step);
            o_str(") >> "); o_int(sh);
        }
        o_str("] = ");
        if (need_mask64) o_ch('(');
        if (dpk != 0) { rhs = e_mat(rhs, rprec, rbt, rdir); print_ebuf(rhs); }
        else o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk));
        if (need_mask64) o_str(") & 18446744073709551615");
        return;
    }
    (void)base_var;
    o_ch('_'); o_ch('p'); o_ch(wch == 'F' ? 'd' : wch); o_str("(_M, ");
    o_addr_add(base_e, base_prec, idx_e, idx_prec, step);
    o_str(", ");
    if (need_mask64) o_ch('(');
    if (dpk != 0) { rhs = e_mat(rhs, rprec, rbt, rdir); print_ebuf(rhs); }
    else o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk));
    if (need_mask64) o_str(") & 18446744073709551615");
    o_ch(')');
}

/* Unified memory ++/-- emitter (postfix is_pre=0, prefix is_pre=1), wrapping by (sign, N) */
int e_mem_inc(int arr_off, int idx_off, int idx_prec, int pk, int is_inc, int is_pre) {
    int dpk = ptr_deref(pk);
    int ch = bt_rw_ch(pk, 1);
    int step_e = ptr_elem_bytes(pk, 0, 0);
    int addr_e = arr_off;
    if (idx_off >= 0) {
        addr_e = epos;
        e_addr_add(arr_off, 100, idx_off, idx_prec, step_e);
        eend();
    }
    if (dpk != 0) {
        int pstep = ptr_elem_bytes(dpk, 0, 0);
        int s = epos;
        if (is_pre) e_s6('_', 'm', 'p', 'r', 'e', '(');
        else e_s6('_', 'm', 'i', 'n', 'c', '(');
        ech('_'); ech('r'); ech(ch); ech(','); ech(' ');
        ech('_'); ech('w'); ech(ch); ech(','); ech(' ');
        ecopy(addr_e); ech(','); ech(' ');
        if (!is_inc) ech('-');
        e_int(pstep); ech(')');
        eend();
        expr_is_ptr = dpk; expr_dim = 0; expr_pta = 0;
        expr_bt = 1; expr_sz = 8; expr_prec = 100;
        expr_nonneg = 0; expr_is_const = 0;
        expr_dirty = 0; expr_dmul = 0; expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
        expr_is_var = 0;
        return s;
    }
    int ebt = ptr_bt(pk);
    if (ebt == 0 || ebt == 7) ebt = 1;
    if (bt_is_fp(ebt)) {
        int s = epos;
        if (is_pre) {
            if (ebt == 8 && !opt_float_eval_double) { e_s6('_', 'm', 'p', 'r', 'e', '_'); e_s4('f', '(', 0, 0); }
            else e_s6('_', 'm', 'p', 'r', 'e', '(');
        } else e_s6('_', 'm', 'i', 'n', 'c', '(');
        ech('_'); ech('r'); ech(ch); ech(','); ech(' ');
        ech('_'); ech('w'); ech(ch); ech(','); ech(' ');
        ecopy(addr_e); ech(','); ech(' ');
        if (!is_inc) ech('-');
        e_s4('1', '.', '0', 0);
        ech(')');
        eend();
        expr_is_ptr = 0; expr_dim = 0; expr_pta = 0;
        expr_bt = ebt; expr_sz = bt_size(ebt);
        expr_prec = 100; expr_nonneg = 0; expr_is_const = 0;
        expr_dirty = 0; expr_dmul = 0; expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
        expr_is_var = 0;
        return s;
    }
    int eu = bt_is_uns(ebt);
    int en = bt_bits(ebt);
    int s = epos;
    if (opt_trap && !eu) {
        if (is_pre) e_s6('_', 'm', 'p', 'r', 'e', '_');
        else e_s6('_', 'm', 'i', 'n', 'c', '_');
        ech('t'); ech('(');
        ech('_'); ech('r'); ech(ch); ech(','); ech(' ');
        ech('_'); ech('w'); ech(ch); ech(','); ech(' ');
        ecopy(addr_e); ech(','); ech(' ');
        if (is_inc) ech('1'); else { ech('-'); ech('1'); }
        ech(','); ech(' '); e_int(en); ech(')');
    } else if (eu) {
        if (is_pre) e_s6('_', 'm', 'p', 'r', 'e', '_');
        else e_s6('_', 'm', 'i', 'n', 'c', '_');
        ech('u'); ech('(');
        ech('_'); ech('r'); ech(ch); ech(','); ech(' ');
        ech('_'); ech('w'); ech(ch); ech(','); ech(' ');
        ecopy(addr_e); ech(','); ech(' ');
        if (is_inc) ech('1'); else { ech('-'); ech('1'); }
        ech(','); ech(' '); e_mask(en); ech(')');
    } else if (ebt != 1) {
        if (is_pre) e_s6('_', 'm', 'p', 'r', 'e', '_');
        else e_s6('_', 'm', 'i', 'n', 'c', '_');
        ech('s'); ech('(');
        ech('_'); ech('r'); ech(ch); ech(','); ech(' ');
        ech('_'); ech('w'); ech(ch); ech(','); ech(' ');
        ecopy(addr_e); ech(','); ech(' ');
        if (is_inc) ech('1'); else { ech('-'); ech('1'); }
        ech(','); ech(' '); e_mask(en);
        ech(','); ech(' '); e_signbit(en); ech(')');
    } else {
        if (is_pre) e_s6('_', 'm', 'p', 'r', 'e', '(');
        else e_s6('_', 'm', 'i', 'n', 'c', '(');
        ech('_'); ech('r'); ech(ch); ech(','); ech(' ');
        ech('_'); ech('w'); ech(ch); ech(','); ech(' ');
        ecopy(addr_e); ech(','); ech(' ');
        if (is_inc) ech('1'); else { ech('-'); ech('1'); }
        ech(')');
    }
    eend();
    expr_is_ptr = 0;
    expr_dim = 0; expr_pta = 0;
    expr_bt = ebt;
    expr_sz = bt_size(ebt);
    expr_prec = 100;
    expr_nonneg = eu;
    expr_is_const = 0;
    expr_dirty = 0; expr_dmul = 0;
    set_expr_bt_rng(ebt);
    expr_is_var = 0;
    return s;
}

/* Unified memory compound assignment emitter: arr[idx] op= rhs or (*ptr) op= rhs (idx_off < 0).
   Evaluates address once via walrus temp if non-trivial, wraps result by (sign, N). */
int e_mem_aug(int arr_off, int arr_var, int idx_off, int idx_prec, int pk, int op, int rhs, int rbt, int rprec) {
    int dpk = ptr_deref(pk);
    int ch = bt_rw_ch(pk, 1);
    int step_e = ptr_elem_bytes(pk, 0, 0);
    int addr_e = arr_off;
    int bind_a = 0;
    if (idx_off >= 0) {
        addr_e = epos;
        e_addr_add(arr_off, 100, idx_off, idx_prec, step_e);
        eend();
        bind_a = 1;
    } else if (!arr_var) {
        bind_a = 1;
    }
    int uid = inl_uid++;
    int a_ref = addr_e;
    if (bind_a) {
        a_ref = epos;
        ech('_'); ech('a'); e_int(uid);
        eend();
    }
    int old_e = epos;
    ech('_'); ech('r'); ech(ch); ech('('); ecopy(a_ref); ech(')');
    eend();

    if (dpk != 0) {
        int pstep = ptr_elem_bytes(dpk, 0, 0);
        int val_e = epos;
        ecopy(old_e);
        if (op == 30) e_s4(' ', '+', ' ', 0);
        else e_s4(' ', '-', ' ', 0);
        e_mul_stride(rhs, rprec, pstep);
        eend();
        int s = epos;
        if (bind_a) {
            ech('('); ech('('); ecopy(a_ref); e_s4(' ', ':', '=', ' '); ecopy(addr_e); e_s4(')', ',', ' ', 0);
        }
        ech('_'); ech('w'); ech(ch); ech('('); ecopy(a_ref); ech(','); ech(' '); ecopy(val_e); ech(')');
        if (bind_a) e_s6(')', '[', '-', '1', ']', 0);
        eend();
        expr_is_ptr = dpk; expr_dim = 0; expr_pta = 0;
        expr_bt = 1; expr_sz = 8; expr_prec = 100;
        expr_nonneg = 0; expr_is_const = 0;
        expr_dirty = 0; expr_dmul = 0; expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
        expr_is_var = 0;
        return s;
    }

    int ebt = ptr_bt(pk);
    if (ebt == 0 || ebt == 7) ebt = 1;
    int eu = bt_is_uns(ebt);
    int en = bt_bits(ebt);
    int ubt = bt_uac(ebt, rbt);
    int do_t = (opt_trap && !eu) ? 1 : 0;

    if (bt_is_fp(ubt)) {
        int oe = e_conv_to(old_e, 100, ebt, 0, 0, 0, 0, ubt); int oprec = expr_prec;
        int re = e_conv_to(rhs, rprec, rbt, 0, 0, 0, 0, ubt); int rrprec = expr_prec;
        int raw_e = epos;
        int raw_prec = 100;
        int w32 = (ubt == 8 && !opt_float_eval_double && ebt != 8) ? 1 : 0;
        if (op == 30) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(oe, oprec, 10); e_s4(' ', '+', ' ', 0); ecopy_p(re, rrprec, 11); if (w32) { ech(')'); raw_prec = 100; } else raw_prec = 10; }
        else if (op == 31) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(oe, oprec, 10); e_s4(' ', '-', ' ', 0); ecopy_p(re, rrprec, 11); if (w32) { ech(')'); raw_prec = 100; } else raw_prec = 10; }
        else if (op == 32) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(oe, oprec, 11); e_s4(' ', '*', ' ', 0); ecopy_p(re, rrprec, 12); if (w32) { ech(')'); raw_prec = 100; } else raw_prec = 11; }
        else if (op == 33) {
            if (ubt == 9 || opt_float_eval_double) {
                e_s6('_', 'f', 'd', 'i', 'v', '('); ecopy(oe); ech(','); ech(' '); ecopy(re); ech(')'); raw_prec = 100;
            } else {
                e_s6('_', 'f', 'd', 'i', 'v', '3'); e_s4('2', '(', 0, 0); ecopy(oe); ech(','); ech(' '); ecopy(re); ech(')'); raw_prec = 100;
            }
        }
        eend();
        int val_e = e_conv_to(raw_e, raw_prec, ubt, 0, 0, 0, 0, ebt);
        int s = epos;
        if (bind_a) {
            ech('('); ech('('); ecopy(a_ref); e_s4(' ', ':', '=', ' '); ecopy(addr_e); e_s4(')', ',', ' ', 0);
        }
        ech('_'); ech('w'); ech(ch); ech('('); ecopy(a_ref); ech(','); ech(' '); ecopy(val_e); ech(')');
        if (bind_a) e_s6(')', '[', '-', '1', ']', 0);
        eend();
        expr_is_ptr = 0; expr_dim = 0; expr_pta = 0;
        expr_bt = ebt; expr_sz = bt_size(ebt);
        expr_prec = 100; expr_nonneg = bt_is_uns(ebt); expr_is_const = 0;
        expr_dirty = 0; expr_dmul = 0; expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
        expr_is_var = 0;
        return s;
    }

    int raw_e = epos;
    int raw_prec = 100;
    if (op == 30) {
        if (do_t && !needs_conv(ubt, ebt)) {
            if (en == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
            else { e_s6('_', 'c', 'h', 'k', 's', '('); }
            ecopy(old_e); e_s4(' ', '+', ' ', 0); ecopy_p(rhs, rprec, 11);
            if (en != 32) { ech(','); ech(' '); e_int(en); }
            ech(')'); raw_prec = 100;
        } else {
            ecopy(old_e); e_s4(' ', '+', ' ', 0); ecopy_p(rhs, rprec, 11); raw_prec = 11;
        }
    } else if (op == 31) {
        if (do_t && !needs_conv(ubt, ebt)) {
            if (en == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
            else { e_s6('_', 'c', 'h', 'k', 's', '('); }
            ecopy(old_e); e_s4(' ', '-', ' ', 0); ecopy_p(rhs, rprec, 11);
            if (en != 32) { ech(','); ech(' '); e_int(en); }
            ech(')'); raw_prec = 100;
        } else {
            ecopy(old_e); e_s4(' ', '-', ' ', 0); ecopy_p(rhs, rprec, 11); raw_prec = 11;
        }
    } else if (op == 32) {
        if (do_t && !needs_conv(ubt, ebt)) {
            if (en == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
            else { e_s6('_', 'c', 'h', 'k', 's', '('); }
            ecopy(old_e); e_s4(' ', '*', ' ', 0); ecopy_p(rhs, rprec, 12);
            if (en != 32) { ech(','); ech(' '); e_int(en); }
            ech(')'); raw_prec = 100;
        } else {
            ecopy(old_e); e_s4(' ', '*', ' ', 0); ecopy_p(rhs, rprec, 12); raw_prec = 12;
        }
    } else if (op == 33) {
        if (do_t) { if (en == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); } else { e_s6('_', 'c', 'h', 'k', 's', '('); } }
        e_s6('_', 'c', 'd', 'i', 'v', '('); ecopy(old_e); ech(','); ech(' '); ecopy(rhs); ech(')');
        if (do_t) { if (en != 32) { ech(','); ech(' '); e_int(en); } ech(')'); }
        raw_prec = 100;
    } else if (op == 34) {
        e_s6('_', 'c', 'm', 'o', 'd', '('); ecopy(old_e); ech(','); ech(' '); ecopy(rhs); ech(')');
        raw_prec = 100;
    } else if (op == 35) {
        if (eu && opt_trap) {
            e_s6('_', 's', 'h', 'l', 'u', '('); ecopy(old_e); ech(','); ech(' '); ecopy(rhs); ech(','); ech(' '); e_int(en); ech(')');
            raw_prec = 100;
        } else if (do_t) {
            if (en == 32) { e_s6('_', 's', 'h', 'l', '3', '2'); ech('('); }
            else { e_s6('_', 's', 'h', 'l', 's', '('); }
            ecopy(old_e); ech(','); ech(' '); ecopy(rhs);
            if (en != 32) { ech(','); ech(' '); e_int(en); }
            ech(')'); raw_prec = 100;
        } else {
            ecopy(old_e); e_s4(' ', '<', '<', ' '); ecopy_p(rhs, rprec, 10); raw_prec = 10;
        }
    } else if (op == 36) {
        if (eu && opt_trap) {
            e_s6('_', 's', 'h', 'r', 'u', '('); ecopy(old_e); ech(','); ech(' '); ecopy(rhs); ech(','); ech(' '); e_int(en); ech(')');
            raw_prec = 100;
        } else if (do_t) {
            if (en == 32) { e_s6('_', 's', 'h', 'r', '3', '2'); ech('('); }
            else { e_s6('_', 's', 'h', 'r', 's', '('); }
            ecopy(old_e); ech(','); ech(' '); ecopy(rhs);
            if (en != 32) { ech(','); ech(' '); e_int(en); }
            ech(')'); raw_prec = 100;
        } else {
            ecopy(old_e); e_s4(' ', '>', '>', ' '); ecopy_p(rhs, rprec, 10); raw_prec = 10;
        }
    } else if (op == 141) {
        ecopy(old_e); e_s4(' ', '&', ' ', 0); ecopy_p(rhs, rprec, 8); raw_prec = 8;
    } else if (op == 142) {
        ecopy(old_e); e_s4(' ', '|', ' ', 0); ecopy_p(rhs, rprec, 6); raw_prec = 6;
    } else {
        ecopy(old_e); e_s4(' ', '^', ' ', 0); ecopy_p(rhs, rprec, 7); raw_prec = 7;
    }
    eend();

    int need_w = 0;
    if (eu) {
        if (op == 30 || op == 31 || op == 32 || op == 35 || op == 142 || op == 143 || needs_conv(ubt, ebt)) need_w = 1;
    } else if (ebt != 1 || needs_conv(ubt, ebt)) {
        if (!do_t || needs_conv(ubt, ebt)) need_w = 1;
    }

    int val_e = raw_e;
    if (need_w) {
        val_e = epos;
        e_wrap_bt(raw_e, raw_prec, ebt);
        eend();
    }

    int s = epos;
    if (bind_a) {
        ech('('); ech('('); ecopy(a_ref); e_s4(' ', ':', '=', ' '); ecopy(addr_e); e_s4(')', ',', ' ', 0);
    }
    ech('_'); ech('w'); ech(ch); ech('('); ecopy(a_ref); ech(','); ech(' '); ecopy(val_e); ech(')');
    if (bind_a) {
        e_s6(')', '[', '-', '1', ']', 0);
    }
    eend();
    expr_is_ptr = 0;
    expr_dim = 0; expr_pta = 0;
    expr_bt = ebt;
    expr_sz = bt_size(ebt);
    expr_prec = 100;
    expr_nonneg = eu;
    expr_is_const = 0;
    expr_dirty = 0; expr_dmul = 0;
    set_expr_bt_rng(ebt);
    expr_is_var = 0;
    return s;
}

int parse_base_type() {
    last_decl_stat = 0;
    last_td_ptr = 0;
    last_td_dim = 0;
    last_td_pta = 0;
    int is_uns = 0;
    int has_spec = 0;
    int kind = 0; /* 0=int, 1=char, 2=short, 3=void, 4=_BitInt, 5=typedef */
    int l_cnt = 0;
    int bi_w = 0;
    int td_res_bt = 1;
    while (is_type_tok(tok) || (!has_spec && tok == 3 && find_td(tok_id) >= 0)) {
        if (tok == 3) {
            int tdi = find_td(tok_id);
            td_res_bt = td_bt[tdi];
            last_td_ptr = td_ptr[tdi];
            last_td_dim = td_dim[tdi];
            last_td_pta = td_pta[tdi];
            kind = 5;
            has_spec = 1;
            next_tok();
            continue;
        }
        if (tok == 132) { is_uns = 1; has_spec = 1; }
        else if (tok == 133) has_spec = 1;
        else if (tok == 10) has_spec = 1;
        else if (tok == 136) last_decl_stat = 1;
        else if (tok == 130) { kind = 1; has_spec = 1; }
        else if (tok == 131) { kind = 2; has_spec = 1; }
        else if (tok == 11) { kind = 3; has_spec = 1; }
        else if (tok == 147) { kind = 6; has_spec = 1; has_float = 1; has_fp = 1; }
        else if (tok == 148) { kind = 7; has_spec = 1; has_fp = 1; }
        else if (tok == 138) { l_cnt++; has_spec = 1; }
        else if (tok == 139) {
            kind = 4;
            has_spec = 1;
            next_tok();
            expect('(');
            bi_w = pc_bor();
            expect(')');
            continue;
        }
        next_tok();
    }
    if (kind == 5) return td_res_bt;
    if (l_cnt > 2) {
        err_loc();
        fprintf(stderr, "too many 'long' specifiers\n");
        err_count++;
    }
    if (kind == 4) {
        if (!is_uns && bi_w < 2) {
            err_loc();
            fprintf(stderr, "signed _BitInt must have a bit size of at least 2\n");
            err_count++;
            bi_w = 2;
        } else if (is_uns && bi_w < 1) {
            err_loc();
            fprintf(stderr, "unsigned _BitInt must have a bit size of at least 1\n");
            err_count++;
            bi_w = 1;
        } else if (bi_w > 64) {
            err_loc();
            fprintf(stderr, "_BitInt width %d exceeds BITINT_MAXWIDTH (64)\n", bi_w);
            err_count++;
            bi_w = 64;
        }
        return bt_make_bi(is_uns, bi_w);
    }
    if (kind == 6) return 8;
    if (kind == 7) return 9;
    if (kind == 3) return 7;
    if (kind == 1) return is_uns ? 3 : 2;
    if (kind == 2) return is_uns ? 5 : 4;
    if (l_cnt > 0) return is_uns ? 2064 : 1064;
    return is_uns ? 6 : 1;
}

void check_unsigned_scalar(int name, int bt, int pk, int arr_n) {
    (void)name; (void)bt; (void)pk; (void)arr_n;
}

void e_fmt_tok(int bt) {
    if (bt == 8) { ech('\''); ech('f'); ech('\''); return; }
    if (bt == 9) { ech('\''); ech('d'); ech('\''); return; }
    int n = bt_bits(bt);
    int u = bt_is_uns(bt);
    if (n <= 8) { ech('\''); ech(u ? 'B' : 'b'); ech('\''); }
    else if (n <= 16) { ech('\''); ech(u ? 'H' : 'h'); ech('\''); }
    else if (n <= 32) { if (u) e_s4('_', 'U', '3', '2'); else e_s4('_', 'I', '3', '2'); }
    else { ech('\''); ech(u ? 'Q' : 'q'); ech('\''); }
}

void print_fmt_tok(int bt) {
    if (bt == 8) { o_str("'f'"); return; }
    if (bt == 9) { o_str("'d'"); return; }
    int n = bt_bits(bt);
    int u = bt_is_uns(bt);
    if (n <= 8) o_str(u ? "'B'" : "'b'");
    else if (n <= 16) o_str(u ? "'H'" : "'h'");
    else if (n <= 32) o_str(u ? "_U32" : "_I32");
    else o_str(u ? "'Q'" : "'q'");
}

/* --- Symbol Table Helpers --- */
int find_loc(int name_off) {
    int i = n_loc - 1;
    while (i >= 0) {
        if (loc_name[i] == name_off) return i;
        i--;
    }
    return -1;
}

int find_glb(int name_off) {
    int i = glb_hhead[id_bucket(name_off)];
    while (i >= 0) {
        if (glb_name[i] == name_off) return i;
        i = glb_hnext[i];
    }
    return -1;
}

int is_seen_loc(int name_off) {
    int i = 0;
    while (i < n_seen_loc) {
        if (seen_loc[i] == name_off) return 1;
        i++;
    }
    return 0;
}

void note_seen_loc(int name_off) {
    if (is_seen_loc(name_off)) return;
    if (n_seen_loc >= seen_loc_cap) {
        seen_loc_cap = seen_loc_cap * 2;
        seen_loc = grow_i32(seen_loc, n_seen_loc, seen_loc_cap);
    }
    seen_loc[n_seen_loc++] = name_off;
}

int make_renamed_ident(int name_off) {
    loc_uid++;
    int start = pool_len;
    pool_push('_');
    pool_push('L');
    int u = loc_uid;
    int digs[12];
    int nd = 0;
    while (u > 0) { digs[nd++] = '0' + (u % 10); u = u / 10; }
    while (nd > 0) { nd--; pool_push(digs[nd]); }
    pool_push('_');
    int k = 0;
    while (pool[name_off + k] != 0) {
        int ch = pool[name_off + k];
        pool_push(ch);
        k++;
    }
    pool_push(0);
    return start;
}

int make_static_ident(int name_off) {
    stat_loc_uid++;
    int start = pool_len;
    pool_push('_');
    pool_push('S');
    int u = stat_loc_uid;
    int digs[12];
    int nd = 0;
    while (u > 0) { digs[nd++] = '0' + (u % 10); u = u / 10; }
    while (nd > 0) { nd--; pool_push(digs[nd]); }
    pool_push('_');
    int k = 0;
    while (pool[name_off + k] != 0) {
        int ch = pool[name_off + k];
        pool_push(ch);
        k++;
    }
    pool_push(0);
    return start;
}

void sl_ch(int c) {
    if (sl_len >= sl_cap) {
        sl_cap = sl_cap * 2;
        sl_buf = grow_u8(sl_buf, sl_len, sl_cap);
    }
    sl_buf[sl_len++] = c & 255;
}

void sl_str(char *st) {
    int i = 0;
    while (st[i] != 0) { sl_ch(st[i] & 255); i++; }
}

void sl_int(int v) {
    if (v < 0) { sl_ch('-'); v = -v; }
    if (v == 0) { sl_ch('0'); return; }
    int d[12]; int nd = 0;
    while (v > 0) { d[nd++] = '0' + (v % 10); v = v / 10; }
    while (nd > 0) { nd--; sl_ch(d[nd]); }
}

void sl_pool(int off) {
    int i = 0;
    while (pool[off + i] != 0) { sl_ch(pool[off + i]); i++; }
}

void sl_ebuf(int off) {
    int i = 0;
    while (ebuf[off + i] != 0) { sl_ch(ebuf[off + i]); i++; }
}

void sl_fmt_tok(int bt) {
    if (bt == 8) { sl_str("'f'"); return; }
    if (bt == 9) { sl_str("'d'"); return; }
    int n = bt_bits(bt);
    int u = bt_is_uns(bt);
    if (n <= 8) sl_str(u ? "'B'" : "'b'");
    else if (n <= 16) sl_str(u ? "'H'" : "'h'");
    else if (n <= 32) sl_str(u ? "_U32" : "_I32");
    else sl_str(u ? "'Q'" : "'q'");
}

void add_loc_ex(int name_off, int is_ptr, int bt, int arr_n, int is_esc, int is_param) {
    int py_off = -1;
    if (!is_param) {
        int need_ren = 0;
        if (find_loc(name_off) >= 0) need_ren = 1;
        else if (find_glb(name_off) >= 0 || find_ext(name_off) >= 0) need_ren = 1;
        else if (find_fn(name_off) >= 0) need_ren = 1;
        else if (block_depth > 1 && is_seen_loc(name_off)) need_ren = 1;
        if (need_ren) py_off = make_renamed_ident(name_off);
    }
    note_seen_loc(name_off);
    if (n_loc >= loc_cap) {
        loc_cap = loc_cap * 2;
        loc_name = grow_i32(loc_name, n_loc, loc_cap);
        loc_ptr = grow_i32(loc_ptr, n_loc, loc_cap);
        loc_bt = grow_i32(loc_bt, n_loc, loc_cap);
        loc_arr = grow_i32(loc_arr, n_loc, loc_cap);
        loc_parr = grow_i32(loc_parr, n_loc, loc_cap);
        loc_dim = grow_i32(loc_dim, n_loc, loc_cap);
        loc_pta = grow_i32(loc_pta, n_loc, loc_cap);
        loc_esc = grow_i32(loc_esc, n_loc, loc_cap);
        loc_py = grow_i32(loc_py, n_loc, loc_cap);
        loc_has_rng = grow_i32(loc_has_rng, n_loc, loc_cap);
        loc_rlo = grow_i32(loc_rlo, n_loc, loc_cap);
        loc_rhi = grow_i32(loc_rhi, n_loc, loc_cap);
    }
    loc_name[n_loc] = name_off;
    loc_ptr[n_loc] = is_ptr;
    loc_bt[n_loc] = bt;
    loc_arr[n_loc] = arr_n;
    loc_parr[n_loc] = 0;
    loc_dim[n_loc] = 0;
    loc_pta[n_loc] = 0;
    loc_esc[n_loc] = is_esc;
    loc_py[n_loc] = py_off;
    if (is_ptr == 0 && bt_has_safe_rng(bt)) {
        loc_has_rng[n_loc] = 1;
        loc_rlo[n_loc] = bt_rng_lo(bt);
        loc_rhi[n_loc] = bt_rng_hi(bt);
    } else {
        loc_has_rng[n_loc] = 0;
        loc_rlo[n_loc] = 0;
        loc_rhi[n_loc] = 0;
    }
    n_loc++;
    if (find_td(name_off) >= 0) add_td(name_off, -1, 0);
}

void add_loc(int name_off, int is_ptr, int bt, int arr_n, int is_esc) {
    add_loc_ex(name_off, is_ptr, bt, arr_n, is_esc, 0);
}

int is_esc_name(int name_off) {
    int i = 0;
    while (i < n_esc) {
        if (esc_name[i] == name_off) return 1;
        i++;
    }
    return 0;
}

int is_gesc_name(int name_off) {
    int i = 0;
    while (i < n_gesc) {
        if (gesc_name[i] == name_off) return 1;
        i++;
    }
    return 0;
}

void prescan_addr_of() {
    int p = 0;
    int prev_c = 0;
    while (p < src_len) {
        int c = src[p] & 255;
        if (c == '/' && p + 1 < src_len && (src[p + 1] & 255) == '/') {
            p = p + 2;
            while (p < src_len && (src[p] & 255) != 10) p++;
            continue;
        }
        if (c == '/' && p + 1 < src_len && (src[p + 1] & 255) == '*') {
            p = p + 2;
            while (p + 1 < src_len && !((src[p] & 255) == '*' && (src[p + 1] & 255) == '/')) p++;
            if (p + 1 < src_len) p = p + 2;
            continue;
        }
        if (c == '"' || c == '\'') {
            int q = c;
            p++;
            while (p < src_len && (src[p] & 255) != q) {
                if ((src[p] & 255) == '\\' && p + 1 < src_len) p = p + 2;
                else p++;
            }
            if (p < src_len) p++;
            prev_c = q;
            continue;
        }
        if (c == '&') {
            int nc = (p + 1 < src_len) ? (src[p + 1] & 255) : 0;
            int is_un = (nc != '&' && nc != '=' && !is_alpha(prev_c) && !is_digit(prev_c) && prev_c != ')' && prev_c != ']');
            if (is_un) {
                int q = p + 1;
                while (q < src_len && ((src[q] & 255) == ' ' || (src[q] & 255) == 9 || (src[q] & 255) == 10 || (src[q] & 255) == 13)) q++;
                if (q < src_len && is_alpha(src[q] & 255)) {
                    int start = pool_len;
                    int h = 0;
                    int ilen = 0;
                    while (q < src_len && (is_alpha(src[q] & 255) || is_digit(src[q] & 255))) {
                        int ch = src[q] & 255;
                        pool_push(ch);
                        h = (h * 31 + ch) & 4095;
                        ilen++;
                        q++;
                    }
                    pool_push(0);
                    int r = q;
                    while (r < src_len && ((src[r] & 255) == ' ' || (src[r] & 255) == 9)) r++;
                    if (r >= src_len || (src[r] & 255) != '[') {
                        int idx_v = intern_id(start, h, ilen);
                        int id_off_v = id_off[idx_v];
                        if (!is_gesc_name(id_off_v)) {
                            if (n_gesc >= gesc_cap) {
                                gesc_cap = gesc_cap * 2;
                                gesc_name = grow_i32(gesc_name, n_gesc, gesc_cap);
                            }
                            gesc_name[n_gesc++] = id_off_v;
                        }
                    } else {
                        pool_len = start;
                    }
                    p = q;
                    prev_c = 'a';
                    continue;
                }
            }
            if (nc == '&' || nc == '=') { p = p + 2; prev_c = '&'; continue; }
            p++;
            prev_c = '&';
            continue;
        }
        if (c != ' ' && c != 9 && c != 10 && c != 13) prev_c = c;
        p++;
    }
}

int is_loc_esc(int name_off) {
    if (inl_sp == 0) {
        int idx = find_loc(name_off);
        if (idx >= 0) return loc_esc[idx];
    }
    int g = find_glb(name_off);
    if (g >= 0) return glb_esc[g];
    return 0;
}

int get_sym_bt(int name_off) {
    int idx = 0;
    if (inl_sp == 0) {
        idx = find_loc(name_off);
        if (idx >= 0) return loc_bt[idx];
    }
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

void record_fn_tokens() {
    n_ft = 0;
    ft_slen = 0;
    int depth = 0;
    while (tok != 0) {
        if (n_ft >= ft_cap) {
            ft_cap = ft_cap * 2;
            ft_tok = grow_i32(ft_tok, n_ft, ft_cap);
            ft_num = grow_i32(ft_num, n_ft, ft_cap);
            ft_id = grow_i32(ft_id, n_ft, ft_cap);
            ft_uns = grow_i32(ft_uns, n_ft, ft_cap);
            ft_nstr = grow_i32(ft_nstr, n_ft, ft_cap);
            ft_line = grow_i32(ft_line, n_ft, ft_cap);
        }
        ft_tok[n_ft] = tok;
        ft_line[n_ft] = src_line;
        if (tok == 2) {
            while (ft_slen + str_len > ft_scap) {
                ft_scap = ft_scap * 2;
                ft_sbuf = grow_i32(ft_sbuf, ft_slen, ft_scap);
            }
            ft_id[n_ft] = ft_slen;
            ft_num[n_ft] = str_len;
            ft_uns[n_ft] = 0;
            ft_nstr[n_ft] = -1;
            int k = 0;
            while (k < str_len) {
                ft_sbuf[ft_slen++] = str_buf[k++];
            }
        } else {
            ft_num[n_ft] = tok_num;
            ft_id[n_ft] = tok_id;
            ft_uns[n_ft] = tok_is_uns;
            ft_nstr[n_ft] = tok_num_str;
        }
        n_ft++;
        if (tok == '{') depth++;
        else if (tok == '}') {
            depth--;
            if (depth == 0) break;
        }
        next_tok();
    }
    fn_end_pos = n_ft - 1;
}

void scan_fn_body() {
    n_esc = 0;
    fn_has_stack = 0;
    fn_has_parr = 0;
    int gi = 0;
    while (gi < n_glb) { glb_written[gi] = 0; gi++; }
    int floc_cap = 256;
    int *floc = malloc(floc_cap * 4);
    int n_floc = 0;
    int k = 1;
    int k_end = fn_end_pos;
    int prev_t = '{';
    int in_decl_stmt = 0;
    int in_decl_init = 0;
    int paren_d = 0;
    int saw_static = 0;
    while (k < k_end) {
        int t = ft_tok[k];
        if (t == '{' || t == '}' || t == ';') {
            in_decl_stmt = 0;
            in_decl_init = 0;
            saw_static = 0;
            prev_t = t;
            k++;
            continue;
        }
        if (t == '(') {
            paren_d++;
            prev_t = t;
            k++;
            continue;
        }
        if (t == ')') {
            if (paren_d > 0) paren_d--;
            prev_t = t;
            k++;
            continue;
        }
        if (t == '=') {
            if (in_decl_stmt && paren_d == 0) in_decl_init = 1;
            prev_t = t;
            k++;
            continue;
        }
        if (t == ',') {
            if (in_decl_stmt && paren_d == 0) { in_decl_init = 0; }
            prev_t = t;
            k++;
            continue;
        }
        if (t == '*') {
            prev_t = t;
            k++;
            continue;
        }
        if (t == '[') {
            if (in_decl_stmt && !in_decl_init && !saw_static && paren_d == 0 && prev_t != ')') {
                fn_has_stack = 1;
            }
            prev_t = t;
            k++;
            continue;
        }
        if (t == 10 || t == 130 || t == 131 || t == 132 || t == 133 || t == 136 || t == 137 || t == 138 || t == 139 || t == 141 || t == 147 || t == 148) {
            if (t == 136) saw_static = 1;
            if (paren_d == 0 && t != 141) { in_decl_stmt = 1; in_decl_init = 0; }
            prev_t = t;
            k++;
            if (t == 139 && k < k_end && ft_tok[k] == '(') {
                int pd = 1; k++;
                while (k < k_end && pd > 0) {
                    if (ft_tok[k] == '(') pd++;
                    else if (ft_tok[k] == ')') pd--;
                    k++;
                }
            }
            continue;
        }
        if (t == '&') {
            int is_u = !(prev_t == 3 || prev_t == 1 || prev_t == ')' || prev_t == ']');
            if (is_u && k + 1 < k_end && ft_tok[k + 1] == 3) {
                int id_s = ft_id[k + 1];
                if (k + 2 >= k_end || ft_tok[k + 2] != '[') {
                    if (!is_esc_name(id_s)) {
                        if (n_esc >= esc_cap) {
                            esc_cap = esc_cap * 2;
                            esc_name = grow_i32(esc_name, n_esc, esc_cap);
                        }
                        esc_name[n_esc++] = id_s;
                        fn_has_stack = 1;
                    }
                }
                prev_t = 3;
                k += 2;
                continue;
            }
            prev_t = '&';
            k++;
            continue;
        }
        if (t == 3) {
            int id_s = ft_id[k];
            if (!in_decl_stmt && paren_d == 0 && (prev_t == '{' || prev_t == ';' || prev_t == '}') && find_td(id_s) >= 0) {
                in_decl_stmt = 1;
                in_decl_init = 0;
                prev_t = 3;
                k++;
                continue;
            }
            if (in_decl_stmt && !in_decl_init && (paren_d == 0 || (paren_d == 1 && prev_t == '*'))) {
                if (paren_d == 1 || k + 1 >= k_end || (ft_tok[k + 1] != ')' && ft_tok[k + 1] != '(')) {
                    if (n_floc >= floc_cap) {
                        floc_cap = floc_cap * 2;
                        floc = grow_i32(floc, n_floc, floc_cap);
                    }
                    floc[n_floc++] = id_s;
                }
            } else {
                int gidx = find_glb(id_s);
                if (gidx >= 0 && glb_arr[gidx] == 0) {
                    int is_fl = 0;
                    int fi = 0;
                    while (fi < n_floc) {
                        if (floc[fi] == id_s) { is_fl = 1; break; }
                        fi++;
                    }
                    if (!is_fl) {
                        int wr = (prev_t == 28 || prev_t == 29) ? 1 : 0;
                        if (!wr && k + 1 < k_end) {
                            int nt = ft_tok[k + 1];
                            if (nt == '=' || (nt >= 28 && nt <= 36) || (nt >= 141 && nt <= 143)) wr = 1;
                        }
                        if (wr) glb_written[gidx] = 1;
                    }
                }
            }
            prev_t = 3;
            k++;
            continue;
        }
        prev_t = t;
        k++;
    }
    free(floc);
}

int is_nn_loc(int name_off) {
    int i = 0;
    while (i < n_nn_loc) {
        if (nn_loc_name[i] == name_off) return 1;
        i++;
    }
    return 0;
}

/* Check if ft_tok[q..p_end] (up to ; , )) is a nonneg int literal (optionally parenthesized) */
int is_nonneg_atom_tok(int q, int p_end) {
    int np = 0;
    while (q < p_end && ft_tok[q] == '(') { np++; q++; }
    if (q >= p_end || ft_tok[q] != 1 || ft_num[q] < 0) return 0;
    q++;
    while (np > 0) {
        if (q >= p_end || ft_tok[q] != ')') return 0;
        q++; np--;
    }
    if (q < p_end && (ft_tok[q] == ';' || ft_tok[q] == ',' || ft_tok[q] == ')')) return 1;
    return 0;
}

/* Check if ft_tok[q..p_end] is either a nonneg atom OR `vname + <nonneg_atom>` */
int is_nonneg_rhs_tok(int q, int p_end, int vname) {
    if (is_nonneg_atom_tok(q, p_end)) return 1;
    if (q < p_end && ft_tok[q] == 3 && ft_id[q] == vname) {
        if (q + 1 < p_end && ft_tok[q + 1] == '+') {
            return is_nonneg_atom_tok(q + 2, p_end);
        }
    }
    return 0;
}

int is_ssa_loc(int name_off) {
    int i = 0;
    while (i < n_ssa_loc) {
        if (ssa_loc_name[i] == name_off) return 1;
        i++;
    }
    return 0;
}

/* Single-pass combined nonneg + SSA local scout over ft_tok[1..fn_end_pos]
   (runs once after scan_fn_body, using a 256-bucket hash for O(1) candidate lookup
   and O(1) statement IDs for RHS self-reference checks). */
void scan_fn_nonneg_ssa(int *pnames, int nparams) {
    n_nn_loc = 0;
    n_ssa_loc = 0;
    int cap = 128;
    int *nm = malloc(cap * 4);
    int *hnext = malloc(cap * 4);
    int *nn_seen = malloc(cap * 4);
    int *cok = malloc(cap * 4);
    int *ssa_seen = malloc(cap * 4);
    int *wcnt = malloc(cap * 4);
    int *wpos = malloc(cap * 4);
    int *wstmt = malloc(cap * 4);
    int *fpos = malloc(cap * 4);
    int *bad = malloc(cap * 4);
    int *hhead = scan_hhead;
    int nc = 0;

    int k = 1;
    int k_end = fn_end_pos;
    int in_int_decl = 0;
    int in_ssa_decl = 0;
    int saw_static = 0;
    int prev_t = '{';
    int stmt_id = 0;
    while (k < k_end) {
        int t = ft_tok[k];
        if (t == ';' || t == '{' || t == '}') {
            in_int_decl = 0;
            in_ssa_decl = 0;
            saw_static = 0;
            stmt_id++;
            prev_t = t;
            k++;
            continue;
        }
        if (t == '(' || t == ')') {
            in_int_decl = 0;
            prev_t = t;
            k++;
            continue;
        }
        if (t == '*') {
            in_int_decl = 0;
            prev_t = t;
            k++;
            continue;
        }
        if (t == 10 || t == 11 || t == 130 || t == 131 || t == 132 || t == 133 || t == 136 || t == 137 || t == 138 || t == 139 || t == 147 || t == 148) {
            if (t == 136) {
                saw_static = 1;
                in_int_decl = 0;
                in_ssa_decl = 0;
            } else if (saw_static) {
                in_int_decl = 0;
                in_ssa_decl = 0;
            } else if (t == 10) {
                if (k + 1 < k_end && ft_tok[k + 1] != ')' && ft_tok[k + 1] != '*') in_int_decl = 1;
                in_ssa_decl = 1;
            } else {
                in_int_decl = 0;
                if (t != 11) in_ssa_decl = 1;
            }
            prev_t = t;
            k++;
            if (t == 139 && k < k_end && ft_tok[k] == '(') {
                int pd = 1; k++;
                while (k < k_end && pd > 0) {
                    if (ft_tok[k] == '(') pd++;
                    else if (ft_tok[k] == ')') pd--;
                    k++;
                }
            }
            continue;
        }
        if (t == 3) {
            int id = ft_id[k];
            int hb = id_bucket(id) & 255;
            int ci = hhead[hb];
            while (ci >= 0) {
                if (nm[ci] == id) break;
                ci = hnext[ci];
            }
            int is_p = 0;
            if (in_int_decl || in_ssa_decl) {
                int pi = 0;
                while (pi < nparams) { if (pnames[pi] == id) { is_p = 1; break; } pi++; }
            }
            int nt = (k + 1 < k_end) ? ft_tok[k + 1] : 0;

            /* 1. nonneg declaration / use */
            if (in_int_decl) {
                if (!is_p && !is_esc_name(id) && nt != '[') {
                    int ok_init = 1;
                    if (nt == '=') ok_init = is_nonneg_atom_tok(k + 2, k_end);
                    if (ci < 0) {
                        if (nc >= cap) {
                            cap = cap * 2;
                            nm = grow_i32(nm, nc, cap);
                            hnext = grow_i32(hnext, nc, cap);
                            nn_seen = grow_i32(nn_seen, nc, cap);
                            cok = grow_i32(cok, nc, cap);
                            ssa_seen = grow_i32(ssa_seen, nc, cap);
                            wcnt = grow_i32(wcnt, nc, cap);
                            wpos = grow_i32(wpos, nc, cap);
                            wstmt = grow_i32(wstmt, nc, cap);
                            fpos = grow_i32(fpos, nc, cap);
                            bad = grow_i32(bad, nc, cap);
                        }
                        ci = nc++;
                        nm[ci] = id;
                        hnext[ci] = hhead[hb]; hhead[hb] = ci;
                        nn_seen[ci] = 1; cok[ci] = ok_init;
                        ssa_seen[ci] = 0; wcnt[ci] = 0; wpos[ci] = -1; wstmt[ci] = -1; fpos[ci] = -1; bad[ci] = 0;
                    } else if (!nn_seen[ci]) {
                        nn_seen[ci] = 1; cok[ci] = ok_init;
                    } else {
                        if (!ok_init) cok[ci] = 0;
                    }
                } else {
                    if (ci >= 0 && nn_seen[ci]) cok[ci] = 0;
                }
                if (nt == '=') in_int_decl = 0;
            } else if (ci >= 0 && nn_seen[ci] && cok[ci]) {
                if (prev_t == 29) cok[ci] = 0;
                else if (nt == 29) cok[ci] = 0;
                else if (nt == 28) { /* ok */ }
                else if (nt == 30) { if (!is_nonneg_atom_tok(k + 2, k_end)) cok[ci] = 0; }
                else if (nt == '=') { if (!is_nonneg_rhs_tok(k + 2, k_end, id)) cok[ci] = 0; }
                else if ((nt >= 31 && nt <= 36) || (nt >= 141 && nt <= 143)) cok[ci] = 0;
            }

            /* 2. SSA declaration / use */
            if (in_ssa_decl && !is_p && !is_esc_name(id) && nt != '[' && nt != '(') {
                if (ci < 0) {
                    if (nc >= cap) {
                        cap = cap * 2;
                        nm = grow_i32(nm, nc, cap);
                        hnext = grow_i32(hnext, nc, cap);
                        nn_seen = grow_i32(nn_seen, nc, cap);
                        cok = grow_i32(cok, nc, cap);
                        ssa_seen = grow_i32(ssa_seen, nc, cap);
                        wcnt = grow_i32(wcnt, nc, cap);
                        wpos = grow_i32(wpos, nc, cap);
                        wstmt = grow_i32(wstmt, nc, cap);
                        fpos = grow_i32(fpos, nc, cap);
                        bad = grow_i32(bad, nc, cap);
                    }
                    ci = nc++;
                    nm[ci] = id;
                    hnext[ci] = hhead[hb]; hhead[hb] = ci;
                    nn_seen[ci] = 0; cok[ci] = 0;
                    ssa_seen[ci] = 1; wcnt[ci] = 0; wpos[ci] = -1; wstmt[ci] = -1; fpos[ci] = -1; bad[ci] = 0;
                } else if (!ssa_seen[ci]) {
                    ssa_seen[ci] = 1;
                } else {
                    bad[ci] = 1;
                }
                if (nt == '=') {
                    wcnt[ci]++; wpos[ci] = k; wstmt[ci] = stmt_id;
                    in_ssa_decl = 0;
                    prev_t = '=';
                    k += 2;
                    continue;
                }
                if (nt == ',') {
                    prev_t = ',';
                    k += 2;
                    continue;
                }
                in_ssa_decl = 0;
                prev_t = 3;
                k++;
                continue;
            } else if (ci >= 0 && ssa_seen[ci]) {
                if (prev_t == 28 || prev_t == 29) {
                    bad[ci] = 1;
                } else if (nt == '=') {
                    wcnt[ci]++;
                    if (wcnt[ci] == 1) { wpos[ci] = k; wstmt[ci] = stmt_id; }
                    else bad[ci] = 1;
                } else if (nt == 28 || nt == 29 || (nt >= 30 && nt <= 36) || (nt >= 141 && nt <= 143)) {
                    bad[ci] = 1;
                } else {
                    if (fpos[ci] < 0) fpos[ci] = k;
                    if (wpos[ci] >= 0 && k > wpos[ci] && wstmt[ci] == stmt_id) bad[ci] = 1;
                }
            }

            prev_t = 3;
            k++;
            continue;
        }
        prev_t = t;
        k++;
    }

    int i = 0;
    while (i < nc) {
        if (nn_seen[i] && cok[i] && !is_esc_name(nm[i])) {
            if (n_nn_loc >= nn_loc_cap) {
                nn_loc_cap = nn_loc_cap * 2;
                nn_loc_name = grow_i32(nn_loc_name, n_nn_loc, nn_loc_cap);
            }
            nn_loc_name[n_nn_loc++] = nm[i];
        }
        if (ssa_seen[i] && !bad[i] && wcnt[i] == 1 && (fpos[i] < 0 || fpos[i] > wpos[i])) {
            if (n_ssa_loc >= ssa_loc_cap) {
                ssa_loc_cap = ssa_loc_cap * 2;
                ssa_loc_name = grow_i32(ssa_loc_name, n_ssa_loc, ssa_loc_cap);
            }
            ssa_loc_name[n_ssa_loc++] = nm[i];
        }
        i++;
    }
    i = 0;
    while (i < nc) { hhead[id_bucket(nm[i]) & 255] = -1; i++; }
    free(nm); free(hnext); free(nn_seen); free(cok);
    free(ssa_seen); free(wcnt); free(wpos); free(wstmt); free(fpos); free(bad);
}

int find_fn(int name_off) {
    int i = fn_hhead[id_bucket(name_off)];
    int r = -1;
    while (i >= 0) {
        if (fn_name[i] == name_off) r = i;
        i = fn_hnext[i];
    }
    return r;
}

int reg_fn(int name_off, int ret_kind, int ret_bt, int def_kind, int is_stat, int dline) {
    int i = find_fn(name_off);
    if (i >= 0) {
        fn_ret[i] = ret_kind;
        fn_ret_bt[i] = ret_bt;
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
    if (n_fn >= fn_cap) {
        int old_cap = fn_cap;
        fn_cap = fn_cap * 2;
        fn_name = grow_i32(fn_name, n_fn, fn_cap);
        fn_hnext = grow_i32(fn_hnext, n_fn, fn_cap);
        fn_ret = grow_i32(fn_ret, n_fn, fn_cap);
        fn_ret_bt = grow_i32(fn_ret_bt, n_fn, fn_cap);
        fn_def = grow_i32(fn_def, n_fn, fn_cap);
        fn_file = grow_i32(fn_file, n_fn, fn_cap);
        fn_line = grow_i32(fn_line, n_fn, fn_cap);
        fn_stat = grow_i32(fn_stat, n_fn, fn_cap);
        fn_called = grow_i32(fn_called, n_fn, fn_cap);
        fn_cfile = grow_i32(fn_cfile, n_fn, fn_cap);
        fn_cline = grow_i32(fn_cline, n_fn, fn_cap);
        fn_is_inl = grow_i32(fn_is_inl, n_fn, fn_cap);
        fn_inl_pos = grow_i32(fn_inl_pos, n_fn, fn_cap);
        fn_inl_end = grow_i32(fn_inl_end, n_fn, fn_cap);
        fn_inl_np = grow_i32(fn_inl_np, n_fn, fn_cap);
        fn_inl_pbase = grow_i32(fn_inl_pbase, n_fn, fn_cap);
        fn_inl_busy = grow_i32(fn_inl_busy, n_fn, fn_cap);
        fn_has_rng = grow_i32(fn_has_rng, n_fn, fn_cap);
        fn_rlo = grow_i32(fn_rlo, n_fn, fn_cap);
        fn_rhi = grow_i32(fn_rhi, n_fn, fn_cap);
        fn_is_empty = grow_i32(fn_is_empty, n_fn, fn_cap);
        if (opt_compact) {
            fn_out_s = grow_i32(fn_out_s, old_cap, fn_cap);
            fn_out_e = grow_i32(fn_out_e, old_cap, fn_cap);
            fn_live = grow_i32(fn_live, old_cap, fn_cap);
            int ci = old_cap;
            while (ci < fn_cap) { fn_out_s[ci] = -1; fn_out_e[ci] = -1; fn_live[ci] = 0; ci++; }
        }
    }
    fn_name[n_fn] = name_off;
    { int fh = id_bucket(name_off); fn_hnext[n_fn] = fn_hhead[fh]; fn_hhead[fh] = n_fn; }
    fn_ret[n_fn] = ret_kind;
    fn_ret_bt[n_fn] = ret_bt;
    fn_def[n_fn] = def_kind;
    fn_file[n_fn] = cur_file;
    fn_line[n_fn] = dline;
    fn_stat[n_fn] = is_stat;
    fn_called[n_fn] = 0;
    fn_cfile[n_fn] = cur_file;
    fn_cline[n_fn] = dline;
    fn_is_inl[n_fn] = 0;
    fn_inl_pos[n_fn] = 0;
    fn_inl_end[n_fn] = 0;
    fn_inl_np[n_fn] = 0;
    fn_inl_pbase[n_fn] = 0;
    fn_inl_busy[n_fn] = 0;
    fn_has_rng[n_fn] = 0;
    fn_rlo[n_fn] = 0;
    fn_rhi[n_fn] = 0;
    fn_is_empty[n_fn] = 0;
    n_fn++;
    return n_fn - 1;
}

int get_fn_ret(int name_off) {
    if (pool_eq_lit(name_off, 'm', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 7;
    if (pool_eq_lit(name_off, 'c', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 7;
    if (pool_eq_lit(name_off, 'r', 'e', 'a', 'l', 'l', 'o', 'c', 0)) return 7;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 'c', 'p', 'y', 0, 0)) return 7;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 'm', 'o', 'v', 'e', 0)) return 7;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 's', 'e', 't', 0, 0)) return 7;
    if (pool[name_off] == '_' && pool[name_off + 1] == '_' && pool[name_off + 2] == 'f' && pool[name_off + 3] == 'o' && pool[name_off + 4] == 'p' && pool[name_off + 5] == 'e' && pool[name_off + 6] == 'n' && pool[name_off + 7] == '_' && pool[name_off + 8] == 'r' && pool[name_off + 9] == 0) return 7;
    int i = find_fn(name_off);
    if (i >= 0) return fn_ret[i];
    return 0;
}

int get_fn_ret_bt(int name_off) {
    int i = find_fn(name_off);
    if (i >= 0) return fn_ret_bt[i];
    return 1;
}

int is_sym_ptr(int name_off) {
    int idx = 0;
    if (inl_sp == 0) {
        idx = find_loc(name_off);
        if (idx >= 0) return loc_ptr[idx];
    }
    idx = find_glb(name_off);
    if (idx >= 0) return glb_ptr[idx];
    idx = find_ext(name_off);
    if (idx >= 0) return ext_ptr[idx];
    return 0;
}

int is_sym_parr(int name_off) {
    int idx = 0;
    if (inl_sp == 0) {
        idx = find_loc(name_off);
        if (idx >= 0) return loc_parr[idx];
    }
    idx = find_glb(name_off);
    if (idx >= 0) return glb_parr[idx];
    return 0;
}

int get_sym_dim(int name_off) {
    int idx = 0;
    if (inl_sp == 0) {
        idx = find_loc(name_off);
        if (idx >= 0) return loc_dim[idx];
    }
    idx = find_glb(name_off);
    if (idx >= 0) return glb_dim[idx];
    return 0;
}

int get_sym_pta(int name_off) {
    int idx = 0;
    if (inl_sp == 0) {
        idx = find_loc(name_off);
        if (idx >= 0) return loc_pta[idx];
    }
    idx = find_glb(name_off);
    if (idx >= 0) return glb_pta[idx];
    return 0;
}

int math_fn_ret(int name_off) {
    int c = pool[name_off];
    if (c == 's') {
        if (pool_eq_lit(name_off, 's', 'q', 'r', 't', 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 's', 'i', 'n', 0, 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 's', 'i', 'n', 'h', 0, 0, 0, 0)) return 9;
        return 0;
    }
    if (c == 'c') {
        if (pool_eq_lit(name_off, 'c', 'o', 's', 0, 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 'c', 'o', 's', 'h', 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 'c', 'e', 'i', 'l', 0, 0, 0, 0)) return 9;
        return 0;
    }
    if (c == 't') {
        if (pool_eq_lit(name_off, 't', 'a', 'n', 0, 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 't', 'a', 'n', 'h', 0, 0, 0, 0)) return 9;
        return 0;
    }
    if (c == 'a') {
        if (pool_eq_lit(name_off, 'a', 's', 'i', 'n', 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 'a', 'c', 'o', 's', 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 'a', 't', 'a', 'n', 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 'a', 't', 'a', 'n', '2', 0, 0, 0)) return 9;
        return 0;
    }
    if (c == 'e') {
        if (pool_eq_lit(name_off, 'e', 'x', 'p', 0, 0, 0, 0, 0)) return 9;
        return 0;
    }
    if (c == 'l') {
        if (pool_eq_lit(name_off, 'l', 'o', 'g', 0, 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 'l', 'o', 'g', '1', '0', 0, 0, 0)) return 9;
        return 0;
    }
    if (c == 'p') {
        if (pool_eq_lit(name_off, 'p', 'o', 'w', 0, 0, 0, 0, 0)) return 9;
        return 0;
    }
    if (c == 'f') {
        if (pool_eq_lit(name_off, 'f', 'l', 'o', 'o', 'r', 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 'f', 'a', 'b', 's', 0, 0, 0, 0)) return 9;
        if (pool_eq_lit(name_off, 'f', 'm', 'o', 'd', 0, 0, 0, 0)) return 9;
        return 0;
    }
    if (c == 'i') {
        if (pool_eq_lit(name_off, 'i', 's', 'n', 'a', 'n', 0, 0, 0)) return 1;
        if (pool_eq_lit(name_off, 'i', 's', 'i', 'n', 'f', 0, 0, 0)) return 1;
        return 0;
    }
    return 0;
}

int is_builtin_fn(int name_off) {
    if (pool_eq_lit(name_off, 'g', 'e', 't', 'c', 'h', 'a', 'r', 0)) return 1;
    if (pool_eq_lit(name_off, 'p', 'u', 't', 'c', 'h', 'a', 'r', 0)) return 1;
    if (pool_eq_lit(name_off, 'p', 'u', 't', 's', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'p', 'r', 'i', 'n', 't', 'f', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'f', 'p', 'r', 'i', 'n', 't', 'f', 0)) return 1;
    if (pool_eq_lit(name_off, 's', 'c', 'a', 'n', 'f', 0, 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'm', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'c', 'a', 'l', 'l', 'o', 'c', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'r', 'e', 'a', 'l', 'l', 'o', 'c', 0)) return 1;
    if (pool_eq_lit(name_off, 'f', 'r', 'e', 'e', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'e', 'x', 'i', 't', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 'c', 'p', 'y', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 'm', 'o', 'v', 'e', 0)) return 1;
    if (pool_eq_lit(name_off, 'm', 'e', 'm', 's', 'e', 't', 0, 0)) return 1;
    if (pool_eq_lit(name_off, 'a', 't', 'o', 'i', 0, 0, 0, 0)) return 1;
    if (pool_eq_lit(name_off, '_', '_', 'f', 'g', 'e', 't', 'c', 0)) return 1;
    if (pool_eq_lit(name_off, '_', '_', 'f', 'c', 'l', 'o', 's', 'e')) return 1;
    if (pool[name_off] == '_' && pool[name_off + 1] == '_' && pool[name_off + 2] == 'f' && pool[name_off + 3] == 'o' && pool[name_off + 4] == 'p' && pool[name_off + 5] == 'e' && pool[name_off + 6] == 'n' && pool[name_off + 7] == '_' && pool[name_off + 8] == 'r' && pool[name_off + 9] == 0) return 1;
    if (pool_eq_lit(name_off, '_', '_', 'o', 'u', 't', '_', 't', 'o')) return 1;
    if (pool_eq_lit(name_off, '_', '_', 'r', 'u', 'n', '_', 'b', 'g')) return 1;
    if (pool_eq_lit(name_off, '_', '_', 'r', 'u', 'n', '_', 'g', 'o')) return 1;
    if (math_fn_ret(name_off) != 0) return 1;
    return 0;
}

/* --- Expression Parser (returns offset of null-terminated Python expr in ebuf) --- */

int parse_unary();

int parse_primary() {
    if (tok == 4) {
        int cur = epos;
        int is_f = tok_is_uns;
        int lstr = tok_num_str;
        has_fp = 1;
        if (is_f) {
            has_float = 1;
            e_f32_const_id(lstr);
        } else {
            epool(lstr);
        }
        eend();
        next_tok();
        expr_is_ptr = 0; expr_dim = 0; expr_pta = 0;
        expr_bt = is_f ? 8 : 9;
        expr_sz = is_f ? 4 : 8;
        expr_prec = 100;
        expr_nonneg = 0;
        expr_is_const = 0; expr_cval = 0;
        expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
        expr_dirty = 0; expr_dmul = 0;
        expr_is_var = 0;
        return cur;
    }
    if (tok == 1) {
        int cur = epos;
        if (tok_num_str >= 0) epool(tok_num_str);
        else e_int(tok_num);
        eend();
        int ip = 0;
        int idim = 0; int ipta = 0;
        int ibt = (tok_is_uns >= 1000) ? tok_is_uns : (tok_is_uns ? 6 : 1);
        int isz = bt_size(ibt);
        int iprec = (tok_num_str < 0 && tok_num < 0) ? 12 : 100;
        int inn = (tok_num_str >= 0 || tok_num >= 0) ? 1 : 0;
        int ic = (tok_num_str < 0 || tok_num < 214748364) ? 1 : 0;
        int icv = tok_num;
        int ihr = 0; int ilo = 0; int ihi = 0;
        if (ic && rng_safe(icv)) { ihr = 1; ilo = icv; ihi = icv; }
        next_tok();
        while (tok == '[') {
            next_tok();
            int idx = parse_expr();
            idx = e_mat_cur(idx);
            int idx_p = expr_is_ptr;
            int idx_dim = expr_dim; int idx_pta = expr_pta;
            int idx_prec = expr_prec;
            expect(']');
            int base = cur; int base_p = ip; int base_prec = iprec;
            int bdim = idim; int bpta = ipta;
            int sub = idx; int ix_prec = idx_prec;
            if (ip == 0 && idx_p != 0) {
                base = idx; base_p = idx_p; base_prec = idx_prec;
                bdim = idx_dim; bpta = idx_pta;
                sub = cur; ix_prec = iprec;
            }
            if (bdim > 0 && (bpta != 0 || dim_next[bdim] > 0)) {
                int step = ptr_elem_bytes(base_p, bdim, bpta);
                int nxt = epos;
                e_addr_add(base, base_prec, sub, ix_prec, step);
                eend();
                cur = nxt;
                ip = base_p;
                idim = bpta ? bdim : dim_next[bdim];
                ipta = 0;
                ibt = 1;
                isz = dim_total(idim) * ((ptr_depth(base_p) >= 2) ? 8 : bt_size(ptr_bt(base_p)));
                iprec = 10; ic = 0; icv = 0; ihr = 0; ilo = 0; ihi = 0; inn = 0;
                continue;
            }
            if (tok == 28 || tok == 29) {
                int is_inc = (tok == 28);
                next_tok();
                return e_mem_inc(base, sub, ix_prec, base_p, is_inc, 0);
            }
            int step = ptr_elem_bytes(base_p, 0, 0);
            int addr = epos;
            e_addr_add(base, base_prec, sub, ix_prec, step);
            eend();
            int nxt = epos;
            e_rd_addr(addr, base_p, 1);
            eend();
            cur = nxt;
            iprec = 100; ic = 0; icv = 0;
            int dpk = ptr_deref(base_p);
            if (dpk != 0) {
                ip = dpk; idim = 0; ipta = 0; ibt = 1; isz = 8;
                ihr = 0; ilo = 0; ihi = 0; inn = 0;
            } else {
                int rbt_ = (base_p > 0 && base_p != 7) ? base_p : 1;
                ip = 0; idim = 0; ipta = 0;
                ibt = bt_promote(rbt_);
                isz = bt_size(rbt_);
                if (bt_has_safe_rng(rbt_)) { ihr = 1; ilo = bt_rng_lo(rbt_); ihi = bt_rng_hi(rbt_); }
                else { ihr = 0; ilo = 0; ihi = 0; }
                inn = bt_is_uns(rbt_) ? 1 : 0;
            }
        }
        expr_is_ptr = ip;
        expr_dim = idim; expr_pta = ipta;
        expr_bt = ibt;
        expr_sz = isz;
        expr_prec = iprec;
        expr_nonneg = inn;
        expr_is_const = ic;
        expr_cval = icv;
        expr_dirty = 0; expr_dmul = 0;
        expr_has_rng = ihr; expr_lo = ilo; expr_hi = ihi;
        expr_is_var = 0;
        return cur;
    }
    if (tok == 2) {
        int cur = epos;
        e_py_string();
        eend();
        int ip = 2;
        int ibt = 2;
        int isz = str_len + 1;
        int iprec = 100;
        int inn = 0;
        int ihr = 0; int ilo = 0; int ihi = 0;
        next_tok();
        while (tok == '[') {
            next_tok();
            int idx = parse_expr();
            idx = e_mat_cur(idx);
            int idx_prec = expr_prec;
            expect(']');
            int addr = epos;
            e_addr_add(cur, iprec, idx, idx_prec, 1);
            eend();
            int nxt = epos;
            e_rd_addr(addr, ip, 2);
            eend();
            cur = nxt;
            iprec = 100;
            ibt = (ip > 0) ? bt_promote(ip) : 1;
            isz = (ip > 0) ? bt_size(ip) : 4;
            if (ip > 0 && bt_has_safe_rng(ip)) { ihr = 1; ilo = bt_rng_lo(ip); ihi = bt_rng_hi(ip); }
            else { ihr = 0; ilo = 0; ihi = 0; }
            inn = (ip > 0 && bt_is_uns(ip)) ? 1 : 0;
            ip = 0;
        }
        expr_is_ptr = ip;
        expr_dim = 0; expr_pta = 0;
        expr_bt = ibt;
        expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
        expr_has_rng = ihr; expr_lo = ilo; expr_hi = ihi;
        expr_sz = isz;
        expr_prec = iprec;
        expr_nonneg = inn;
        expr_is_var = 0;
        return cur;
    }
    if (tok == '(') {
        next_tok();
        if (tok == '*') {
            int sp_t = cur_tok_pos();
            int sp_e = epos;
            next_tok();
            int p_e = parse_unary();
            int p_bt = expr_is_ptr;
            if (tok == ')') {
                next_tok();
                if (tok == 28 || tok == 29) {
                    int is_inc = (tok == 28);
                    next_tok();
                    return e_mem_inc(p_e, -1, 100, p_bt, is_inc, 0);
                }
            }
            tok_restore(sp_t);
            epos = sp_e;
        }
        int cur = parse_expr();
        int ip = expr_is_ptr;
        int idim = expr_dim; int ipta = expr_pta;
        int ibt = expr_bt;
        int ic = expr_is_const; int icv = expr_cval;
        int ihr = expr_has_rng; int ilo = expr_lo; int ihi = expr_hi;
        int idir = expr_dirty; int idm = expr_dmul;
        int isz = expr_sz;
        int iprec = expr_prec;
        int inn = expr_nonneg;
        int ivar = expr_is_var;
        expect(')');
        while (tok == '[') {
            next_tok();
            int idx = parse_expr();
            idx = e_mat_cur(idx);
            int idx_p = expr_is_ptr;
            int idx_dim = expr_dim; int idx_pta = expr_pta;
            int idx_prec = expr_prec;
            expect(']');
            int base = cur; int base_p = ip; int base_prec = iprec;
            int bdim = idim; int bpta = ipta;
            int sub = idx; int ix_prec = idx_prec;
            if (ip == 0 && idx_p != 0) {
                base = idx; base_p = idx_p; base_prec = idx_prec;
                bdim = idx_dim; bpta = idx_pta;
                sub = cur; ix_prec = iprec;
            }
            if (bdim > 0 && (bpta != 0 || dim_next[bdim] > 0)) {
                int step = ptr_elem_bytes(base_p, bdim, bpta);
                int nxt = epos;
                e_addr_add(base, base_prec, sub, ix_prec, step);
                eend();
                cur = nxt;
                ip = base_p;
                idim = bpta ? bdim : dim_next[bdim];
                ipta = 0;
                ibt = 1;
                isz = dim_total(idim) * ((ptr_depth(base_p) >= 2) ? 8 : bt_size(ptr_bt(base_p)));
                iprec = 10; ic = 0; idir = 0; idm = 0; ihr = 0; ilo = 0; ihi = 0; inn = 0; ivar = 0;
                continue;
            }
            if (tok == 28 || tok == 29) {
                int is_inc = (tok == 28);
                next_tok();
                return e_mem_inc(base, sub, ix_prec, base_p, is_inc, 0);
            }
            int step = ptr_elem_bytes(base_p, 0, 0);
            int addr = epos;
            e_addr_add(base, base_prec, sub, ix_prec, step);
            eend();
            int nxt = epos;
            e_rd_addr(addr, base_p, 1);
            eend();
            cur = nxt;
            iprec = 100; ic = 0; idir = 0; idm = 0; ivar = 0;
            int dpk = ptr_deref(base_p);
            if (dpk != 0) {
                ip = dpk; idim = 0; ipta = 0; ibt = 1; isz = 8;
                ihr = 0; ilo = 0; ihi = 0; inn = 0;
            } else {
                int rbt_ = (base_p > 0 && base_p != 7) ? base_p : 1;
                ip = 0; idim = 0; ipta = 0;
                ibt = bt_promote(rbt_);
                isz = bt_size(rbt_);
                if (bt_has_safe_rng(rbt_)) { ihr = 1; ilo = bt_rng_lo(rbt_); ihi = bt_rng_hi(rbt_); }
                else { ihr = 0; ilo = 0; ihi = 0; }
                inn = bt_is_uns(rbt_) ? 1 : 0;
            }
        }
        expr_is_ptr = ip;
        expr_dim = idim; expr_pta = ipta;
        expr_bt = ibt;
        expr_is_const = ic; expr_cval = icv;
        expr_has_rng = ihr; expr_lo = ilo; expr_hi = ihi;
        expr_dirty = idir; expr_dmul = idm;
        expr_sz = isz;
        expr_prec = iprec;
        expr_nonneg = inn;
        expr_is_var = ivar;
        return cur;
    }
    if (tok == 3) {
        int name = tok_id;
        next_tok();

        /* <stdint.h> constant-suffix macros INTn_C(x) / UINTn_C(x) / INTMAX_C(x) / UINTMAX_C(x) */
        if (tok == '(' && inc_stdint && (pool[name] == 'I' || pool[name] == 'U')) {
            int c_bt = 0;
            if (pool_eq_cstr(name, "INT8_C") || pool_eq_cstr(name, "INT16_C") || pool_eq_cstr(name, "INT32_C")) c_bt = 1;
            else if (pool_eq_cstr(name, "INT64_C") || pool_eq_cstr(name, "INTMAX_C")) c_bt = 1064;
            else if (pool_eq_cstr(name, "UINT8_C") || pool_eq_cstr(name, "UINT16_C") || pool_eq_cstr(name, "UINT32_C")) c_bt = 6;
            else if (pool_eq_cstr(name, "UINT64_C") || pool_eq_cstr(name, "UINTMAX_C")) c_bt = 2064;
            if (c_bt != 0) {
                next_tok();
                int s = 0;
                int neg_lit = 0;
                if (tok == '-') {
                    int sv_pos = src_pos; int sv_line = src_line; int sv_tk = tok;
                    int sv_ft = cur_tok_pos();
                    next_tok();
                    if (tok == 1) { neg_lit = 1; }
                    else {
                        if (inl_sp > 0 || ft_mode) tok_restore(sv_ft);
                        else { src_pos = sv_pos; src_line = sv_line; tok = sv_tk; }
                    }
                }
                if (tok == 1) {
                    s = epos;
                    if (neg_lit) ech('-');
                    if (tok_num_str >= 0) epool(tok_num_str);
                    else e_int(tok_num);
                    eend();
                    next_tok();
                    expect(')');
                    expr_prec = neg_lit ? 12 : 100;
                    if (bt_is_uns(c_bt) && neg_lit) s = e_conv_to(s, expr_prec, 1064, 0, 0, 0, 0, c_bt);
                } else {
                    int arg = parse_assign();
                    int aprec = expr_prec; int abt = expr_bt; int adir = expr_dirty;
                    int ahr = expr_has_rng; int alo = expr_lo; int ahi = expr_hi;
                    expect(')');
                    s = e_conv_to(arg, aprec, abt, adir, ahr, alo, ahi, c_bt);
                }
                expr_is_ptr = 0; expr_dim = 0; expr_pta = 0;
                expr_bt = c_bt; expr_sz = bt_size(c_bt);
                expr_dirty = 0; expr_dmul = 0;
                expr_is_const = 0; expr_cval = 0;
                set_expr_bt_rng(c_bt);
                expr_nonneg = bt_is_uns(c_bt);
                expr_is_var = 0;
                return s;
            }
        }
        /* Function call */
        if (tok == '(') {
            int call_line = src_line;
            int prev_calls = n_eu_calls;
            next_tok();
            int abase = ca_sp;
            if (ca_sp + 32 > ca_cap) {
                ca_cap = ca_cap * 2;
                ca_e = grow_i32(ca_e, ca_sp, ca_cap);
                ca_prec = grow_i32(ca_prec, ca_sp, ca_cap);
                ca_bt = grow_i32(ca_bt, ca_sp, ca_cap);
                ca_ptr = grow_i32(ca_ptr, ca_sp, ca_cap);
                ca_c = grow_i32(ca_c, ca_sp, ca_cap);
                ca_cv = grow_i32(ca_cv, ca_sp, ca_cap);
                ca_hr = grow_i32(ca_hr, ca_sp, ca_cap);
                ca_rlo = grow_i32(ca_rlo, ca_sp, ca_cap);
                ca_rhi = grow_i32(ca_rhi, ca_sp, ca_cap);
                ca_nn = grow_i32(ca_nn, ca_sp, ca_cap);
                ca_var = grow_i32(ca_var, ca_sp, ca_cap);
            }
            ca_sp = abase + 32;
            int nargs = 0;
            int is_pf = pool_eq_lit(name, 'p', 'r', 'i', 'n', 't', 'f', 0, 0);
            int is_fpf = pool_eq_lit(name, 'f', 'p', 'r', 'i', 'n', 't', 'f', 0);
            if (tok != ')') {
                while (1) {
                    if (((is_pf && nargs == 0) || (is_fpf && nargs == 1)) && tok == 2 && str_is_plain_ascii()) {
                        if (inl_sp == 0 && ft_pos < n_ft && (ft_tok[ft_pos] == ',' || ft_tok[ft_pos] == ')')) {
                            int ps = epos;
                            e_py_str_body();
                            eend();
                            ca_e[abase + nargs] = ps;
                            ca_prec[abase + nargs] = 100;
                            ca_bt[abase + nargs] = 2; ca_ptr[abase + nargs] = 2;
                            ca_c[abase + nargs] = 0; ca_cv[abase + nargs] = 0;
                            ca_hr[abase + nargs] = 0; ca_rlo[abase + nargs] = 0; ca_rhi[abase + nargs] = 0;
                            ca_nn[abase + nargs] = 0; ca_var[abase + nargs] = 0;
                            nargs++;
                            next_tok();
                            if (tok == ',') { next_tok(); continue; }
                            break;
                        }
                    }
                    if (nargs >= 32) {
                        err_loc();
                        fprintf(stderr, "too many function arguments (limit 32)\n");
                        exit(1);
                    }
                    int ae_arg = parse_assign();
                    ae_arg = e_mat_cur(ae_arg);
                    ca_e[abase + nargs] = ae_arg;
                    ca_prec[abase + nargs] = expr_prec;
                    ca_bt[abase + nargs] = expr_bt;
                    ca_ptr[abase + nargs] = expr_is_ptr;
                    ca_c[abase + nargs] = expr_is_const;
                    ca_cv[abase + nargs] = expr_cval;
                    ca_hr[abase + nargs] = expr_has_rng;
                    ca_rlo[abase + nargs] = expr_lo;
                    ca_rhi[abase + nargs] = expr_hi;
                    ca_nn[abase + nargs] = expr_nonneg;
                    ca_var[abase + nargs] = expr_is_var;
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
                if (opt_compact && fidx >= 0 && cur_fn_idx >= 0) {
                    if (n_cg >= cg_cap) {
                        cg_cap = cg_cap * 2;
                        cg_from = grow_i32(cg_from, n_cg, cg_cap);
                        cg_to = grow_i32(cg_to, n_cg, cg_cap);
                    }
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
                ecopy_p(ca_e[abase + 0], ca_prec[abase + 0], 8);
                e_s6(' ', '&', ' ', '4', '2', '9');
                e_s6('4', '9', '6', '7', '2', '9');
                e_s6('5', ')', '.', 'b', 'i', 't');
                e_s6('_', 'l', 'e', 'n', 'g', 't');
                e_s4('h', '(', ')', 0);
                eend();
                ca_sp = abase;
                expr_is_ptr = 0;
                expr_dim = 0; expr_pta = 0;
                expr_bt = 1; expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                expr_has_rng = 1; expr_lo = 0; expr_hi = 32;
                expr_sz = 4;
                expr_prec = 100;
                expr_nonneg = 1;
                expr_is_var = 0;
                return s;
            }
            /* Expand user `inline` function if eligible and !opt_no_inline */
            int inl_fi = find_fn(name);
            if (!opt_no_inline && !in_sizeof && inl_fi >= 0 && fn_is_inl[inl_fi] && !fn_inl_busy[inl_fi] && nargs == fn_inl_np[inl_fi] && inl_sp < 16) {
                int pbase = fn_inl_pbase[inl_fi];
                int ipos = fn_inl_pos[inl_fi];
                int iend = fn_inl_end[inl_fi];
                int sbase = sub_len;
                int *bind_names = malloc(32 * 4);
                int *bind_exprs = malloc(32 * 4);
                int nbind = 0;
                int k = 0;
                while (k < nargs) {
                    int pn = inl_pname[pbase + k];
                    int pp = inl_pptr[pbase + k];
                    int pb = inl_pbt[pbase + k];
                    int pdim_k = inl_pdim[pbase + k];
                    int ppta_k = inl_ppta[pbase + k];
                    int uses = 0;
                    int ti = ipos;
                    while (ti < iend) {
                        if (inl_tok[ti] == 3 && pool_eq(inl_id[ti], pn)) uses++;
                        ti++;
                    }
                    int need_pconv = (pp == 0 && pb != 1 && pb != 7 && needs_conv(ca_bt[abase + k], pb) && !(ca_hr[abase + k] && rng_fits_bt(ca_rlo[abase + k], ca_rhi[abase + k], pb))) ? 1 : 0;
                    int ae = ca_e[abase + k];
                    int aprec = ca_prec[abase + k];
                    if (need_pconv) {
                        int we = epos;
                        e_wrap_bt(ae, aprec, pb);
                        eend();
                        ae = we;
                        aprec = expr_prec;
                    }
                    int body_br = 0;
                    int body_impure = 0;
                    ti = ipos;
                    while (ti < iend) {
                        int bt_t = inl_tok[ti];
                        if (bt_t == '?' || bt_t == 24 || bt_t == 25) body_br = 1;
                        if (bt_t == '=' || bt_t == '(' || bt_t == 28 || bt_t == 29 || (bt_t >= 30 && bt_t <= 35) || (bt_t >= 141 && bt_t <= 143)) body_impure = 1;
                        ti++;
                    }
                    int can_direct = 0;
                    if (ca_c[abase + k] && !need_pconv && uses >= 1) can_direct = 1;
                    else if (ca_var[abase + k] && !need_pconv && !body_impure && uses >= 1) can_direct = 1;
                    else if (!need_pconv && uses == 1 && nargs == 1 && (ca_var[abase + k] || !body_br)) can_direct = 1;

                    if (sub_len >= sub_cap) {
                        sub_cap = sub_cap * 2;
                        sub_name = grow_i32(sub_name, sub_len, sub_cap);
                        sub_ebuf = grow_i32(sub_ebuf, sub_len, sub_cap);
                        sub_first = grow_i32(sub_first, sub_len, sub_cap);
                        sub_prec = grow_i32(sub_prec, sub_len, sub_cap);
                        sub_bt = grow_i32(sub_bt, sub_len, sub_cap);
                        sub_ptr = grow_i32(sub_ptr, sub_len, sub_cap);
                        sub_dim = grow_i32(sub_dim, sub_len, sub_cap);
                        sub_pta = grow_i32(sub_pta, sub_len, sub_cap);
                        sub_nn = grow_i32(sub_nn, sub_len, sub_cap);
                        sub_c = grow_i32(sub_c, sub_len, sub_cap);
                        sub_cv = grow_i32(sub_cv, sub_len, sub_cap);
                        sub_hr = grow_i32(sub_hr, sub_len, sub_cap);
                        sub_rlo = grow_i32(sub_rlo, sub_len, sub_cap);
                        sub_rhi = grow_i32(sub_rhi, sub_len, sub_cap);
                    }
                    sub_name[sub_len] = pn;
                    sub_first[sub_len] = -1;
                    if (can_direct) {
                        sub_ebuf[sub_len] = ae;
                        sub_prec[sub_len] = aprec;
                        sub_c[sub_len] = ca_c[abase + k];
                        sub_cv[sub_len] = ca_cv[abase + k];
                    } else if (!body_br && nargs == 1 && uses >= 1) {
                        int tname = epos;
                        e_s4('_', 'i', 'a', 0);
                        e_int(inl_uid++);
                        eend();
                        int fe = epos;
                        ech('('); ecopy(tname); e_s4(' ', ':', '=', ' '); ecopy(ae); ech(')');
                        eend();
                        sub_first[sub_len] = fe;
                        sub_ebuf[sub_len] = tname;
                        sub_prec[sub_len] = 100;
                        sub_c[sub_len] = 0;
                        sub_cv[sub_len] = 0;
                    } else {
                        int tname = epos;
                        e_s4('_', 'i', 'a', 0);
                        e_int(inl_uid++);
                        eend();
                        bind_names[nbind] = tname;
                        bind_exprs[nbind] = ae;
                        nbind++;
                        sub_ebuf[sub_len] = tname;
                        sub_prec[sub_len] = 100;
                        sub_c[sub_len] = 0;
                        sub_cv[sub_len] = 0;
                    }
                    sub_bt[sub_len] = pp ? 1 : pb;
                    sub_ptr[sub_len] = pp;
                    sub_dim[sub_len] = pdim_k;
                    sub_pta[sub_len] = ppta_k;
                    sub_nn[sub_len] = (pp == 0 && (bt_is_uns(pb) || (!need_pconv && ca_nn[abase + k]))) ? 1 : 0;
                    if (pp == 0 && !need_pconv && ca_hr[abase + k]) {
                        sub_hr[sub_len] = 1; sub_rlo[sub_len] = ca_rlo[abase + k]; sub_rhi[sub_len] = ca_rhi[abase + k];
                    } else if (pp == 0 && bt_has_safe_rng(pb)) {
                        sub_hr[sub_len] = 1; sub_rlo[sub_len] = bt_rng_lo(pb); sub_rhi[sub_len] = bt_rng_hi(pb);
                    } else {
                        sub_hr[sub_len] = 0; sub_rlo[sub_len] = 0; sub_rhi[sub_len] = 0;
                    }
                    sub_len++;
                    k++;
                }

                /* Save lexer state and replay inline body expression */
                int sv_tok = tok; int sv_num = tok_num; int sv_id = tok_id;
                int sv_uns = tok_is_uns; int sv_nstr = tok_num_str; int sv_line = src_line;
                fn_inl_busy[inl_fi] = 1;
                inl_pos_st[inl_sp] = ipos;
                inl_end_st[inl_sp] = iend;
                inl_sbase_st[inl_sp] = sbase;
                inl_np_st[inl_sp] = nargs;
                inl_sp++;
                next_tok();
                int body_e = parse_expr();
                int body_prec = expr_prec;
                int body_bt = expr_bt;
                int body_nn = expr_nonneg;
                int body_c = expr_is_const;
                int body_cv = expr_cval;
                int body_hr = expr_has_rng; int body_lo = expr_lo; int body_hi = expr_hi;
                int body_dir = expr_dirty;
                inl_sp--;
                fn_inl_busy[inl_fi] = 0;
                sub_len = sbase;
                tok = sv_tok; tok_num = sv_num; tok_id = sv_id;
                tok_is_uns = sv_uns; tok_num_str = sv_nstr; src_line = sv_line;

                int rptr = fn_ret[inl_fi];
                int rbt = rptr ? 1 : fn_ret_bt[inl_fi];
                if (rptr == 0 && rbt != 7) {
                    int new_be = e_conv_to(body_e, body_prec, body_bt, body_dir, body_hr, body_lo, body_hi, rbt);
                    if (new_be != body_e) {
                        body_e = new_be;
                        body_prec = expr_prec;
                        body_c = 0;
                        if (bt_has_safe_rng(rbt)) { body_hr = 1; body_lo = bt_rng_lo(rbt); body_hi = bt_rng_hi(rbt); }
                        else body_hr = 0;
                    }
                }
                int res_e = body_e;
                int res_prec = body_prec;
                if (nbind > 0) {
                    res_e = epos;
                    ech('(');
                    int bi = 0;
                    while (bi < nbind) {
                        ech('('); ecopy(bind_names[bi]); e_s4(' ', ':', '=', ' '); ecopy(bind_exprs[bi]); e_s4(')', ',', ' ', 0);
                        bi++;
                    }
                    ecopy(body_e);
                    e_s6(')', '[', '-', '1', ']', 0);
                    eend();
                    res_prec = 100;
                }
                free(bind_names); free(bind_exprs);
                ca_sp = abase;
                expr_is_ptr = rptr;
                expr_dim = 0; expr_pta = 0;
                expr_bt = rbt;
                expr_sz = rptr ? 8 : bt_size(rbt);
                expr_prec = res_prec;
                expr_has_rng = (rptr == 0) ? body_hr : 0;
                expr_lo = body_lo; expr_hi = body_hi;
                expr_dirty = 0; expr_dmul = 0;
                expr_nonneg = (rptr == 0 && (bt_is_uns(rbt) || body_nn || (body_hr && body_lo >= 0))) ? 1 : 0;
                expr_is_const = (nbind == 0) ? body_c : 0;
                expr_cval = body_cv;
                expr_is_var = 0;
                return res_e;
            }

            int mret = math_fn_ret(name);
            int is_puts = pool_eq_lit(name, 'p', 'u', 't', 's', 0, 0, 0, 0);
            int s = epos;
            if (is_puts) {
                e_s6('_', 'p', 'r', 'i', 'n', 't');
                e_s6('f', '(', '\'', '%', 's', '\\');
                e_s4('n', '\'', ',', ' ');
                if (nargs > 0) ecopy(ca_e[abase]);
                else { ech('\''); ech('\''); }
                ech(')');
            } else {
                if (mret != 0) has_fp = 1;
                if (is_builtin_fn(name)) {
                    ech('_');
                    epool(name);
                } else if (inl_sp > 0 && find_loc(name) >= 0 && loc_py[find_loc(name)] < 0) {
                    e_s6('g', 'l', 'o', 'b', 'a', 'l');
                    e_s6('s', '(', ')', '[', '\'', 0);
                    e_raw_py_ident(name);
                    ech('\''); ech(']');
                } else {
                    e_raw_py_ident(name);
                }
                ech('(');
                int i = 0;
                while (i < nargs) {
                    if (i > 0) { ech(','); ech(' '); }
                    if (mret != 0 && ca_bt[abase + i] != 9) {
                        e_s6('_', 'f', 'l', 'o', 'a', 't'); e_s4('_', 't', '(', 0);
                        ecopy(ca_e[abase + i]); ech(')');
                    } else {
                        ecopy(ca_e[abase + i]);
                    }
                    i++;
                }
                if (is_mem_fn(name) && !opt_no_asan) {
                    if (nargs > 0) { ech(','); ech(' '); }
                    e_int(src_line);
                }
                ech(')');
            }
            eend();
            ca_sp = abase;
            expr_is_ptr = (mret != 0 || is_puts) ? 0 : get_fn_ret(name);
            expr_dim = 0; expr_pta = 0;
            expr_bt = (mret != 0) ? mret : (is_puts ? 1 : (expr_is_ptr ? 1 : get_fn_ret_bt(name)));
            expr_sz = expr_is_ptr ? 8 : bt_size(expr_bt);
            expr_prec = 100;
            expr_dirty = 0; expr_dmul = 0;
            int rfi = find_fn(name);
            if (!expr_is_ptr && rfi >= 0 && fn_has_rng[rfi]) {
                expr_has_rng = 1; expr_lo = fn_rlo[rfi]; expr_hi = fn_rhi[rfi];
            } else if (!expr_is_ptr) {
                set_expr_bt_rng(expr_bt);
            } else {
                expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
            }
            expr_nonneg = (!expr_is_ptr && (bt_is_uns(expr_bt) || (expr_has_rng && expr_lo >= 0))) ? 1 : 0;
            expr_is_const = 0;
            expr_is_var = 0;
            return s;
        }

        /* Postfix ++ / -- on variable inside expression (optionally followed by [idx], e.g. i++[a] / p++[k]) */
        if (tok == 28 || tok == 29) {
            int is_inc = (tok == 28);
            eu_note_mod(name);
            next_tok();
            int vpk = is_sym_ptr(name);
            int vdim = get_sym_dim(name);
            int vpta = get_sym_pta(name);
            int vbt = get_sym_bt(name);
            int vu = (vpk == 0 && bt_is_uns(vbt)) ? 1 : 0;
            int vn = bt_bits(vbt);
            int do_t = (opt_trap && vpk == 0 && !vu && !bt_is_fp(vbt)) ? 1 : 0;
            int cur = -1;
            int ip = vpk;
            int idim = vdim; int ipta = vpta;
            int ibt = vpk ? 1 : vbt;
            int isz = vpk ? 8 : bt_size(vbt);
            int iprec = vu ? 8 : 100;
            int inn = vu;
            int ihr = 0; int ilo = 0; int ihi = 0;
            if (is_loc_esc(name)) {
                int na = epos; e_py_ident(name); eend();
                cur = e_mem_inc(na, -1, 100, ptr_add_star(vpk, vbt), is_inc, 0);
                ip = expr_is_ptr; idim = expr_dim; ipta = expr_pta;
                ibt = expr_bt; isz = expr_sz; iprec = expr_prec; inn = expr_nonneg;
                ihr = expr_has_rng; ilo = expr_lo; ihi = expr_hi;
            } else {
                int s = epos;
                if (vpk != 0) {
                    int vst = ptr_elem_bytes(vpk, vdim, vpta);
                    int pid_n = inl_uid++;
                    ech('('); ech('('); ech('_'); ech('i'); e_int(pid_n);
                    e_s4(' ', ':', '=', ' '); e_py_ident(name);
                    e_s4(')', ',', ' ', '(');
                    e_py_ident(name); e_s4(' ', ':', '=', ' ');
                    e_py_ident(name);
                    if (is_inc) e_s4(' ', '+', ' ', 0);
                    else e_s4(' ', '-', ' ', 0);
                    e_int(vst);
                    e_s6(')', ')', '[', '0', ']', 0);
                } else if (bt_is_fp(vbt)) {
                    int pid_n = inl_uid++;
                    ech('('); ech('('); ech('_'); ech('i'); e_int(pid_n);
                    e_s4(' ', ':', '=', ' '); e_py_ident(name);
                    e_s4(')', ',', ' ', '(');
                    e_py_ident(name); e_s4(' ', ':', '=', ' ');
                    if (vbt == 8 && !opt_float_eval_double) { e_s4('_', 'f', '3', '2'); ech('('); }
                    e_py_ident(name);
                    if (is_inc) e_s4(' ', '+', ' ', 0);
                    else e_s4(' ', '-', ' ', 0);
                    e_s4('1', '.', '0', 0);
                    if (vbt == 8 && !opt_float_eval_double) ech(')');
                    e_s6(')', ')', '[', '0', ']', 0);
                } else if (vu) {
                    ech('('); ech('(');
                    e_py_ident(name);
                    e_s4(' ', ':', '=', ' ');
                    ech('('); e_py_ident(name);
                    if (is_inc) e_s4(' ', '+', ' ', '1');
                    else e_s4(' ', '-', ' ', '1');
                    e_s4(')', ' ', '&', ' '); e_mask(vn);
                    ech(')');
                    if (is_inc) e_s4(' ', '-', ' ', '1');
                    else e_s4(' ', '+', ' ', '1');
                    e_s4(')', ' ', '&', ' '); e_mask(vn);
                } else if (do_t) {
                    ech('('); ech('(');
                    e_py_ident(name);
                    e_s4(' ', ':', '=', ' ');
                    if (vn == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                    else { e_s6('_', 'c', 'h', 'k', 's', '('); }
                    e_py_ident(name);
                    if (is_inc) e_s4(' ', '+', ' ', '1');
                    else e_s4(' ', '-', ' ', '1');
                    if (vn != 32) { ech(','); ech(' '); e_int(vn); }
                    ech(')'); ech(')');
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
                cur = s;
                if (vpk == 0 && bt_has_safe_rng(vbt)) { ihr = 1; ilo = bt_rng_lo(vbt); ihi = bt_rng_hi(vbt); }
            }
            while (tok == '[') {
                next_tok();
                int idx = parse_expr();
                idx = e_mat_cur(idx);
                int idx_p = expr_is_ptr;
                int idx_dim = expr_dim; int idx_pta = expr_pta;
                    int idx_prec = expr_prec;
                expect(']');
                int base = cur; int base_p = ip; int base_prec = iprec;
                int bdim = idim; int bpta = ipta;
                int sub = idx; int ix_prec = idx_prec;
                if (ip == 0 && idx_p != 0) {
                    base = idx; base_p = idx_p; base_prec = idx_prec;
                    bdim = idx_dim; bpta = idx_pta;
                    sub = cur; ix_prec = iprec;
                }
                if (bdim > 0 && (bpta != 0 || dim_next[bdim] > 0)) {
                    int step = ptr_elem_bytes(base_p, bdim, bpta);
                    int nxt = epos;
                    e_addr_add(base, base_prec, sub, ix_prec, step);
                    eend();
                    cur = nxt;
                    ip = base_p;
                    idim = bpta ? bdim : dim_next[bdim];
                    ipta = 0;
                    ibt = 1;
                    isz = dim_total(idim) * ((ptr_depth(base_p) >= 2) ? 8 : bt_size(ptr_bt(base_p)));
                    iprec = 10; ihr = 0; ilo = 0; ihi = 0; inn = 0;
                    continue;
                }
                if (tok == 28 || tok == 29) {
                    int is_inc2 = (tok == 28);
                    next_tok();
                    return e_mem_inc(base, sub, ix_prec, base_p, is_inc2, 0);
                }
                int step = ptr_elem_bytes(base_p, 0, 0);
                int addr = epos;
                e_addr_add(base, base_prec, sub, ix_prec, step);
                eend();
                int nxt = epos;
                e_rd_addr(addr, base_p, 1);
                eend();
                cur = nxt;
                iprec = 100;
                int dpk = ptr_deref(base_p);
                if (dpk != 0) {
                    ip = dpk; idim = 0; ipta = 0; ibt = 1; isz = 8;
                    ihr = 0; ilo = 0; ihi = 0; inn = 0;
                } else {
                    int rbt_ = (base_p > 0 && base_p != 7) ? base_p : 1;
                    ip = 0; idim = 0; ipta = 0;
                    ibt = bt_promote(rbt_);
                    isz = bt_size(rbt_);
                    if (bt_has_safe_rng(rbt_)) { ihr = 1; ilo = bt_rng_lo(rbt_); ihi = bt_rng_hi(rbt_); }
                    else { ihr = 0; ilo = 0; ihi = 0; }
                    inn = bt_is_uns(rbt_) ? 1 : 0;
                }
            }
            expr_is_ptr = ip;
            expr_dim = idim; expr_pta = ipta;
            expr_bt = ibt;
            expr_sz = isz;
            expr_prec = iprec;
            expr_nonneg = inn;
            expr_is_const = 0;
            expr_dirty = 0; expr_dmul = 0;
            expr_has_rng = ihr; expr_lo = ilo; expr_hi = ihi;
            expr_is_var = 0;
            return cur;
        }

        /* Array indexing a[i] (possibly multi-dim or multi-level pointer or followed by ++ / --) */
        if (tok == '[') {
            int apk = is_sym_ptr(name);
            int adim = get_sym_dim(name);
            int apta = get_sym_pta(name);
            int cur = -1;
            int cur_prec = 100;
            if (inl_sp > 0) {
                int sb = inl_sbase_st[inl_sp - 1];
                int snp = inl_np_st[inl_sp - 1];
                int si = 0;
                while (si < snp) {
                    if (sub_name[sb + si] == name) {
                        int sk = sb + si;
                        apk = sub_ptr[sk];
                        adim = sub_dim[sk];
                        apta = sub_pta[sk];
                        cur_prec = sub_prec[sk];
                        if (sub_first[sk] >= 0) { cur = sub_first[sk]; sub_first[sk] = -1; }
                        else cur = sub_ebuf[sk];
                        break;
                    }
                    si++;
                }
            }
            int cur_var = 0;
            int cur_aligned = 0;
            if (cur < 0) {
                cur = epos;
                if (is_loc_esc(name)) {
                    int ch_ = (apk != 0) ? 'q' : bt_rw_ch(0, get_sym_bt(name));
                    e_rd_esc(name, ch_);
                } else {
                    e_py_ident(name);
                    cur_var = 1;
                    if (get_sym_arr(name) > 0 || (adim > 0 && !apta)) cur_aligned = 1;
                }
                eend();
                cur_prec = 100;
            }
            int depth = 0;
            int res_bt = 1;
            while (tok == '[') {
                next_tok();
                int idx = parse_expr();
                idx = e_mat_cur(idx);
                int idx_p = expr_is_ptr;
                int idx_dim = expr_dim; int idx_pta = expr_pta;
                int idx_prec = expr_prec;
                int idx_var = expr_is_var;
                expect(']');
                depth++;
                int base = cur;
                int base_prec = cur_prec;
                int base_var = cur_var;
                int base_al = cur_aligned;
                int sub = idx;
                int ix_prec = idx_prec;
                if (depth == 1 && apk == 0 && idx_p != 0) {
                    base = idx; base_prec = idx_prec;
                    base_var = idx_var; base_al = 0;
                    sub = cur; ix_prec = cur_prec;
                    apk = idx_p;
                    adim = idx_dim; apta = idx_pta;
                }
                if (adim > 0 && (apta != 0 || dim_next[adim] > 0)) {
                    int step = ptr_elem_bytes(apk, adim, apta);
                    int nxt = epos;
                    e_addr_add(base, base_prec, sub, ix_prec, step);
                    eend();
                    cur = nxt; cur_prec = 10; cur_var = 0; cur_aligned = base_al;
                    adim = apta ? adim : dim_next[adim];
                    apta = 0;
                    continue;
                }
                /* Check for postfix ++ / -- right after ] */
                if (tok == 28 || tok == 29) {
                    int is_inc = (tok == 28);
                    next_tok();
                    return e_mem_inc(base, sub, ix_prec, apk, is_inc, 0);
                }
                int step = ptr_elem_bytes(apk, 0, 0);
                int nxt = epos;
                e_rd_view(base, base_prec, base_var, base_al, sub, ix_prec, step, apk, 1);
                eend();
                cur = nxt; cur_prec = 100; cur_var = 0; cur_aligned = 0;
                int dpk = ptr_deref(apk);
                if (dpk != 0) {
                    apk = dpk;
                    adim = 0; apta = 0;
                    res_bt = 1;
                } else {
                    res_bt = (apk != 0 && apk != 7) ? apk : 1;
                    apk = 0;
                    adim = 0; apta = 0;
                }
            }
            if (adim > 0) {
                expr_is_ptr = apk;
                expr_dim = adim; expr_pta = apta;
                expr_bt = 1;
                expr_sz = apta ? 8 : (dim_total(adim) * ((ptr_depth(apk) >= 2) ? 8 : bt_size(ptr_bt(apk))));
                expr_prec = cur_prec;
                expr_nonneg = 0;
                expr_is_const = 0;
                expr_dirty = 0; expr_dmul = 0;
                expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
                expr_is_var = 0;
                return cur;
            }
            if (apk != 0) {
                expr_is_ptr = apk;
                expr_dim = 0; expr_pta = 0;
                expr_bt = 1;
                expr_sz = 8;
                expr_prec = cur_prec;
                expr_nonneg = 0;
                expr_is_const = 0;
                expr_dirty = 0; expr_dmul = 0;
                expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
                expr_is_var = 0;
                return cur;
            }
            expr_is_ptr = 0;
            expr_dim = 0; expr_pta = 0;
            expr_bt = res_bt;
            expr_sz = bt_size(expr_bt);
            expr_prec = cur_prec;
            expr_nonneg = bt_is_uns(expr_bt);
            expr_is_const = 0;
            expr_dirty = 0; expr_dmul = 0;
            set_expr_bt_rng(expr_bt);
            expr_is_var = 0;
            return cur;
        }

        /* Inline parameter substitution (hygienic: checked before caller locals/globals) */
        if (inl_sp > 0) {
            int sb = inl_sbase_st[inl_sp - 1];
            int snp = inl_np_st[inl_sp - 1];
            int si = 0;
            while (si < snp) {
                if (sub_name[sb + si] == name) {
                    int k = sb + si;
                    expr_is_ptr = sub_ptr[k];
                    expr_dim = sub_dim[k]; expr_pta = sub_pta[k];
                    expr_bt = sub_bt[k];
                    expr_sz = expr_is_ptr ? 8 : bt_size(expr_bt);
                    expr_prec = sub_prec[k];
                    expr_nonneg = sub_nn[k];
                    expr_is_const = sub_c[k];
                    expr_cval = sub_cv[k];
                    expr_has_rng = sub_hr[k]; expr_lo = sub_rlo[k]; expr_hi = sub_rhi[k];
                    expr_dirty = 0; expr_dmul = 0;
                    expr_is_var = 0;
                    if (sub_first[k] >= 0) {
                        int fe = sub_first[k];
                        sub_first[k] = -1;
                        return fe;
                    }
                    return sub_ebuf[k];
                }
                si++;
            }
        }

        /* Plain variable */
        eu_note_read(name);
        int s = epos;
        int lesc = is_loc_esc(name);
        int spk = is_sym_ptr(name);
        int sbt = get_sym_bt(name);
        if (lesc) {
            int ch_ = (spk != 0) ? 'q' : bt_rw_ch(0, sbt);
            e_rd_esc(name, ch_);
        } else {
            e_py_ident(name);
        }
        eend();
        int sarr = get_sym_arr(name);
        int sdim = get_sym_dim(name);
        int spta = get_sym_pta(name);
        expr_is_ptr = spk;
        expr_dim = sdim; expr_pta = spta;
        expr_bt = (spk == 0) ? sbt : 1;
        if (sarr > 0) expr_sz = sarr * ((ptr_depth(spk) >= 2) ? 8 : bt_size(sbt));
        else if (spk > 0) expr_sz = 8;
        else expr_sz = bt_size(sbt);
        expr_prec = 100;
        expr_is_const = 0;
        expr_dirty = 0; expr_dmul = 0;
        int v_li = (inl_sp == 0) ? find_loc(name) : -1;
        if (spk == 0 && v_li >= 0 && loc_has_rng[v_li]) {
            expr_has_rng = 1; expr_lo = loc_rlo[v_li]; expr_hi = loc_rhi[v_li];
        } else if (spk == 0) {
            set_expr_bt_rng(sbt);
        } else {
            expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
        }
        expr_is_var = (!lesc && spk == 0) ? 1 : 0;
        expr_nonneg = (spk == 0 && (bt_is_uns(sbt) || (expr_has_rng && expr_lo >= 0) || (!lesc && v_li >= 0 && is_nn_loc(name)))) ? 1 : 0;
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
            int saved_ft = cur_tok_pos();
            int sv_sp = src_pos; int sv_sl = src_line; int sv_tk = tok;
            int sv_tn = tok_num; int sv_ti = tok_id; int sv_tu = tok_is_uns; int sv_tns = tok_num_str;
            next_tok();
            if (is_type_start()) {
                int bt = parse_base_type();
                int tdim = last_td_dim; int tpta = last_td_pta;
                int is_p = (last_td_ptr != 0 && (tdim == 0 || tpta != 0)) ? 1 : 0;
                while (tok == '*') { is_p = 1; next_tok(); if (tok == 137) next_tok(); }
                if (tok == '(') {
                    next_tok();
                    while (tok == '*') { is_p = 1; tpta = 1; next_tok(); if (tok == 137) next_tok(); }
                    expect(')');
                }
                int mult = 1;
                while (tok == '[') {
                    next_tok();
                    if (tok != ']') mult = mult * pc_bor();
                    expect(']');
                }
                expect(')');
                if (tpta) sz = 8;
                else if (is_p) sz = 8 * mult;
                else if (tdim > 0) sz = dim_total(tdim) * mult * bt_size(bt);
                else sz = bt_size(bt) * mult;
            } else {
                if (inl_sp > 0 || ft_mode) tok_restore(saved_ft);
                else { src_pos = sv_sp; src_line = sv_sl; tok = sv_tk; tok_num = sv_tn; tok_id = sv_ti; tok_is_uns = sv_tu; tok_num_str = sv_tns; }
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
        expr_dim = 0; expr_pta = 0;
        expr_bt = 2064;
        expr_is_const = 1; expr_cval = sz;
        expr_has_rng = 1; expr_lo = sz; expr_hi = sz;
        expr_dirty = 0; expr_dmul = 0;
        expr_sz = 8;
        expr_prec = 100;
        expr_nonneg = 1;
        expr_is_var = 0;
        return s;
    }
    if (tok == '(') {
        int saved_ft = cur_tok_pos();
        next_tok();
        if (is_type_start()) {
            int bt = parse_base_type();
            int c_pk = last_td_ptr;
            int c_dim = last_td_dim;
            int c_pta = last_td_pta;
            while (tok == '*') { c_pk = ptr_add_star(c_pk, bt); next_tok(); if (tok == 137) next_tok(); }
            if (tok == '(') {
                next_tok();
                while (tok == '*') { c_pk = ptr_add_star(c_pk, bt); c_pta = 1; next_tok(); if (tok == 137) next_tok(); }
                expect(')');
                int cdims[16]; int cnd = 0;
                while (tok == '[') {
                    next_tok();
                    int dv = 0;
                    if (tok != ']') dv = pc_bor();
                    expect(']');
                    if (cnd < 16) cdims[cnd++] = dv;
                }
                if (cnd > 0) c_dim = dim_build(cdims, 0, cnd);
            }
            expect(')');
            int a = parse_unary();
            int a_is_ptr = expr_is_ptr;
            int aprec = expr_prec;
            int ann = expr_nonneg;
            int abt = expr_bt;
            int ac = expr_is_const; int acv = expr_cval;
            int ahr = expr_has_rng; int alo = expr_lo; int ahi = expr_hi;
            int adir = expr_dirty;
            if (c_pk != 0) {
                a = e_mat(a, aprec, abt, adir);
                aprec = expr_prec;
                expr_is_ptr = c_pk;
                expr_dim = c_dim; expr_pta = c_pta;
                expr_bt = 1;
                expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
                expr_sz = 8;
                expr_prec = aprec;
                expr_nonneg = 0;
                expr_is_var = 0;
                return a;
            }
            if (a_is_ptr != 0) {
                abt = 2064;
                ahr = 0; alo = 0; ahi = 0;
                ac = 0; acv = 0;
            }
            if (bt != 7 && (bt_is_fp(bt) || bt_is_fp(abt))) {
                int s = e_conv_to(a, aprec, abt, adir, ahr, alo, ahi, bt);
                expr_is_ptr = 0;
                expr_dim = 0; expr_pta = 0;
                expr_bt = bt;
                expr_sz = bt_size(bt);
                expr_dirty = 0; expr_dmul = 0;
                expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
                expr_nonneg = bt_is_uns(bt);
                expr_is_const = 0;
                expr_cval = 0;
                expr_is_var = 0;
                return s;
            }
            if (bt != 7) {
                if (adir) {
                    int bn_ = bt_bits(bt); int abn_ = bt_bits(abt);
                    if (bn_ > abn_) {
                        a = e_mat(a, aprec, abt, 1);
                        aprec = expr_prec;
                        adir = 0;
                        if (bt_has_safe_rng(abt)) { ahr = 1; alo = bt_rng_lo(abt); ahi = bt_rng_hi(abt); }
                        else ahr = 0;
                    }
                }
                int skip_w = 0;
                if (!adir) {
                    if (bt != 1 && !needs_conv(abt, bt)) skip_w = 1;
                    else if (ahr && rng_fits_bt(alo, ahi, bt)) skip_w = 1;
                }
                int s = epos;
                if (skip_w) {
                    ecopy(a);
                    expr_prec = aprec;
                } else {
                    e_wrap_bt(a, aprec, bt);
                }
                eend();
                expr_is_ptr = 0;
                expr_dim = 0; expr_pta = 0;
                expr_bt = bt;
                expr_sz = bt_size(bt);
                expr_dirty = 0; expr_dmul = 0;
                if (skip_w && ahr) {
                    expr_has_rng = 1; expr_lo = alo; expr_hi = ahi;
                } else {
                    set_expr_bt_rng(bt);
                }
                expr_nonneg = (bt_is_uns(bt) || (expr_has_rng && expr_lo >= 0)) ? 1 : 0;
                expr_is_const = (skip_w && ac) ? 1 : 0;
                expr_cval = acv;
                expr_is_var = 0;
                return s;
            } else {
                a = e_mat(a, aprec, abt, adir);
                expr_is_ptr = 0; expr_dim = 0; expr_pta = 0; expr_bt = 1; expr_sz = 4; expr_nonneg = ann;
                expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
                expr_is_var = 0;
                return a;
            }
        }
        if (ft_mode || inl_sp > 0) {
            tok_restore(saved_ft);
        } else {
            int cur = parse_expr();
            expect(')');
            return cur;
        }
    }
    if (tok == '&') {
        next_tok();
        if (tok == 3) {
            int name = tok_id;
            next_tok();
            if (tok == '[') {
                int apk = is_sym_ptr(name);
                if (apk == 0) apk = get_sym_bt(name);
                int adim = get_sym_dim(name);
                int apta = get_sym_pta(name);
                int cur = epos;
                int cur_prec = 100;
                if (is_loc_esc(name)) {
                    int ch_ = (is_sym_ptr(name) != 0) ? 'q' : bt_rw_ch(0, get_sym_bt(name));
                    e_rd_esc(name, ch_);
                } else {
                    e_py_ident(name);
                }
                eend();
                while (tok == '[') {
                    next_tok();
                    int idx = parse_expr();
                    idx = e_mat_cur(idx);
                    int idx_prec = expr_prec;
                    expect(']');
                    if (tok == '[') {
                        if (adim > 0 && (apta != 0 || dim_next[adim] > 0)) {
                            int step = ptr_elem_bytes(apk, adim, apta);
                            int nxt = epos;
                            e_addr_add(cur, cur_prec, idx, idx_prec, step);
                            eend();
                            cur = nxt; cur_prec = 10;
                            adim = apta ? adim : dim_next[adim];
                            apta = 0;
                        } else {
                            int step = ptr_elem_bytes(apk, 0, 0);
                            int addr = epos;
                            e_addr_add(cur, cur_prec, idx, idx_prec, step);
                            eend();
                            int nxt = epos;
                            e_rd_addr(addr, apk, 1);
                            eend();
                            cur = nxt; cur_prec = 100;
                            apk = ptr_deref(apk);
                            adim = 0; apta = 0;
                        }
                    } else {
                        int step = ptr_elem_bytes(apk, adim, apta);
                        int nxt = epos;
                        e_addr_add(cur, cur_prec, idx, idx_prec, step);
                        eend();
                        cur = nxt; cur_prec = 10;
                        if (adim > 0) {
                            if (apta != 0) apta = 0;
                            else adim = dim_next[adim];
                        }
                    }
                }
                expr_is_ptr = apk;
                expr_dim = adim;
                expr_pta = (adim > 0) ? 1 : 0;
                expr_bt = 1; expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
                expr_sz = 8;
                expr_prec = cur_prec;
                expr_nonneg = 0;
                expr_is_var = 0;
                return cur;
            }
            if (find_loc(name) < 0) {
                int g_i = find_glb(name);
                if (g_i >= 0 && glb_arr[g_i] == 0 && !glb_esc[g_i]) {
                    err_loc();
                    fprintf(stderr, "address of global scalar '");
                    err_str(name);
                    fprintf(stderr, "' is not supported\n");
                    err_count++;
                } else if (g_i < 0 && find_ext(name) >= 0) {
                    int e_i = find_ext(name);
                    if (ext_ptr[e_i] == 0) {
                        err_loc();
                        fprintf(stderr, "address of global scalar '");
                        err_str(name);
                        fprintf(stderr, "' is not supported\n");
                        err_count++;
                    }
                }
            }
            int s = epos;
            e_py_ident(name);
            eend();
            int spk = is_sym_ptr(name);
            int sbt = get_sym_bt(name);
            int sarr = get_sym_arr(name);
            if (sarr > 0) {
                expr_is_ptr = spk;
                int adim = get_sym_dim(name);
                int apta = get_sym_pta(name);
                if (adim > 0 && apta == 0) { expr_dim = adim; expr_pta = 1; }
                else { expr_dim = 0; expr_pta = 0; }
            } else {
                expr_is_ptr = ptr_add_star(spk, sbt);
                expr_dim = 0; expr_pta = 0;
            }
            expr_bt = 1; expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
            expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
            expr_sz = 8;
            expr_prec = 100;
            expr_nonneg = 0;
            expr_is_var = 0;
            return s;
        }
        if (tok == '*') {
            next_tok();
            int a = parse_unary();
            expr_sz = 8;
            expr_bt = 1; expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
            expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
            return a;
        }
        err_loc();
        fprintf(stderr, "unsupported operand to unary '&'\n");
        exit(1);
    }
    if (tok == '-') {
        next_tok();
        int a = parse_unary();
        int abt = bt_promote(expr_bt);
        int au = bt_is_uns(abt);
        int an = bt_bits(abt);
        int aprec = expr_prec;
        int ac = expr_is_const; int acv = expr_cval;
        int ahr = expr_has_rng; int alo = expr_lo; int ahi = expr_hi;
        int adm = expr_dmul;
        int s = epos;
        if (au) {
            /* Lazy masking: unary - on unsigned leaves expr_dirty = 1 */
            ech('-'); ecopy_p(a, aprec, 13);
            expr_prec = 13;
            expr_dirty = 1; expr_dmul = adm;
            expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
        } else if (opt_trap && !bt_is_fp(abt)) {
            if (an == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); ech('-'); ecopy_p(a, aprec, 13); ech(')'); }
            else { e_s6('_', 'c', 'h', 'k', 's', '('); ech('-'); ecopy_p(a, aprec, 13); ech(','); ech(' '); e_int(an); ech(')'); }
            expr_prec = 100;
            expr_dirty = 0; expr_dmul = 0;
            if (ahr && alo > -1073741824) { expr_has_rng = 1; expr_lo = -ahi; expr_hi = -alo; }
            else { expr_has_rng = 0; expr_lo = 0; expr_hi = 0; }
        } else {
            ech('-');
            ecopy_p(a, aprec, 13);
            expr_prec = 13;
            expr_dirty = 0; expr_dmul = 0;
            if (ahr && alo > -1073741824) { expr_has_rng = 1; expr_lo = -ahi; expr_hi = -alo; }
            else { expr_has_rng = 0; expr_lo = 0; expr_hi = 0; }
        }
        eend();
        expr_is_ptr = 0;
        expr_dim = 0; expr_pta = 0;
        expr_bt = abt;
        expr_sz = bt_size(abt);
        expr_nonneg = (au || (expr_has_rng && expr_lo >= 0)) ? 1 : 0;
        expr_is_const = (!au && ac) ? 1 : 0;
        expr_cval = -acv;
        expr_is_var = 0;
        return s;
    }
    if (tok == '+') {
        next_tok();
        int a = parse_unary();
        expr_bt = bt_promote(expr_bt);
        expr_sz = bt_size(expr_bt);
        return a;
    }
    if (tok == '!') {
        next_tok();
        int a = parse_unary();
        a = e_mat_cur(a);
        int aprec = expr_prec;
        int s = epos;
        e_s6('0', ' ', 'i', 'f', ' ', 0);
        ecopy_p(a, aprec, 2);
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        ech('1');
        eend();
        expr_is_ptr = 0;
        expr_dim = 0; expr_pta = 0;
        expr_bt = 1;
        expr_sz = 4;
        expr_prec = 1;
        expr_nonneg = 1;
        expr_is_const = 0;
        expr_has_rng = 1; expr_lo = 0; expr_hi = 1;
        expr_dirty = 0; expr_dmul = 0;
        expr_is_var = 0;
        return s;
    }
    if (tok == '~') {
        next_tok();
        int a = parse_unary();
        int abt = bt_promote(expr_bt);
        int au = bt_is_uns(abt);
        int aprec = expr_prec;
        int adm = expr_dmul;
        int s = epos;
        ech('~');
        ecopy_p(a, aprec, 13);
        expr_prec = 13;
        eend();
        expr_is_ptr = 0;
        expr_dim = 0; expr_pta = 0;
        expr_bt = abt;
        expr_sz = bt_size(abt);
        expr_nonneg = au;
        expr_is_const = 0;
        expr_dirty = au ? 1 : 0;
        expr_dmul = au ? adm : 0;
        expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
        expr_is_var = 0;
        return s;
    }
    if (tok == '*') {
        next_tok();
        int a = parse_unary();
        a = e_mat_cur(a);
        int ap = expr_is_ptr;
        int adim = expr_dim;
        int apta = expr_pta;
        int aprec = expr_prec;
        int a_var = expr_is_var;
        if (adim > 0 && (apta != 0 || dim_next[adim] > 0)) {
            int ndim = apta ? adim : dim_next[adim];
            expr_is_ptr = ap;
            expr_dim = ndim;
            expr_pta = 0;
            expr_bt = 1;
            expr_sz = dim_total(ndim) * ((ptr_depth(ap) >= 2) ? 8 : bt_size(ptr_bt(ap)));
            expr_prec = aprec;
            expr_nonneg = 0;
            expr_is_const = 0;
            expr_dirty = 0; expr_dmul = 0;
            expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
            expr_is_var = 0;
            return a;
        }
        int s = epos;
        e_rd_view(a, aprec, a_var, 0, -1, 100, 0, ap, 1);
        eend();
        int dpk = ptr_deref(ap);
        if (dpk != 0) {
            expr_is_ptr = dpk;
            expr_dim = 0; expr_pta = 0;
            expr_bt = 1;
            expr_sz = 8;
            expr_prec = 100;
            expr_nonneg = 0;
            expr_is_const = 0;
            expr_dirty = 0; expr_dmul = 0;
            expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
            expr_is_var = 0;
            return s;
        }
        int deref_bt = (ap != 0 && ap != 7) ? ap : 1;
        expr_is_ptr = 0;
        expr_dim = 0; expr_pta = 0;
        expr_bt = deref_bt;
        expr_sz = bt_size(expr_bt);
        expr_prec = 100;
        expr_nonneg = bt_is_uns(expr_bt);
        expr_is_const = 0;
        expr_dirty = 0; expr_dmul = 0;
        set_expr_bt_rng(expr_bt);
        expr_is_var = 0;
        return s;
    }
    if (tok == 28 || tok == 29) {
        int is_inc = (tok == 28);
        next_tok();
        /* Prefix ++/-- on *p or (*p) or (*(p+k)) */
        if (tok == '*') {
            next_tok();
            int p_e = parse_unary();
            int p_bt = expr_is_ptr;
            return e_mem_inc(p_e, -1, 100, p_bt, is_inc, 1);
        }
        if (tok == '(') {
            next_tok();
            if (tok == '*') {
                next_tok();
                int p_e = parse_unary();
                int p_bt = expr_is_ptr;
                expect(')');
                return e_mem_inc(p_e, -1, 100, p_bt, is_inc, 1);
            }
            /* (++(a[i])) */
            if (tok == 3) {
                int aname = tok_id;
                next_tok();
                if (tok == '[') {
                    next_tok();
                    int idx = parse_expr();
                    int idx_prec = expr_prec;
                    expect(']');
                    expect(')');
                    int cur = epos; e_py_ident(aname); eend();
                    return e_mem_inc(cur, idx, idx_prec, is_sym_ptr(aname), is_inc, 1);
                }
            }
            err_loc(); fprintf(stderr, "invalid lvalue for prefix ++/--\n"); exit(1);
        }
        int name = tok_id;
        eu_note_mod(name);
        next_tok();
        /* Prefix ++/-- on a[i] or a[i][j]... */
        if (tok == '[') {
            int apk = is_sym_ptr(name);
            int adim = get_sym_dim(name);
            int apta = get_sym_pta(name);
            int cur = epos;
            int cur_prec = 100;
            if (is_loc_esc(name)) {
                int ch_ = (apk != 0) ? 'q' : bt_rw_ch(0, get_sym_bt(name));
                e_rd_esc(name, ch_);
            } else {
                e_py_ident(name);
            }
            eend();
            while (1) {
                next_tok();
                int idx = parse_expr();
                idx = e_mat_cur(idx);
                int idx_prec = expr_prec;
                expect(']');
                if (tok == '[') {
                    if (adim > 0 && (apta != 0 || dim_next[adim] > 0)) {
                        int step = ptr_elem_bytes(apk, adim, apta);
                        int nxt = epos;
                        e_addr_add(cur, cur_prec, idx, idx_prec, step);
                        eend();
                        cur = nxt; cur_prec = 10;
                        adim = apta ? adim : dim_next[adim];
                        apta = 0;
                        continue;
                    }
                    int step = ptr_elem_bytes(apk, 0, 0);
                    int addr = epos;
                    e_addr_add(cur, cur_prec, idx, idx_prec, step);
                    eend();
                    int nxt = epos;
                    e_rd_addr(addr, apk, 1);
                    eend();
                    cur = nxt; cur_prec = 100;
                    apk = ptr_deref(apk);
                    adim = 0; apta = 0;
                    continue;
                }
                return e_mem_inc(cur, idx, idx_prec, apk, is_inc, 1);
            }
        }
        int vpk = is_sym_ptr(name);
        int vdim = get_sym_dim(name);
        int vpta = get_sym_pta(name);
        int vbt = get_sym_bt(name);
        int vu = (vpk == 0 && bt_is_uns(vbt)) ? 1 : 0;
        int vn = bt_bits(vbt);
        int s = epos;
        if (is_loc_esc(name)) {
            int na = epos; e_py_ident(name); eend();
            return e_mem_inc(na, -1, 100, ptr_add_star(vpk, vbt), is_inc, 1);
        } else if (vpk != 0) {
            int vst = ptr_elem_bytes(vpk, vdim, vpta);
            ech('(');
            e_py_ident(name);
            e_s4(' ', ':', '=', ' ');
            e_py_ident(name);
            if (is_inc) e_s4(' ', '+', ' ', 0);
            else e_s4(' ', '-', ' ', 0);
            e_int(vst);
            ech(')');
        } else if (vu) {
            ech('(');
            e_py_ident(name);
            e_s4(' ', ':', '=', ' ');
            ech('('); e_py_ident(name);
            if (is_inc) e_s4(' ', '+', ' ', '1');
            else e_s4(' ', '-', ' ', '1');
            e_s4(')', ' ', '&', ' '); e_mask(vn);
            ech(')');
        } else if (vpk == 0 && bt_is_fp(vbt)) {
            ech('(');
            e_py_ident(name);
            e_s4(' ', ':', '=', ' ');
            if (vbt == 8 && !opt_float_eval_double) { e_s4('_', 'f', '3', '2'); ech('('); }
            e_py_ident(name);
            if (is_inc) e_s4(' ', '+', ' ', 0);
            else e_s4(' ', '-', ' ', 0);
            e_s4('1', '.', '0', 0);
            if (vbt == 8 && !opt_float_eval_double) ech(')');
            ech(')');
        } else if (opt_trap && vpk == 0) {
            ech('(');
            e_py_ident(name);
            e_s4(' ', ':', '=', ' ');
            if (vn == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
            else { e_s6('_', 'c', 'h', 'k', 's', '('); }
            e_py_ident(name);
            if (is_inc) e_s4(' ', '+', ' ', '1');
            else e_s4(' ', '-', ' ', '1');
            if (vn != 32) { ech(','); ech(' '); e_int(vn); }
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
        expr_is_ptr = vpk;
        expr_dim = vdim; expr_pta = vpta;
        expr_bt = vpk ? 1 : vbt;
        expr_sz = vpk ? 8 : bt_size(vbt);
        expr_prec = 100;
        expr_nonneg = vu;
        expr_is_const = 0;
        expr_dirty = 0; expr_dmul = 0;
        if (vpk == 0) set_expr_bt_rng(vbt); else { expr_has_rng = 0; expr_lo = 0; expr_hi = 0; }
        expr_is_var = 0;
        return s;
    }
    return parse_primary();
}

/* Helper: prepare operand for binary op in target res_bt; materialize if dirty and widening/signed */
int prep_bin_op(int e, int prec, int bt, int dir, int res_bt) {
    int is_u = bt_is_uns(res_bt);
    int rn_ = bt_bits(res_bt); int bn_ = bt_bits(bt);
    if (dir && (!is_u || rn_ > bn_)) {
        e = e_mat(e, prec, bt, 1);
        prec = expr_prec;
        dir = 0;
    }
    if (is_u && !bt_is_uns(bt)) {
        /* signed -> unsigned conversion for /, %, comparisons, bitwise */
        int s = epos;
        e_wrap_bt(e, prec, res_bt);
        eend();
        return s;
    }
    expr_prec = prec;
    return e;
}

int parse_mul() {
    int a = parse_unary();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == '*' || tok == '/' || tok == '%') {
        ldim = 0; lpta = 0;
        int op = tok;
        next_tok();
        int b = parse_unary();
        int rbt = expr_bt;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int rc = expr_is_const; int rcv = expr_cval;
        int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
        int rdir = expr_dirty; int rdm = expr_dmul;
        int res_bt = bt_uac(lbt, rbt);
        if (bt_is_fp(res_bt)) {
            a = e_conv_to(a, lprec, lbt, ldir, lhr, llo, lhi, res_bt); lprec = expr_prec;
            b = e_conv_to(b, rprec, rbt, rdir, rhr, rlo, rhi, res_bt); rprec = expr_prec;
            int s = epos;
            if (op == '*') {
                if (res_bt == 8 && !opt_float_eval_double) {
                    e_s4('_', 'f', '3', '2'); ech('(');
                    ecopy_p(a, lprec, 11); e_s4(' ', '*', ' ', 0); ecopy_p(b, rprec, 12);
                    ech(')'); lprec = 100;
                } else {
                    ecopy_p(a, lprec, 11); e_s4(' ', '*', ' ', 0); ecopy_p(b, rprec, 12);
                    lprec = 11;
                }
            } else {
                if (res_bt == 9 || opt_float_eval_double) {
                    e_s6('_', 'f', 'd', 'i', 'v', '(');
                    ecopy(a); ech(','); ech(' '); ecopy(b); ech(')');
                    lprec = 100;
                } else {
                    e_s6('_', 'f', 'd', 'i', 'v', '3'); e_s4('2', '(', 0, 0);
                    ecopy(a); ech(','); ech(' '); ecopy(b); ech(')');
                    lprec = 100;
                }
            }
            eend();
            a = s; lp = 0; lbt = res_bt; lsz = bt_size(res_bt);
            lhr = 0; llo = 0; lhi = 0; ldir = 0; ldm = 0; lnn = 0; lc = 0; lcv = 0;
            expr_is_var = 0;
            continue;
        }
        int is_u = bt_is_uns(res_bt);
        int rn = bt_bits(res_bt);

        /* Materialize operands if widening/signed, or for / and %, or to cap PyLong growth on chained * */
        if (op == '*') {
            int lbn_ = bt_bits(lbt); int rbn_ = bt_bits(rbt);
            if (ldir && (!is_u || rn > lbn_ || ldm)) {
                a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0;
                if (bt_has_safe_rng(lbt)) { lhr = 1; llo = bt_rng_lo(lbt); lhi = bt_rng_hi(lbt); } else lhr = 0;
            }
            if (rdir && (!is_u || rn > rbn_ || rdm)) {
                b = e_mat(b, rprec, rbt, 1); rprec = expr_prec; rdir = 0; rdm = 0;
                if (bt_has_safe_rng(rbt)) { rhr = 1; rlo = bt_rng_lo(rbt); rhi = bt_rng_hi(rbt); } else rhr = 0;
            }
        } else {
            if (ldir) {
                a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0;
                if (bt_has_safe_rng(lbt)) { lhr = 1; llo = bt_rng_lo(lbt); lhi = bt_rng_hi(lbt); } else lhr = 0;
            }
            if (rdir) {
                b = e_mat(b, rprec, rbt, 1); rprec = expr_prec; rdir = 0; rdm = 0;
                if (bt_has_safe_rng(rbt)) { rhr = 1; rlo = bt_rng_lo(rbt); rhi = bt_rng_hi(rbt); } else rhr = 0;
            }
        }

        /* Compute interval [nlo, nhi] if both sides have safe ranges */
        int nhr = 0; int nlo = 0; int nhi = 0;
        if (op == '*') {
            if (!ldir && !rdir && lhr && rhr && rng_mul_ok(llo, lhi, rlo, rhi)) {
                int p1 = llo * rlo; int p2 = llo * rhi;
                int p3 = lhi * rlo; int p4 = lhi * rhi;
                nlo = p1; if (p2 < nlo) nlo = p2; if (p3 < nlo) nlo = p3; if (p4 < nlo) nlo = p4;
                nhi = p1; if (p2 > nhi) nhi = p2; if (p3 > nhi) nhi = p3; if (p4 > nhi) nhi = p4;
                if (rng_safe(nlo) && rng_safe(nhi)) nhr = 1;
            }
        } else if (op == '/') {
            if (lhr && rc && rcv > 0) {
                nlo = llo / rcv; nhi = lhi / rcv; nhr = 1;
            } else if (is_u && bt_has_safe_rng(res_bt)) {
                nhr = 1; nlo = 0; nhi = bt_rng_hi(res_bt);
            }
        } else {
            if (rc && rcv > 0 && rng_safe(rcv)) {
                nhr = 1;
                nlo = (is_u || lnn || (lhr && llo >= 0)) ? 0 : -(rcv - 1);
                nhi = rcv - 1;
            } else if (is_u && bt_has_safe_rng(res_bt)) {
                nhr = 1; nlo = 0; nhi = bt_rng_hi(res_bt);
            }
        }

        int s = epos;
        int ndir = 0; int ndm = 0;
        if (op == '*') {
            if (is_u) {
                ecopy_p(a, lprec, 11); e_s4(' ', '*', ' ', 0); ecopy_p(b, rprec, 12);
                lprec = 11;
                if (nhr && rng_fits_bt(nlo, nhi, res_bt)) {
                    ndir = 0; ndm = 0;
                } else {
                    ndir = 1; ndm = 1; nhr = 0;
                }
            } else if (opt_trap && !(nhr && rng_fits_bt(nlo, nhi, res_bt))) {
                if (rn == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                else { e_s6('_', 'c', 'h', 'k', 's', '('); }
                ecopy_p(a, lprec, 11); e_s4(' ', '*', ' ', 0); ecopy_p(b, rprec, 12);
                if (rn != 32) { ech(','); ech(' '); e_int(rn); }
                ech(')'); lprec = 100;
            } else {
                ecopy_p(a, lprec, 11); e_s4(' ', '*', ' ', 0); ecopy_p(b, rprec, 12);
                lprec = 11;
            }
        } else if (op == '/') {
            if (opt_trap && !is_u) {
                if (rn == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                else { e_s6('_', 'c', 'h', 'k', 's', '('); }
            }
            e_s6('_', 'c', 'd', 'i', 'v', '(');
            if (is_u && !bt_is_uns(lbt)) e_wrap_bt(a, lprec, res_bt);
            else ecopy(a);
            ech(','); ech(' ');
            if (is_u && !bt_is_uns(rbt)) e_wrap_bt(b, rprec, res_bt);
            else ecopy(b);
            ech(')');
            if (opt_trap && !is_u) {
                if (rn != 32) { ech(','); ech(' '); e_int(rn); }
                ech(')');
            }
            lprec = 100;
        } else {
            e_s6('_', 'c', 'm', 'o', 'd', '(');
            if (is_u && !bt_is_uns(lbt)) e_wrap_bt(a, lprec, res_bt);
            else ecopy(a);
            ech(','); ech(' ');
            if (is_u && !bt_is_uns(rbt)) e_wrap_bt(b, rprec, res_bt);
            else ecopy(b);
            ech(')');
            lprec = 100;
        }
        eend();
        a = s;
        lp = 0;
        lbt = res_bt;
        lsz = bt_size(res_bt);
        lhr = nhr; llo = nlo; lhi = nhi;
        ldir = ndir; ldm = ndm;
        lnn = (is_u || (lnn && rnn) || (lhr && llo >= 0)) ? 1 : 0;
        lc = 0; lcv = 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    return a;
}

int parse_add() {
    int a = parse_mul();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == '+' || tok == '-') {
        int op = tok;
        next_tok();
        int b = parse_mul();
        int rp = expr_is_ptr;
        int rdim = expr_dim; int rpta = expr_pta;
        int rbt = expr_bt;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
        int rdir = expr_dirty; int rdm = expr_dmul;
        if (lp && !rp) {
            if (rdir) { b = e_mat(b, rprec, rbt, 1); rprec = expr_prec; rdir = 0; }
            int step = ptr_elem_bytes(lp, ldim, lpta);
            int s = epos;
            ecopy_p(a, lprec, 10);
            if (op == '-') {
                e_s4(' ', '-', ' ', 0);
                if (step > 1) e_mul_stride(b, rprec, step);
                else ecopy_p(b, rprec, 11);
            } else {
                e_s4(' ', '+', ' ', 0);
                e_mul_stride(b, rprec, step);
            }
            eend();
            a = s;
            if (ldim > 0 && lpta == 0) {
                ldim = dim_next[ldim];
                lpta = (ldim > 0) ? 1 : 0;
            }
            lbt = 1;
            lsz = 8;
            lprec = 10;
            lnn = 0;
            lc = 0; lcv = 0;
            lhr = 0; llo = 0; lhi = 0; ldir = 0; ldm = 0;
        } else if (!lp && rp && op == '+') {
            if (ldir) { a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; }
            int step = ptr_elem_bytes(rp, rdim, rpta);
            int s = epos;
            ecopy_p(b, rprec, 10);
            e_s4(' ', '+', ' ', 0);
            e_mul_stride(a, lprec, step);
            eend();
            a = s;
            lp = rp;
            if (rdim > 0 && rpta == 0) {
                ldim = dim_next[rdim];
                lpta = (ldim > 0) ? 1 : 0;
            } else {
                ldim = rdim; lpta = rpta;
            }
            lbt = 1;
            lsz = 8;
            lprec = 10;
            lnn = 0;
            lc = 0; lcv = 0;
            lhr = 0; llo = 0; lhi = 0; ldir = 0; ldm = 0;
        } else if (lp && rp && op == '-') {
            int step = ptr_elem_bytes(lp, ldim, lpta);
            int s = epos;
            if (opt_trap && !opt_no_asan) {
                e_s6('_', 'p', 'd', 'i', 'f', 'f');
                e_s4('_', 't', '(', 0);
                ecopy(a); ech(','); ech(' '); ecopy(b); ech(','); ech(' '); e_int(step); ech(')');
                lprec = 100;
            } else if (step == 1) {
                ecopy_p(a, lprec, 10); e_s4(' ', '-', ' ', 0); ecopy_p(b, rprec, 11);
                lprec = 10;
            } else {
                e_s6('_', 'c', 'd', 'i', 'v', '(');
                ecopy_p(a, lprec, 10); e_s4(' ', '-', ' ', 0); ecopy_p(b, rprec, 11);
                ech(','); ech(' '); e_int(step); ech(')');
                lprec = 100;
            }
            eend();
            a = s;
            lp = 0; ldim = 0; lpta = 0;
            lbt = 1064;
            lsz = 8;
            lnn = 0;
            lc = 0; lcv = 0;
            lhr = 0; llo = 0; lhi = 0; ldir = 0; ldm = 0;
        } else {
            int res_bt = bt_uac(lbt, rbt);
            if (bt_is_fp(res_bt)) {
                a = e_conv_to(a, lprec, lbt, ldir, lhr, llo, lhi, res_bt); lprec = expr_prec;
                b = e_conv_to(b, rprec, rbt, rdir, rhr, rlo, rhi, res_bt); rprec = expr_prec;
                int s = epos;
                if (res_bt == 8 && !opt_float_eval_double) {
                    e_s4('_', 'f', '3', '2'); ech('(');
                    ecopy_p(a, lprec, 10); ech(' '); ech(op); ech(' '); ecopy_p(b, rprec, 11);
                    ech(')'); lprec = 100;
                } else {
                    ecopy_p(a, lprec, 10); ech(' '); ech(op); ech(' '); ecopy_p(b, rprec, 11);
                    lprec = 10;
                }
                eend();
                a = s; lp = 0; ldim = 0; lpta = 0; lbt = res_bt; lsz = bt_size(res_bt);
                lhr = 0; llo = 0; lhi = 0; ldir = 0; ldm = 0; lnn = 0; lc = 0; lcv = 0;
                expr_is_var = 0;
                continue;
            }
            int is_u = bt_is_uns(res_bt);
            int rn = bt_bits(res_bt);
            int lbn_ = bt_bits(lbt); int rbn_ = bt_bits(rbt);
            if (ldir && (!is_u || rn > lbn_)) {
                a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0;
                if (bt_has_safe_rng(lbt)) { lhr = 1; llo = bt_rng_lo(lbt); lhi = bt_rng_hi(lbt); } else lhr = 0;
            }
            if (rdir && (!is_u || rn > rbn_)) {
                b = e_mat(b, rprec, rbt, 1); rprec = expr_prec; rdir = 0; rdm = 0;
                if (bt_has_safe_rng(rbt)) { rhr = 1; rlo = bt_rng_lo(rbt); rhi = bt_rng_hi(rbt); } else rhr = 0;
            }
            int nhr = 0; int nlo = 0; int nhi = 0;
            if (!ldir && !rdir && lhr && rhr) {
                if (op == '+' && safe_add_ok(llo, rlo) && safe_add_ok(lhi, rhi)) {
                    nlo = llo + rlo; nhi = lhi + rhi; nhr = 1;
                } else if (op == '-' && safe_sub_ok(llo, rhi) && safe_sub_ok(lhi, rlo)) {
                    nlo = llo - rhi; nhi = lhi - rlo; nhr = 1;
                }
            }
            int s = epos;
            int ndir = 0; int ndm = 0;
            if (is_u) {
                ecopy_p(a, lprec, 10); ech(' '); ech(op); ech(' '); ecopy_p(b, rprec, 11);
                lprec = 10;
                if (nhr && rng_fits_bt(nlo, nhi, res_bt)) {
                    ndir = 0; ndm = 0;
                } else {
                    ndir = 1; ndm = (ldm || rdm) ? 1 : 0; nhr = 0;
                }
            } else if (opt_trap && !(nhr && rng_fits_bt(nlo, nhi, res_bt))) {
                if (rn == 32) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                else { e_s6('_', 'c', 'h', 'k', 's', '('); }
                ecopy_p(a, lprec, 10); ech(' '); ech(op); ech(' '); ecopy_p(b, rprec, 11);
                if (rn != 32) { ech(','); ech(' '); e_int(rn); }
                ech(')'); lprec = 100;
            } else {
                ecopy_p(a, lprec, 10); ech(' '); ech(op); ech(' '); ecopy_p(b, rprec, 11);
                lprec = 10;
            }
            eend();
            a = s;
            lp = 0; ldim = 0; lpta = 0;
            lbt = res_bt;
            lsz = bt_size(res_bt);
            lhr = nhr; llo = nlo; lhi = nhi;
            ldir = ndir; ldm = ndm;
            lnn = (is_u || (op == '+' && lnn && rnn) || (lhr && llo >= 0)) ? 1 : 0;
            lc = 0; lcv = 0;
            expr_is_var = 0;
        }
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    return a;
}

int parse_shift() {
    int a = parse_add();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == 26 || tok == 27) {
        ldim = 0; lpta = 0;
        int op = tok;
        next_tok();
        int b = parse_add();
        /* Shift count MUST always be materialized */
        b = e_mat_cur(b);
        int rprec = expr_prec;
        int rc = expr_is_const; int rcv = expr_cval;
        int res_bt = bt_promote(lbt);
        int is_u = bt_is_uns(res_bt);
        int rn = bt_bits(res_bt);
        /* For >> (and under --trap), left operand MUST be materialized */
        int lbn_ = bt_bits(lbt);
        if (ldir && (op == 27 || opt_trap || !is_u || rn > lbn_)) {
            a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0;
            if (bt_has_safe_rng(lbt)) { lhr = 1; llo = bt_rng_lo(lbt); lhi = bt_rng_hi(lbt); } else lhr = 0;
        }
        int nhr = 0; int nlo = 0; int nhi = 0;
        if (!ldir && lhr && rc && rcv >= 0 && rcv < 30) {
            if (op == 26) {
                if (llo >= 0 && lhi <= (1073741823 >> rcv)) {
                    nlo = llo << rcv; nhi = lhi << rcv; nhr = 1;
                }
            } else {
                nlo = c_asr(llo, rcv); nhi = c_asr(lhi, rcv); nhr = 1;
            }
        }
        int s = epos;
        int ndir = 0; int ndm = 0;
        if (opt_trap) {
            if (!is_u) {
                if (rn == 32) {
                    if (op == 26) e_s6('_', 's', 'h', 'l', '3', '2');
                    else e_s6('_', 's', 'h', 'r', '3', '2');
                    ech('('); ecopy(a); ech(','); ech(' '); ecopy(b); ech(')');
                } else {
                    if (op == 26) e_s6('_', 's', 'h', 'l', 's', '(');
                    else e_s6('_', 's', 'h', 'r', 's', '(');
                    ecopy(a); ech(','); ech(' '); ecopy(b); ech(','); ech(' '); e_int(rn); ech(')');
                }
            } else {
                if (op == 26) e_s6('_', 's', 'h', 'l', 'u', '(');
                else e_s6('_', 's', 'h', 'r', 'u', '(');
                ecopy(a); ech(','); ech(' '); ecopy(b); ech(','); ech(' '); e_int(rn); ech(')');
            }
            lprec = 100;
            if (is_u && !nhr && bt_has_safe_rng(res_bt)) { nhr = 1; nlo = 0; nhi = bt_rng_hi(res_bt); }
        } else {
            ecopy_p(a, lprec, 9);
            if (op == 26) e_s4(' ', '<', '<', ' ');
            else e_s4(' ', '>', '>', ' ');
            ecopy_p(b, rprec, 10);
            lprec = 9;
            if (op == 26 && is_u) {
                if (nhr && rng_fits_bt(nlo, nhi, res_bt)) { ndir = 0; ndm = 0; }
                else { ndir = 1; ndm = ldm; nhr = 0; }
            } else if (op == 27 && is_u && !nhr && bt_has_safe_rng(res_bt)) {
                nhr = 1; nlo = 0; nhi = bt_rng_hi(res_bt);
            }
        }
        eend();
        a = s;
        lp = 0;
        lbt = res_bt;
        lsz = bt_size(res_bt);
        lhr = nhr; llo = nlo; lhi = nhi;
        ldir = ndir; ldm = ndm;
        lnn = (is_u || (op == 27 && lnn) || (lhr && llo >= 0)) ? 1 : 0;
        lc = 0; lcv = 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    return a;
}

int parse_rel() {
    int a = parse_shift();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == '<' || tok == '>' || tok == 22 || tok == 23) {
        ldim = 0; lpta = 0;
        int op = tok;
        next_tok();
        int b = parse_shift();
        int rp = expr_is_ptr;
        int rbt = expr_bt;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int rdir = expr_dirty;
        /* Comparisons require materialized operands */
        if (ldir) { a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0; }
        if (rdir) { b = e_mat(b, rprec, rbt, 1); rprec = expr_prec; rdir = 0; }
        if (lp && rp && opt_trap && !opt_no_asan) {
            int s = epos;
            if (op == '<') e_s6('_', 'p', 'l', 't', '(', 0);
            else if (op == '>') e_s6('_', 'p', 'g', 't', '(', 0);
            else if (op == 22) e_s6('_', 'p', 'l', 'e', '(', 0);
            else e_s6('_', 'p', 'g', 'e', '(', 0);
            ecopy(a); ech(','); ech(' '); ecopy(b); ech(')');
            eend();
            a = s; lp = 0; lbt = 1; lsz = 4; lprec = 100;
            lnn = 1; lc = 0; lcv = 0; lhr = 1; llo = 0; lhi = 1; ldir = 0; ldm = 0;
            continue;
        }
        int res_bt = bt_uac(lbt, rbt);
        if (bt_is_fp(res_bt)) {
            a = e_conv_to(a, lprec, lbt, 0, 0, 0, 0, res_bt); lprec = expr_prec;
            b = e_conv_to(b, rprec, rbt, 0, 0, 0, 0, res_bt); rprec = expr_prec;
            int s = epos;
            e_s6('(', '1', ' ', 'i', 'f', ' ');
            ecopy_p(a, lprec, 6);
            if (op == '<') e_s4(' ', '<', ' ', 0);
            else if (op == '>') e_s4(' ', '>', ' ', 0);
            else if (op == 22) e_s4(' ', '<', '=', ' ');
            else e_s4(' ', '>', '=', ' ');
            ecopy_p(b, rprec, 6);
            e_s6(' ', 'e', 'l', 's', 'e', ' ');
            ech('0'); ech(')');
            eend();
            a = s; lp = 0; lbt = 1; lsz = 4; lprec = 100;
            lnn = 1; lc = 0; lcv = 0; lhr = 1; llo = 0; lhi = 1; ldir = 0; ldm = 0;
            continue;
        }
        int is_u = bt_is_uns(res_bt);
        int lu = bt_is_uns(lbt);
        int ru = bt_is_uns(rbt);
        if (!in_sizeof && is_u && lu != ru) {
            int s_nn = (!lu) ? lnn : rnn;
            if (!s_nn) {
                warn_loc();
                fprintf(stderr, "comparison of integers of different signs\n");
            }
        }
        int s = epos;
        if (is_u && !lu) {
            int saved_p = expr_prec;
            e_wrap_bt(a, lprec, res_bt);
            expr_prec = saved_p;
        } else {
            ecopy_p(a, lprec, 6);
        }
        if (op == '<') e_s4(' ', '<', ' ', 0);
        else if (op == '>') e_s4(' ', '>', ' ', 0);
        else if (op == 22) e_s4(' ', '<', '=', ' ');
        else e_s4(' ', '>', '=', ' ');
        if (is_u && !ru) {
            int saved_p = expr_prec;
            e_wrap_bt(b, rprec, res_bt);
            expr_prec = saved_p;
        } else {
            ecopy_p(b, rprec, 6);
        }
        eend();
        a = s;
        lp = 0;
        lbt = 1;
        lsz = 4;
        lprec = 5;
        lnn = 1; lc = 0; lcv = 0;
        lhr = 1; llo = 0; lhi = 1; ldir = 0; ldm = 0;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    if (lprec == 5) { expr_nonneg = 1; expr_is_var = 0; }
    return a;
}

int parse_eq() {
    int a = parse_rel();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == 20 || tok == 21) {
        ldim = 0; lpta = 0;
        int op = tok;
        next_tok();
        int b = parse_rel();
        int rbt = expr_bt;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int rdir = expr_dirty;
        if (ldir) { a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0; }
        if (rdir) { b = e_mat(b, rprec, rbt, 1); rprec = expr_prec; rdir = 0; }
        int res_bt = bt_uac(lbt, rbt);
        if (bt_is_fp(res_bt)) {
            a = e_conv_to(a, lprec, lbt, 0, 0, 0, 0, res_bt); lprec = expr_prec;
            b = e_conv_to(b, rprec, rbt, 0, 0, 0, 0, res_bt); rprec = expr_prec;
            int s = epos;
            e_s6('(', '1', ' ', 'i', 'f', ' ');
            ecopy_p(a, lprec, 6);
            if (op == 20) e_s4(' ', '=', '=', ' ');
            else e_s4(' ', '!', '=', ' ');
            ecopy_p(b, rprec, 6);
            e_s6(' ', 'e', 'l', 's', 'e', ' ');
            ech('0'); ech(')');
            eend();
            a = s; lp = 0; lbt = 1; lsz = 4; lprec = 100;
            lnn = 1; lc = 0; lcv = 0; lhr = 1; llo = 0; lhi = 1; ldir = 0; ldm = 0;
            continue;
        }
        int is_u = bt_is_uns(res_bt);
        int lu = bt_is_uns(lbt);
        int ru = bt_is_uns(rbt);
        if (!in_sizeof && is_u && lu != ru) {
            int s_nn = (!lu) ? lnn : rnn;
            if (!s_nn) {
                warn_loc();
                fprintf(stderr, "comparison of integers of different signs\n");
            }
        }
        int s = epos;
        if (is_u && !lu) {
            int saved_p = expr_prec;
            e_wrap_bt(a, lprec, res_bt);
            expr_prec = saved_p;
        } else {
            ecopy_p(a, lprec, 6);
        }
        if (op == 20) e_s4(' ', '=', '=', ' ');
        else e_s4(' ', '!', '=', ' ');
        if (is_u && !ru) {
            int saved_p = expr_prec;
            e_wrap_bt(b, rprec, res_bt);
            expr_prec = saved_p;
        } else {
            ecopy_p(b, rprec, 6);
        }
        eend();
        a = s;
        lp = 0;
        lbt = 1;
        lsz = 4;
        lprec = 5;
        lnn = 1; lc = 0; lcv = 0;
        lhr = 1; llo = 0; lhi = 1; ldir = 0; ldm = 0;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    if (lprec == 5) { expr_nonneg = 1; expr_is_var = 0; }
    return a;
}

int parse_bitand() {
    int a = parse_eq();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == '&') {
        ldim = 0; lpta = 0;
        next_tok();
        int b = parse_eq();
        int rbt = expr_bt;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int rc = expr_is_const; int rcv = expr_cval;
        int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
        int rdir = expr_dirty; int rdm = expr_dmul;
        int res_bt = bt_uac(lbt, rbt);
        int is_u = bt_is_uns(res_bt);
        /* Special case: & K where K >= 0 fits in res_bt clears upper bits automatically */
        int rc_clears = (rc && rcv >= 0 && rng_safe(rcv) && (!is_u || rng_fits_bt(0, rcv, res_bt))) ? 1 : 0;
        int lc_clears = (lc && lcv >= 0 && rng_safe(lcv) && (!is_u || rng_fits_bt(0, lcv, res_bt))) ? 1 : 0;
        int rn_ = bt_bits(res_bt); int lbn_ = bt_bits(lbt); int rbn_ = bt_bits(rbt);
        if (ldir && (!is_u || (rn_ > lbn_ && !(rc_clears && rng_fits_bt(0, rcv, lbt))))) {
            a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0;
        }
        if (rdir && (!is_u || (rn_ > rbn_ && !(lc_clears && rng_fits_bt(0, lcv, rbt))))) {
            b = e_mat(b, rprec, rbt, 1); rprec = expr_prec; rdir = 0; rdm = 0;
        }
        int s = epos;
        if (is_u && !bt_is_uns(lbt) && !rc_clears) e_wrap_bt(a, lprec, res_bt);
        else ecopy_p(a, lprec, 8);
        e_s4(' ', '&', ' ', 0);
        if (is_u && !bt_is_uns(rbt) && !lc_clears) e_wrap_bt(b, rprec, res_bt);
        else ecopy_p(b, rprec, 9);
        eend();
        int nhr = 0; int nlo = 0; int nhi = 0;
        int ndir = 0; int ndm = 0;
        if (rc_clears) {
            nhr = 1; nlo = 0; nhi = rcv; ndir = 0; ndm = 0;
        } else if (lc_clears) {
            nhr = 1; nlo = 0; nhi = lcv; ndir = 0; ndm = 0;
        } else {
            ndir = (is_u && (ldir || rdir)) ? 1 : 0;
            ndm = ndir ? ((ldm || rdm) ? 1 : 0) : 0;
            if (!ndir) {
                if (lhr && llo >= 0 && rhr && rlo >= 0) {
                    nhr = 1; nlo = 0; nhi = (lhi < rhi) ? lhi : rhi;
                } else if (lhr && llo >= 0) {
                    nhr = 1; nlo = 0; nhi = lhi;
                } else if (rhr && rlo >= 0) {
                    nhr = 1; nlo = 0; nhi = rhi;
                } else if (is_u && bt_has_safe_rng(res_bt)) {
                    nhr = 1; nlo = 0; nhi = bt_rng_hi(res_bt);
                }
            }
        }
        a = s;
        lp = 0;
        lbt = res_bt;
        lsz = bt_size(res_bt);
        lprec = 8;
        lhr = nhr; llo = nlo; lhi = nhi;
        ldir = ndir; ldm = ndm;
        lnn = (is_u || lnn || rnn || (lhr && llo >= 0)) ? 1 : 0;
        lc = 0; lcv = 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    return a;
}

int parse_bitxor() {
    int a = parse_bitand();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == '^') {
        ldim = 0; lpta = 0;
        next_tok();
        int b = parse_bitand();
        int rbt = expr_bt;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
        int rdir = expr_dirty; int rdm = expr_dmul;
        int res_bt = bt_uac(lbt, rbt);
        int is_u = bt_is_uns(res_bt);
        int rn_ = bt_bits(res_bt); int lbn_ = bt_bits(lbt); int rbn_ = bt_bits(rbt);
        if (ldir && (!is_u || rn_ > lbn_)) {
            a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0;
        }
        if (rdir && (!is_u || rn_ > rbn_)) {
            b = e_mat(b, rprec, rbt, 1); rprec = expr_prec; rdir = 0; rdm = 0;
        }
        int s = epos;
        if (is_u && !bt_is_uns(lbt)) e_wrap_bt(a, lprec, res_bt);
        else ecopy_p(a, lprec, 7);
        e_s4(' ', '^', ' ', 0);
        if (is_u && !bt_is_uns(rbt)) e_wrap_bt(b, rprec, res_bt);
        else ecopy_p(b, rprec, 8);
        eend();
        int ndir = (is_u && (ldir || rdir)) ? 1 : 0;
        int ndm = ndir ? ((ldm || rdm) ? 1 : 0) : 0;
        int nhr = 0; int nlo = 0; int nhi = 0;
        if (!ndir) {
            if (lhr && llo >= 0 && rhr && rlo >= 0) {
                int mx = (lhi > rhi) ? lhi : rhi;
                nhr = 1; nlo = 0; nhi = rng_bitor_hi(mx);
            } else if (is_u && bt_has_safe_rng(res_bt)) {
                nhr = 1; nlo = 0; nhi = bt_rng_hi(res_bt);
            }
        }
        a = s;
        lp = 0;
        lbt = res_bt;
        lsz = bt_size(res_bt);
        lprec = 7;
        lhr = nhr; llo = nlo; lhi = nhi;
        ldir = ndir; ldm = ndm;
        lnn = (is_u || (lnn && rnn) || (lhr && llo >= 0)) ? 1 : 0;
        lc = 0; lcv = 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    return a;
}

int parse_bitor() {
    int a = parse_bitxor();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == '|') {
        ldim = 0; lpta = 0;
        next_tok();
        int b = parse_bitxor();
        int rbt = expr_bt;
        int rprec = expr_prec;
        int rnn = expr_nonneg;
        int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
        int rdir = expr_dirty; int rdm = expr_dmul;
        int res_bt = bt_uac(lbt, rbt);
        int is_u = bt_is_uns(res_bt);
        int rn_ = bt_bits(res_bt); int lbn_ = bt_bits(lbt); int rbn_ = bt_bits(rbt);
        if (ldir && (!is_u || rn_ > lbn_)) {
            a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0;
        }
        if (rdir && (!is_u || rn_ > rbn_)) {
            b = e_mat(b, rprec, rbt, 1); rprec = expr_prec; rdir = 0; rdm = 0;
        }
        int s = epos;
        if (is_u && !bt_is_uns(lbt)) e_wrap_bt(a, lprec, res_bt);
        else ecopy_p(a, lprec, 6);
        e_s4(' ', '|', ' ', 0);
        if (is_u && !bt_is_uns(rbt)) e_wrap_bt(b, rprec, res_bt);
        else ecopy_p(b, rprec, 7);
        eend();
        int ndir = (is_u && (ldir || rdir)) ? 1 : 0;
        int ndm = ndir ? ((ldm || rdm) ? 1 : 0) : 0;
        int nhr = 0; int nlo = 0; int nhi = 0;
        if (!ndir) {
            if (lhr && llo >= 0 && rhr && rlo >= 0) {
                int mx = (lhi > rhi) ? lhi : rhi;
                nhr = 1; nlo = 0; nhi = rng_bitor_hi(mx);
            } else if (is_u && bt_has_safe_rng(res_bt)) {
                nhr = 1; nlo = 0; nhi = bt_rng_hi(res_bt);
            }
        }
        a = s;
        lp = 0;
        lbt = res_bt;
        lsz = bt_size(res_bt);
        lprec = 6;
        lhr = nhr; llo = nlo; lhi = nhi;
        ldir = ndir; ldm = ndm;
        lnn = (is_u || (lnn && rnn) || (lhr && llo >= 0)) ? 1 : 0;
        lc = 0; lcv = 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    return a;
}

int parse_and() {
    int a = parse_bitor();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == 24) {
        ldim = 0; lpta = 0;
        if (ldir) { a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0; }
        next_tok();
        eu_reset();
        int b = parse_bitor();
        b = e_mat_cur(b);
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
        lbt = 1;
        lsz = 4;
        lprec = 1;
        lnn = 1; lc = 0; lcv = 0;
        lhr = 1; llo = 0; lhi = 1; ldir = 0; ldm = 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    return a;
}

int parse_or() {
    int a = parse_and();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int lprec = expr_prec;
    int lnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    while (tok == 25) {
        ldim = 0; lpta = 0;
        if (ldir) { a = e_mat(a, lprec, lbt, 1); lprec = expr_prec; ldir = 0; ldm = 0; }
        next_tok();
        eu_reset();
        int b = parse_and();
        b = e_mat_cur(b);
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
        lbt = 1;
        lsz = 4;
        lprec = 1;
        lnn = 1; lc = 0; lcv = 0;
        lhr = 1; llo = 0; lhi = 1; ldir = 0; ldm = 0;
        expr_is_var = 0;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = lprec;
    expr_nonneg = lnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    return a;
}

int parse_ternary() {
    int c = parse_or();
    int lp = expr_is_ptr;
    int ldim = expr_dim; int lpta = expr_pta;
    int lbt = expr_bt;
    int lsz = expr_sz;
    int cprec = expr_prec;
    int cnn = expr_nonneg;
    int lc = expr_is_const; int lcv = expr_cval;
    int lhr = expr_has_rng; int llo = expr_lo; int lhi = expr_hi;
    int ldir = expr_dirty; int ldm = expr_dmul;
    if (tok == '?') {
        if (ldir) { c = e_mat(c, cprec, lbt, 1); cprec = expr_prec; ldir = 0; ldm = 0; }
        next_tok();
        eu_reset();
        int tv = parse_expr();
        tv = e_mat_cur(tv);
        int tp = expr_is_ptr;
        int tdim = expr_dim; int tpta = expr_pta;
        int tbt = expr_bt;
        int tprec = expr_prec;
        int tnn = expr_nonneg;
        int thr = expr_has_rng; int tlo = expr_lo; int thi = expr_hi;
        expect(':');
        eu_reset();
        int fv = parse_ternary();
        fv = e_mat_cur(fv);
        int fp = expr_is_ptr;
        int fdim = expr_dim; int fpta = expr_pta;
        int fbt = expr_bt;
        int fprec = expr_prec;
        int fnn = expr_nonneg;
        int fhr = expr_has_rng; int flo = expr_lo; int fhi = expr_hi;
        if ((tp == 0 && fp != 0) || (tp == 7 && fp != 0 && fp != 7)) {
            tp = fp; tdim = fdim; tpta = fpta;
        }
        int res_bt = tp ? 1 : bt_uac(tbt, fbt);
        int is_u = (!tp && bt_is_uns(res_bt)) ? 1 : 0;
        if (!tp && bt_is_fp(res_bt)) {
            tv = e_conv_to(tv, tprec, tbt, 0, 0, 0, 0, res_bt); tprec = expr_prec;
            fv = e_conv_to(fv, fprec, fbt, 0, 0, 0, 0, res_bt); fprec = expr_prec;
        }
        int s = epos;
        if (is_u && !bt_is_uns(tbt)) e_wrap_bt(tv, tprec, res_bt);
        else ecopy_p(tv, tprec, 2);
        e_s4(' ', 'i', 'f', ' ');
        ecopy_p(c, cprec, 2);
        e_s6(' ', 'e', 'l', 's', 'e', ' ');
        if (is_u && !bt_is_uns(fbt)) e_wrap_bt(fv, fprec, res_bt);
        else ecopy_p(fv, fprec, 1);
        eend();
        expr_is_ptr = tp;
        expr_dim = tdim; expr_pta = tpta;
        expr_bt = res_bt;
        expr_sz = tp ? 8 : bt_size(res_bt);
        expr_prec = 1;
        expr_dirty = 0; expr_dmul = 0;
        if (!tp && thr && fhr && !(is_u && (!bt_is_uns(tbt) || !bt_is_uns(fbt)))) {
            expr_has_rng = 1;
            expr_lo = (tlo < flo) ? tlo : flo;
            expr_hi = (thi > fhi) ? thi : fhi;
        } else if (!tp && is_u && bt_has_safe_rng(res_bt)) {
            set_expr_bt_rng(res_bt);
        } else {
            expr_has_rng = 0; expr_lo = 0; expr_hi = 0;
        }
        expr_nonneg = (is_u || (tnn && fnn) || (expr_has_rng && expr_lo >= 0)) ? 1 : 0;
        expr_is_const = 0;
        expr_is_var = 0;
        return s;
    }
    expr_is_ptr = lp;
    expr_dim = ldim; expr_pta = lpta;
    expr_bt = lbt;
    expr_sz = lsz;
    expr_prec = cprec;
    expr_nonneg = cnn;
    expr_is_const = lc; expr_cval = lcv;
    expr_has_rng = lhr; expr_lo = llo; expr_hi = lhi;
    expr_dirty = ldir; expr_dmul = ldm;
    return c;
}

int parse_assign() {
    if (tok == '*' && (ft_mode || inl_sp > 0)) {
        int saved_ft = cur_tok_pos();
        int saved_epos = epos;
        next_tok();
        int lhs = parse_unary();
        int lptr_bt = expr_is_ptr;
        int lhs_var = expr_is_var;
        if (is_assign_op(tok)) {
            int op = tok;
            next_tok();
            int rhs = parse_assign();
            int rbt = expr_bt; int rprec = expr_prec;
            int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
            int rdir = expr_dirty;
            if (op != '=') {
                rhs = e_mat(rhs, rprec, rbt, rdir); rprec = expr_prec;
                return e_mem_aug(lhs, lhs_var, -1, 100, lptr_bt, op, rhs, rbt, rprec);
            }
            int dpk = ptr_deref(lptr_bt);
            int cv_rhs = dpk ? e_mat(rhs, rprec, rbt, rdir) : e_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(lptr_bt));
            int s = epos;
            e_wr_addr(lhs, cv_rhs, lptr_bt, 1);
            eend();
            if (dpk != 0) {
                expr_is_ptr = dpk;
                expr_dim = 0; expr_pta = 0;
                expr_bt = 1; expr_sz = 8; expr_prec = 100;
                expr_nonneg = 0; expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                expr_has_rng = 0; expr_lo = 0; expr_hi = 0; expr_is_var = 0;
                return s;
            }
            expr_is_ptr = 0;
            expr_dim = 0; expr_pta = 0;
            int eb = ptr_bt(lptr_bt);
            expr_bt = (eb != 0 && eb != 7) ? eb : 1;
            expr_sz = bt_size(expr_bt);
            expr_prec = 100;
            expr_nonneg = bt_is_uns(expr_bt);
            expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
            set_expr_bt_rng(expr_bt);
            expr_is_var = 0;
            return s;
        }
        tok_restore(saved_ft);
        epos = saved_epos;
    }
    if (tok == 1 && (ft_mode || inl_sp > 0)) {
        int saved_ft = cur_tok_pos();
        int saved_epos = epos;
        int n_e = epos;
        if (tok_num_str >= 0) epool(tok_num_str);
        else e_int(tok_num);
        eend();
        next_tok();
        if (tok == '[') {
            int depth = 1;
            int p = cur_tok_pos();
            int pend = cur_tok_end();
            while (p < pend && depth > 0) {
                if (tok_at(p) == '[') depth++;
                else if (tok_at(p) == ']') depth--;
                p++;
            }
            if (p < pend && is_assign_op(tok_at(p))) {
                next_tok();
                int base = parse_expr();
                base = e_mat_cur(base);
                int bpk = expr_is_ptr;
                int bprec = expr_prec;
                expect(']');
                int op = tok;
                next_tok();
                int rhs = parse_assign();
                int rbt = expr_bt; int rprec = expr_prec;
                int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
                int rdir = expr_dirty;
                if (op != '=') {
                    rhs = e_mat(rhs, rprec, rbt, rdir); rprec = expr_prec;
                    if (bprec < 10) { int w = epos; ech('('); ecopy(base); ech(')'); eend(); base = w; }
                    return e_mem_aug(base, 0, n_e, 100, bpk, op, rhs, rbt, rprec);
                }
                int dpk = ptr_deref(bpk);
                int step = ptr_elem_bytes(bpk, 0, 0);
                int addr_e = epos;
                e_addr_add(base, bprec, n_e, 100, step);
                eend();
                int cv_rhs = dpk ? e_mat(rhs, rprec, rbt, rdir) : e_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(bpk));
                int s = epos;
                e_wr_addr(addr_e, cv_rhs, bpk, 1);
                eend();
                if (dpk != 0) {
                    expr_is_ptr = dpk;
                    expr_dim = 0; expr_pta = 0;
                    expr_bt = 1; expr_sz = 8; expr_prec = 100;
                    expr_nonneg = 0; expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                    expr_has_rng = 0; expr_lo = 0; expr_hi = 0; expr_is_var = 0;
                    return s;
                }
                expr_is_ptr = 0;
                expr_dim = 0; expr_pta = 0;
                int eb = ptr_bt(bpk);
                expr_bt = (eb != 0 && eb != 7) ? eb : 1;
                expr_sz = bt_size(expr_bt);
                expr_prec = 100;
                expr_nonneg = bt_is_uns(expr_bt);
                expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                set_expr_bt_rng(expr_bt);
                expr_is_var = 0;
                return s;
            }
        }
        tok_restore(saved_ft);
        epos = saved_epos;
    }
    if (tok == '(' && (ft_mode || inl_sp > 0)) {
        int saved_ft = cur_tok_pos();
        int saved_epos = epos;
        int pd = 1;
        int p = cur_tok_pos();
        int pend = cur_tok_end();
        while (p < pend && pd > 0) {
            if (tok_at(p) == '(') pd++;
            else if (tok_at(p) == ')') pd--;
            p++;
        }
        if (p < pend && tok_at(p) == '[') {
            int n_br = 0;
            while (p < pend && tok_at(p) == '[') {
                int bd = 1;
                p++;
                while (p < pend && bd > 0) {
                    if (tok_at(p) == '[') bd++;
                    else if (tok_at(p) == ']') bd--;
                    p++;
                }
                n_br++;
            }
            if (p < pend && is_assign_op(tok_at(p))) {
                next_tok();
                int lhs = parse_expr();
                lhs = e_mat_cur(lhs);
                int lp = expr_is_ptr; int ldim = expr_dim; int lpta = expr_pta; int lprec = expr_prec;
                expect(')');
                int cur = lhs; int cur_prec = lprec; int bpk = lp; int bdim = ldim; int bpta = lpta;
                int sub_e = 0; int sub_prec = 100;
                int bi = 0;
                while (bi < n_br) {
                    expect('[');
                    int idx = parse_expr();
                    idx = e_mat_cur(idx);
                    int idx_p = expr_is_ptr; int idx_dim = expr_dim; int idx_pta = expr_pta;
                    int idx_prec = expr_prec;
                    expect(']');
                    if (bi == 0 && bpk == 0 && idx_p != 0) {
                        int tmp_c = cur; int tmp_p = cur_prec;
                        cur = idx; cur_prec = idx_prec; bpk = idx_p; bdim = idx_dim; bpta = idx_pta;
                        idx = tmp_c; idx_prec = tmp_p;
                    }
                    if (bi < n_br - 1) {
                        if (bdim > 0 && (bpta != 0 || dim_next[bdim] > 0)) {
                            int step = ptr_elem_bytes(bpk, bdim, bpta);
                            int nxt = epos;
                            e_addr_add(cur, cur_prec, idx, idx_prec, step);
                            eend();
                            cur = nxt; cur_prec = 10;
                            bdim = bpta ? bdim : dim_next[bdim]; bpta = 0;
                        } else {
                            int step = ptr_elem_bytes(bpk, 0, 0);
                            int addr_e = epos;
                            e_addr_add(cur, cur_prec, idx, idx_prec, step);
                            eend();
                            int nxt = epos;
                            e_rd_addr(addr_e, bpk, 1);
                            eend();
                            cur = nxt; cur_prec = 100;
                            bpk = ptr_deref(bpk);
                        }
                    } else {
                        sub_e = idx; sub_prec = idx_prec;
                    }
                    bi++;
                }
                int op = tok;
                next_tok();
                int rhs = parse_assign();
                int rbt = expr_bt; int rprec = expr_prec;
                int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
                int rdir = expr_dirty;
                if (op != '=') {
                    rhs = e_mat(rhs, rprec, rbt, rdir); rprec = expr_prec;
                    if (cur_prec < 10) { int w = epos; ech('('); ecopy(cur); ech(')'); eend(); cur = w; }
                    return e_mem_aug(cur, 0, sub_e, sub_prec, bpk, op, rhs, rbt, rprec);
                }
                int dpk = ptr_deref(bpk);
                int step = ptr_elem_bytes(bpk, bdim, bpta);
                int addr_e = epos;
                e_addr_add(cur, cur_prec, sub_e, sub_prec, step);
                eend();
                int cv_rhs = dpk ? e_mat(rhs, rprec, rbt, rdir) : e_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(bpk));
                int s = epos;
                e_wr_addr(addr_e, cv_rhs, bpk, 1);
                eend();
                if (dpk != 0) {
                    expr_is_ptr = dpk;
                    expr_dim = 0; expr_pta = 0;
                    expr_bt = 1; expr_sz = 8; expr_prec = 100;
                    expr_nonneg = 0; expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                    expr_has_rng = 0; expr_lo = 0; expr_hi = 0; expr_is_var = 0;
                    return s;
                }
                expr_is_ptr = 0;
                expr_dim = 0; expr_pta = 0;
                int eb = ptr_bt(bpk);
                expr_bt = (eb != 0 && eb != 7) ? eb : 1;
                expr_sz = bt_size(expr_bt);
                expr_prec = 100;
                expr_nonneg = bt_is_uns(expr_bt);
                expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                set_expr_bt_rng(expr_bt);
                expr_is_var = 0;
                return s;
            }
        }
        tok_restore(saved_ft);
        epos = saved_epos;
    }
    if (tok == 3 && (ft_mode || inl_sp > 0)) {
        int saved_ft = cur_tok_pos();
        int name = tok_id;
        next_tok();

        /* Simple or compound assignment to variable inside expression: (x := ...) */
        if (is_assign_op(tok)) {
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
            int rbt = expr_bt;
            int rprec = expr_prec;
            int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
            int rdir = expr_dirty;
            if (op != '=') { rhs = e_mat(rhs, rprec, rbt, rdir); rprec = expr_prec; rdir = 0; }
            int lpk = is_sym_ptr(name);
            int ldim = get_sym_dim(name);
            int lpta = get_sym_pta(name);
            int lbt = get_sym_bt(name);
            int lu = (lpk == 0 && bt_is_uns(lbt)) ? 1 : 0;
            int ln = bt_bits(lbt);
            int lesc = is_loc_esc(name);
            int esc_ch = lpk ? 'q' : bt_rw_ch(0, lbt);
            int do_t = (opt_trap && lpk == 0 && !lu) ? 1 : 0;
            int snr = (!lu && lpk == 0 && needs_conv(bt_uac(lbt, rbt), lbt)) ? 1 : 0;
            int val_e = 0;
            if (op == '=') {
                if (lpk == 0) {
                    val_e = e_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, lbt);
                } else {
                    val_e = e_mat(rhs, rprec, rbt, rdir);
                }
            } else {
                int lhs_e = epos;
                if (lesc) { e_rd_esc(name, esc_ch); }
                else e_py_ident(name);
                eend();
                if (lpk == 0 && (bt_is_fp(lbt) || bt_is_fp(rbt)) && (op >= 30 && op <= 33)) {
                    int ubt = bt_uac(lbt, rbt);
                    int le = e_conv_to(lhs_e, 100, lbt, 0, 0, 0, 0, ubt); int lp2 = expr_prec;
                    int re = e_conv_to(rhs, rprec, rbt, 0, 0, 0, 0, ubt); int rp2 = expr_prec;
                    int raw = epos; int rawp = 10;
                    int w32 = (ubt == 8 && !opt_float_eval_double && !(lesc && lbt == 8)) ? 1 : 0;
                    if (op == 30) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(le, lp2, 10); e_s4(' ', '+', ' ', 0); ecopy_p(re, rp2, 11); if (w32) { ech(')'); rawp = 100; } else rawp = 10; }
                    else if (op == 31) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(le, lp2, 10); e_s4(' ', '-', ' ', 0); ecopy_p(re, rp2, 11); if (w32) { ech(')'); rawp = 100; } else rawp = 10; }
                    else if (op == 32) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(le, lp2, 11); e_s4(' ', '*', ' ', 0); ecopy_p(re, rp2, 12); if (w32) { ech(')'); rawp = 100; } else rawp = 11; }
                    else {
                        if (ubt == 9 || opt_float_eval_double) {
                            e_s6('_', 'f', 'd', 'i', 'v', '('); ecopy(le); ech(','); ech(' '); ecopy(re); ech(')'); rawp = 100;
                        } else {
                            e_s6('_', 'f', 'd', 'i', 'v', '3'); e_s4('2', '(', 0, 0); ecopy(le); ech(','); ech(' '); ecopy(re); ech(')'); rawp = 100;
                        }
                    }
                    eend();
                    val_e = e_conv_to(raw, rawp, ubt, 0, 0, 0, 0, lbt);
                } else if (op == 30 && lpk != 0) {
                    int step = ptr_elem_bytes(lpk, ldim, lpta);
                    val_e = epos;
                    ecopy(lhs_e); e_s4(' ', '+', ' ', 0); e_mul_stride(rhs, rprec, step);
                    eend();
                } else if (op == 31 && lpk != 0) {
                    int step = ptr_elem_bytes(lpk, ldim, lpta);
                    val_e = epos;
                    ecopy(lhs_e); e_s4(' ', '-', ' ', 0);
                    if (step > 1) e_mul_stride(rhs, rprec, step);
                    else ecopy_p(rhs, rprec, 11);
                    eend();
                } else if (do_t && (op == 30 || op == 31 || op == 32 || op == 33 || op == 35 || op == 36)) {
                    int is_bi_t = (lbt >= 1000) ? 1 : 0;
                    int raw_t = epos;
                    if (op == 35) {
                        if (!is_bi_t) { e_s6('_', 's', 'h', 'l', '3', '2'); ech('('); }
                        else { e_s6('_', 's', 'h', 'l', 's', '('); }
                        ecopy(lhs_e); ech(','); ech(' '); ecopy(rhs);
                        if (is_bi_t) { ech(','); ech(' '); e_int(ln); }
                        ech(')');
                    } else if (op == 36) {
                        if (!is_bi_t) { e_s6('_', 's', 'h', 'r', '3', '2'); ech('('); }
                        else { e_s6('_', 's', 'h', 'r', 's', '('); }
                        ecopy(lhs_e); ech(','); ech(' '); ecopy(rhs);
                        if (is_bi_t) { ech(','); ech(' '); e_int(ln); }
                        ech(')');
                    } else {
                        if (!is_bi_t) { e_s6('_', 'c', 'h', 'k', '3', '2'); ech('('); }
                        else { e_s6('_', 'c', 'h', 'k', 's', '('); }
                        if (op == 33) {
                            e_s6('_', 'c', 'd', 'i', 'v', '('); ecopy(lhs_e); ech(','); ech(' '); ecopy(rhs); ech(')');
                        } else {
                            ecopy(lhs_e);
                            if (op == 30) e_s4(' ', '+', ' ', 0);
                            else if (op == 31) e_s4(' ', '-', ' ', 0);
                            else e_s4(' ', '*', ' ', 0);
                            ecopy_p(rhs, rprec, (op == 32) ? 12 : 11);
                        }
                        if (is_bi_t) { ech(','); ech(' '); e_int(ln); }
                        ech(')');
                    }
                    eend();
                    if (snr && !is_bi_t) {
                        val_e = epos;
                        e_wrap_bt(raw_t, 100, lbt);
                        eend();
                    } else {
                        val_e = raw_t;
                    }
                } else if (lu && opt_trap && (op == 35 || op == 36)) {
                    int is_bi_u = (lbt >= 1000) ? 1 : 0;
                    int raw_u = epos;
                    if (op == 35) e_s6('_', 's', 'h', 'l', 'u', '(');
                    else e_s6('_', 's', 'h', 'r', 'u', '(');
                    ecopy(lhs_e); ech(','); ech(' '); ecopy(rhs); ech(','); ech(' '); e_int(is_bi_u ? ln : 32); ech(')');
                    eend();
                    if (!is_bi_u && ln < 32) {
                        val_e = epos; e_wrap_bt(raw_u, 100, lbt); eend();
                    } else {
                        val_e = raw_u;
                    }
                } else {
                    int raw = epos; int rawp = 10;
                    if (op == 30) { ecopy(lhs_e); e_s4(' ', '+', ' ', 0); ecopy_p(rhs, rprec, 11); rawp = 10; }
                    else if (op == 31) { ecopy(lhs_e); e_s4(' ', '-', ' ', 0); ecopy_p(rhs, rprec, 11); rawp = 10; }
                    else if (op == 32) { ecopy(lhs_e); e_s4(' ', '*', ' ', 0); ecopy_p(rhs, rprec, 12); rawp = 11; }
                    else if (op == 33) { e_s6('_', 'c', 'd', 'i', 'v', '('); ecopy(lhs_e); ech(','); ech(' '); ecopy(rhs); ech(')'); rawp = 100; }
                    else if (op == 34) { e_s6('_', 'c', 'm', 'o', 'd', '('); ecopy(lhs_e); ech(','); ech(' '); ecopy(rhs); ech(')'); rawp = 100; }
                    else if (op == 35) { ecopy(lhs_e); e_s4(' ', '<', '<', ' '); ecopy_p(rhs, rprec, 10); rawp = 9; }
                    else if (op == 36) { ecopy(lhs_e); e_s4(' ', '>', '>', ' '); ecopy_p(rhs, rprec, 10); rawp = 9; }
                    else if (op == 141) { ecopy(lhs_e); e_s4(' ', '&', ' ', 0); ecopy_p(rhs, rprec, 8); rawp = 8; }
                    else if (op == 142) { ecopy(lhs_e); e_s4(' ', '|', ' ', 0); ecopy_p(rhs, rprec, 6); rawp = 6; }
                    else { ecopy(lhs_e); e_s4(' ', '^', ' ', 0); ecopy_p(rhs, rprec, 7); rawp = 7; }
                    eend();
                    if ((lu && op != 141) || snr) {
                        val_e = epos;
                        e_wrap_bt(raw, rawp, lbt);
                        eend();
                    } else {
                        val_e = raw;
                    }
                }
            }
            int s = epos;
            if (lesc) {
                ech('_'); ech('w'); ech(esc_ch); ech('(');
                e_py_ident(name);
                ech(','); ech(' ');
                ecopy(val_e);
                ech(')');
            } else {
                ech('(');
                e_py_ident(name);
                e_s4(' ', ':', '=', ' ');
                ecopy(val_e);
                ech(')');
            }
            eend();
            expr_is_ptr = lpk;
            expr_dim = ldim; expr_pta = lpta;
            expr_bt = lpk ? 1 : lbt;
            expr_sz = lpk ? 8 : bt_size(lbt);
            expr_prec = 100;
            expr_nonneg = lu;
            expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
            if (lpk == 0) set_expr_bt_rng(lbt); else { expr_has_rng = 0; expr_lo = 0; expr_hi = 0; }
            expr_is_var = 0;
            return s;
        }

        /* Array element assignment or compound assignment inside expression (1D & multi-dim) */
        if (tok == '[') {
            int p = cur_tok_pos();
            int pend = cur_tok_end();
            int n_br = 0;
            while (1) {
                int depth = 1;
                while (p < pend && depth > 0) {
                    if (tok_at(p) == '[') depth++;
                    else if (tok_at(p) == ']') depth--;
                    p++;
                }
                n_br++;
                if (p < pend && tok_at(p) == '[') { p++; continue; }
                break;
            }
            if (p < pend && is_assign_op(tok_at(p))) {
                int apk = is_sym_ptr(name);
                int adim = get_sym_dim(name);
                int apta = get_sym_pta(name);
                int ach = apk ? 'q' : bt_rw_ch(0, get_sym_bt(name));
                int arr_e = epos;
                if (is_loc_esc(name)) { e_rd_esc(name, ach); }
                else e_py_ident(name);
                eend();
                int base_e = arr_e; int base_prec = 100; int base_var = is_loc_esc(name) ? 0 : 1;
                int sub_e = 0; int sub_prec = 100;
                int bi = 0;
                while (bi < n_br) {
                    expect('[');
                    int idx = parse_expr();
                    idx = e_mat_cur(idx);
                    int idx_p = expr_is_ptr; int idx_dim = expr_dim; int idx_pta = expr_pta;
                    int idx_prec = expr_prec;
                    expect(']');
                    if (bi == 0 && apk == 0 && idx_p != 0) {
                        int tmp_e = base_e; int tmp_p = base_prec;
                        base_e = idx; base_prec = idx_prec; base_var = 0;
                        idx = tmp_e; idx_prec = tmp_p;
                        apk = idx_p; adim = idx_dim; apta = idx_pta;
                    }
                    if (bi < n_br - 1) {
                        if (adim > 0 && (apta != 0 || dim_next[adim] > 0)) {
                            int step = ptr_elem_bytes(apk, adim, apta);
                            int nxt = epos;
                            e_addr_add(base_e, base_prec, idx, idx_prec, step);
                            eend();
                            base_e = nxt; base_prec = 10; base_var = 0;
                            adim = apta ? adim : dim_next[adim];
                            apta = 0;
                        } else {
                            int step = ptr_elem_bytes(apk, 0, 0);
                            int addr_e = epos;
                            e_addr_add(base_e, base_prec, idx, idx_prec, step);
                            eend();
                            int nxt = epos;
                            e_rd_addr(addr_e, apk, 1);
                            eend();
                            base_e = nxt; base_prec = 100; base_var = 0;
                            apk = ptr_deref(apk);
                        }
                    } else {
                        sub_e = idx; sub_prec = idx_prec;
                    }
                    bi++;
                }
                int op = tok;
                next_tok();
                int rhs = parse_assign();
                int rbt = expr_bt; int rprec = expr_prec;
                int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
                int rdir = expr_dirty;
                if (op != '=') {
                    rhs = e_mat(rhs, rprec, rbt, rdir); rprec = expr_prec;
                    if (base_prec < 10) { int w = epos; ech('('); ecopy(base_e); ech(')'); eend(); base_e = w; }
                    return e_mem_aug(base_e, base_var, sub_e, sub_prec, apk, op, rhs, rbt, rprec);
                }
                int dpk = ptr_deref(apk);
                int step = ptr_elem_bytes(apk, adim, apta);
                int addr_e = epos;
                e_addr_add(base_e, base_prec, sub_e, sub_prec, step);
                eend();
                int cv_rhs = dpk ? e_mat(rhs, rprec, rbt, rdir) : e_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(apk));
                int s = epos;
                e_wr_addr(addr_e, cv_rhs, apk, 1);
                eend();
                if (dpk != 0) {
                    expr_is_ptr = dpk;
                    expr_dim = 0; expr_pta = 0;
                    expr_bt = 1; expr_sz = 8; expr_prec = 100;
                    expr_nonneg = 0; expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                    expr_has_rng = 0; expr_lo = 0; expr_hi = 0; expr_is_var = 0;
                    return s;
                }
                expr_is_ptr = 0;
                expr_dim = 0; expr_pta = 0;
                int eb = ptr_bt(apk);
                expr_bt = (eb != 0 && eb != 7) ? eb : 1;
                expr_sz = bt_size(expr_bt);
                expr_prec = 100;
                expr_nonneg = bt_is_uns(expr_bt);
                expr_is_const = 0; expr_dirty = 0; expr_dmul = 0;
                set_expr_bt_rng(expr_bt);
                expr_is_var = 0;
                return s;
            }
        }

        /* Restore lexer */
        tok_restore(saved_ft);
    }
    return parse_ternary();
}

int parse_expr() {
    int a = parse_assign();
    if (tok != ',') return a;
    a = e_mat_cur(a);
    int cap = 16;
    int *ce = malloc(cap * 4);
    int n = 0;
    ce[n++] = a;
    while (tok == ',') {
        next_tok();
        eu_reset();
        int b = parse_assign();
        b = e_mat_cur(b);
        if (n >= cap) { cap = cap * 2; ce = grow_i32(ce, n, cap); }
        ce[n++] = b;
    }
    int s = epos;
    ech('(');
    int i = 0;
    while (i < n) {
        if (i > 0) { ech(','); ech(' '); }
        ecopy(ce[i]);
        i++;
    }
    e_s6(')', '[', '-', '1', ']', 0);
    eend();
    free(ce);
    expr_prec = 100;
    expr_is_const = 0;
    expr_dirty = 0; expr_dmul = 0;
    expr_is_var = 0;
    return s;
}

/* --- Statement-level fast emitter (emits clean `x = rhs`, `a[i] = rhs`, `x += 1`) --- */
void emit_expr_stmt_body() {
    if (tok == '*') {
        int saved_ft = ft_pos;
        int saved_epos = epos;
        next_tok();
        int lhs = parse_unary();
        int lptr_bt = expr_is_ptr;
        int lhs_prec = expr_prec;
        int lhs_var = expr_is_var;
        if (tok == '=') {
            next_tok();
            int rhs = parse_assign();
            int rbt = expr_bt; int rprec = expr_prec;
            int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
            int rdir = expr_dirty;
            int dpk = ptr_deref(lptr_bt);
            o_wr_view_stmt(lhs, lhs_prec, lhs_var, 0, -1, 100, 0, lptr_bt, dpk, rhs, rprec, rbt, rdir, rhr, rlo, rhi);
            return;
        }
        ft_restore(saved_ft);
        epos = saved_epos;
    }
    if (tok == 1) {
        int saved_ft = ft_pos;
        int saved_epos = epos;
        int n_e = epos;
        if (tok_num_str >= 0) epool(tok_num_str);
        else e_int(tok_num);
        eend();
        next_tok();
        if (tok == '[') {
            int depth = 1;
            int p = ft_pos;
            while (p < n_ft && depth > 0) {
                if (ft_tok[p] == '[') depth++;
                else if (ft_tok[p] == ']') depth--;
                p++;
            }
            if (p < n_ft && ft_tok[p] == '=') {
                next_tok();
                int base = parse_expr();
                base = e_mat_cur(base);
                int bpk = expr_is_ptr;
                int bprec = expr_prec;
                expect(']');
                expect('=');
                int rhs = parse_assign();
                int rbt = expr_bt; int rprec = expr_prec;
                int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
                int rdir = expr_dirty;
                int dpk = ptr_deref(bpk);
                int ch = bt_rw_ch(bpk, 1);
                int step = ptr_elem_bytes(bpk, 0, 0);
                o_ch('_'); o_ch('w'); o_ch(ch); o_ch('(');
                o_addr_add(base, bprec, n_e, 100, step);
                o_str(", ");
                if (dpk != 0) { rhs = e_mat(rhs, rprec, rbt, rdir); print_ebuf(rhs); }
                else o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(bpk));
                o_ch(')');
                return;
            }
        }
        ft_restore(saved_ft);
        epos = saved_epos;
    }
    if (tok == 3) {
        int saved_ft = ft_pos;
        int name = tok_id;
        next_tok();

        /* --compact: elide statement-level calls to empty functions (free & user empty bodies) */
        if (opt_compact && tok == '(') {
            int is_emp_call = 0;
            if (pool_eq_lit(name, 'f', 'r', 'e', 'e', 0, 0, 0, 0)) is_emp_call = 1;
            else {
                int efi = find_fn(name);
                if (efi >= 0 && fn_def[efi] == 1 && fn_is_empty[efi]) is_emp_call = 1;
            }
            if (is_emp_call) {
                int p_scan = ft_pos;
                int pd = 1;
                while (p_scan < n_ft && pd > 0) {
                    if (ft_tok[p_scan] == '(') pd++;
                    else if (ft_tok[p_scan] == ')') pd--;
                    p_scan++;
                }
                if (p_scan < n_ft && (ft_tok[p_scan] == ';' || ft_tok[p_scan] == ')' || ft_tok[p_scan] == ',')) {
                    next_tok();
                    int emitted_any = 0;
                    if (tok != ')') {
                        while (1) {
                            int a_s = ft_pos - 1;
                            int a_e = parse_assign();
                            int a_end = ft_pos - 1;
                            int has_se = 0;
                            int qi = a_s;
                            while (qi < a_end) {
                                int qt = ft_tok[qi];
                                if (qt == '=' || qt == 28 || qt == 29 || (qt >= 30 && qt <= 36) || (qt >= 141 && qt <= 143)) { has_se = 1; break; }
                                if (qt == 3 && qi + 1 < a_end && ft_tok[qi + 1] == '(') { has_se = 1; break; }
                                qi++;
                            }
                            if (has_se) {
                                if (emitted_any) o_str("; ");
                                a_e = e_mat_cur(a_e);
                                print_ebuf(a_e);
                                emitted_any = 1;
                            }
                            if (tok == ',') { next_tok(); continue; }
                            break;
                        }
                    }
                    expect(')');
                    if (!emitted_any) stmt_elided = 1;
                    return;
                }
            }
        }

        /* Standalone x++ / x-- */
        if (tok == 28 || tok == 29) {
            int is_inc = (tok == 28);
            next_tok();
            if (tok == ';' || tok == ')' || tok == ',') {
                int lesc = is_loc_esc(name);
                int vpk = is_sym_ptr(name);
                int vdim = get_sym_dim(name);
                int vpta = get_sym_pta(name);
                int vbt = get_sym_bt(name);
                int vu = (vpk == 0 && bt_is_uns(vbt)) ? 1 : 0;
                int vn = bt_bits(vbt);
                int do_t = (opt_trap && vpk == 0 && !vu) ? 1 : 0;
                if (lesc) {
                    int ech_c = vpk ? 'q' : bt_rw_ch(0, vbt);
                    o_ch('_'); o_ch('w'); o_ch(ech_c); o_ch('(');
                    print_py_ident(name); o_str(", ");
                    if (vpk != 0) {
                        int step = ptr_elem_bytes(vpk, vdim, vpta);
                        o_str("_rq("); print_py_ident(name); o_ch(')');
                        if (is_inc) o_str(" + "); else o_str(" - ");
                        o_int(step);
                    } else if (vu) {
                        o_str("(_r"); o_ch(ech_c); o_ch('('); print_py_ident(name); o_ch(')');
                        if (is_inc) o_str(" + 1) & "); else o_str(" - 1) & ");
                        o_mask(vn);
                    } else if (bt_is_fp(vbt)) {
                        o_str("_r"); o_ch(ech_c); o_ch('('); print_py_ident(name); o_ch(')');
                        if (is_inc) o_str(" + 1.0"); else o_str(" - 1.0");
                    } else if (do_t) {
                        if (vn == 32) o_str("_chk32("); else o_str("_chks(");
                        o_str("_r"); o_ch(ech_c); o_ch('('); print_py_ident(name); o_ch(')');
                        if (is_inc) o_str(" + 1"); else o_str(" - 1");
                        if (vn != 32) { o_str(", "); o_int(vn); }
                        o_ch(')');
                    } else {
                        o_str("_r"); o_ch(ech_c); o_ch('('); print_py_ident(name); o_ch(')');
                        if (is_inc) o_str(" + 1"); else o_str(" - 1");
                    }
                    o_ch(')');
                    return;
                }
                print_py_ident(name);
                if (vpk != 0) {
                    int step = ptr_elem_bytes(vpk, vdim, vpta);
                    if (is_inc) o_str(" += "); else o_str(" -= ");
                    o_int(step);
                } else if (vu) {
                    o_str(" = (");
                    print_py_ident(name);
                    if (is_inc) o_str(" + 1) & ");
                    else o_str(" - 1) & ");
                    o_mask(vn);
                } else if (bt_is_fp(vbt)) {
                    o_str(" = ");
                    if (vbt == 8 && !opt_float_eval_double) o_str("_f32(");
                    print_py_ident(name);
                    if (is_inc) o_str(" + 1.0");
                    else o_str(" - 1.0");
                    if (vbt == 8 && !opt_float_eval_double) o_ch(')');
                } else if (do_t) {
                    if (vn == 32) o_str(" = _chk32(");
                    else o_str(" = _chks(");
                    print_py_ident(name);
                    if (is_inc) o_str(" + 1");
                    else o_str(" - 1");
                    if (vn != 32) { o_str(", "); o_int(vn); }
                    o_ch(')');
                } else {
                    if (is_inc) o_str(" += 1");
                    else o_str(" -= 1");
                }
                return;
            }
        }

        /* Standalone x = rhs / x += rhs / etc. */
        if (is_assign_op(tok)) {
            int op = tok;
            next_tok();
            int rhs = parse_assign();
            if (!in_sizeof && eu_has(eu_mod, n_eu_mod, name)) {
                warn_loc();
                fprintf(stderr, "unsequenced modification and access to '");
                err_str(name);
                fprintf(stderr, "'\n");
            }
            int rbt = expr_bt; int rprec = expr_prec;
            int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
            int rdir = expr_dirty;
            if (op != '=') { rhs = e_mat(rhs, rprec, rbt, rdir); rprec = expr_prec; rdir = 0; }
            int lesc = is_loc_esc(name);
            int lpk = is_sym_ptr(name);
            int ldim = get_sym_dim(name);
            int lpta = get_sym_pta(name);
            int lbt = get_sym_bt(name);
            int lu = (lpk == 0 && bt_is_uns(lbt)) ? 1 : 0;
            int ln = bt_bits(lbt);
            int do_t = (opt_trap && lpk == 0 && !lu) ? 1 : 0;
            int snr = (!lu && lpk == 0 && needs_conv(bt_uac(lbt, rbt), lbt)) ? 1 : 0;
            if (lesc) {
                int ech_c = lpk ? 'q' : bt_rw_ch(0, lbt);
                o_ch('_'); o_ch('w'); o_ch(ech_c); o_ch('(');
                print_py_ident(name); o_str(", ");
                if (op == '=') {
                    if (lpk == 0) o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, lbt);
                    else { rhs = e_mat(rhs, rprec, rbt, rdir); print_ebuf(rhs); }
                } else {
                    int lhs_e = epos;
                    ech('_'); ech('r'); ech(ech_c); ech('('); e_py_ident(name); ech(')');
                    eend();
                    if (lpk == 0 && (bt_is_fp(lbt) || bt_is_fp(rbt)) && (op >= 30 && op <= 33)) {
                        int ubt = bt_uac(lbt, rbt);
                        int le = e_conv_to(lhs_e, 100, lbt, 0, 0, 0, 0, ubt); int lp2 = expr_prec;
                        int re = e_conv_to(rhs, rprec, rbt, 0, 0, 0, 0, ubt); int rp2 = expr_prec;
                        int raw = epos; int rawp = 10;
                        int w32 = (ubt == 8 && !opt_float_eval_double && lbt != 8) ? 1 : 0;
                        if (op == 30) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(le, lp2, 10); e_s4(' ', '+', ' ', 0); ecopy_p(re, rp2, 11); if (w32) { ech(')'); rawp = 100; } else rawp = 10; }
                        else if (op == 31) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(le, lp2, 10); e_s4(' ', '-', ' ', 0); ecopy_p(re, rp2, 11); if (w32) { ech(')'); rawp = 100; } else rawp = 10; }
                        else if (op == 32) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(le, lp2, 11); e_s4(' ', '*', ' ', 0); ecopy_p(re, rp2, 12); if (w32) { ech(')'); rawp = 100; } else rawp = 11; }
                        else {
                            if (ubt == 9 || opt_float_eval_double) {
                                e_s6('_', 'f', 'd', 'i', 'v', '('); ecopy(le); ech(','); ech(' '); ecopy(re); ech(')'); rawp = 100;
                            } else {
                                e_s6('_', 'f', 'd', 'i', 'v', '3'); e_s4('2', '(', 0, 0); ecopy(le); ech(','); ech(' '); ecopy(re); ech(')'); rawp = 100;
                            }
                        }
                        eend();
                        o_conv_to(raw, rawp, ubt, 0, 0, 0, 0, lbt);
                    } else if (op == 30 && lpk != 0) {
                        int step = ptr_elem_bytes(lpk, ldim, lpta);
                        print_ebuf(lhs_e); o_str(" + "); o_mul_stride(rhs, rprec, step);
                    } else if (op == 31 && lpk != 0) {
                        int step = ptr_elem_bytes(lpk, ldim, lpta);
                        print_ebuf(lhs_e); o_str(" - ");
                        if (step > 1) o_mul_stride(rhs, rprec, step);
                        else if (rprec < 11) { o_ch('('); print_ebuf(rhs); o_ch(')'); }
                        else print_ebuf(rhs);
                    } else {
                        int raw = epos; int rawp = 10;
                        if (op == 30) { ecopy(lhs_e); e_s4(' ', '+', ' ', 0); ecopy_p(rhs, rprec, 11); rawp = 10; }
                        else if (op == 31) { ecopy(lhs_e); e_s4(' ', '-', ' ', 0); ecopy_p(rhs, rprec, 11); rawp = 10; }
                        else if (op == 32) { ecopy(lhs_e); e_s4(' ', '*', ' ', 0); ecopy_p(rhs, rprec, 12); rawp = 11; }
                        else if (op == 33) { e_s6('_', 'c', 'd', 'i', 'v', '('); ecopy(lhs_e); ech(','); ech(' '); ecopy(rhs); ech(')'); rawp = 100; }
                        else if (op == 34) { e_s6('_', 'c', 'm', 'o', 'd', '('); ecopy(lhs_e); ech(','); ech(' '); ecopy(rhs); ech(')'); rawp = 100; }
                        else if (op == 35) { ecopy(lhs_e); e_s4(' ', '<', '<', ' '); ecopy_p(rhs, rprec, 10); rawp = 9; }
                        else if (op == 36) { ecopy(lhs_e); e_s4(' ', '>', '>', ' '); ecopy_p(rhs, rprec, 10); rawp = 9; }
                        else if (op == 141) { ecopy(lhs_e); e_s4(' ', '&', ' ', 0); ecopy_p(rhs, rprec, 8); rawp = 8; }
                        else if (op == 142) { ecopy(lhs_e); e_s4(' ', '|', ' ', 0); ecopy_p(rhs, rprec, 6); rawp = 6; }
                        else { ecopy(lhs_e); e_s4(' ', '^', ' ', 0); ecopy_p(rhs, rprec, 7); rawp = 7; }
                        eend();
                        if (do_t && (op == 30 || op == 31 || op == 32 || op == 33)) {
                            if (ln == 32) o_str("_chk32("); else o_str("_chks(");
                            print_ebuf(raw); if (ln != 32) { o_str(", "); o_int(ln); } o_ch(')');
                        } else if (do_t && (op == 35 || op == 36)) {
                            if (op == 35) { if (ln == 32) o_str("_shl32("); else o_str("_shls("); }
                            else { if (ln == 32) o_str("_shr32("); else o_str("_shrs("); }
                            print_ebuf(lhs_e); o_str(", "); print_ebuf(rhs);
                            if (ln != 32) { o_str(", "); o_int(ln); } o_ch(')');
                        } else if (lu && opt_trap && (op == 35 || op == 36)) {
                            if (op == 35) o_str("_shlu("); else o_str("_shru(");
                            print_ebuf(lhs_e); o_str(", "); print_ebuf(rhs); o_str(", "); o_int(ln); o_ch(')');
                        } else if ((lu && op != 141) || snr) {
                            o_wrap_bt(raw, rawp, lbt);
                        } else {
                            print_ebuf(raw);
                        }
                    }
                }
                o_ch(')');
                return;
            }
            print_py_ident(name);
            if (op == '=') {
                if (lpk == 0) {
                    o_str(" = ");
                    o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, lbt);
                    int s_li = find_loc(name);
                    if (s_li >= 0 && is_ssa_loc(name)) {
                        if (rhr && !rdir && (!needs_conv(rbt, lbt) || rng_fits_bt(rlo, rhi, lbt))) {
                            loc_has_rng[s_li] = 1;
                            loc_rlo[s_li] = (rlo < 0) ? rlo : 0;
                            loc_rhi[s_li] = (rhi > 0) ? rhi : 0;
                        } else if (bt_has_safe_rng(lbt)) {
                            loc_has_rng[s_li] = 1;
                            loc_rlo[s_li] = bt_rng_lo(lbt);
                            loc_rhi[s_li] = bt_rng_hi(lbt);
                        } else {
                            loc_has_rng[s_li] = 0;
                        }
                    }
                } else {
                    rhs = e_mat(rhs, rprec, rbt, rdir);
                    o_str(" = "); print_ebuf(rhs);
                }
            }
            else if (lpk == 0 && (bt_is_fp(lbt) || bt_is_fp(rbt)) && (op >= 30 && op <= 33)) {
                int ubt = bt_uac(lbt, rbt);
                int le = epos;
                e_py_ident(name);
                eend();
                le = e_conv_to(le, 100, lbt, 0, 0, 0, 0, ubt); int lp2 = expr_prec;
                int re = e_conv_to(rhs, rprec, rbt, 0, 0, 0, 0, ubt); int rp2 = expr_prec;
                int raw = epos; int rawp = 10;
                int w32 = (ubt == 8 && !opt_float_eval_double) ? 1 : 0;
                if (op == 30) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(le, lp2, 10); e_s4(' ', '+', ' ', 0); ecopy_p(re, rp2, 11); if (w32) { ech(')'); rawp = 100; } else rawp = 10; }
                else if (op == 31) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(le, lp2, 10); e_s4(' ', '-', ' ', 0); ecopy_p(re, rp2, 11); if (w32) { ech(')'); rawp = 100; } else rawp = 10; }
                else if (op == 32) { if (w32) { e_s4('_', 'f', '3', '2'); ech('('); } ecopy_p(le, lp2, 11); e_s4(' ', '*', ' ', 0); ecopy_p(re, rp2, 12); if (w32) { ech(')'); rawp = 100; } else rawp = 11; }
                else {
                    if (ubt == 9 || opt_float_eval_double) {
                        e_s6('_', 'f', 'd', 'i', 'v', '('); ecopy(le); ech(','); ech(' '); ecopy(re); ech(')'); rawp = 100;
                    } else {
                        e_s6('_', 'f', 'd', 'i', 'v', '3'); e_s4('2', '(', 0, 0); ecopy(le); ech(','); ech(' '); ecopy(re); ech(')'); rawp = 100;
                    }
                }
                eend();
                o_str(" = ");
                o_conv_to(raw, rawp, ubt, 0, 0, 0, 0, lbt);
            }
            else if (op == 30) {
                if (lpk != 0) { int step = ptr_elem_bytes(lpk, ldim, lpta); o_str(" += "); o_mul_stride(rhs, rprec, step); }
                else if (lu) { o_str(" = ("); print_py_ident(name); o_str(" + "); if (rprec < 11) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); }
                else if (snr) { o_str(" = (("); print_py_ident(name); o_str(" + "); if (rprec < 11) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); o_str(" ^ "); o_signbit(ln); o_str(") - "); o_signbit(ln); }
                else if (do_t) { if (ln == 32) o_str(" = _chk32("); else o_str(" = _chks("); print_py_ident(name); o_str(" + "); print_ebuf(rhs); if (ln != 32) { o_str(", "); o_int(ln); } o_ch(')'); }
                else { o_str(" += "); print_ebuf(rhs); }
            }
            else if (op == 31) {
                if (lpk != 0) { int step = ptr_elem_bytes(lpk, ldim, lpta); o_str(" -= "); o_mul_stride(rhs, rprec, step); }
                else if (lu) { o_str(" = ("); print_py_ident(name); o_str(" - "); if (rprec < 11) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); }
                else if (snr) { o_str(" = (("); print_py_ident(name); o_str(" - "); if (rprec < 11) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); o_str(" ^ "); o_signbit(ln); o_str(") - "); o_signbit(ln); }
                else if (do_t) { if (ln == 32) o_str(" = _chk32("); else o_str(" = _chks("); print_py_ident(name); o_str(" - "); print_ebuf(rhs); if (ln != 32) { o_str(", "); o_int(ln); } o_ch(')'); }
                else { o_str(" -= "); print_ebuf(rhs); }
            }
            else if (op == 32) {
                if (lu) { o_str(" = ("); print_py_ident(name); o_str(" * "); if (rprec < 12) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); }
                else if (snr) { o_str(" = (("); print_py_ident(name); o_str(" * "); if (rprec < 12) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); o_str(" ^ "); o_signbit(ln); o_str(") - "); o_signbit(ln); }
                else if (do_t) { if (ln == 32) o_str(" = _chk32("); else o_str(" = _chks("); print_py_ident(name); o_str(" * "); print_ebuf(rhs); if (ln != 32) { o_str(", "); o_int(ln); } o_ch(')'); }
                else { o_str(" *= "); print_ebuf(rhs); }
            }
            else if (op == 33) {
                int raw = epos; e_s6('_', 'c', 'd', 'i', 'v', '('); e_py_ident(name); ech(','); ech(' '); ecopy(rhs); ech(')'); eend();
                if (do_t) {
                    if (ln == 32) o_str(" = _chk32("); else o_str(" = _chks(");
                    print_ebuf(raw); if (ln != 32) { o_str(", "); o_int(ln); } o_ch(')');
                } else if (lu || snr) {
                    o_str(" = "); o_wrap_bt(raw, 100, lbt);
                } else {
                    o_str(" = "); print_ebuf(raw);
                }
            }
            else if (op == 34) {
                int raw = epos; e_s6('_', 'c', 'm', 'o', 'd', '('); e_py_ident(name); ech(','); ech(' '); ecopy(rhs); ech(')'); eend();
                if (lu || snr) { o_str(" = "); o_wrap_bt(raw, 100, lbt); }
                else { o_str(" = "); print_ebuf(raw); }
            }
            else if (op == 35) {
                if (lu && opt_trap) { o_str(" = _shlu("); print_py_ident(name); o_str(", "); print_ebuf(rhs); o_str(", "); o_int(ln); o_ch(')'); }
                else if (lu) { o_str(" = ("); print_py_ident(name); o_str(" << "); if (rprec < 10) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); }
                else if (do_t) { if (ln == 32) o_str(" = _shl32("); else o_str(" = _shls("); print_py_ident(name); o_str(", "); print_ebuf(rhs); if (ln != 32) { o_str(", "); o_int(ln); } o_ch(')'); }
                else if (snr) { o_str(" = (("); print_py_ident(name); o_str(" << "); if (rprec < 10) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); o_str(" ^ "); o_signbit(ln); o_str(") - "); o_signbit(ln); }
                else { o_str(" <<= "); print_ebuf(rhs); }
            }
            else if (op == 36) {
                if (lu && opt_trap) { o_str(" = _shru("); print_py_ident(name); o_str(", "); print_ebuf(rhs); o_str(", "); o_int(ln); o_ch(')'); }
                else if (do_t) { if (ln == 32) o_str(" = _shr32("); else o_str(" = _shrs("); print_py_ident(name); o_str(", "); print_ebuf(rhs); if (ln != 32) { o_str(", "); o_int(ln); } o_ch(')'); }
                else if (snr) { o_str(" = (("); print_py_ident(name); o_str(" >> "); if (rprec < 10) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); o_str(" ^ "); o_signbit(ln); o_str(") - "); o_signbit(ln); }
                else { o_str(" >>= "); print_ebuf(rhs); }
            }
            else if (op == 141) {
                if (snr) { o_str(" = (("); print_py_ident(name); o_str(" & "); if (rprec < 8) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); o_str(" ^ "); o_signbit(ln); o_str(") - "); o_signbit(ln); }
                else { o_str(" &= "); print_ebuf(rhs); }
            }
            else if (op == 142) {
                if (lu) { o_str(" = ("); print_py_ident(name); o_str(" | "); if (rprec < 6) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); }
                else if (snr) { o_str(" = (("); print_py_ident(name); o_str(" | "); if (rprec < 6) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); o_str(" ^ "); o_signbit(ln); o_str(") - "); o_signbit(ln); }
                else { o_str(" |= "); print_ebuf(rhs); }
            }
            else {
                if (lu) { o_str(" = ("); print_py_ident(name); o_str(" ^ "); if (rprec < 7) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); }
                else if (snr) { o_str(" = (("); print_py_ident(name); o_str(" ^ "); if (rprec < 7) { o_ch('('); print_ebuf(rhs); o_ch(')'); } else print_ebuf(rhs); o_str(") & "); o_mask(ln); o_str(" ^ "); o_signbit(ln); o_str(") - "); o_signbit(ln); }
                else { o_str(" ^= "); print_ebuf(rhs); }
            }
            return;
        }

        /* Standalone a[idx]... = rhs (1D & multi-dim & multi-level) */
        if (tok == '[') {
            int p = ft_pos;
            int n_br = 0;
            while (1) {
                int depth = 1;
                while (p < n_ft && depth > 0) {
                    if (ft_tok[p] == '[') depth++;
                    else if (ft_tok[p] == ']') depth--;
                    p++;
                }
                n_br++;
                if (p < n_ft && ft_tok[p] == '[') { p++; continue; }
                break;
            }
            if (p < n_ft && ft_tok[p] == '=') {
                int apk = is_sym_ptr(name);
                int adim = get_sym_dim(name);
                int apta = get_sym_pta(name);
                int ach = apk ? 'q' : bt_rw_ch(0, get_sym_bt(name));
                int cur = epos;
                int cur_var = 0;
                int cur_al = 0;
                if (is_loc_esc(name)) { e_rd_esc(name, ach); }
                else {
                    e_py_ident(name);
                    cur_var = 1;
                    if (get_sym_arr(name) > 0 || (adim > 0 && !apta)) cur_al = 1;
                }
                eend();
                int cur_prec = 100;
                int sub = 0; int sub_prec = 100;
                int bi = 0;
                while (bi < n_br) {
                    expect('[');
                    int idx = parse_expr();
                    idx = e_mat_cur(idx);
                    int idx_p = expr_is_ptr; int idx_dim = expr_dim; int idx_pta = expr_pta;
                    int idx_prec = expr_prec;
                    int idx_var = expr_is_var;
                    expect(']');
                    if (bi == 0 && apk == 0 && idx_p != 0) {
                        int tmp_c = cur; int tmp_p = cur_prec;
                        cur = idx; cur_prec = idx_prec; cur_var = idx_var; cur_al = 0;
                        idx = tmp_c; idx_prec = tmp_p;
                        apk = idx_p; adim = idx_dim; apta = idx_pta;
                    }
                    if (bi < n_br - 1) {
                        if (adim > 0 && (apta != 0 || dim_next[adim] > 0)) {
                            int step = ptr_elem_bytes(apk, adim, apta);
                            int nxt = epos;
                            e_addr_add(cur, cur_prec, idx, idx_prec, step);
                            eend();
                            cur = nxt; cur_prec = 10; cur_var = 0;
                            adim = apta ? adim : dim_next[adim];
                            apta = 0;
                        } else {
                            int step = ptr_elem_bytes(apk, 0, 0);
                            int nxt = epos;
                            e_rd_view(cur, cur_prec, cur_var, cur_al, idx, idx_prec, step, apk, 1);
                            eend();
                            cur = nxt; cur_prec = 100; cur_var = 0; cur_al = 0;
                            apk = ptr_deref(apk);
                        }
                    } else {
                        sub = idx; sub_prec = idx_prec;
                    }
                    bi++;
                }
                expect('=');
                int rhs = parse_assign();
                int rbt = expr_bt; int rprec = expr_prec;
                int rhr = expr_has_rng; int rlo = expr_lo; int rhi = expr_hi;
                int rdir = expr_dirty;
                int dpk = ptr_deref(apk);
                int step = ptr_elem_bytes(apk, adim, apta);
                o_wr_view_stmt(cur, cur_prec, cur_var, cur_al, sub, sub_prec, step, apk, dpk, rhs, rprec, rbt, rdir, rhr, rlo, rhi);
                return;
            }
        }

        /* Restore lexer */
        ft_restore(saved_ft);
    }

    int e = parse_assign();
    e = e_mat_cur(e);
    print_ebuf(e);
}

void emit_expr_stmt_list(int st_line, int need_pass_if_empty) {
    int emitted_any = 0;
    while (1) {
        int saved_ol = out_len;
        stmt_elided = 0;
        rec_line(st_line);
        emit_indent();
        emit_expr_stmt_body();
        if (stmt_elided) {
            out_len = saved_ol;
        } else {
            nl();
            emitted_any = 1;
        }
        stmt_elided = 0;
        epos = 0;
        if (tok == ',') {
            next_tok();
            eu_reset();
            continue;
        }
        break;
    }
    if (!emitted_any) {
        if (need_pass_if_empty) {
            emit_indent();
            o_str("pass");
            nl();
        } else {
            stmt_elided = 1;
        }
    }
}

/* --- Constant Expression Parser (for array sizes & global initializers) --- */
int pc_bor();

int pc_prim() {
    if (tok == '(') {
        next_tok();
        int v = pc_bor();
        expect(')');
        return v;
    }
    if (tok != 1) expect(1);
    int v = tok_num;
    next_tok();
    return v;
}

int pc_un() {
    if (tok == '-') { next_tok(); return -pc_un(); }
    if (tok == '+') { next_tok(); return pc_un(); }
    if (tok == '~') { next_tok(); return ~pc_un(); }
    if (tok == '!') { next_tok(); return pc_un() ? 0 : 1; }
    return pc_prim();
}

int pc_mul() {
    int v = pc_un();
    while (tok == '*' || tok == '/' || tok == '%') {
        int op = tok; next_tok();
        int r = pc_un();
        if (op == '*') v = v * r;
        else if (r != 0) v = (op == '/') ? (v / r) : (v % r);
    }
    return v;
}

int pc_add() {
    int v = pc_mul();
    while (tok == '+' || tok == '-') {
        int op = tok; next_tok();
        int r = pc_mul();
        v = (op == '+') ? (v + r) : (v - r);
    }
    return v;
}

int pc_shift() {
    int v = pc_add();
    while (tok == 26 || tok == 27) {
        int op = tok; next_tok();
        int r = pc_add();
        v = (op == 26) ? (v << r) : (v >> r);
    }
    return v;
}

int pc_bor() {
    int v = pc_shift();
    while (tok == '&' || tok == '^' || tok == '|') {
        int op = tok; next_tok();
        int r = pc_shift();
        if (op == '&') v = v & r;
        else if (op == '^') v = v ^ r;
        else v = v | r;
    }
    return v;
}

/* --- Statements --- */
void parse_init_flat(int bt, int parr_pk, int *dims, int ndims, int lvl) {
    int stride = 1;
    int di = lvl + 1;
    while (di < ndims) { stride = stride * dims[di]; di++; }
    int cur_len = dims[lvl];
    expect('{');
    int start_n = iv_len;
    int max_n = (cur_len > 0) ? (start_n + cur_len * stride) : 1000000000;
    while (tok != '}' && tok != 0) {
        if (tok == '{') {
            if (lvl + 1 < ndims) {
                parse_init_flat(bt, parr_pk, dims, ndims, lvl + 1);
            } else {
                next_tok();
                if (tok != '}') {
                    int ae = parse_assign();
                    if (parr_pk != 0) ae = e_mat_cur(ae);
                    else ae = e_conv_to(ae, expr_prec, expr_bt, expr_dirty, expr_has_rng, expr_lo, expr_hi, bt);
                    iv_push(ae);
                }
                expect('}');
            }
        } else if (tok == 2 && parr_pk == 0 && lvl + 1 < ndims && dims[ndims - 1] > 0 && bt_bits(bt) == 8) {
            int row_n = dims[ndims - 1];
            int si = 0;
            while (si < str_len && si < row_n) {
                int cv = str_buf[si] & 255;
                if (!bt_is_uns(bt) && cv >= 128) cv = cv - 256;
                int ce = epos; e_int(cv); eend();
                iv_push(ce);
                si++;
            }
            while (si < row_n) { iv_push(-1); si++; }
            next_tok();
        } else {
            int ae = parse_assign();
            if (parr_pk != 0) ae = e_mat_cur(ae);
            else ae = e_conv_to(ae, expr_prec, expr_bt, expr_dirty, expr_has_rng, expr_lo, expr_hi, bt);
            iv_push(ae);
        }
        if (tok == ',') { next_tok(); if (tok == '}') break; continue; }
        break;
    }
    expect('}');
    if (cur_len > 0) {
        while (iv_len < max_n) iv_push(-1);
    }
}

void parse_typedef_decl() {
    next_tok(); /* consume 'typedef' */
    int bt = parse_base_type();
    int base_ptr = last_td_ptr;
    while (1) {
        int pk = base_ptr;
        int is_pta = 0;
        while (tok == '*') { pk = ptr_add_star(pk, bt); next_tok(); if (tok == 137) next_tok(); }
        int name = 0;
        if (tok == '(') {
            next_tok();
            while (tok == '*') { pk = ptr_add_star(pk, bt); is_pta = 1; next_tok(); if (tok == 137) next_tok(); }
            if (tok != 3) expect(3);
            name = tok_id;
            next_tok();
            expect(')');
        } else {
            if (tok != 3) expect(3);
            name = tok_id;
            next_tok();
        }
        int dims[16];
        int ndims = 0;
        while (tok == '[') {
            next_tok();
            int dv = 0;
            if (tok != ']') dv = pc_bor();
            expect(']');
            if (ndims < 16) dims[ndims++] = dv;
        }
        if (ndims > 0 && !is_pta) pk = ptr_add_star(pk, bt);
        add_td(name, bt, pk);
        if (ndims > 0) {
            td_dim[n_td - 1] = dim_build(dims, 0, ndims);
            td_pta[n_td - 1] = is_pta;
        }
        if (tok == ',') { next_tok(); continue; }
        break;
    }
    expect(';');
}

void skip_proto_params() {
    expect('(');
    int pd = 1;
    while (tok != 0 && pd > 0) {
        if (tok == '(') pd++;
        else if (tok == ')') pd--;
        next_tok();
    }
}

void parse_local_decl() {
    int decl_line = src_line;
    int bt = parse_base_type();
    int is_stat = last_decl_stat;
    int base_ptr = last_td_ptr;
    int base_dim = last_td_dim;
    int base_pta = last_td_pta;
    int emitted_any = 0;
    while (1) {
        int pk = base_ptr;
        int is_pta = base_pta;
        while (tok == '*') { pk = ptr_add_star(pk, bt); next_tok(); if (tok == 137) next_tok(); }
        int name = 0;
        if (tok == '(') {
            next_tok();
            while (tok == '*') { pk = ptr_add_star(pk, bt); is_pta = 1; next_tok(); if (tok == 137) next_tok(); }
            if (tok != 3) expect(3);
            name = tok_id;
            next_tok();
            expect(')');
        } else {
            if (tok != 3) expect(3);
            name = tok_id;
            next_tok();
        }
        if (tok == '(') {
            skip_proto_params();
            reg_fn(name, pk, bt, 0, is_stat, decl_line);
            epos = 0;
            if (tok == ',') { next_tok(); continue; }
            break;
        }
        int dims[16];
        int ndims = 0;
        int unsized_arr = 0;
        while (tok == '[') {
            next_tok();
            int dv = 0;
            if (tok == ']') { if (ndims == 0) unsized_arr = 1; }
            else { dv = pc_bor(); }
            expect(']');
            if (ndims < 16) dims[ndims++] = dv;
        }
        int arr_n = 0;
        int elem_is_ptr = 0;
        int sym_dim = base_dim;
        int sym_pta = is_pta;
        if (is_pta && ndims > 0) {
            sym_dim = dim_build(dims, 0, ndims);
            sym_pta = 1;
            arr_n = 0;
            unsized_arr = 0;
        } else if (ndims == 1) {
            arr_n = dims[0];
            if (pk != 0) elem_is_ptr = 1;
            pk = ptr_add_star(pk, bt);
        } else if (ndims >= 2) {
            if (pk != 0) elem_is_ptr = 1;
            pk = ptr_add_star(pk, bt);
            if (!unsized_arr) {
                sym_dim = dim_build(dims, 0, ndims);
                arr_n = dim_total(sym_dim);
            }
        } else if (base_dim > 0 && !base_pta) {
            arr_n = dim_total(base_dim);
            if (ptr_depth(pk) >= 2) elem_is_ptr = 1;
        }
        check_unsigned_scalar(name, bt, pk, arr_n || unsized_arr);
        int is_esc = (arr_n == 0 && !unsized_arr && bt != 7 && is_esc_name(name)) ? 1 : 0;
        add_loc(name, pk, bt, arr_n, is_esc);
        loc_parr[n_loc - 1] = 0;
        loc_dim[n_loc - 1] = sym_dim;
        loc_pta[n_loc - 1] = sym_pta;
        emitted_any = 1;
        int elem_sz = elem_is_ptr ? 8 : bt_size(bt);
        int wr_ch = elem_is_ptr ? 'q' : bt_rw_ch(0, bt);
        if (is_stat) {
            int py_off = make_static_ident(name);
            loc_py[n_loc - 1] = py_off;
            rec_line(decl_line);
            emit_indent();
            o_str("global ");
            print_pool(py_off);
            nl();
            sl_pool(py_off);
            if (arr_n > 0 || unsized_arr) {
                if (tok == '=') {
                    next_tok();
                    if (tok == 2 && !elem_is_ptr) {
                        int nlen = str_len + 1;
                        if (unsized_arr || arr_n < nlen) arr_n = nlen;
                        if (unsized_arr) loc_arr[n_loc - 1] = arr_n;
                        sl_str(" = _galloc("); sl_int(arr_n * elem_sz); sl_str(")\n");
                        int si = 0;
                        while (si < str_len) {
                            sl_str("_w"); sl_ch(wr_ch); sl_ch('('); sl_pool(py_off);
                            if (si > 0) { sl_str(" + "); sl_int(si * elem_sz); }
                            sl_str(", ");
                            int cv = str_buf[si] & 255;
                            if (!bt_is_uns(bt) && bt_bits(bt) == 8 && cv >= 128) cv = cv - 256;
                            sl_int(cv); sl_str(")\n");
                            si++;
                        }
                        next_tok();
                    } else if (tok == '{') {
                        iv_len = 0;
                        parse_init_flat(bt, elem_is_ptr, dims, (ndims > 0) ? ndims : 1, 0);
                        if (unsized_arr) {
                            if (ndims >= 2) {
                                int ist = 1; int di = 1;
                                while (di < ndims) { ist = ist * dims[di]; di++; }
                                dims[0] = (iv_len + ist - 1) / ist;
                                if (dims[0] <= 0) dims[0] = 1;
                                sym_dim = dim_build(dims, 0, ndims);
                                arr_n = dim_total(sym_dim);
                                loc_dim[n_loc - 1] = sym_dim;
                            } else {
                                arr_n = (iv_len > 0) ? iv_len : 1;
                            }
                            loc_arr[n_loc - 1] = arr_n;
                        }
                        sl_str(" = _galloc("); sl_int(arr_n * elem_sz); sl_str(")\n");
                        int si = 0;
                        while (si < iv_len && si < arr_n) {
                            if (iv_buf[si] >= 0) {
                                sl_str("_w"); sl_ch(wr_ch); sl_ch('('); sl_pool(py_off);
                                if (si > 0) { sl_str(" + "); sl_int(si * elem_sz); }
                                sl_str(", "); sl_ebuf(iv_buf[si]); sl_str(")\n");
                            }
                            si++;
                        }
                    }
                } else {
                    if (arr_n <= 0) arr_n = 1;
                    sl_str(" = _galloc("); sl_int(arr_n * elem_sz); sl_str(")\n");
                }
            } else {
                int init_e = -1;
                if (tok == '=') {
                    next_tok();
                    int init_start_ft = ft_pos - 1;
                    eu_reset();
                    int init = parse_assign();
                    int init_end_ft = ft_pos - 1;
                    int ibt = expr_bt; int iprec = expr_prec;
                    int ihr = expr_has_rng; int ilo = expr_lo; int ihi = expr_hi;
                    int idir = expr_dirty;
                    int has_ident = 0;
                    if (!expr_is_const) {
                        int qi = init_start_ft;
                        while (qi < init_end_ft) {
                            if (ft_tok[qi] == 3) { has_ident = 1; break; }
                            qi++;
                        }
                    }
                    if (has_ident) {
                        err_str(cur_file);
                        fprintf(stderr, ":%d: error: initializer element for static local '", decl_line);
                        err_str(name);
                        fprintf(stderr, "' is not constant\n");
                        err_count++;
                    }
                    if (pk == 0) {
                        init_e = e_conv_to(init, iprec, ibt, idir, ihr, ilo, ihi, bt);
                    } else {
                        init_e = e_mat(init, iprec, ibt, idir);
                    }
                }
                if (is_esc) {
                    sl_str(" = _slot(");
                    if (pk != 0) sl_str("'q'"); else sl_fmt_tok(bt);
                    sl_str(", ");
                    if (init_e >= 0) sl_ebuf(init_e);
                    else sl_ch('0');
                    sl_str(")\n");
                } else if (init_e >= 0) {
                    sl_str(" = "); sl_ebuf(init_e); sl_ch(10);
                } else {
                    if (pk == 0 && bt == 8) sl_str(" = 0.0\n");
                    else if (pk == 0 && bt == 9) sl_str(" = 0.0\n");
                    else sl_str(" = 0\n");
                }
            }
            epos = 0;
            if (tok == ',') { next_tok(); continue; }
            break;
        }
        rec_line(decl_line);
        emit_indent();
        print_py_ident(name);
        if (arr_n > 0 || unsized_arr) {
            if (tok == '=') {
                next_tok();
                if (tok == 2 && !elem_is_ptr) {
                    int nlen = str_len + 1;
                    if (unsized_arr || arr_n < nlen) arr_n = nlen;
                    if (unsized_arr) loc_arr[n_loc - 1] = arr_n;
                    o_str(" = _salloc("); o_int(arr_n * elem_sz);
                    if (!opt_no_asan) o_str(", _stk)");
                    else o_ch(')');
                    nl();
                    int si = 0;
                    while (si < str_len) {
                        emit_indent(); o_str("_w"); o_ch(wr_ch); o_ch('('); print_py_ident(name);
                        if (si > 0) { o_str(" + "); o_int(si * elem_sz); }
                        o_str(", ");
                        int cv = str_buf[si] & 255;
                        if (!bt_is_uns(bt) && bt_bits(bt) == 8 && cv >= 128) cv = cv - 256;
                        o_int(cv); o_ch(')'); nl();
                        si++;
                    }
                    next_tok();
                } else if (tok == '{') {
                    iv_len = 0;
                    parse_init_flat(bt, elem_is_ptr, dims, (ndims > 0) ? ndims : 1, 0);
                    if (unsized_arr) {
                        if (ndims >= 2) {
                            int ist = 1; int di = 1;
                            while (di < ndims) { ist = ist * dims[di]; di++; }
                            dims[0] = (iv_len + ist - 1) / ist;
                            if (dims[0] <= 0) dims[0] = 1;
                            sym_dim = dim_build(dims, 0, ndims);
                            arr_n = dim_total(sym_dim);
                            loc_dim[n_loc - 1] = sym_dim;
                        } else {
                            arr_n = (iv_len > 0) ? iv_len : 1;
                        }
                        loc_arr[n_loc - 1] = arr_n;
                    }
                    o_str(" = _salloc("); o_int(arr_n * elem_sz);
                    if (!opt_no_asan) o_str(", _stk)");
                    else o_ch(')');
                    nl();
                    int si = 0;
                    while (si < iv_len && si < arr_n) {
                        if (iv_buf[si] >= 0) {
                            emit_indent(); o_str("_w"); o_ch(wr_ch); o_ch('('); print_py_ident(name);
                            if (si > 0) { o_str(" + "); o_int(si * elem_sz); }
                            o_str(", "); print_ebuf(iv_buf[si]); o_ch(')'); nl();
                        }
                        si++;
                    }
                }
            } else {
                if (arr_n <= 0) arr_n = 1;
                o_str(" = _salloc("); o_int(arr_n * elem_sz);
                if (!opt_no_asan) o_str(", _stk)");
                else o_ch(')');
                nl();
            }
        } else if (is_esc) {
            if (tok == '=') {
                next_tok();
                int init = parse_assign();
                int ibt = expr_bt; int iprec = expr_prec;
                int ihr = expr_has_rng; int ilo = expr_lo; int ihi = expr_hi;
                int idir = expr_dirty;
                o_str(" = _slot(");
                if (pk != 0) o_str("'q'"); else print_fmt_tok(bt);
                o_str(", ");
                if (pk == 0) o_conv_to(init, iprec, ibt, idir, ihr, ilo, ihi, bt);
                else { init = e_mat(init, iprec, ibt, idir); print_ebuf(init); }
                if (!opt_no_asan) o_str(", _stk)");
                else o_str(", 1)");
                nl();
            } else {
                o_str(" = _slot(");
                if (pk != 0) o_str("'q'"); else print_fmt_tok(bt);
                if (!opt_no_asan) o_str(", 0, _stk)");
                else o_str(", 0, 1)");
                nl();
            }
        } else if (tok == '=') {
            next_tok();
            eu_reset();
            int init = parse_assign();
            int ibt = expr_bt; int iprec = expr_prec;
            int ihr = expr_has_rng; int ilo = expr_lo; int ihi = expr_hi;
            int idir = expr_dirty;
            if (pk == 0) {
                o_str(" = ");
                o_conv_to(init, iprec, ibt, idir, ihr, ilo, ihi, bt);
                nl();
                int s_li = n_loc - 1;
                if (is_ssa_loc(name)) {
                    if (ihr && !idir && (!needs_conv(ibt, bt) || rng_fits_bt(ilo, ihi, bt))) {
                        loc_has_rng[s_li] = 1; loc_rlo[s_li] = ilo; loc_rhi[s_li] = ihi;
                    } else if (bt_has_safe_rng(bt)) {
                        loc_has_rng[s_li] = 1; loc_rlo[s_li] = bt_rng_lo(bt); loc_rhi[s_li] = bt_rng_hi(bt);
                    } else {
                        loc_has_rng[s_li] = 0;
                    }
                }
            } else {
                o_str(" = ");
                init = e_mat(init, iprec, ibt, idir);
                print_ebuf(init);
                nl();
            }
        } else {
            if (pk == 0 && bt == 8) { o_str(" = "); o_f32_zero(); }
            else if (pk == 0 && bt == 9) o_str(" = 0.0");
            else o_str(" = 0");
            nl();
        }
        epos = 0;
        if (tok == ',') { next_tok(); continue; }
        break;
    }
    if (!emitted_any) stmt_elided = 1;
    expect(';');
}

void parse_block() {
    expect('{');
    block_depth++;
    int saved_loc = n_loc;
    int saved_td = n_td;
    int count = 0;
    while (tok != '}' && tok != 0) {
        if (tok == ';') { next_tok(); continue; }
        stmt_elided = 0;
        if (tok == 141) { parse_typedef_decl(); stmt_elided = 1; }
        else if (is_type_start()) parse_local_decl();
        else parse_stmt();
        if (!stmt_elided) count++;
    }
    if (count == 0) {
        emit_indent();
        o_str("pass");
        nl();
    }
    expect('}');
    n_loc = saved_loc;
    n_td = saved_td;
    block_depth--;
}

int loop_body_has_continue() {
    if (tok == 18 || tok == 12 || tok == 14 || tok == 15 || tok == 19 || tok == 144) return 1;
    if (tok != '{') return 0;
    int p = ft_pos;
    int depth = 1;
    while (p < n_ft && depth > 0) {
        int t = ft_tok[p];
        if (t == '{') depth++;
        else if (t == '}') depth--;
        else if (t == 18) return 1;
        p++;
    }
    return 0;
}

int find_stmt_end(int start_p, int first_tok) {
    if (first_tok == '{') {
        int p = start_p;
        int depth = 1;
        while (p < n_ft && depth > 0) {
            if (ft_tok[p] == '{') depth++;
            else if (ft_tok[p] == '}') depth--;
            p++;
        }
        return (depth == 0) ? p : -1;
    }
    if (first_tok == 12 || first_tok == 14 || first_tok == 15 || first_tok == 19 || first_tok == 144) return -1;
    int p = start_p;
    int pdepth = 0;
    while (p < n_ft) {
        int t = ft_tok[p];
        if (t == '(') pdepth++;
        else if (t == ')') pdepth--;
        else if (t == ';' && pdepth == 0) return p + 1;
        else if (t == '{' || t == '}') return -1;
        p++;
    }
    return -1;
}

int scan_var_modified(int p_start, int p_end, int v1, int v2) {
    int p = p_start;
    int prev_t = '{';
    while (p < p_end) {
        int t = ft_tok[p];
        if (t == '&') {
            int is_u = !(prev_t == 3 || prev_t == 1 || prev_t == ')' || prev_t == ']');
            if (is_u && p + 1 < p_end && ft_tok[p + 1] == 3) {
                int id_s = ft_id[p + 1];
                if (pool_eq(id_s, v1) || (v2 >= 0 && pool_eq(id_s, v2))) return 1;
                prev_t = 3;
                p += 2;
                continue;
            }
            prev_t = '&';
            p++;
            continue;
        }
        if (t == 3) {
            int id_s = ft_id[p];
            if (pool_eq(id_s, v1) || (v2 >= 0 && pool_eq(id_s, v2))) {
                if (prev_t == 28 || prev_t == 29) return 1;
                if (p + 1 < p_end) {
                    int nt = ft_tok[p + 1];
                    if (nt == '=' || (nt >= 28 && nt <= 36) || (nt >= 141 && nt <= 143)) return 1;
                }
            }
            prev_t = 3;
            p++;
            continue;
        }
        prev_t = t;
        p++;
    }
    return 0;
}

int var_dead_in_range(int p_start, int p_end, int vname) {
    int p = p_start;
    int depth = 0;
    int uncond = 1;
    int in_for_init = 0;
    while (p < p_end) {
        int t = ft_tok[p];
        if (t == '{') { depth++; uncond = 0; in_for_init = 0; p++; continue; }
        if (t == '}') { depth--; uncond = 0; in_for_init = 0; p++; continue; }
        if (t == ';') { in_for_init = 0; p++; continue; }
        if (depth == 0 && uncond && t == 15) {
            if (p + 1 < p_end && ft_tok[p + 1] == '(') {
                p += 2;
                in_for_init = 1;
                continue;
            }
            uncond = 0;
            p++;
            continue;
        }
        if ((t >= 12 && t <= 19) || t == 144 || t == 145 || t == 146) {
            uncond = 0;
            in_for_init = 0;
            p++;
            continue;
        }
        if (t == 3) {
            if (pool_eq(ft_id[p], vname)) {
                if (depth == 0 && uncond && p + 1 < p_end && ft_tok[p + 1] == '=') {
                    int r = p + 2;
                    int rhs_ok = 1;
                    while (r < p_end && ft_tok[r] != ';') {
                        if (ft_tok[r] == 3 && pool_eq(ft_id[r], vname)) { rhs_ok = 0; break; }
                        if (ft_tok[r] == '{' || ft_tok[r] == '}') { rhs_ok = 0; break; }
                        r++;
                    }
                    if (rhs_ok) return 1;
                }
                return 0;
            }
            if (in_for_init) { uncond = 0; in_for_init = 0; }
        }
        p++;
    }
    return 1;
}

void skip_paren_group() {
    if (tok != '(') return;
    next_tok();
    int pd = 1;
    while (tok != 0 && pd > 0) {
        if (tok == '(') pd++;
        else if (tok == ')') pd--;
        next_tok();
    }
}

void skip_stmt_tokens() {
    if (tok == '{') {
        next_tok();
        int bd = 1;
        while (tok != 0 && bd > 0) {
            if (tok == '{') bd++;
            else if (tok == '}') bd--;
            next_tok();
        }
        return;
    }
    if (tok == ';') { next_tok(); return; }
    if (tok == 12) { /* if */
        next_tok(); skip_paren_group(); skip_stmt_tokens();
        if (tok == 13) { next_tok(); skip_stmt_tokens(); }
        return;
    }
    if (tok == 14 || tok == 15 || tok == 144) { /* while, for, switch */
        next_tok(); skip_paren_group(); skip_stmt_tokens();
        return;
    }
    if (tok == 19) { /* do */
        next_tok(); skip_stmt_tokens();
        if (tok == 14) { next_tok(); skip_paren_group(); }
        if (tok == ';') next_tok();
        return;
    }
    while (tok != 0 && tok != ';' && tok != '}') next_tok();
    if (tok == ';') next_tok();
}

void parse_stmt_or_block() {
    if (tok == '{') {
        parse_block();
    } else if (tok == ';') {
        next_tok();
        emit_indent();
        o_str("pass"); nl();
    } else {
        stmt_elided = 0;
        parse_stmt();
        if (stmt_elided) {
            emit_indent();
            o_str("pass"); nl();
            stmt_elided = 0;
        }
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
        cond = e_mat_cur(cond);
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
                c2 = e_mat_cur(c2);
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
        cond = e_mat_cur(cond);
        expect(')');
        rec_line(st_line);
        emit_indent();
        o_str("while ");
        print_ebuf(cond);
        o_ch(':'); nl();
        epos = 0;
        int saved_ols = outer_loop_start;
        if (loop_depth == 0) outer_loop_start = ft_pos;
        loop_depth++;
        sw_inner_loop++;
        indent++;
        parse_stmt_or_block();
        indent--;
        sw_inner_loop--;
        loop_depth--;
        outer_loop_start = saved_ols;
        return;
    }

    if (tok == 15) { /* for (init; cond; step) */
        int for_start_pos = ft_pos;
        next_tok();
        expect('(');
        int saved_loc = n_loc;
        int saved_td = n_td;

        /* Try safe `for i in range(...)` when !opt_trap */
        if (!opt_trap) {
            int sp_ft = ft_pos;
            int ok_r = 1;
            int decl_in_for = 0;
            if (tok == 10) { decl_in_for = 1; next_tok(); }
            int r_var = -1;
            if (tok == 3) {
                r_var = tok_id;
                if (decl_in_for) {
                    if (is_esc_name(r_var) || find_loc(r_var) >= 0 || find_glb(r_var) >= 0 || find_ext(r_var) >= 0 || find_fn(r_var) >= 0 || is_seen_loc(r_var)) ok_r = 0;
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
                int body_end = find_stmt_end(ft_pos, tok);
                if (body_end < 0) ok_r = 0;
                if (ok_r && scan_var_modified(ft_pos, body_end, r_var, bd_is_id ? bd_id : -1)) ok_r = 0;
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
                if (loop_depth == 0) outer_loop_start = ft_pos;
                loop_depth++;
                sw_inner_loop++;
                indent++;
                parse_stmt_or_block();
                indent--;
                sw_inner_loop--;
                loop_depth--;
                outer_loop_start = saved_ols;
                n_loc = saved_loc;
                n_td = saved_td;
                return;
            }
            ft_restore(sp_ft);
        }
        if (is_type_start()) {
            parse_local_decl();
        } else if (tok != ';') {
            emit_expr_stmt_list(src_line, 0);
            stmt_elided = 0;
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
            cond_off = e_mat_cur(cond_off);
        }
        expect(';');

        /* Copy cond text out before we reset epos */
        int clen = 0;
        if (has_cond) {
            while (ebuf[cond_off + clen] != 0) clen++;
        }
        int *cond_save = malloc((clen + 1) * 4);
        if (has_cond) {
            int ci = 0;
            while (ci < clen) { cond_save[ci] = ebuf[cond_off + ci]; ci++; }
            cond_save[clen] = 0;
        }
        epos = 0;

        /* Save lexer position of step expression */
        int step_ft = ft_pos;
        int step_line = src_line;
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
            int after_ft = ft_pos;
            ft_restore(step_ft);
            eu_reset();
            emit_expr_stmt_list(step_line, 1);
            stmt_elided = 0;
            ft_restore(after_ft);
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
            if (loop_depth == 0) outer_loop_start = ft_pos;
            loop_depth++;
            sw_inner_loop++;
            parse_stmt_or_block();
            sw_inner_loop--;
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
            if (loop_depth == 0) outer_loop_start = ft_pos;
            loop_depth++;
            sw_inner_loop++;
            indent++;
            parse_stmt_or_block();
            sw_inner_loop--;
            loop_depth--;
            outer_loop_start = saved_ols2;
            /* Emit step at end of loop body */
            int after_ft = ft_pos;
            ft_restore(step_ft);
            eu_reset();
            emit_expr_stmt_list(step_line, 0);
            stmt_elided = 0;
            ft_restore(after_ft);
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
            if (loop_depth == 0) outer_loop_start = ft_pos;
            loop_depth++;
            sw_inner_loop++;
            indent++;
            parse_stmt_or_block();
            indent--;
            sw_inner_loop--;
            loop_depth--;
            outer_loop_start = saved_ols3;
        }
        free(cond_save);
        n_loc = saved_loc;
        n_td = saved_td;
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
            int vbt = expr_bt; int vprec = expr_prec;
            int vhr = expr_has_rng; int vlo = expr_lo; int vhi = expr_hi;
            int vdir = expr_dirty;
            expect(';');
            o_str("return ");
            if (cur_fn_ret_ptr == 0 && cur_fn_ret_bt != 7) {
                o_conv_to(v, vprec, vbt, vdir, vhr, vlo, vhi, cur_fn_ret_bt);
                /* Accumulate function return range */
                int r_ok = 0; int r_l = 0; int r_h = 0;
                if (vhr && !vdir && (!needs_conv(vbt, cur_fn_ret_bt) || rng_fits_bt(vlo, vhi, cur_fn_ret_bt))) {
                    r_ok = 1; r_l = vlo; r_h = vhi;
                } else if (bt_has_safe_rng(cur_fn_ret_bt)) {
                    r_ok = 1; r_l = bt_rng_lo(cur_fn_ret_bt); r_h = bt_rng_hi(cur_fn_ret_bt);
                }
                if (r_ok) {
                    if (!cur_fn_ret_seen) { cur_fn_rlo = r_l; cur_fn_rhi = r_h; cur_fn_ret_seen = 1; }
                    else { if (r_l < cur_fn_rlo) cur_fn_rlo = r_l; if (r_h > cur_fn_rhi) cur_fn_rhi = r_h; }
                } else {
                    cur_fn_ret_ok = 0;
                }
            } else {
                v = e_mat(v, vprec, vbt, vdir);
                print_ebuf(v);
                cur_fn_ret_ok = 0;
            }
            nl();
        }
        epos = 0;
        return;
    }

    if (tok == 19) { /* do ... while (cond); */
        next_tok();
        int body_ft = ft_pos;
        skip_stmt_tokens();
        expect(14);
        expect('(');
        eu_reset();
        int cond = parse_expr();
        cond = e_mat_cur(cond);
        expect(')');
        expect(';');
        int after_ft = ft_pos;
        for_id++;
        int fid = for_id;
        rec_line(st_line);
        emit_indent();
        o_str("_f"); o_int(fid); o_str(" = True"); nl();
        emit_indent();
        o_str("while _f"); o_int(fid); o_str(" or (");
        print_ebuf(cond);
        o_str("):"); nl();
        epos = 0;
        indent++;
        emit_indent();
        o_str("_f"); o_int(fid); o_str(" = False"); nl();
        int saved_ols = outer_loop_start;
        if (loop_depth == 0) outer_loop_start = body_ft;
        loop_depth++;
        sw_inner_loop++;
        ft_restore(body_ft);
        parse_stmt_or_block();
        sw_inner_loop--;
        loop_depth--;
        outer_loop_start = saved_ols;
        indent--;
        ft_restore(after_ft);
        return;
    }

    if (tok == 145 || tok == 146) { /* case / default inside nested statement (Duff's device) */
        err_loc();
        fprintf(stderr, "error: 'case'/'default' label inside nested statement is not supported\n");
        exit(1);
    }

    if (tok == 144) { /* switch (expr) { ... } */
        next_tok();
        expect('(');
        int sw_e = parse_expr();
        sw_e = e_mat_cur(sw_e);
        expect(')');
        expect('{');
        sw_uid++;
        int sid = sw_uid;
        rec_line(st_line);
        emit_indent();
        o_str("_sw"); o_int(sid); o_str(" = ");
        print_ebuf(sw_e); nl();
        epos = 0;
        if (tok == '}') {
            next_tok();
            return;
        }
        /* Pre-scan top-level case values & detect whether continue targeting enclosing loop appears */
        int body_start_ft = ft_pos;
        int cval_cap = 64;
        int *cvals = malloc(cval_cap * 4);
        int ncvals = 0;
        int has_sw_cont = 0;
        int bdepth = 0;
        while (tok != 0 && !(bdepth == 0 && tok == '}')) {
            if (bdepth == 0 && tok == 145) {
                next_tok();
                int cv = pc_bor();
                expect(':');
                if (ncvals >= cval_cap) { cval_cap = cval_cap * 2; cvals = grow_i32(cvals, ncvals, cval_cap); }
                cvals[ncvals++] = cv;
                continue;
            }
            if (bdepth == 0 && tok == 146) {
                next_tok();
                expect(':');
                continue;
            }
            if (bdepth > 0 && (tok == 145 || tok == 146)) {
                err_loc();
                fprintf(stderr, "error: 'case'/'default' label inside nested statement is not supported\n");
                exit(1);
            }
            if (tok == 144) {
                int ns_start = ft_pos;
                skip_stmt_tokens();
                int ns_end = ft_pos;
                ft_restore(ns_start);
                next_tok();
                skip_paren_group();
                while (ft_pos < ns_end && tok != 0) {
                    if (tok == 14 || tok == 15 || tok == 19) { skip_stmt_tokens(); continue; }
                    if (tok == 18 && loop_depth > 0) has_sw_cont = 1;
                    next_tok();
                }
                ft_restore(ns_end);
                continue;
            }
            if (tok == 14 || tok == 15 || tok == 19) {
                /* Scan loop body for nested case/default (Duff's device) without counting its continue */
                int lp_start = ft_pos;
                skip_stmt_tokens();
                int lp_end = ft_pos;
                ft_restore(lp_start);
                while (ft_pos < lp_end && tok != 0) {
                    if (tok == 144) { skip_stmt_tokens(); continue; }
                    if (tok == 145 || tok == 146) {
                        err_loc();
                        fprintf(stderr, "error: 'case'/'default' label inside nested statement is not supported\n");
                        exit(1);
                    }
                    next_tok();
                }
                ft_restore(lp_end);
                continue;
            }
            if (tok == '{') { bdepth++; next_tok(); continue; }
            if (tok == '}') { if (bdepth > 0) bdepth--; next_tok(); continue; }
            if (tok == 18 && loop_depth > 0) has_sw_cont = 1;
            next_tok();
        }
        ft_restore(body_start_ft);

        block_depth++;
        int saved_loc = n_loc;
        int saved_td = n_td;
        int saved_inner = sw_inner_loop;
        sw_inner_loop = 0;
        if (sw_sp >= 64) { err_loc(); fprintf(stderr, "error: switch nesting too deep\n"); exit(1); }
        sw_st[sw_sp] = sid;
        sw_has_c[sw_sp] = has_sw_cont;
        sw_sp++;

        /* Parse any local declarations before first case/default */
        while (tok != 0 && tok != '}' && tok != 145 && tok != 146) {
            if (tok == ';') { next_tok(); continue; }
            if (tok == 141) { parse_typedef_decl(); continue; }
            if (is_type_start()) { parse_local_decl(); continue; }
            /* Unreachable statement before first case/default */
            skip_stmt_tokens();
        }

        if (tok != '}') {
            emit_indent();
            o_str("_sm"); o_int(sid); o_str(" = 0"); nl();
            if (has_sw_cont) {
                emit_indent();
                o_str("_sc"); o_int(sid); o_str(" = False"); nl();
            }
            emit_indent();
            o_str("while True:"); nl();
            indent++;
            int sec_idx = 0;
            while (tok != 0 && tok != '}') {
                int g_cap = 32;
                int *g_vals = malloc(g_cap * 4);
                int g_n = 0;
                int g_has_def = 0;
                int lbl_line = src_line;
                while (tok == 145 || tok == 146) {
                    if (tok == 145) {
                        next_tok();
                        int cv = pc_bor();
                        expect(':');
                        if (g_n >= g_cap) { g_cap = g_cap * 2; g_vals = grow_i32(g_vals, g_n, g_cap); }
                        g_vals[g_n++] = cv;
                    } else {
                        next_tok();
                        expect(':');
                        g_has_def = 1;
                    }
                }
                rec_line(lbl_line);
                emit_indent();
                if (g_has_def) {
                    /* default matches when _sm or _sw not in (other case values) */
                    int n_other = 0;
                    int oi = 0;
                    while (oi < ncvals) {
                        int in_grp = 0;
                        int gi = 0;
                        while (gi < g_n) { if (g_vals[gi] == cvals[oi]) { in_grp = 1; break; } gi++; }
                        if (!in_grp) n_other++;
                        oi++;
                    }
                    if (n_other == 0) {
                        o_str("if True:");
                    } else {
                        o_str("if ");
                        if (sec_idx > 0) { o_str("_sm"); o_int(sid); o_str(" or "); }
                        o_str("_sw"); o_int(sid);
                        if (n_other == 1) {
                            o_str(" != ");
                            oi = 0;
                            while (oi < ncvals) {
                                int in_grp = 0;
                                int gi = 0;
                                while (gi < g_n) { if (g_vals[gi] == cvals[oi]) { in_grp = 1; break; } gi++; }
                                if (!in_grp) { o_int(cvals[oi]); break; }
                                oi++;
                            }
                            o_ch(':');
                        } else {
                            o_str(" not in (");
                            int first_o = 1;
                            oi = 0;
                            while (oi < ncvals) {
                                int in_grp = 0;
                                int gi = 0;
                                while (gi < g_n) { if (g_vals[gi] == cvals[oi]) { in_grp = 1; break; } gi++; }
                                if (!in_grp) {
                                    if (!first_o) o_str(", ");
                                    o_int(cvals[oi]);
                                    first_o = 0;
                                }
                                oi++;
                            }
                            o_str("):");
                        }
                    }
                } else {
                    o_str("if ");
                    if (sec_idx > 0) { o_str("_sm"); o_int(sid); o_str(" or "); }
                    o_str("_sw"); o_int(sid);
                    if (g_n == 1) {
                        o_str(" == "); o_int(g_vals[0]); o_ch(':');
                    } else {
                        o_str(" in (");
                        int gi = 0;
                        while (gi < g_n) {
                            if (gi > 0) o_str(", ");
                            o_int(g_vals[gi]);
                            gi++;
                        }
                        o_str("):");
                    }
                }
                nl();
                free(g_vals);
                indent++;
                emit_indent();
                o_str("_sm"); o_int(sid); o_str(" = 1"); nl();
                while (tok != 0 && tok != '}' && tok != 145 && tok != 146) {
                    if (tok == ';') { next_tok(); continue; }
                    stmt_elided = 0;
                    if (tok == 141) { parse_typedef_decl(); stmt_elided = 1; }
                    else if (is_type_start()) parse_local_decl();
                    else parse_stmt();
                }
                indent--;
                sec_idx++;
            }
            emit_indent();
            o_str("break"); nl();
            indent--;
            if (has_sw_cont) {
                emit_indent();
                o_str("if _sc"); o_int(sid); o_str(": ");
                if (sw_sp >= 2 && saved_inner == 0) {
                    o_str("_sc"); o_int(sw_st[sw_sp - 2]); o_str(" = True; break");
                } else {
                    o_str("continue");
                }
                nl();
            }
        }
        expect('}');
        free(cvals);
        sw_sp--;
        sw_inner_loop = saved_inner;
        n_loc = saved_loc;
        n_td = saved_td;
        block_depth--;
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
        if (sw_sp > 0 && sw_inner_loop == 0) {
            o_str("_sc"); o_int(sw_st[sw_sp - 1]); o_str(" = True; break"); nl();
        } else {
            o_str("continue"); nl();
        }
        return;
    }

    emit_expr_stmt_list(st_line, 0);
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
        if (!shadowed && glb_written[i] && !glb_esc[i]) {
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
    if (obj_mode) {
        int ei = 0;
        while (ei < n_ext) {
            if (ext_mod[ei] < 0 && find_glb(ext_name[ei]) < 0) {
                int shadowed = 0;
                int j = 0;
                while (j < nparams) {
                    if (pool_eq(ext_name[ei], pnames[j])) shadowed = 1;
                    j++;
                }
                if (!shadowed) {
                    if (!any) {
                        emit_indent();
                        o_str("global ");
                        any = 1;
                    } else {
                        o_str(", ");
                    }
                    print_py_ident(ext_name[ei]);
                }
            }
            ei++;
        }
    }
    if (any) nl();
}

void parse_program() {
    while (tok != 0) {
        if (tok == ';') { next_tok(); continue; }
        if (tok == 141) {
            parse_typedef_decl();
            continue;
        }
        int is_ext = 0;
        int is_stat = 0;
        int is_inl = 0;
        while (tok == 135 || tok == 136 || tok == 140) {
            if (tok == 135) is_ext = 1;
            if (tok == 136) is_stat = 1;
            if (tok == 140) is_inl = 1;
            next_tok();
        }
        int decl_line = src_line;
        int bt = 1;
        int base_ptr = 0;
        if (is_type_start()) {
            bt = parse_base_type();
            base_ptr = last_td_ptr;
        } else if (tok == 3 || tok == '*') {
            /* C89 implicit int at top level: main(){...}, f(l){...}, M,W,V; */
            bt = 1;
            base_ptr = 0;
        } else {
            err_loc();
            fprintf(stderr, "expected type at top level, got ");
            err_tok_name(tok);
            fprintf(stderr, "\n");
            exit(1);
        }
        int is_ptr = base_ptr;
        int top_pta = last_td_pta;
        int top_td_dim = last_td_dim;
        while (tok == '*') { is_ptr = ptr_add_star(is_ptr, bt); next_tok(); if (tok == 137) next_tok(); }
        int name = 0;
        if (tok == '(') {
            next_tok();
            while (tok == '*') { is_ptr = ptr_add_star(is_ptr, bt); top_pta = 1; next_tok(); if (tok == 137) next_tok(); }
            if (tok != 3) expect(3);
            name = tok_id;
            next_tok();
            expect(')');
        } else {
            if (tok != 3) expect(3);
            name = tok_id;
            next_tok();
        }

        if (tok == '(') {
            next_tok();
            int *pnames = malloc(32 * 4);
            int *pptr = malloc(32 * 4);
            int *pbt_arr = malloc(32 * 4);
            int *pdim = malloc(32 * 4);
            int *ppta = malloc(32 * 4);
            int nparams = 0;
            if (tok != ')') {
                while (1) {
                    int pbt = 1;
                    int pp = 0;
                    int p_is_pta = 0;
                    int p_td_dim = 0;
                    if (is_type_start()) {
                        pbt = parse_base_type();
                        pp = last_td_ptr;
                        p_td_dim = last_td_dim;
                        p_is_pta = last_td_pta;
                    }
                    while (tok == '*') { pp = ptr_add_star(pp, pbt); next_tok(); if (tok == 137) next_tok(); }
                    int pid = -1;
                    if (tok == '(') {
                        next_tok();
                        while (tok == '*') { pp = ptr_add_star(pp, pbt); p_is_pta = 1; next_tok(); if (tok == 137) next_tok(); }
                        if (tok == 3) { pid = tok_id; next_tok(); }
                        expect(')');
                    } else if (tok == 3) {
                        pid = tok_id;
                        next_tok();
                    }
                    int d_arr[16];
                    int nd = 0;
                    while (tok == '[') {
                        next_tok();
                        int dv = 0;
                        if (tok != ']') dv = pc_bor();
                        expect(']');
                        if (nd < 16) d_arr[nd++] = dv;
                    }
                    if (nd > 0 && !p_is_pta) pp = ptr_add_star(pp, pbt);
                    if (pid >= 0) {
                        int d_id = p_td_dim;
                        int d_pta = p_is_pta;
                        if (p_is_pta && nd > 0) {
                            d_id = dim_build(d_arr, 0, nd);
                            d_pta = 1;
                        } else if (nd >= 2) {
                            d_id = dim_build(d_arr, 1, nd);
                            d_pta = 1;
                        }
                        check_unsigned_scalar(pid, pbt, pp, 0);
                        if (nparams >= 32) {
                            err_loc();
                            fprintf(stderr, "too many function parameters (limit 32)\n");
                            exit(1);
                        }
                        pnames[nparams] = pid;
                        pptr[nparams] = pp;
                        pbt_arr[nparams] = pbt;
                        pdim[nparams] = d_id;
                        ppta[nparams] = d_pta;
                        nparams++;
                    }
                    if (tok == ',') { next_tok(); continue; }
                    break;
                }
            }
            expect(')');

            /* K&R parameter declarations between ')' and '{' */
            while (is_type_start()) {
                int kbt = parse_base_type();
                int kbptr = last_td_ptr;
                int kbdim = last_td_dim;
                int kbpta = last_td_pta;
                while (1) {
                    int kpp = kbptr;
                    int k_is_pta = kbpta;
                    while (tok == '*') { kpp = ptr_add_star(kpp, kbt); next_tok(); if (tok == 137) next_tok(); }
                    int knm = 0;
                    if (tok == '(') {
                        next_tok();
                        while (tok == '*') { kpp = ptr_add_star(kpp, kbt); k_is_pta = 1; next_tok(); if (tok == 137) next_tok(); }
                        if (tok != 3) expect(3);
                        knm = tok_id;
                        next_tok();
                        expect(')');
                    } else {
                        if (tok != 3) expect(3);
                        knm = tok_id;
                        next_tok();
                    }
                    int kd_arr[16];
                    int knd = 0;
                    while (tok == '[') {
                        next_tok();
                        int dv = 0;
                        if (tok != ']') dv = pc_bor();
                        expect(']');
                        if (knd < 16) kd_arr[knd++] = dv;
                    }
                    if (knd > 0 && !k_is_pta) kpp = ptr_add_star(kpp, kbt);
                    int kd_id = kbdim;
                    int kd_pta = k_is_pta;
                    if (k_is_pta && knd > 0) {
                        kd_id = dim_build(kd_arr, 0, knd);
                        kd_pta = 1;
                    } else if (knd >= 2) {
                        kd_id = dim_build(kd_arr, 1, knd);
                        kd_pta = 1;
                    }
                    check_unsigned_scalar(knm, kbt, kpp, 0);
                    int pi = 0;
                    while (pi < nparams) {
                        if (pnames[pi] == knm) {
                            pptr[pi] = kpp;
                            pbt_arr[pi] = kbt;
                            pdim[pi] = kd_id;
                            ppta[pi] = kd_pta;
                            break;
                        }
                        pi++;
                    }
                    if (tok == ',') { next_tok(); continue; }
                    break;
                }
                expect(';');
            }

            /* Forward declaration or imported header prototype (including comma-separated declarator list) */
            if (tok == ';' || tok == ',') {
                int more_decls = (tok == ',') ? 1 : 0;
                next_tok();
                if (in_hdr_mod >= 0 && (self_mod < 0 || !pool_eq(in_hdr_mod, self_mod))) {
                    reg_fn(name, is_ptr, bt, 2, 0, decl_line);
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
                    reg_fn(name, is_ptr, bt, 0, is_stat, decl_line);
                }
                free(pnames);
                free(pptr);
                free(pbt_arr);
                free(pdim);
                free(ppta);
                if (!more_decls) continue;
                while (1) {
                    int m_ptr = base_ptr;
                    while (tok == '*') { m_ptr = ptr_add_star(m_ptr, bt); next_tok(); if (tok == 137) next_tok(); }
                    if (tok != 3) expect(3);
                    int m_name = tok_id;
                    next_tok();
                    if (tok == '(') {
                        skip_proto_params();
                        if (in_hdr_mod >= 0 && (self_mod < 0 || !pool_eq(in_hdr_mod, self_mod))) {
                            reg_fn(m_name, m_ptr, bt, 2, 0, decl_line);
                            ensure_mod_import(in_hdr_mod);
                            print_py_ident(m_name);
                            o_str(" = _link("); print_pool(in_hdr_mod); o_str(", '");
                            print_py_ident(m_name); o_str("', '"); print_pool(cur_file);
                            o_str("', "); o_int(decl_line); o_ch(')'); nl();
                        } else {
                            reg_fn(m_name, m_ptr, bt, 0, is_stat, decl_line);
                        }
                    } else {
                        int m_arr = 0; int m_uns = 0; int m_ep = 0;
                        if (tok == '[') {
                            next_tok();
                            if (tok == ']') m_uns = 1;
                            else m_arr = pc_bor();
                            expect(']');
                            if (m_ptr != 0) m_ep = 1;
                            m_ptr = ptr_add_star(m_ptr, bt);
                        }
                        if (m_uns && m_arr <= 0) m_arr = 1;
                        if (!is_ext && find_glb(m_name) < 0) {
                            if (n_glb >= glb_cap) {
                                glb_cap = glb_cap * 2;
                                glb_name = grow_i32(glb_name, n_glb, glb_cap);
                                glb_hnext = grow_i32(glb_hnext, n_glb, glb_cap);
                                glb_ptr = grow_i32(glb_ptr, n_glb, glb_cap);
                                glb_bt = grow_i32(glb_bt, n_glb, glb_cap);
                                glb_arr = grow_i32(glb_arr, n_glb, glb_cap);
                                glb_parr = grow_i32(glb_parr, n_glb, glb_cap);
                                glb_dim = grow_i32(glb_dim, n_glb, glb_cap);
                                glb_pta = grow_i32(glb_pta, n_glb, glb_cap);
                                glb_file = grow_i32(glb_file, n_glb, glb_cap);
                                glb_line = grow_i32(glb_line, n_glb, glb_cap);
                                glb_stat = grow_i32(glb_stat, n_glb, glb_cap);
                                glb_written = grow_i32(glb_written, n_glb, glb_cap);
                                glb_esc = grow_i32(glb_esc, n_glb, glb_cap);
                            }
                            glb_name[n_glb] = m_name;
                            { int gh = id_bucket(m_name); glb_hnext[n_glb] = glb_hhead[gh]; glb_hhead[gh] = n_glb; }
                            glb_ptr[n_glb] = m_ptr; glb_bt[n_glb] = bt; glb_arr[n_glb] = m_arr; glb_parr[n_glb] = 0;
                            glb_dim[n_glb] = 0; glb_pta[n_glb] = 0;
                            glb_file[n_glb] = cur_file; glb_line[n_glb] = decl_line; glb_stat[n_glb] = is_stat;
                            int m_gesc = (m_arr == 0 && bt != 7 && is_gesc_name(m_name)) ? 1 : 0;
                            glb_esc[n_glb] = m_gesc;
                            n_glb++;
                            print_py_ident(m_name);
                            if (m_arr > 0) {
                                int m_esz = m_ep ? 8 : bt_size(bt);
                                o_str(" = _galloc("); o_int(m_arr * m_esz); o_ch(')'); nl();
                            } else if (m_gesc) {
                                o_str(" = _slot("); if (m_ptr != 0) o_str("'q'"); else print_fmt_tok(bt); o_str(", 0)"); nl();
                            } else {
                                o_str(" = 0"); nl();
                            }
                        }
                    }
                    if (tok == ',') { next_tok(); continue; }
                    break;
                }
                expect(';');
                continue;
            }

            int this_fi = reg_fn(name, is_ptr, bt, 1, is_stat, decl_line);
            cur_fn_ret_bt = bt;
            cur_fn_ret_ptr = is_ptr;
            cur_fn_idx = this_fi;
            if (opt_compact) fn_out_s[this_fi] = out_len;
            if (pool_eq_lit(name, 'm', 'a', 'i', 'n', 0, 0, 0, 0)) main_nparams = nparams;
            int saved_fn_td = n_td;
            n_loc = 0;
            n_seen_loc = 0;
            loc_uid = 0;
            block_depth = 0;
            int has_ft_rec = 0;
            int post_tok = 0; int post_num = 0; int post_id = 0;
            int post_uns = 0; int post_nstr = -1; int post_line = 0;
            if (tok == '{') {
                record_fn_tokens();
                next_tok();
                post_tok = tok; post_num = tok_num; post_id = tok_id;
                post_uns = tok_is_uns; post_nstr = tok_num_str; post_line = src_line;
                {
                    int is_emp = 1;
                    int ei = 1;
                    while (ei < fn_end_pos) {
                        if (ft_tok[ei] != ';') { is_emp = 0; break; }
                        ei++;
                    }
                    fn_is_empty[this_fi] = is_emp;
                }
                int pti = 0;
                while (pti < nparams) {
                    if (find_td(pnames[pti]) >= 0) add_td(pnames[pti], -1, 0);
                    pti++;
                }
                scan_fn_body();
                n_td = saved_fn_td;
                scan_fn_nonneg_ssa(pnames, nparams);
                /* Record single-return `inline` function for call-site expansion */
                if (is_inl && !fn_has_stack && n_ft >= 4 && ft_tok[0] == '{' && ft_tok[1] == 16 && ft_tok[n_ft - 2] == ';' && ft_tok[n_ft - 1] == '}') {
                    int ok_inl = 1;
                    int gi = 0;
                    while (gi < n_glb) { if (glb_written[gi]) { ok_inl = 0; break; } gi++; }
                    int ti = 2;
                    while (ok_inl && ti < n_ft - 2) {
                        if (ft_tok[ti] == ';' || ft_tok[ti] == 2 || ft_tok[ti] == 136) ok_inl = 0;
                        ti++;
                    }
                    if (ok_inl) {
                        int ip_start = inl_len;
                        ti = 2;
                        while (ti < n_ft - 1) {
                            if (inl_len >= inl_cap) {
                                inl_cap = inl_cap * 2;
                                inl_tok = grow_i32(inl_tok, inl_len, inl_cap);
                                inl_num = grow_i32(inl_num, inl_len, inl_cap);
                                inl_id = grow_i32(inl_id, inl_len, inl_cap);
                                inl_uns = grow_i32(inl_uns, inl_len, inl_cap);
                                inl_nstr = grow_i32(inl_nstr, inl_len, inl_cap);
                                inl_line = grow_i32(inl_line, inl_len, inl_cap);
                            }
                            inl_tok[inl_len] = ft_tok[ti];
                            inl_num[inl_len] = ft_num[ti];
                            inl_id[inl_len] = ft_id[ti];
                            inl_uns[inl_len] = ft_uns[ti];
                            inl_nstr[inl_len] = ft_nstr[ti];
                            inl_line[inl_len] = ft_line[ti];
                            inl_len++;
                            ti++;
                        }
                        int pb_start = inl_plen;
                        int pi = 0;
                        while (pi < nparams) {
                            if (inl_plen >= inl_pcap) {
                                inl_pcap = inl_pcap * 2;
                                inl_pname = grow_i32(inl_pname, inl_plen, inl_pcap);
                                inl_pptr = grow_i32(inl_pptr, inl_plen, inl_pcap);
                                inl_pbt = grow_i32(inl_pbt, inl_plen, inl_pcap);
                                inl_pdim = grow_i32(inl_pdim, inl_plen, inl_pcap);
                                inl_ppta = grow_i32(inl_ppta, inl_plen, inl_pcap);
                            }
                            inl_pname[inl_plen] = pnames[pi];
                            inl_pptr[inl_plen] = pptr[pi];
                            inl_pbt[inl_plen] = pbt_arr[pi];
                            inl_pdim[inl_plen] = pdim[pi];
                            inl_ppta[inl_plen] = ppta[pi];
                            inl_plen++;
                            pi++;
                        }
                        fn_is_inl[this_fi] = 1;
                        fn_inl_pos[this_fi] = ip_start;
                        fn_inl_end[this_fi] = inl_len - 1;
                        fn_inl_np[this_fi] = nparams;
                        fn_inl_pbase[this_fi] = pb_start;
                    }
                }
                ft_mode = 1;
                ft_pos = 1;
                ft_load(0);
                has_ft_rec = 1;
            } else {
                n_esc = 0; n_nn_loc = 0; fn_has_stack = 0; fn_has_parr = 0;
            }
            int has_stk = fn_has_stack;
            rec_line(src_line);
            o_str("def ");
            print_py_ident(name);
            o_ch('(');
            int i = 0;
            while (i < nparams) {
                if (i > 0) o_str(", ");
                print_py_ident(pnames[i]);
                int pesc = is_esc_name(pnames[i]) ? 1 : 0;
                add_loc_ex(pnames[i], pptr[i], pbt_arr[i], 0, pesc, 1);
                loc_dim[n_loc - 1] = pdim[i];
                loc_pta[n_loc - 1] = ppta[i];
                i++;
            }
            o_str("):"); nl();
            indent = 1;
            emit_globals_decl(pnames, nparams);
            int use_stk = (has_stk && !opt_no_asan) ? 1 : 0;
            int use_sp = (has_stk && opt_no_asan) ? 1 : 0;
            if (use_stk) {
                emit_indent(); o_str("_stk = []"); nl();
                emit_indent(); o_str("try:"); nl();
                indent++;
            } else if (use_sp) {
                emit_indent(); o_str("_sp0 = _SP[0]"); nl();
                emit_indent(); o_str("try:"); nl();
                indent++;
            }
            i = 0;
            while (i < nparams) {
                if (pptr[i] == 0 && pbt_arr[i] != 1 && pbt_arr[i] != 7) {
                    int pb = pbt_arr[i];
                    int pn = bt_bits(pb);
                    emit_indent();
                    print_py_ident(pnames[i]);
                    o_str(" = ");
                    if (pb == 8) {
                        o_str(opt_float_eval_double ? "_float_t(" : "_f32(");
                        print_py_ident(pnames[i]);
                        o_ch(')');
                    } else if (pb == 9) {
                        o_str("_float_t(");
                        print_py_ident(pnames[i]);
                        o_ch(')');
                    } else if (bt_is_uns(pb)) {
                        print_py_ident(pnames[i]);
                        o_str(" & ");
                        o_mask(pn);
                    } else if (pn == 8) {
                        o_str("_i8(");
                        print_py_ident(pnames[i]);
                        o_ch(')');
                    } else {
                        o_ch('(');
                        print_py_ident(pnames[i]);
                        o_str(" & ");
                        o_mask(pn);
                        o_str(" ^ ");
                        o_signbit(pn);
                        o_str(") - ");
                        o_signbit(pn);
                    }
                    nl();
                }
                i++;
            }
            if (has_stk) {
                i = 0;
                while (i < nparams) {
                    if (is_esc_name(pnames[i])) {
                        emit_indent();
                        print_py_ident(pnames[i]);
                        o_str(" = _slot(");
                        if (pptr[i] != 0) o_str("'q'"); else print_fmt_tok(pbt_arr[i]);
                        o_str(", ");
                        print_py_ident(pnames[i]);
                        if (use_stk) { o_str(", _stk)"); nl(); }
                        else { o_str(", 1)"); nl(); }
                    }
                    i++;
                }
            }
            free(pnames);
            free(pptr);
            free(pbt_arr);
            free(pdim);
            free(ppta);
            cur_fn_ret_seen = 0; cur_fn_ret_ok = 1; cur_fn_rlo = 0; cur_fn_rhi = 0;
            parse_block();
            n_td = saved_fn_td;
            if (is_ptr == 0 && cur_fn_ret_seen && cur_fn_ret_ok) {
                fn_has_rng[this_fi] = 1;
                fn_rlo[this_fi] = cur_fn_rlo;
                fn_rhi[this_fi] = cur_fn_rhi;
            }
            if (has_ft_rec) {
                ft_mode = 0;
                tok = post_tok; tok_num = post_num; tok_id = post_id;
                tok_is_uns = post_uns; tok_num_str = post_nstr; src_line = post_line;
            }
            if (use_stk) {
                indent--;
                emit_indent();
                o_str("finally:"); nl();
                indent++;
                emit_indent(); o_str("_sfree(_stk)"); nl();
                indent--;
            } else if (use_sp) {
                indent--;
                emit_indent();
                o_str("finally:"); nl();
                indent++;
                emit_indent(); o_str("_SP[0] = _sp0"); nl();
                indent--;
            }
            indent = 0;
            nl();
            if (sl_len > 0) {
                int si = 0;
                while (si < sl_len) { o_ch(sl_buf[si]); si++; }
                nl();
                sl_len = 0;
            }
            if (opt_compact) fn_out_e[this_fi] = out_len;
            cur_fn_idx = -1;
        } else {
            /* Global or extern variable(s) / array(s), supporting multi-declarators & brace/string array inits */
            int g_first = 1;
            while (1) {
                int g_is_pta = g_first ? top_pta : 0;
                int g_td_dim = g_first ? top_td_dim : 0;
                if (!g_first) {
                    is_ptr = base_ptr;
                    while (tok == '*') { is_ptr = bt; next_tok(); if (tok == 137) next_tok(); }
                    if (tok == '(') {
                        next_tok();
                        while (tok == '*') { is_ptr = ptr_add_star(is_ptr, bt); g_is_pta = 1; next_tok(); if (tok == 137) next_tok(); }
                        if (tok != 3) expect(3);
                        name = tok_id;
                        next_tok();
                        expect(')');
                    } else {
                        if (tok != 3) expect(3);
                        name = tok_id;
                        next_tok();
                    }
                }
                g_first = 0;
                if (tok == '(') {
                    skip_proto_params();
                    if (in_hdr_mod >= 0 && (self_mod < 0 || !pool_eq(in_hdr_mod, self_mod))) {
                        reg_fn(name, is_ptr, bt, 2, 0, decl_line);
                        ensure_mod_import(in_hdr_mod);
                        print_py_ident(name);
                        o_str(" = _link("); print_pool(in_hdr_mod); o_str(", '");
                        print_py_ident(name); o_str("', '"); print_pool(cur_file);
                        o_str("', "); o_int(decl_line); o_ch(')'); nl();
                    } else {
                        reg_fn(name, is_ptr, bt, 0, is_stat, decl_line);
                    }
                    if (tok == ',') { next_tok(); continue; }
                    break;
                }
                int gdims[16];
                int gndims = 0;
                int unsized_arr = 0;
                while (tok == '[') {
                    next_tok();
                    int dv = 0;
                    if (tok == ']') { if (gndims == 0) unsized_arr = 1; }
                    else { dv = pc_bor(); }
                    expect(']');
                    if (gndims < 16) gdims[gndims++] = dv;
                }
                int arr_n = 0;
                int parr_pk = 0;
                int sym_dim = g_td_dim;
                int sym_pta = g_is_pta;
                if (g_is_pta && gndims > 0) {
                    sym_dim = dim_build(gdims, 0, gndims);
                    sym_pta = 1;
                    arr_n = 0;
                    unsized_arr = 0;
                } else if (gndims == 1) {
                    arr_n = gdims[0];
                    if (is_ptr != 0) parr_pk = 1;
                    is_ptr = ptr_add_star(is_ptr, bt);
                } else if (gndims >= 2) {
                    if (is_ptr != 0) parr_pk = 1;
                    is_ptr = ptr_add_star(is_ptr, bt);
                    if (!unsized_arr) {
                        sym_dim = dim_build(gdims, 0, gndims);
                        arr_n = dim_total(sym_dim);
                    }
                } else if (g_td_dim > 0 && !g_is_pta) {
                    arr_n = dim_total(g_td_dim);
                    if (ptr_depth(is_ptr) >= 2) parr_pk = 1;
                }
                check_unsigned_scalar(name, bt, is_ptr, arr_n || unsized_arr);
                int has_init = 0;
                int init_e = 0; int init_prec = 100; int init_bt = 1;
                int init_hr = 0; int init_lo = 0; int init_hi = 0; int init_dir = 0;
                int g_has_iv = 0; int g_str_init = 0;
                if (tok == '=') {
                    next_tok();
                    has_init = 1;
                    epos = 0;
                    if ((arr_n > 0 || unsized_arr) && tok == '{') {
                        iv_len = 0;
                        parse_init_flat(bt, parr_pk, gdims, (gndims > 0) ? gndims : 1, 0);
                        g_has_iv = 1;
                        if (unsized_arr) {
                            if (gndims >= 2) {
                                int ist = 1; int di = 1;
                                while (di < gndims) { ist = ist * gdims[di]; di++; }
                                gdims[0] = (iv_len + ist - 1) / ist;
                                if (gdims[0] <= 0) gdims[0] = 1;
                                sym_dim = dim_build(gdims, 0, gndims);
                                arr_n = dim_total(sym_dim);
                            } else {
                                arr_n = (iv_len > 0) ? iv_len : 1;
                            }
                        }
                    } else if ((arr_n > 0 || unsized_arr) && tok == 2 && parr_pk == 0) {
                        g_str_init = 1;
                        int nlen = str_len + 1;
                        if (unsized_arr || arr_n < nlen) arr_n = nlen;
                        next_tok();
                    } else {
                        init_e = parse_assign();
                        init_prec = expr_prec;
                        init_bt = expr_bt;
                        init_hr = expr_has_rng; init_lo = expr_lo; init_hi = expr_hi;
                        init_dir = expr_dirty;
                    }
                }
                if (unsized_arr && arr_n <= 0) arr_n = 1;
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
            } else if (is_ext && obj_mode) {
                if (find_glb(name) < 0 && find_ext(name) < 0)
                    add_ext(name, -1, is_ptr, bt);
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
                    if (n_glb >= glb_cap) {
                        glb_cap = glb_cap * 2;
                        glb_name = grow_i32(glb_name, n_glb, glb_cap);
                        glb_hnext = grow_i32(glb_hnext, n_glb, glb_cap);
                        glb_ptr = grow_i32(glb_ptr, n_glb, glb_cap);
                        glb_bt = grow_i32(glb_bt, n_glb, glb_cap);
                        glb_arr = grow_i32(glb_arr, n_glb, glb_cap);
                        glb_parr = grow_i32(glb_parr, n_glb, glb_cap);
                        glb_dim = grow_i32(glb_dim, n_glb, glb_cap);
                        glb_pta = grow_i32(glb_pta, n_glb, glb_cap);
                        glb_file = grow_i32(glb_file, n_glb, glb_cap);
                        glb_line = grow_i32(glb_line, n_glb, glb_cap);
                        glb_stat = grow_i32(glb_stat, n_glb, glb_cap);
                        glb_written = grow_i32(glb_written, n_glb, glb_cap);
                        glb_esc = grow_i32(glb_esc, n_glb, glb_cap);
                    }
                    glb_name[n_glb] = name;
                    { int gh = id_bucket(name); glb_hnext[n_glb] = glb_hhead[gh]; glb_hhead[gh] = n_glb; }
                    glb_ptr[n_glb] = is_ptr;
                    glb_bt[n_glb] = bt;
                    glb_arr[n_glb] = arr_n;
                    glb_parr[n_glb] = 0;
                    glb_dim[n_glb] = sym_dim;
                    glb_pta[n_glb] = sym_pta;
                    glb_file[n_glb] = cur_file;
                    glb_line[n_glb] = decl_line;
                    glb_stat[n_glb] = is_stat;
                    int is_gesc = (arr_n == 0 && bt != 7 && is_gesc_name(name)) ? 1 : 0;
                    glb_esc[n_glb] = is_gesc;
                    n_glb++;
                    int g_esz = (parr_pk != 0) ? 8 : bt_size(bt);
                    int g_wch = (parr_pk != 0) ? 'q' : bt_rw_ch(0, bt);
                    print_py_ident(name);
                    if (arr_n > 0) {
                        o_str(" = _galloc("); o_int(arr_n * g_esz); o_ch(')'); nl();
                        if (g_str_init) {
                            int si = 0;
                            while (si < str_len) {
                                o_str("_w"); o_ch(g_wch); o_ch('('); print_py_ident(name);
                                if (si > 0) { o_str(" + "); o_int(si * g_esz); }
                                o_str(", ");
                                int cv = str_buf[si] & 255;
                                if (!bt_is_uns(bt) && bt_bits(bt) == 8 && cv >= 128) cv = cv - 256;
                                o_int(cv); o_ch(')'); nl();
                                si++;
                            }
                        } else if (g_has_iv) {
                            int si = 0;
                            while (si < iv_len && si < arr_n) {
                                if (iv_buf[si] >= 0) {
                                    o_str("_w"); o_ch(g_wch); o_ch('('); print_py_ident(name);
                                    if (si > 0) { o_str(" + "); o_int(si * g_esz); }
                                    o_str(", "); print_ebuf(iv_buf[si]); o_ch(')'); nl();
                                }
                                si++;
                            }
                        }
                    } else if (is_gesc) {
                        o_str(" = _slot(");
                        if (is_ptr != 0) o_str("'q'"); else print_fmt_tok(bt);
                        o_str(", ");
                        if (!has_init) {
                            o_ch('0');
                        } else if (is_ptr == 0) {
                            o_conv_to(init_e, init_prec, init_bt, init_dir, init_hr, init_lo, init_hi, bt);
                        } else {
                            init_e = e_mat(init_e, init_prec, init_bt, init_dir);
                            print_ebuf(init_e);
                        }
                        o_ch(')'); nl();
                    } else {
                        o_str(" = ");
                        if (!has_init) {
                            if (is_ptr == 0 && bt == 8) o_f32_zero();
                            else if (is_ptr == 0 && bt == 9) o_str("0.0");
                            else o_ch('0');
                        } else if (is_ptr == 0 && bt != 7) {
                            o_conv_to(init_e, init_prec, init_bt, init_dir, init_hr, init_lo, init_hi, bt);
                        } else {
                            init_e = e_mat(init_e, init_prec, init_bt, init_dir);
                            print_ebuf(init_e);
                        }
                        nl();
                    }
                }
            }
                if (tok == ',') { next_tok(); continue; }
                break;
            }
            expect(';');
        }
    }
    if (n_f32_lit > 0 && !opt_float_eval_double) {
        int fi_lit = 0;
        while (fi_lit < n_f32_lit) {
            o_str("_F"); o_int(fi_lit); o_str(" = _f32(");
            print_pool(f32_lit_off[fi_lit]);
            o_ch(')'); nl();
            fi_lit++;
        }
    }
}

/* --- Prescan for float/double/math usage (keeps integer-only output 100% byte-identical) --- */
int prescan_is_fp_id(int s_off, int len) {
    if (len == 5 && src[s_off] == 'f' && src[s_off+1] == 'l' && src[s_off+2] == 'o' && src[s_off+3] == 'a' && src[s_off+4] == 't') return 2;
    if (len == 6 && src[s_off] == 'd' && src[s_off+1] == 'o' && src[s_off+2] == 'u' && src[s_off+3] == 'b' && src[s_off+4] == 'l' && src[s_off+5] == 'e') return 1;
    if (len == 3) {
        int c0 = src[s_off]; int c1 = src[s_off+1]; int c2 = src[s_off+2];
        if ((c0 == 's' && c1 == 'i' && c2 == 'n') || (c0 == 'c' && c1 == 'o' && c2 == 's') ||
            (c0 == 't' && c1 == 'a' && c2 == 'n') || (c0 == 'e' && c1 == 'x' && c2 == 'p') ||
            (c0 == 'l' && c1 == 'o' && c2 == 'g') || (c0 == 'p' && c1 == 'o' && c2 == 'w')) return 1;
    } else if (len == 4) {
        int c0 = src[s_off]; int c1 = src[s_off+1]; int c2 = src[s_off+2]; int c3 = src[s_off+3];
        if ((c0 == 's' && c1 == 'q' && c2 == 'r' && c3 == 't') ||
            (c0 == 's' && c1 == 'i' && c2 == 'n' && c3 == 'h') ||
            (c0 == 'c' && c1 == 'o' && c2 == 's' && c3 == 'h') ||
            (c0 == 't' && c1 == 'a' && c2 == 'n' && c3 == 'h') ||
            (c0 == 'a' && c1 == 's' && c2 == 'i' && c3 == 'n') ||
            (c0 == 'a' && c1 == 'c' && c2 == 'o' && c3 == 's') ||
            (c0 == 'a' && c1 == 't' && c2 == 'a' && c3 == 'n') ||
            (c0 == 'c' && c1 == 'e' && c2 == 'i' && c3 == 'l') ||
            (c0 == 'f' && c1 == 'a' && c2 == 'b' && c3 == 's') ||
            (c0 == 'f' && c1 == 'm' && c2 == 'o' && c3 == 'd')) return 1;
    } else if (len == 5) {
        int c0 = src[s_off]; int c1 = src[s_off+1]; int c2 = src[s_off+2]; int c3 = src[s_off+3]; int c4 = src[s_off+4];
        if ((c0 == 'a' && c1 == 't' && c2 == 'a' && c3 == 'n' && c4 == '2') ||
            (c0 == 'l' && c1 == 'o' && c2 == 'g' && c3 == '1' && c4 == '0') ||
            (c0 == 'f' && c1 == 'l' && c2 == 'o' && c3 == 'o' && c4 == 'r') ||
            (c0 == 'i' && c1 == 's' && c2 == 'n' && c3 == 'a' && c4 == 'n') ||
            (c0 == 'i' && c1 == 's' && c2 == 'i' && c3 == 'n' && c4 == 'f')) return 1;
    }
    return 0;
}

int prescan_is_heap_id(int st, int ln) {
    if (ln == 4 && src[st]=='f' && src[st+1]=='r' && src[st+2]=='e' && src[st+3]=='e') return 1;
    if (ln == 6 && src[st]=='m' && src[st+1]=='a' && src[st+2]=='l' && src[st+3]=='l' && src[st+4]=='o' && src[st+5]=='c') return 1;
    if (ln == 6 && src[st]=='c' && src[st+1]=='a' && src[st+2]=='l' && src[st+3]=='l' && src[st+4]=='o' && src[st+5]=='c') return 1;
    if (ln == 7 && src[st]=='r' && src[st+1]=='e' && src[st+2]=='a' && src[st+3]=='l' && src[st+4]=='l' && src[st+5]=='o' && src[st+6]=='c') return 1;
    return 0;
}

void prescan_float_usage() {
    int p = src_pos;
    while (p < src_len) {
        int c = src[p];
        if (c == '/' && p + 1 < src_len && src[p + 1] == '/') {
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
            int q = c; p++;
            while (p < src_len && src[p] != q) {
                if (src[p] == '\\' && p + 1 < src_len) p += 2;
                else p++;
            }
            if (p < src_len) p++;
            continue;
        }
        if (ch_cls[c & 255] == 3) {
            int st = p;
            while (p < src_len && ch_cls[src[p] & 255] >= 2) p++;
            int r = prescan_is_fp_id(st, p - st);
            if (r == 2) { has_float = 1; has_fp = 1; }
            else if (r == 1) { has_fp = 1; }
            if (prescan_is_heap_id(st, p - st)) has_heap = 1;
            if (p - st == 7 && src[st]=='i' && src[st+1]=='n' && src[st+2]=='c' && src[st+3]=='l' && src[st+4]=='u' && src[st+5]=='d' && src[st+6]=='e') {
                int q = p;
                while (q < src_len && (src[q] == ' ' || src[q] == '\t')) q++;
                if (q < src_len && src[q] == '"') has_heap = 1;
            }
            continue;
        }
        if (ch_cls[c & 255] == 2 || (c == '.' && p + 1 < src_len && ch_cls[src[p + 1] & 255] == 2)) {
            if (c == '0' && p + 1 < src_len && (src[p + 1] == 'x' || src[p + 1] == 'X')) {
                p += 2;
                while (p < src_len && is_hex(src[p])) p++;
                continue;
            }
            while (p < src_len && ch_cls[src[p] & 255] == 2) p++;
            int fp = 0;
            if (p < src_len && src[p] == '.') {
                fp = 1; p++;
                while (p < src_len && ch_cls[src[p] & 255] == 2) p++;
            }
            if (p < src_len && (src[p] == 'e' || src[p] == 'E')) {
                fp = 1; p++;
                if (p < src_len && (src[p] == '+' || src[p] == '-')) p++;
                while (p < src_len && ch_cls[src[p] & 255] == 2) p++;
            }
            if (fp) {
                has_fp = 1;
                if (p < src_len && (src[p] == 'f' || src[p] == 'F')) { has_float = 1; p++; }
            }
            continue;
        }
        p++;
    }
}

void emit_libpy_libm();

void emit_float_runtime() {
    if (opt_compact) printf("_ValueError,_OverflowError,_ZeroDivisionError = ValueError,OverflowError,ZeroDivisionError\n");
    printf("import math as _math\n");
    printf("_float_t = float\n");
    printf("_FMTSZ['f'] = 4\n");
    printf("_FMTSZ['d'] = 8\n");
    printf("_S_f = _struct.Struct('<f'); _pf = _S_f.pack_into; _uf = _S_f.unpack_from; _pkf = _S_f.pack; _upf = _S_f.unpack\n");
    printf("_S_d = _struct.Struct('<d'); _pd = _S_d.pack_into; _ud = _S_d.unpack_from\n");
    printf("_INF = _float_t('inf'); _NINF = _float_t('-inf'); _NAN = _float_t('nan')\n");
    printf("_copysign = _math.copysign; _serr = _struct.error\n");
    if (has_float && !opt_float_eval_double) {
        printf("def _f32(x, _pk=_pkf, _up=_upf, _O=_OverflowError, _E=_serr, _I=_INF, _N=_NINF):\n");
        printf("    try: return _up(_pk(x))[0]\n");
        printf("    except (_O, _E): return _I if x > 0 else _N\n");
        printf("def _fdiv32(a, b, _pk=_pkf, _up=_upf, _Z=_ZeroDivisionError, _O=_OverflowError, _E=_serr, _I=_INF, _N=_NAN, _cs=_copysign):\n");
        printf("    try: return _up(_pk(a / b))[0]\n");
        printf("    except _Z:\n");
        printf("        if a == 0.0 or a != a: return _N\n");
        printf("        return _cs(_I, _cs(1.0, a) * _cs(1.0, b))\n");
        printf("    except (_O, _E): return _cs(_I, _cs(1.0, a) * _cs(1.0, b))\n");
    } else {
        printf("_f32 = _float_t\n");
    }
    if (!opt_no_asan) {
        printf("def _rf(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVf[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 3):\n");
        printf("                ix = o >> 2\n");
        printf("                if ix < _len(mv): return mv[ix]\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n");
        printf("                if _BKIND[bid] == 4: return _uf(b, o)[0]\n");
        printf("                return _get_bv(bid, 'f', 4)[o >> 2]\n");
        printf("    _mem_err(p, bid, o, 4, 0)\n");
        printf("def _wf(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVf[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 3):\n");
        printf("                ix = o >> 2\n");
        printf("                if ix < _len(mv): mv[ix] = v; return mv[ix]\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n");
        printf("                mv = _get_bv(bid, 'f', 4); ix = o >> 2; mv[ix] = v; return mv[ix]\n");
        printf("    _mem_err(p, bid, o, 4, 1)\n");
        printf("def _rF(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVd[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 7):\n");
        printf("                ix = o >> 3\n");
        printf("                if ix < _len(mv): return mv[ix]\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n");
        printf("                if _BKIND[bid] == 4: return _ud(b, o)[0]\n");
        printf("                return _get_bv(bid, 'd', 8)[o >> 3]\n");
        printf("    _mem_err(p, bid, o, 8, 0)\n");
        printf("def _wF(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVd[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 7):\n");
        printf("                ix = o >> 3\n");
        printf("                if ix < _len(mv): mv[ix] = v; return _float_t(v)\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n");
        printf("                _get_bv(bid, 'd', 8)[o >> 3] = v; return _float_t(v)\n");
        printf("    _mem_err(p, bid, o, 8, 1)\n");
    } else {
        printf("def _rf(p): return _uf(_M, p)[0]\n");
        printf("def _wf(p, v): _pf(_M, p, v); return _uf(_M, p)[0]\n");
        printf("def _rF(p): return _ud(_M, p)[0]\n");
        printf("def _wF(p, v): _pd(_M, p, v); return _float_t(v)\n");
    }
    printf("def _mpre_f(r, w, a, d): return w(a, r(a) + d)\n");
    printf("def _fdiv(a, b, _Z=_ZeroDivisionError, _I=_INF, _N=_NAN, _cs=_copysign):\n");
    printf("    try: return a / b\n");
    printf("    except _Z:\n");
    printf("        if a == 0.0 or a != a: return _N\n");
    printf("        return _cs(_I, _cs(1.0, a) * _cs(1.0, b))\n");
    if (opt_use_libpy) {
        printf("from libpy import libm as _lm\n");
        printf("_sqrt,_sin,_cos,_tan,_asin,_acos,_atan,_atan2 = _lm.sqrt,_lm.sin,_lm.cos,_lm.tan,_lm.asin,_lm.acos,_lm.atan,_lm.atan2\n");
        printf("_sinh,_cosh,_tanh,_exp,_exp2,_log,_log10,_log2,_pow = _lm.sinh,_lm.cosh,_lm.tanh,_lm.exp,_lm.exp2,_lm.log,_lm.log10,_lm.log2,_lm.pow\n");
        printf("_floor,_ceil,_trunc,_round,_fabs,_fmod,_cbrt,_hypot,_ldexp = _lm.floor,_lm.ceil,_lm.trunc,_lm.round,_lm.fabs,_lm.fmod,_lm.cbrt,_lm.hypot,_lm.ldexp\n");
        printf("_fmin,_fmax,_isnan,_isinf,_isfinite,_signbit = _lm.fmin,_lm.fmax,_lm.isnan,_lm.isinf,_lm.isfinite,_lm.signbit\n");
    } else {
        emit_libpy_libm();
    }
}

/* === BEGIN GENERATED CRT/STDIO === */
/* Auto-generated from LibPy (stdio.py + libm.py) by tools/gen_otcc_libpy.py -- do not hand-edit. */
void emit_crt_stdio_fmt() {
    printf("_CRT_FMT_CACHE_MAX = 512\n");
    printf("_CRT_FMT_CACHE = {}\n");
    printf("_CRT_S_F64_PACK = _struct.Struct('<d').pack\n");
    printf("_CRT_S_U64_UNPACK = _struct.Struct('<Q').unpack\n");
    printf("def _crt_on_error(msg):\n");
    printf("    raise _RuntimeError(msg)\n");
    printf("def _crt_hex_round_up(raw, prec, lead, frac):\n");
    printf("    if prec >= _len(raw):\n");
    printf("        return False\n");
    printf("    digit = raw[prec]\n");
    printf("    if digit < '8':\n");
    printf("        return False\n");
    printf("    if digit > '8' or _any((c != '0' for c in raw[prec + 1:])):\n");
    printf("        return True\n");
    printf("    if prec == 0:\n");
    printf("        return lead & 1 == 1\n");
    printf("    return _int(frac[-1], 16) & 1 == 1\n");
    printf("def _crt_hex_float(x, prec, alt):\n");
    printf("    bits = _CRT_S_U64_UNPACK(_CRT_S_F64_PACK(_float_t(x)))[0]\n");
    printf("    bexp = bits >> 52 & 2047\n");
    printf("    mant = bits & (1 << 52) - 1\n");
    printf("    if bexp == 0 and mant == 0:\n");
    printf("        exp = 0\n");
    printf("        lead = 0\n");
    printf("        raw = ''\n");
    printf("    elif bexp == 0:\n");
    printf("        exp = -1022\n");
    printf("        lead = 0\n");
    printf("        raw = f'{mant:013x}'\n");
    printf("    else:\n");
    printf("        exp = bexp - 1023\n");
    printf("        lead = 1\n");
    printf("        raw = f'{mant:013x}'\n");
    printf("    if prec < 0:\n");
    printf("        frac = raw.rstrip('0')\n");
    printf("        if not frac:\n");
    printf("            return f'0x{lead:x}.p{exp:+d}' if alt else f'0x{lead:x}p{exp:+d}'\n");
    printf("        return f'0x{lead:x}.{frac}p{exp:+d}'\n");
    printf("    if prec == 0:\n");
    printf("        round_up = _crt_hex_round_up(raw, 0, lead, '')\n");
    printf("        frac = ''\n");
    printf("    elif _len(raw) <= prec:\n");
    printf("        round_up = False\n");
    printf("        frac = raw + '0' * (prec - _len(raw))\n");
    printf("    else:\n");
    printf("        frac = raw[:prec]\n");
    printf("        round_up = _crt_hex_round_up(raw, prec, lead, frac)\n");
    printf("    if round_up:\n");
    printf("        if prec == 0:\n");
    printf("            lead += 1\n");
    printf("        else:\n");
    printf("            n = _int(frac, 16) + 1\n");
    printf("            if n >= 1 << 4 * prec:\n");
    printf("                lead += 1\n");
    printf("                frac = '0' * prec\n");
    printf("            else:\n");
    printf("                frac = f'{n:0{prec}x}'\n");
    printf("    if prec == 0:\n");
    printf("        return f'0x{lead:x}.p{exp:+d}' if alt else f'0x{lead:x}p{exp:+d}'\n");
    printf("    return f'0x{lead:x}.{frac}p{exp:+d}'\n");
    printf("def _crt_pad_raw(raw, flags, width):\n");
    printf("    if width is None or _len(raw) >= width:\n");
    printf("        return raw\n");
    printf("    pad = b' ' * (width - _len(raw))\n");
    printf("    return raw + pad if '-' in flags else pad + raw\n");
    printf("def _crt_pad_num_parts(prefix, body, flags, width, allow_zero):\n");
    printf("    raw = (prefix + body).encode('latin1')\n");
    printf("    if width is None or _len(raw) >= width:\n");
    printf("        return raw\n");
    printf("    pad = width - _len(raw)\n");
    printf("    if '-' in flags:\n");
    printf("        return raw + b' ' * pad\n");
    printf("    if allow_zero and '0' in flags:\n");
    printf("        return (prefix + '0' * pad + body).encode('latin1')\n");
    printf("    return b' ' * pad + raw\n");
    printf("def _crt_parse_fmt(raw):\n");
    printf("    if _isinstance(raw, _str_t):\n");
    printf("        raw = raw.encode('latin1')\n");
    printf("    parts = []\n");
    printf("    lit = _bytearray()\n");
    printf("    i = 0\n");
    printf("    n = _len(raw)\n");
    printf("    while i < n:\n");
    printf("        ch = raw[i]\n");
    printf("        if ch != 37:\n");
    printf("            j = raw.find(37, i)\n");
    printf("            if j < 0:\n");
    printf("                lit.extend(raw[i:])\n");
    printf("                break\n");
    printf("            lit.extend(raw[i:j])\n");
    printf("            i = j\n");
    printf("            continue\n");
    printf("        if i + 1 >= n:\n");
    printf("            lit.append(37)\n");
    printf("            break\n");
    printf("        if raw[i + 1] == 37:\n");
    printf("            lit.append(37)\n");
    printf("            i += 2\n");
    printf("            continue\n");
    printf("        if lit:\n");
    printf("            parts.append(_bytes(lit))\n");
    printf("            lit.clear()\n");
    printf("        j = i + 1\n");
    printf("        flags = ''\n");
    printf("        while j < n and raw[j] in b'-+ #0':\n");
    printf("            c = _chr(raw[j])\n");
    printf("            if c not in flags:\n");
    printf("                flags += c\n");
    printf("            j += 1\n");
    printf("        width = None\n");
    printf("        if j < n and raw[j] == 42:\n");
    printf("            width = '*'\n");
    printf("            j += 1\n");
    printf("        else:\n");
    printf("            ws = j\n");
    printf("            while j < n and 48 <= raw[j] <= 57:\n");
    printf("                j += 1\n");
    printf("            if j > ws:\n");
    printf("                width = _int(raw[ws:j])\n");
    printf("        prec = None\n");
    printf("        if j < n and raw[j] == 46:\n");
    printf("            j += 1\n");
    printf("            if j < n and raw[j] == 42:\n");
    printf("                prec = '*'\n");
    printf("                j += 1\n");
    printf("            else:\n");
    printf("                ps = j\n");
    printf("                while j < n and 48 <= raw[j] <= 57:\n");
    printf("                    j += 1\n");
    printf("                prec = _int(raw[ps:j]) if j > ps else 0\n");
    printf("        length = ''\n");
    printf("        if j + 1 < n and raw[j:j + 2] in (b'hh', b'll'):\n");
    printf("            length = raw[j:j + 2].decode('ascii')\n");
    printf("            j += 2\n");
    printf("        elif j < n and raw[j] in b'hlLzjt':\n");
    printf("            length = _chr(raw[j])\n");
    printf("            j += 1\n");
    printf("        if j >= n:\n");
    printf("            parts.append(('__trunc__', '', '', None, None))\n");
    printf("            break\n");
    printf("        spec = _chr(raw[j])\n");
    printf("        parts.append((spec, length, flags, width, prec))\n");
    printf("        i = j + 1\n");
    printf("    if lit:\n");
    printf("        parts.append(_bytes(lit))\n");
    printf("    return _tuple(parts)\n");
    printf("def _crt_format_parsed(parsed, args, read_cstr, mlong=64, on_error=None):\n");
    printf("    if on_error is None:\n");
    printf("        on_error = _crt_on_error\n");
    printf("    out = _bytearray()\n");
    printf("    ai = 0\n");
    printf("    nargs = _len(args)\n");
    printf("    for item in parsed:\n");
    printf("        if _isinstance(item, _bytes):\n");
    printf("            out.extend(item)\n");
    printf("            continue\n");
    printf("        spec, length, flags, width, prec = item\n");
    printf("        if spec == '__trunc__':\n");
    printf("            on_error('truncated format string')\n");
    printf("            return _bytes(out)\n");
    printf("        if width == '*':\n");
    printf("            if ai >= nargs:\n");
    printf("                on_error(f'missing printf width argument for %%{spec}')\n");
    printf("                return _bytes(out)\n");
    printf("            w = _int(args[ai])\n");
    printf("            ai += 1\n");
    printf("            if w < 0:\n");
    printf("                if '-' not in flags:\n");
    printf("                    flags = flags + '-'\n");
    printf("                w = -w\n");
    printf("            width = w\n");
    printf("        if prec == '*':\n");
    printf("            if ai >= nargs:\n");
    printf("                on_error(f'missing printf precision argument for %%{spec}')\n");
    printf("                return _bytes(out)\n");
    printf("            pr = _int(args[ai])\n");
    printf("            ai += 1\n");
    printf("            prec = None if pr < 0 else pr\n");
    printf("        if ai >= nargs:\n");
    printf("            on_error(f'missing printf argument for %%{spec}')\n");
    printf("            return _bytes(out)\n");
    printf("        arg = args[ai]\n");
    printf("        ai += 1\n");
    printf("        if spec in ('d', 'i'):\n");
    printf("            if length == 'hh':\n");
    printf("                bits = 8\n");
    printf("            elif length == 'h':\n");
    printf("                bits = 16\n");
    printf("            elif length in ('ll', 'j'):\n");
    printf("                bits = 64\n");
    printf("            elif length in ('l', 'z', 't'):\n");
    printf("                bits = mlong\n");
    printf("            else:\n");
    printf("                bits = 32\n");
    printf("            mask = (1 << bits) - 1\n");
    printf("            v = _int(arg) & mask\n");
    printf("            sign_bit = 1 << bits - 1\n");
    printf("            if v >= sign_bit:\n");
    printf("                v -= 1 << bits\n");
    printf("            if v < 0:\n");
    printf("                prefix = '-'\n");
    printf("                av = -v\n");
    printf("            elif '+' in flags:\n");
    printf("                prefix = '+'\n");
    printf("                av = v\n");
    printf("            elif ' ' in flags:\n");
    printf("                prefix = ' '\n");
    printf("                av = v\n");
    printf("            else:\n");
    printf("                prefix = ''\n");
    printf("                av = v\n");
    printf("            if av == 0 and prec == 0:\n");
    printf("                body = ''\n");
    printf("            else:\n");
    printf("                body = _str_t(av)\n");
    printf("                if prec is not None and _len(body) < prec:\n");
    printf("                    body = '0' * (prec - _len(body)) + body\n");
    printf("            out.extend(_crt_pad_num_parts(prefix, body, flags, width, allow_zero=prec is None))\n");
    printf("        elif spec in ('u', 'x', 'X', 'o'):\n");
    printf("            if length == 'hh':\n");
    printf("                bits = 8\n");
    printf("            elif length == 'h':\n");
    printf("                bits = 16\n");
    printf("            elif length in ('ll', 'j'):\n");
    printf("                bits = 64\n");
    printf("            elif length in ('l', 'z', 't'):\n");
    printf("                bits = mlong\n");
    printf("            else:\n");
    printf("                bits = 32\n");
    printf("            v = _int(arg) & (1 << bits) - 1\n");
    printf("            if v == 0 and prec == 0:\n");
    printf("                body = '0' if spec == 'o' and '#' in flags else ''\n");
    printf("                prefix = ''\n");
    printf("            else:\n");
    printf("                if spec == 'u':\n");
    printf("                    body = _str_t(v)\n");
    printf("                    prefix = ''\n");
    printf("                elif spec == 'o':\n");
    printf("                    body = _format(v, 'o')\n");
    printf("                    prefix = ''\n");
    printf("                    if prec is not None and _len(body) < prec:\n");
    printf("                        body = '0' * (prec - _len(body)) + body\n");
    printf("                    if '#' in flags and (not body or body[0] != '0'):\n");
    printf("                        body = '0' + body\n");
    printf("                else:\n");
    printf("                    body = _format(v, 'x' if spec == 'x' else 'X')\n");
    printf("                    if prec is not None and _len(body) < prec:\n");
    printf("                        body = '0' * (prec - _len(body)) + body\n");
    printf("                    prefix = ('0x' if spec == 'x' else '0X') if '#' in flags and v != 0 else ''\n");
    printf("                if spec == 'u' and prec is not None and (_len(body) < prec):\n");
    printf("                    body = '0' * (prec - _len(body)) + body\n");
    printf("            out.extend(_crt_pad_num_parts(prefix, body, flags, width, allow_zero=prec is None))\n");
    printf("        elif spec == 'c':\n");
    printf("            out.extend(_crt_pad_raw(_bytes([_int(arg) & 255]), flags, width))\n");
    printf("        elif spec == 's':\n");
    printf("            if _isinstance(arg, _bytes):\n");
    printf("                data = arg\n");
    printf("            elif _isinstance(arg, _str_t):\n");
    printf("                data = arg.encode('latin1')\n");
    printf("            elif arg == 0 or arg is None:\n");
    printf("                data = b'(null)' if prec is None or prec >= 6 else b''\n");
    printf("            else:\n");
    printf("                data = read_cstr(arg)\n");
    printf("            if prec is not None:\n");
    printf("                data = data[:prec]\n");
    printf("            out.extend(_crt_pad_raw(data, flags, width))\n");
    printf("        elif spec == 'p':\n");
    printf("            iv = 0 if arg is None else _int(arg)\n");
    printf("            if iv == 0:\n");
    printf("                data = b'(nil)'\n");
    printf("            else:\n");
    printf("                data = f'0x{iv & 18446744073709551615:x}'.encode('ascii')\n");
    printf("            out.extend(_crt_pad_raw(data, flags, width))\n");
    printf("        elif spec in ('f', 'F', 'e', 'E', 'g', 'G', 'a', 'A'):\n");
    printf("            x = _float_t(arg)\n");
    printf("            upper = spec in ('F', 'E', 'G', 'A')\n");
    printf("            is_special = False\n");
    printf("            if x != x:\n");
    printf("                body = 'NAN' if upper else 'nan'\n");
    printf("                neg = False\n");
    printf("                is_special = True\n");
    printf("            elif _math.isinf(x):\n");
    printf("                body = 'INF' if upper else 'inf'\n");
    printf("                neg = x < 0\n");
    printf("                is_special = True\n");
    printf("            else:\n");
    printf("                neg = x < 0 or (x == 0.0 and _math.copysign(1.0, x) < 0)\n");
    printf("                ax = -x if neg else x\n");
    printf("                if spec in ('a', 'A'):\n");
    printf("                    body = _crt_hex_float(ax, -1 if prec is None else prec, '#' in flags)\n");
    printf("                else:\n");
    printf("                    p = 6 if prec is None else prec\n");
    printf("                    alt = '#' if '#' in flags else ''\n");
    printf("                    if spec in ('f', 'F'):\n");
    printf("                        body = _format(ax, f'{alt}.{p}f')\n");
    printf("                    elif spec in ('e', 'E'):\n");
    printf("                        body = _format(ax, f'{alt}.{p}e')\n");
    printf("                    else:\n");
    printf("                        gp = 1 if p == 0 else p\n");
    printf("                        body = _format(ax, f'{alt}.{gp}g')\n");
    printf("                if upper:\n");
    printf("                    body = body.upper()\n");
    printf("            if neg:\n");
    printf("                prefix = '-'\n");
    printf("            elif '+' in flags:\n");
    printf("                prefix = '+'\n");
    printf("            elif ' ' in flags:\n");
    printf("                prefix = ' '\n");
    printf("            else:\n");
    printf("                prefix = ''\n");
    printf("            if spec in ('a', 'A') and (not is_special):\n");
    printf("                prefix = prefix + body[:2]\n");
    printf("                body = body[2:]\n");
    printf("            out.extend(_crt_pad_num_parts(prefix, body, flags, width, allow_zero=not is_special))\n");
    printf("        else:\n");
    printf("            on_error(f'unsupported format %%{spec}')\n");
    printf("            return _bytes(out)\n");
    printf("    return _bytes(out)\n");
    printf("def _crt_format_c(fmt, args, read_cstr, mlong=64, on_error=None):\n");
    printf("    if _isinstance(fmt, _bytes):\n");
    printf("        raw = fmt\n");
    printf("    elif _isinstance(fmt, _str_t):\n");
    printf("        raw = fmt.encode('latin1')\n");
    printf("    else:\n");
    printf("        raw = read_cstr(fmt)\n");
    printf("    parsed = _CRT_FMT_CACHE.get(raw)\n");
    printf("    if parsed is None:\n");
    printf("        parsed = _crt_parse_fmt(raw)\n");
    printf("        if _len(_CRT_FMT_CACHE) >= _CRT_FMT_CACHE_MAX:\n");
    printf("            _CRT_FMT_CACHE.clear()\n");
    printf("        _CRT_FMT_CACHE[raw] = parsed\n");
    printf("    return _crt_format_parsed(parsed, args, read_cstr, mlong=mlong, on_error=on_error)\n");
    printf("def _cstr_b(p):\n");
    printf("    return p if _isinstance(p, _bytes) else _cstr(p).encode('latin1')\n");
    printf("def _fmt_c(fmt, args):\n");
    printf("    return _crt_format_c(fmt, args, _cstr_b)\n");
}

void emit_libpy_libm() {
    printf("_abs = abs\n_getattr = getattr\n");
    printf("_LM_EDOM = 33\n");
    printf("_LM_ERANGE = 34\n");
    printf("_LM_INF = _math.inf\n");
    printf("_LM_NAN = _math.nan\n");
    printf("_lm_copysign = _math.copysign\n");
    printf("_lm_isinf = _math.isinf\n");
    printf("_lm_isnan = _math.isnan\n");
    printf("def _lm_is_odd_int(y):\n");
    printf("    if y != y or _lm_isinf(y) or y != _math.trunc(y):\n");
    printf("        return False\n");
    printf("    if _abs(y) >= 9007199254740992.0:\n");
    printf("        return False\n");
    printf("    return _int(_abs(y)) & 1 == 1\n");
    printf("def _lm_set_err(on_errno, code):\n");
    printf("    if on_errno is not None:\n");
    printf("        on_errno(code)\n");
    printf("def _sin(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    if _lm_isinf(xf):\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.sin(xf)\n");
    printf("def _cos(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    if _lm_isinf(xf):\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.cos(xf)\n");
    printf("def _tan(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    if _lm_isinf(xf):\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.tan(xf)\n");
    printf("def _asin(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    if xf < -1.0 or xf > 1.0:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.asin(xf)\n");
    printf("def _acos(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    if xf < -1.0 or xf > 1.0:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.acos(xf)\n");
    printf("def _atan(x, on_errno=None):\n");
    printf("    return _math.atan(_float_t(x))\n");
    printf("def _atan2(y, x, on_errno=None):\n");
    printf("    return _math.atan2(_float_t(y), _float_t(x))\n");
    printf("def _sinh(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n");
    printf("        return xf\n");
    printf("    try:\n");
    printf("        return _math.sinh(xf)\n");
    printf("    except _OverflowError:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return _lm_copysign(_LM_INF, xf)\n");
    printf("def _cosh(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    if _lm_isinf(xf):\n");
    printf("        return _LM_INF\n");
    printf("    try:\n");
    printf("        return _math.cosh(xf)\n");
    printf("    except _OverflowError:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return _LM_INF\n");
    printf("def _tanh(x, on_errno=None):\n");
    printf("    return _math.tanh(_float_t(x))\n");
    printf("def _exp(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    try:\n");
    printf("        return _math.exp(xf)\n");
    printf("    except _OverflowError:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return _LM_INF\n");
    printf("def _exp2(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    fn = _getattr(_math, 'exp2', None)\n");
    printf("    try:\n");
    printf("        return fn(xf) if fn is not None else _math.pow(2.0, xf)\n");
    printf("    except _OverflowError:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return _LM_INF\n");
    printf("def _expm1(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or xf == 0.0:\n");
    printf("        return xf\n");
    printf("    try:\n");
    printf("        return _math.expm1(xf)\n");
    printf("    except _OverflowError:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return _LM_INF\n");
    printf("def _log(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    if xf == 0.0:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return -_LM_INF\n");
    printf("    if xf < 0.0:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.log(xf)\n");
    printf("def _log10(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    if xf == 0.0:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return -_LM_INF\n");
    printf("    if xf < 0.0:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.log10(xf)\n");
    printf("def _log2(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf:\n");
    printf("        return xf\n");
    printf("    if xf == 0.0:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return -_LM_INF\n");
    printf("    if xf < 0.0:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.log2(xf)\n");
    printf("def _log1p(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or xf == 0.0:\n");
    printf("        return xf\n");
    printf("    if xf == -1.0:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return -_LM_INF\n");
    printf("    if xf < -1.0:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.log1p(xf)\n");
    printf("def _pow(x, y, on_errno=None):\n");
    printf("    af = _float_t(x)\n");
    printf("    bf = _float_t(y)\n");
    printf("    if bf == 0.0 or af == 1.0:\n");
    printf("        return 1.0\n");
    printf("    if af != af or bf != bf:\n");
    printf("        return _LM_NAN\n");
    printf("    if af == -1.0 and _lm_isinf(bf):\n");
    printf("        return 1.0\n");
    printf("    if af == 0.0 and bf < 0.0:\n");
    printf("        if _lm_isinf(bf):\n");
    printf("            return _LM_INF\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        if _lm_copysign(1.0, af) < 0.0 and _lm_is_odd_int(bf):\n");
    printf("            return -_LM_INF\n");
    printf("        return _LM_INF\n");
    printf("    try:\n");
    printf("        return _math.pow(af, bf)\n");
    printf("    except _OverflowError:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        if af < 0.0 and _lm_is_odd_int(bf):\n");
    printf("            return -_LM_INF\n");
    printf("        return _LM_INF\n");
    printf("    except _ValueError:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("def _sqrt(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or xf == 0.0:\n");
    printf("        return xf\n");
    printf("    if xf < 0.0:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.sqrt(xf)\n");
    printf("def _cbrt(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n");
    printf("        return xf\n");
    printf("    fn = _getattr(_math, 'cbrt', None)\n");
    printf("    if fn is not None:\n");
    printf("        return fn(xf)\n");
    printf("    return _lm_copysign(_abs(xf) ** (1.0 / 3.0), xf)\n");
    printf("def _hypot(x, y, on_errno=None):\n");
    printf("    af = _float_t(x)\n");
    printf("    bf = _float_t(y)\n");
    printf("    if _lm_isinf(af) or _lm_isinf(bf):\n");
    printf("        return _LM_INF\n");
    printf("    if af != af or bf != bf:\n");
    printf("        return _LM_NAN\n");
    printf("    try:\n");
    printf("        r = _math.hypot(af, bf)\n");
    printf("    except _OverflowError:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return _LM_INF\n");
    printf("    if _lm_isinf(r):\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("    return r\n");
    printf("def _fabs(x, on_errno=None):\n");
    printf("    return _math.fabs(_float_t(x))\n");
    printf("def _copysign(x, y, on_errno=None):\n");
    printf("    return _lm_copysign(_float_t(x), _float_t(y))\n");
    printf("def _floor(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n");
    printf("        return xf\n");
    printf("    return _float_t(_math.floor(xf))\n");
    printf("def _ceil(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n");
    printf("        return xf\n");
    printf("    r = _float_t(_math.ceil(xf))\n");
    printf("    if r == 0.0 and xf < 0.0:\n");
    printf("        return -0.0\n");
    printf("    return r\n");
    printf("def _trunc(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0 or (_abs(xf) >= 4503599627370496.0):\n");
    printf("        return xf\n");
    printf("    r = _float_t(_math.trunc(xf))\n");
    printf("    if r == 0.0 and xf < 0.0:\n");
    printf("        return -0.0\n");
    printf("    return r\n");
    printf("def _round(x, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0 or (_abs(xf) >= 4503599627370496.0):\n");
    printf("        return xf\n");
    printf("    if xf >= 0.0:\n");
    printf("        return _float_t(_math.floor(xf + 0.5))\n");
    printf("    r = _float_t(_math.ceil(xf - 0.5))\n");
    printf("    return -0.0 if r == 0.0 else r\n");
    printf("def _fmod(x, y, on_errno=None):\n");
    printf("    af = _float_t(x)\n");
    printf("    bf = _float_t(y)\n");
    printf("    if af != af or bf != bf:\n");
    printf("        return _LM_NAN\n");
    printf("    if _lm_isinf(af) or bf == 0.0:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    if af == 0.0:\n");
    printf("        return af\n");
    printf("    return _math.fmod(af, bf)\n");
    printf("def _remainder(x, y, on_errno=None):\n");
    printf("    af = _float_t(x)\n");
    printf("    bf = _float_t(y)\n");
    printf("    if af != af or bf != bf:\n");
    printf("        return _LM_NAN\n");
    printf("    if _lm_isinf(af) or bf == 0.0:\n");
    printf("        _lm_set_err(on_errno, _LM_EDOM)\n");
    printf("        return _LM_NAN\n");
    printf("    return _math.remainder(af, bf)\n");
    printf("def _ldexp(x, exp_i, on_errno=None):\n");
    printf("    xf = _float_t(x)\n");
    printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n");
    printf("        return xf\n");
    printf("    try:\n");
    printf("        return _math.ldexp(xf, _int(exp_i))\n");
    printf("    except _OverflowError:\n");
    printf("        _lm_set_err(on_errno, _LM_ERANGE)\n");
    printf("        return _lm_copysign(_LM_INF, xf)\n");
    printf("def _fmin(x, y, on_errno=None):\n");
    printf("    a = _float_t(x)\n");
    printf("    b = _float_t(y)\n");
    printf("    if a != a:\n");
    printf("        return b\n");
    printf("    if b != b:\n");
    printf("        return a\n");
    printf("    if a == 0.0 and b == 0.0:\n");
    printf("        return a if _lm_copysign(1.0, a) < 0.0 else b\n");
    printf("    return a if a < b else b\n");
    printf("def _fmax(x, y, on_errno=None):\n");
    printf("    a = _float_t(x)\n");
    printf("    b = _float_t(y)\n");
    printf("    if a != a:\n");
    printf("        return b\n");
    printf("    if b != b:\n");
    printf("        return a\n");
    printf("    if a == 0.0 and b == 0.0:\n");
    printf("        return a if _lm_copysign(1.0, a) > 0.0 else b\n");
    printf("    return a if a > b else b\n");
    printf("def _isnan(x):\n");
    printf("    return 1 if _lm_isnan(_float_t(x)) else 0\n");
    printf("def _isinf(x):\n");
    printf("    return 1 if _lm_isinf(_float_t(x)) else 0\n");
    printf("def _isfinite(x):\n");
    printf("    return 1 if _math.isfinite(_float_t(x)) else 0\n");
    printf("def _signbit(x):\n");
    printf("    return 1 if _lm_copysign(1.0, _float_t(x)) < 0.0 else 0\n");
}
/* === END GENERATED CRT/STDIO === */

void emit_runtime() {
    printf("#!/usr/bin/env python3\n");
    printf("import bisect as _bisect, math as _math, os as _os, struct as _struct, sys as _sys\n");
    printf("_len,_int,_float_t,_str_t,_bytes,_bytearray,_memoryview,_any,_tuple = len,int,float,str,bytes,bytearray,memoryview,any,tuple\n");
    printf("_isinstance,_hasattr,_getattr,_id,_list,_sum,_min = isinstance,hasattr,getattr,id,list,sum,min\n");
    printf("_chr,_ord,_format,_open,_reversed,_frozenset,_enumerate = chr,ord,format,open,reversed,frozenset,enumerate\n");
    printf("_BaseException,_SystemExit,_KeyboardInterrupt = BaseException,SystemExit,KeyboardInterrupt\n");
    printf("_IndexError,_OverflowError,_RuntimeError,_OSError,_TypeError = IndexError,OverflowError,RuntimeError,OSError,TypeError\n");
    printf("_ZeroDivisionError,_ValueError,_BrokenPipeError,_RecursionError,_Exception = ZeroDivisionError,ValueError,BrokenPipeError,RecursionError,Exception\n");
    { int rlim = opt_stack_mb * 4096; if (rlim < 20000) rlim = 20000; if (rlim > 100000) rlim = 100000; printf("_sys.setrecursionlimit(%d)\n", rlim); }
    printf("_I32 = 'i'\n");
    printf("_U32 = 'I'\n");
    printf("_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, 'i': 4, 'I': 4, 'q': 8, 'Q': 8}\n");
    printf("_S_b = _struct.Struct('<b'); _pb = _S_b.pack_into; _ub = _S_b.unpack_from\n");
    printf("_S_h = _struct.Struct('<h'); _ph = _S_h.pack_into; _uh = _S_h.unpack_from\n");
    printf("_S_H = _struct.Struct('<H'); _pH = _S_H.pack_into; _uH = _S_H.unpack_from\n");
    printf("_S_i = _struct.Struct('<i'); _pi = _S_i.pack_into; _ui = _S_i.unpack_from\n");
    printf("_S_I = _struct.Struct('<I'); _pI = _S_I.pack_into; _uI = _S_I.unpack_from\n");
    printf("_S_q = _struct.Struct('<q'); _pq = _S_q.pack_into; _uq = _S_q.unpack_from\n");
    printf("_S_Q = _struct.Struct('<Q'); _pQ = _S_Q.pack_into; _uQ = _S_Q.unpack_from\n");
    printf("stdout = 1\n");
    printf("stderr = 2\n\n");
    printf("_IN = b''\n");
    printf("_INLEN = 0\n");
    printf("_IPOS = 0\n");
    printf("_OUT = _bytearray()\n");
    printf("_LINEBUF = -1\n");
    /* блок stdout как у glibc: st_blksize потока (пайп, файл -- 4096), иначе BUFSIZ */
    printf("try:\n");
    printf("    _OUTBS = _os.fstat(_sys.stdout.fileno()).st_blksize or 8192\n");
    printf("except _Exception:\n");
    printf("    _OUTBS = 8192\n");
    printf("_FILES = [None]\n\n");
    printf("_ASAN = %d\n", opt_no_asan ? 0 : 1);
    printf("_STRS = {}\n");
    printf("def _mem_avail():\n");
    printf("    p = _os.environ.get('OTCC_MEMINFO', '/proc/meminfo')\n");
    printf("    if not p: return -1\n");
    printf("    try:\n");
    printf("        with _open(p, 'r') as f:\n");
    printf("            for line in f:\n");
    printf("                if line.startswith('MemAvailable:'):\n");
    printf("                    return _int(line.split()[1]) * 1024\n");
    printf("    except (_OSError, _ValueError, _IndexError):\n");
    printf("        pass\n");
    printf("    return -1\n\n");
    if (!opt_no_asan) {
        printf("_HEAP_MAX = %d * 1048576\n", opt_heap_mb);
        printf("_HEAP_USED = [0]\n");
        printf("_MEM_RES = %d\n", opt_mem_reserve_mb >= 0 ? opt_mem_reserve_mb * 1048576 : -1);
        printf("_MEM_SINCE = [0]\n");
        printf("_MEM_AV = [-2]\n");
        printf("_MEM_AV0 = [-2]\n");
        printf("_STK_SZ = %d * 1048576\n", opt_stack_mb);
        printf("_STK_USED = [0]\n");
        printf("_BLK = [None]\n");
        printf("_BKIND = [0]\n");
        printf("_BINFO = [None]\n");
        printf("_BREL = [None]\n");
        printf("_BVb = [None]; _BVh = [None]; _BVH = [None]; _BVi = [None]; _BVI = [None]; _BVq = [None]; _BVQ = [None]; _BVf = [None]; _BVd = [None]\n");
        printf("_BVMAP = {'b': _BVb, 'h': _BVh, 'H': _BVH, 'i': _BVi, 'I': _BVI, 'q': _BVq, 'Q': _BVQ, 'f': _BVf, 'd': _BVd}\n");
        printf("_LIVE = {}\n\n");
        printf("def _get_bv(bid, f, sz):\n");
        printf("    b = _BLK[bid]\n");
        printf("    base = _memoryview(b)\n");
        printf("    sl = base[:(_len(b) // sz) * sz]\n");
        printf("    cv = sl.cast(f)\n");
        printf("    rel = _BREL[bid]\n");
        printf("    if rel is None: _BREL[bid] = [base, sl, cv]\n");
        printf("    else: rel.extend((base, sl, cv))\n");
        printf("    _BVMAP[f][bid] = cv\n");
        printf("    return cv\n\n");
        printf("def _rel_blk(bid):\n");
        printf("    rel = _BREL[bid]\n");
        printf("    if rel is not None:\n");
        printf("        for mv in _reversed(rel): mv.release()\n");
        printf("        _BREL[bid] = None\n");
        printf("        _BVb[bid] = _BVh[bid] = _BVH[bid] = _BVi[bid] = _BVI[bid] = _BVq[bid] = _BVQ[bid] = _BVf[bid] = _BVd[bid] = None\n\n");
        printf("def _asan_mem_chk(sz, kind):\n");
        printf("    global _MEM_RES\n");
        printf("    if kind == 1 and _HEAP_MAX and _HEAP_USED[0] + sz > _HEAP_MAX:\n");
        printf("        av = _HEAP_MAX - _HEAP_USED[0]\n");
        printf("        raise _RuntimeError(f'out of memory: {(av if av > 0 else 0) // 1048576} MiB available, request {sz}')\n");
        printf("    if kind not in (1, 2) or sz <= 0:\n");
        printf("        return\n");
        printf("    _MEM_SINCE[0] += sz\n");
        printf("    if _MEM_AV[0] == -1:\n");
        printf("        return\n");
        printf("    if _MEM_AV[0] == -2 or _MEM_SINCE[0] >= 262144 or sz >= 262144 or (_MEM_RES >= 0 and _MEM_AV[0] - _MEM_SINCE[0] < _MEM_RES):\n");
        printf("        av = _mem_avail()\n");
        printf("        if av < 0:\n");
        printf("            _MEM_AV[0] = -1\n");
        printf("            return\n");
        printf("        if _MEM_AV0[0] == -2:\n");
        printf("            _MEM_AV0[0] = av\n");
        printf("        if _MEM_RES < 0:\n");
        printf("            r = av // 10\n");
        printf("            _MEM_RES = r if r > 33554432 else 33554432\n");
        printf("        eff = av - (_HEAP_USED[0] + _STK_USED[0]) if ('OTCC_MEMINFO' in _os.environ and av == _MEM_AV0[0]) else av\n");
        printf("        _MEM_AV[0] = eff\n");
        printf("        _MEM_SINCE[0] = 0\n");
        printf("        if eff - sz < _MEM_RES:\n");
        printf("            if kind == 2:\n");
        printf("                raise _RuntimeError('stack overflow')\n");
        printf("            raise _RuntimeError(f'out of memory: {(eff if eff > 0 else 0) // 1048576} MiB available, request {sz}')\n\n");

        printf("def _mem_err(p, bid, off, sz, is_wr):\n");
        printf("    op = 'write' if is_wr else 'read'\n");
        printf("    if p == 0:\n");
        printf("        raise _RuntimeError(f'[ASan] null pointer dereference ({op})')\n");
        printf("    if bid <= 0 or bid >= _len(_BLK):\n");
        printf("        raise _RuntimeError(f'[ASan] wild pointer dereference ({op})')\n");
        printf("    k = _BKIND[bid]\n");
        printf("    if k == -1:\n");
        printf("        raise _RuntimeError(f'[ASan] heap-use-after-free ({op}, released memoryview)')\n");
        printf("    if k == -2:\n");
        printf("        raise _RuntimeError(f'[ASan] stack-use-after-return ({op}, released memoryview)')\n");
        printf("    if is_wr and k == 4:\n");
        printf("        raise _RuntimeError('[ASan] write to read-only string literal')\n");
        printf("    kn = ('', 'heap', 'stack', 'global', 'global')[k]\n");
        printf("    if off < 0:\n");
        printf("        raise _IndexError(f'[ASan] negative out-of-bounds ({kn}-buffer-overflow, {op}, offset {off})')\n");
        printf("    if off + sz > _len(_BLK[bid]):\n");
        printf("        raise _IndexError(f'[ASan] {kn}-buffer-overflow ({op} of size {sz} at offset {off}, block size {_len(_BLK[bid])})')\n");
        printf("    if sz > 1 and (off & (sz - 1)):\n");
        printf("        raise _RuntimeError(f'[ASan] misaligned {sz}-byte {op} at offset {off}')\n");
        printf("    raise _RuntimeError(f'[ASan] invalid memory {op}')\n\n");

        printf("def _rb(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        b = _BLK[bid]\n");
        printf("        if b is not None and 0 <= o < _len(b):\n");
        printf("            v = b[o]; return v - 256 if v > 127 else v\n");
        printf("    _mem_err(p, bid, o, 1, 0)\n");
        printf("def _wb(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        b = _BLK[bid]\n");
        printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o < _len(b): b[o] = v & 255; return v\n");
        printf("    _mem_err(p, bid, o, 1, 1)\n");
        printf("def _rB(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        b = _BLK[bid]\n");
        printf("        if b is not None and 0 <= o < _len(b): return b[o]\n");
        printf("    _mem_err(p, bid, o, 1, 0)\n");
        printf("def _wB(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        b = _BLK[bid]\n");
        printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o < _len(b): b[o] = v & 255; return v\n");
        printf("    _mem_err(p, bid, o, 1, 1)\n");
        printf("def _rh(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVh[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 1):\n");
        printf("                ix = o >> 1\n");
        printf("                if ix < _len(mv): return mv[ix]\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and 0 <= o and o + 2 <= _len(b) and not (o & 1):\n");
        printf("                if _BKIND[bid] == 4: return _uh(b, o)[0]\n");
        printf("                return _get_bv(bid, 'h', 2)[o >> 1]\n");
        printf("    _mem_err(p, bid, o, 2, 0)\n");
        printf("def _wh(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVh[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 1):\n");
        printf("                ix = o >> 1\n");
        printf("                if ix < _len(mv): mv[ix] = v; return v\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 2 <= _len(b) and not (o & 1):\n");
        printf("                _get_bv(bid, 'h', 2)[o >> 1] = v; return v\n");
        printf("    _mem_err(p, bid, o, 2, 1)\n");
        printf("def _rH(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVH[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 1):\n");
        printf("                ix = o >> 1\n");
        printf("                if ix < _len(mv): return mv[ix]\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and 0 <= o and o + 2 <= _len(b) and not (o & 1):\n");
        printf("                if _BKIND[bid] == 4: return _uH(b, o)[0]\n");
        printf("                return _get_bv(bid, 'H', 2)[o >> 1]\n");
        printf("    _mem_err(p, bid, o, 2, 0)\n");
        printf("def _wH(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVH[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 1):\n");
        printf("                ix = o >> 1\n");
        printf("                if ix < _len(mv): mv[ix] = v; return v\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 2 <= _len(b) and not (o & 1):\n");
        printf("                _get_bv(bid, 'H', 2)[o >> 1] = v; return v\n");
        printf("    _mem_err(p, bid, o, 2, 1)\n");
        printf("def _ri(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVi[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 3):\n");
        printf("                ix = o >> 2\n");
        printf("                if ix < _len(mv): return mv[ix]\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n");
        printf("                if _BKIND[bid] == 4: return _ui(b, o)[0]\n");
        printf("                return _get_bv(bid, 'i', 4)[o >> 2]\n");
        printf("    _mem_err(p, bid, o, 4, 0)\n");
        printf("def _wi(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVi[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 3):\n");
        printf("                ix = o >> 2\n");
        printf("                if ix < _len(mv): mv[ix] = v; return v\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n");
        printf("                _get_bv(bid, 'i', 4)[o >> 2] = v; return v\n");
        printf("    _mem_err(p, bid, o, 4, 1)\n");
        printf("def _rI(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVI[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 3):\n");
        printf("                ix = o >> 2\n");
        printf("                if ix < _len(mv): return mv[ix]\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n");
        printf("                if _BKIND[bid] == 4: return _uI(b, o)[0]\n");
        printf("                return _get_bv(bid, 'I', 4)[o >> 2]\n");
        printf("    _mem_err(p, bid, o, 4, 0)\n");
        printf("def _wI(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVI[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 3):\n");
        printf("                ix = o >> 2\n");
        printf("                if ix < _len(mv): mv[ix] = v; return v\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n");
        printf("                _get_bv(bid, 'I', 4)[o >> 2] = v; return v\n");
        printf("    _mem_err(p, bid, o, 4, 1)\n");
        printf("def _rq(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVq[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 7):\n");
        printf("                ix = o >> 3\n");
        printf("                if ix < _len(mv): return mv[ix]\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n");
        printf("                if _BKIND[bid] == 4: return _uq(b, o)[0]\n");
        printf("                return _get_bv(bid, 'q', 8)[o >> 3]\n");
        printf("    _mem_err(p, bid, o, 8, 0)\n");
        printf("def _wq(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVQ[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 7):\n");
        printf("                ix = o >> 3\n");
        printf("                if ix < _len(mv): mv[ix] = v & 18446744073709551615; return v\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n");
        printf("                _get_bv(bid, 'Q', 8)[o >> 3] = v & 18446744073709551615; return v\n");
        printf("    _mem_err(p, bid, o, 8, 1)\n");
        printf("def _rQ(p):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVQ[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 7):\n");
        printf("                ix = o >> 3\n");
        printf("                if ix < _len(mv): return mv[ix]\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n");
        printf("                if _BKIND[bid] == 4: return _uQ(b, o)[0]\n");
        printf("                return _get_bv(bid, 'Q', 8)[o >> 3]\n");
        printf("    _mem_err(p, bid, o, 8, 0)\n");
        printf("def _wQ(p, v):\n");
        printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n");
        printf("    if 0 < bid < _len(_BLK):\n");
        printf("        mv = _BVQ[bid]\n");
        printf("        if mv is not None:\n");
        printf("            if 0 <= o and not (o & 7):\n");
        printf("                ix = o >> 3\n");
        printf("                if ix < _len(mv): mv[ix] = v & 18446744073709551615; return v\n");
        printf("        else:\n");
        printf("            b = _BLK[bid]\n");
        printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n");
        printf("                _get_bv(bid, 'Q', 8)[o >> 3] = v & 18446744073709551615; return v\n");
        printf("    _mem_err(p, bid, o, 8, 1)\n\n");

        printf("def _alloc(n, kind, ln=0):\n");
        printf("    sz = n if n > 0 else 0\n");
        printf("    _asan_mem_chk(sz, kind)\n");
        printf("    buf = _bytearray(sz)\n");
        printf("    bid = _len(_BLK)\n");
        printf("    _BLK.append(buf)\n");
        printf("    _BKIND.append(kind)\n");
        printf("    _BINFO.append((sz, ln))\n");
        printf("    _BREL.append(None); _BVb.append(None); _BVh.append(None); _BVH.append(None); _BVi.append(None); _BVI.append(None); _BVq.append(None); _BVQ.append(None); _BVf.append(None); _BVd.append(None)\n");
        printf("    if kind == 1:\n");
        printf("        _LIVE[bid] = (sz, ln)\n");
        printf("        _HEAP_USED[0] += sz\n");
        printf("    return (bid << 32) | 2147483648\n\n");

        printf("def _galloc(n):\n");
        printf("    return _alloc(n, 3, 0)\n\n");

        printf("def _salloc(n, stk=None):\n");
        printf("    sz = ((n + 15) & ~15) if n > 0 else 16\n");
        printf("    if _STK_USED[0] + sz > _STK_SZ:\n");
        printf("        raise _RuntimeError('stack overflow')\n");
        printf("    p = _alloc(n, 2, 0)\n");
        printf("    _STK_USED[0] += sz\n");
        printf("    if stk is not None: stk.append((p >> 32, sz))\n");
        printf("    return p\n\n");

        printf("def _sfree(stk):\n");
        printf("    for bid, sz in stk:\n");
        printf("        _STK_USED[0] -= sz\n");
        printf("        _rel_blk(bid)\n");
        printf("        _BKIND[bid] = -2\n");
        printf("        _BLK[bid] = None\n\n");

        printf("def _malloc(n, _ln=0):\n");
        printf("    return _alloc(n, 1, _ln)\n\n");

        printf("def _calloc(n, sz, _ln=0):\n");
        printf("    return _alloc(n * sz, 1, _ln)\n\n");

        printf("def _free(p, _ln=0):\n");
        printf("    if p == 0:\n");
        printf("        return\n");
        printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n");
        printf("    if bid <= 0 or bid >= _len(_BLK):\n");
        printf("        raise _RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')\n");
        printf("    k = _BKIND[bid]\n");
        printf("    if k == -1:\n");
        printf("        raise _RuntimeError(f'[ASan] double free detected at C line {_ln}')\n");
        printf("    if k != 1:\n");
        printf("        raise _RuntimeError(f'[ASan] invalid free of non-heap pointer at C line {_ln}')\n");
        printf("    if off != 0:\n");
        printf("        raise _RuntimeError(f'[ASan] invalid free of interior pointer (offset {off}) at C line {_ln}')\n");
        printf("    _LIVE.pop(bid, None)\n");
        printf("    _HEAP_USED[0] -= _BINFO[bid][0]\n");
        printf("    _rel_blk(bid)\n");
        printf("    _BKIND[bid] = -1\n");
        printf("    _BLK[bid] = None\n\n");

        printf("def _realloc(p, n, _ln=0):\n");
        printf("    if p == 0:\n");
        printf("        return _alloc(n, 1, _ln)\n");
        printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n");
        printf("    if bid <= 0 or bid >= _len(_BLK) or _BKIND[bid] != 1 or off != 0:\n");
        printf("        _free(p, _ln)\n");
        printf("        return 0\n");
        printf("    old_buf = _BLK[bid]\n");
        printf("    if n <= 0:\n");
        printf("        _free(p, _ln)\n");
        printf("        return 0\n");
        printf("    np = _alloc(n, 1, _ln)\n");
        printf("    cp = _min(_len(old_buf), n)\n");
        printf("    if cp > 0:\n");
        printf("        _BLK[np >> 32][:cp] = old_buf[:cp]\n");
        printf("    _free(p, _ln)\n");
        printf("    return np\n\n");

        printf("def _check_leaks(cfile='<unknown>'):\n");
        printf("    if not _LIVE or _os.environ.get('OTCC_LSAN') == '0':\n");
        printf("        return\n");
        printf("    items = _list(_LIVE.values())\n");
        printf("    tot = _sum(e[0] for e in items)\n");
        printf("    parts = [f'line {e[1]} ({e[0]} B)' for e in items[:16]]\n");
        printf("    if _len(items) > 16:\n");
        printf("        parts.append(f'... +{_len(items) - 16} more')\n");
        printf("    _sys.stderr.write(f'{cfile}:{items[0][1]}: [ASan/LSan] leaked {_len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\\n')\n");
        printf("    _sys.exit(1)\n\n");

        printf("def _pchk2(a, b):\n");
        printf("    if (a >> 32) != (b >> 32) or (a >> 32) <= 0:\n");
        printf("        raise _RuntimeError('[ASan] pointer comparison/subtraction across different objects')\n");
        printf("def _plt(a, b): _pchk2(a, b); return 1 if a < b else 0\n");
        printf("def _ple(a, b): _pchk2(a, b); return 1 if a <= b else 0\n");
        printf("def _pgt(a, b): _pchk2(a, b); return 1 if a > b else 0\n");
        printf("def _pge(a, b): _pchk2(a, b); return 1 if a >= b else 0\n");
        printf("def _pdiff_t(a, b, s): _pchk2(a, b); return _cdiv(a - b, s)\n\n");

        printf("def _bchk(p, n, is_wr):\n");
        printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n");
        printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or (is_wr and _BKIND[bid] == 4) or off < 0 or off + n > _len(_BLK[bid]):\n");
        printf("        _mem_err(p, bid, off, n, is_wr)\n");
        printf("    return _BLK[bid], off\n\n");

        printf("def _str(b):\n");
        printf("    p = _STRS.get(b)\n");
        printf("    if p is not None:\n");
        printf("        return p\n");
        printf("    buf = b + b'\\x00'\n");
        printf("    bid = _len(_BLK)\n");
        printf("    _BLK.append(buf)\n");
        printf("    _BKIND.append(4)\n");
        printf("    _BINFO.append((_len(buf), 0))\n");
        printf("    _BREL.append(None); _BVb.append(None); _BVh.append(None); _BVH.append(None); _BVi.append(None); _BVI.append(None); _BVq.append(None); _BVQ.append(None); _BVf.append(None); _BVd.append(None)\n");
        printf("    p = (bid << 32) | 2147483648\n");
        printf("    _STRS[b] = p\n");
        printf("    return p\n\n");

        printf("def _init_argv():\n");
        printf("    n = _len(_sys.argv)\n");
        printf("    ap = _galloc((n + 1) * 8)\n");
        printf("    for i, a in _enumerate(_sys.argv):\n");
        printf("        bs = _os.fsencode(a) + b'\\x00'\n");
        printf("        sp = _galloc(_len(bs))\n");
        printf("        _BLK[sp >> 32][:] = bs\n");
        printf("        _wq(ap + i * 8, sp)\n");
        printf("    return n, ap\n");
    } else {
        printf("_HEAP_MAX = %d * 1048576\n", opt_heap_mb);
        printf("_STK_SZ = %d * 1048576\n", opt_stack_mb);
        printf("_STK_END = 4096 + _STK_SZ\n");
        printf("_MEM_MAX = (_STK_END + _HEAP_MAX) if _HEAP_MAX else 0\n");
        printf("_MEM_RES = %d\n", opt_mem_reserve_mb >= 0 ? opt_mem_reserve_mb * 1048576 : -1);
        printf("_MEM_NO = [0]\n");
        printf("_MEM_AV0 = [-2]\n");
        printf("_M = _bytearray(65536)\n");
        printf("_Z256 = _bytes(262144)\n");
        printf("_VBASE = [None]; _VSL = []; _VCS = []\n");
        printf("_Vb = []; _VB = []; _Vh = []; _VH = []; _Vi = []; _VI = []; _Vq = []; _VQ = []; _Vf = []; _Vd = []\n");
        printf("_SP = [4096]\n");
        printf("_BRK = _STK_END\n");
        if (has_heap) {
            printf("_FB = {}\n");
            printf("_BM = 0\n");
            printf("_FS = {}\n");
            printf("_FE = {}\n");
        }
        printf("\n");
        printf("def _rel_views():\n");
        printf("    for mv in _VCS: mv.release()\n");
        printf("    _VCS.clear()\n");
        printf("    for mv in _VSL: mv.release()\n");
        printf("    _VSL.clear()\n");
        printf("    if _VBASE[0] is not None:\n");
        printf("        _VBASE[0].release()\n");
        printf("        _VBASE[0] = None\n\n");
        printf("def _build_views():\n");
        printf("    base = _memoryview(_M)\n");
        printf("    _VBASE[0] = base\n");
        printf("    for lst, f in ((_Vb,'b'),(_VB,'B'),(_Vh,'h'),(_VH,'H'),(_Vi,'i'),(_VI,'I'),(_Vq,'q'),(_VQ,'Q'),(_Vf,'f'),(_Vd,'d')):\n");
        printf("        lst.clear()\n");
        printf("        cv = base.cast(f)\n");
        printf("        _VCS.append(cv)\n");
        printf("        lst.append(cv)\n\n");
        printf("_build_views()\n\n");

        printf("def _grow(need):\n");
        printf("    global _MEM_RES\n");
        printf("    if _MEM_MAX and need > _MEM_MAX:\n");
        printf("        return 0\n");
        printf("    cur = _len(_M)\n");
        printf("    if need <= cur:\n");
        printf("        return 1\n");
        printf("    g = cur + (cur >> 1)\n");
        printf("    nl = need if need > g else g\n");
        printf("    nl = (nl + 65535) & ~65535\n");
        printf("    if _MEM_MAX and nl > _MEM_MAX:\n");
        printf("        nl = _MEM_MAX\n");
        printf("    if not _MEM_NO[0]:\n");
        printf("        av = _mem_avail()\n");
        printf("        if av < 0:\n");
        printf("            _MEM_NO[0] = 1\n");
        printf("        else:\n");
        printf("            if _MEM_AV0[0] == -2:\n");
        printf("                _MEM_AV0[0] = av\n");
        printf("            if _MEM_RES < 0:\n");
        printf("                r = av // 10\n");
        printf("                _MEM_RES = r if r > 33554432 else 33554432\n");
        printf("            eff = av - (cur - 65536) if ('OTCC_MEMINFO' in _os.environ and av == _MEM_AV0[0]) else av\n");
        printf("            if eff - (nl - cur) < _MEM_RES:\n");
        printf("                need8 = (need + 7) & ~7\n");
        printf("                if eff - (need8 - cur) < _MEM_RES:\n");
        printf("                    return 0\n");
        printf("                nl = need8\n");
        printf("    _rel_views()\n");
        printf("    rem = nl - cur\n");
        printf("    while rem >= 262144:\n");
        printf("        _M.extend(_Z256)\n");
        printf("        rem -= 262144\n");
        printf("    if rem:\n");
        printf("        _M.extend(_bytes(rem))\n");
        printf("    _build_views()\n");
        printf("    return 1\n\n");

        printf("def _rb(p): return _Vb[0][p]\n");
        printf("def _wb(p, v): _M[p] = v & 255; return v\n");
        printf("def _rB(p): return _M[p]\n");
        printf("def _wB(p, v): _M[p] = v & 255; return v\n");
        printf("def _rh(p): return _uh(_M, p)[0]\n");
        printf("def _wh(p, v): _pH(_M, p, v & 65535); return v\n");
        printf("def _rH(p): return _uH(_M, p)[0]\n");
        printf("def _wH(p, v): _pH(_M, p, v & 65535); return v\n");
        printf("def _ri(p): return _ui(_M, p)[0]\n");
        printf("def _wi(p, v): _pI(_M, p, v & 4294967295); return v\n");
        printf("def _rI(p): return _uI(_M, p)[0]\n");
        printf("def _wI(p, v): _pI(_M, p, v & 4294967295); return v\n");
        printf("def _rq(p): return _uq(_M, p)[0]\n");
        printf("def _wq(p, v): _pQ(_M, p, v & 18446744073709551615); return v\n");
        printf("def _rQ(p): return _uQ(_M, p)[0]\n");
        printf("def _wQ(p, v): _pQ(_M, p, v & 18446744073709551615); return v\n\n");

        if (has_heap) {
        printf("def _fbin(sz):\n");
        printf("    if sz < 256: return (sz >> 4) - 2\n");
        printf("    fl = sz.bit_length() - 1\n");
        printf("    return 14 + ((fl - 8) << 3) + ((sz >> (fl - 3)) & 7)\n\n");

        printf("def _fadd(blk, tot):\n");
        printf("    global _BM\n");
        printf("    _FS[blk] = tot\n");
        printf("    _FE[blk + tot] = blk\n");
        printf("    i = _fbin(tot)\n");
        printf("    b = _FB.get(i)\n");
        printf("    if b is None: _FB[i] = {blk: 1}\n");
        printf("    else: b[blk] = 1\n");
        printf("    _BM |= 1 << i\n\n");

        printf("def _fdel(blk, tot):\n");
        printf("    global _BM\n");
        printf("    del _FS[blk]\n");
        printf("    del _FE[blk + tot]\n");
        printf("    i = _fbin(tot)\n");
        printf("    b = _FB[i]\n");
        printf("    del b[blk]\n");
        printf("    if not b: _BM &= ~(1 << i)\n\n");

        printf("def _alloc(n):\n");
        printf("    global _BRK, _BM\n");
        printf("    tot = ((n + 15) & ~15) + 16 if n > 0 else 32\n");
        printf("    if tot < 256:\n");
        printf("        si = (tot >> 4) - 2\n");
        printf("    else:\n");
        printf("        fl = tot.bit_length() - 1\n");
        printf("        si = _fbin(tot + (1 << (fl - 3)) - 1)\n");
        printf("    m = _BM >> si\n");
        printf("    if m:\n");
        printf("        bi = si + (m & -m).bit_length() - 1\n");
        printf("        b = _FB[bi]\n");
        printf("        blk = b.popitem()[0]\n");
        printf("        if not b: _BM &= ~(1 << bi)\n");
        printf("        ftot = _FS.pop(blk)\n");
        printf("        del _FE[blk + ftot]\n");
        printf("        rem = ftot - tot\n");
        printf("        if rem >= 32:\n");
        printf("            _fadd(blk + tot, rem)\n");
        printf("            ftot = tot\n");
        printf("        _pq(_M, blk, ftot)\n");
        printf("        return blk + 16\n");
        printf("    need = _BRK + tot\n");
        printf("    if not _grow(need):\n");
        printf("        return 0\n");
        printf("    blk = _BRK\n");
        printf("    _pq(_M, blk, tot)\n");
        printf("    _BRK = need\n");
        printf("    return blk + 16\n\n");

        }
        printf("def _galloc(n):\n");
        printf("    global _BRK\n");
        printf("    tot = ((n + 15) & ~15) + 16 if n > 0 else 32\n");
        printf("    need = _BRK + tot\n");
        printf("    if not _grow(need): return 0\n");
        printf("    blk = _BRK\n");
        printf("    _pq(_M, blk, tot)\n");
        printf("    _BRK = need\n");
        printf("    return blk + 16\n\n");

        printf("def _salloc(n, _x=None):\n");
        printf("    p = _SP[0]\n");
        printf("    np = p + (((n + 15) & ~15) if n > 0 else 16)\n");
        printf("    if np > _STK_END: raise _RuntimeError('stack overflow')\n");
        printf("    if np > _len(_M) and not _grow(np): raise _RuntimeError('stack overflow')\n");
        printf("    _SP[0] = np\n");
        printf("    if n > 0: _M[p:p + n] = _bytes(n)\n");
        printf("    return p\n\n");

        if (has_heap) {
        printf("def _malloc(n, _ln=0): return _alloc(n)\n");
        printf("def _calloc(n, sz, _ln=0):\n");
        printf("    tot = n * sz\n");
        printf("    p = _alloc(tot)\n");
        printf("    if p and tot > 0: _M[p:p + tot] = _bytes(tot)\n");
        printf("    return p\n\n");

        printf("def _free(p, _ln=0):\n");
        printf("    global _BRK\n");
        printf("    if p == 0: return\n");
        printf("    blk = p - 16\n");
        printf("    tot = _uq(_M, blk)[0]\n");
        printf("    pb = _FE.get(blk)\n");
        printf("    if pb is not None:\n");
        printf("        pt = _FS[pb]\n");
        printf("        _fdel(pb, pt)\n");
        printf("        blk = pb\n");
        printf("        tot += pt\n");
        printf("    nb = blk + tot\n");
        printf("    nt = _FS.get(nb)\n");
        printf("    if nt is not None:\n");
        printf("        _fdel(nb, nt)\n");
        printf("        tot += nt\n");
        printf("    if blk + tot == _BRK:\n");
        printf("        _BRK = blk\n");
        printf("    else:\n");
        printf("        _fadd(blk, tot)\n\n");

        printf("def _realloc(p, n, _ln=0):\n");
        printf("    global _BRK\n");
        printf("    if p == 0: return _alloc(n)\n");
        printf("    if n <= 0: _free(p); return 0\n");
        printf("    blk = p - 16\n");
        printf("    otot = _uq(_M, blk)[0]\n");
        printf("    ntot = ((n + 15) & ~15) + 16\n");
        printf("    if ntot <= otot:\n");
        printf("        rem = otot - ntot\n");
        printf("        if rem >= 32:\n");
        printf("            _pq(_M, blk, ntot)\n");
        printf("            _pq(_M, blk + ntot, rem)\n");
        printf("            _free(blk + ntot + 16)\n");
        printf("        return p\n");
        printf("    end = blk + otot\n");
        printf("    nt = _FS.get(end)\n");
        printf("    if nt is not None and otot + nt >= ntot:\n");
        printf("        _fdel(end, nt)\n");
        printf("        ctot = otot + nt\n");
        printf("        rem = ctot - ntot\n");
        printf("        if rem >= 32:\n");
        printf("            _fadd(blk + ntot, rem)\n");
        printf("            ctot = ntot\n");
        printf("        _pq(_M, blk, ctot)\n");
        printf("        return p\n");
        printf("    if end == _BRK:\n");
        printf("        nd = blk + ntot\n");
        printf("        if _grow(nd):\n");
        printf("            _BRK = nd\n");
        printf("            _pq(_M, blk, ntot)\n");
        printf("            return p\n");
        printf("    np = _alloc(n)\n");
        printf("    if np == 0: return 0\n");
        printf("    _M[np:np + otot - 16] = _M[p:p + otot - 16]\n");
        printf("    _free(p)\n");
        printf("    return np\n\n");
        }

        printf("def _str(b):\n");
        printf("    p = _STRS.get(b)\n");
        printf("    if p is not None: return p\n");
        printf("    buf = b + b'\\x00'\n");
        printf("    n = _len(buf)\n");
        printf("    p = _galloc(n)\n");
        printf("    _M[p:p + n] = buf\n");
        printf("    _STRS[b] = p\n");
        printf("    return p\n\n");

        printf("def _init_argv():\n");
        printf("    n = _len(_sys.argv)\n");
        printf("    ap = _galloc((n + 1) * 8)\n");
        printf("    for i, a in _enumerate(_sys.argv):\n");
        printf("        bs = _os.fsencode(a) + b'\\x00'\n");
        printf("        sp = _galloc(_len(bs))\n");
        printf("        _M[sp:sp + _len(bs)] = bs\n");
        printf("        _wq(ap + i * 8, sp)\n");
        printf("    return n, ap\n");
    }

    printf("def _slot(fmt, v=0, _s=None):\n");
    if (!opt_no_asan) {
        printf("    p = _salloc(_FMTSZ[fmt], _s) if _s is not None else _galloc(_FMTSZ[fmt])\n");
    } else {
        printf("    p = _salloc(_FMTSZ[fmt]) if _s is not None else _galloc(_FMTSZ[fmt])\n");
    }
    printf("    if v:\n");
    printf("        if fmt == 'b': _wb(p, v)\n");
    printf("        elif fmt == 'B': _wB(p, v)\n");
    printf("        elif fmt == 'h': _wh(p, v)\n");
    printf("        elif fmt == 'H': _wH(p, v)\n");
    printf("        elif fmt == 'i': _wi(p, v)\n");
    printf("        elif fmt == 'I': _wI(p, v)\n");
    printf("        elif fmt == 'q': _wq(p, v)\n");
    printf("        elif fmt == 'Q': _wQ(p, v)\n");
    printf("        elif fmt == 'f': _wf(p, v)\n");
    printf("        elif fmt == 'd': _wF(p, v)\n");
    printf("    return p\n\n");

    printf("_ARGC = 0\n_ARGV = 0\n\n");

    printf("def _i8(v):\n");
    printf("    return ((v & 255) ^ 128) - 128\n\n");

    printf("def _u32(v):\n");
    printf("    return v & 4294967295\n\n");

    printf("def _i32(v):\n");
    printf("    return ((v & 4294967295) ^ 2147483648) - 2147483648\n\n");

    printf("def _chk32(v):\n");
    printf("    if v < -2147483648 or v > 2147483647:\n");
    printf("        raise _OverflowError('signed integer overflow')\n");
    printf("    return v\n\n");

    printf("def _shl32(a, b):\n");
    printf("    if b < 0 or b >= 32:\n");
    printf("        raise _OverflowError('shift exponent out of range')\n");
    printf("    if a < 0:\n");
    printf("        raise _OverflowError('left shift of negative value')\n");
    printf("    v = a << b\n");
    printf("    if v < -2147483648 or v > 2147483647:\n");
    printf("        raise _OverflowError('signed integer overflow')\n");
    printf("    return v\n\n");

    printf("def _shr32(a, b):\n");
    printf("    if b < 0 or b >= 32:\n");
    printf("        raise _OverflowError('shift exponent out of range')\n");
    printf("    return a >> b\n\n");

    printf("def _chks(x, n):\n");
    printf("    m = 1 << (n - 1)\n");
    printf("    if x < -m or x >= m:\n");
    printf("        raise _OverflowError('signed integer overflow')\n");
    printf("    return x\n\n");

    printf("def _shls(a, b, n):\n");
    printf("    if b < 0 or b >= n:\n");
    printf("        raise _OverflowError('shift exponent out of range')\n");
    printf("    if a < 0:\n");
    printf("        raise _OverflowError('left shift of negative value')\n");
    printf("    r = a << b\n");
    printf("    if r >= (1 << (n - 1)):\n");
    printf("        raise _OverflowError('signed integer overflow')\n");
    printf("    return r\n\n");

    printf("def _shrs(a, b, n):\n");
    printf("    if b < 0 or b >= n:\n");
    printf("        raise _OverflowError('shift exponent out of range')\n");
    printf("    return a >> b\n\n");

    printf("def _shlu(a, b, n):\n");
    printf("    if b < 0 or b >= n:\n");
    printf("        raise _OverflowError('shift exponent out of range')\n");
    printf("    return (a << b) & ((1 << n) - 1)\n\n");

    printf("def _shru(a, b, n):\n");
    printf("    if b < 0 or b >= n:\n");
    printf("        raise _OverflowError('shift exponent out of range')\n");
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

    printf("def _wu(v, m):\n");
    printf("    return v & m\n\n");

    printf("def _ws(v, m, sb):\n");
    printf("    return ((v & m) ^ sb) - sb\n\n");

    printf("def _minc(r, w, a, d):\n");
    printf("    o = r(a); w(a, o + d); return o\n");
    printf("def _minc_u(r, w, a, d, m):\n");
    printf("    o = r(a); w(a, (o + d) & m); return o\n");
    printf("def _minc_s(r, w, a, d, m, s):\n");
    printf("    o = r(a); w(a, ((o + d) & m ^ s) - s); return o\n");
    printf("def _minc_t(r, w, a, d, n):\n");
    printf("    o = r(a); w(a, _chks(o + d, n)); return o\n");
    printf("def _mpre(r, w, a, d):\n");
    printf("    v = r(a) + d; w(a, v); return v\n");
    printf("def _mpre_u(r, w, a, d, m):\n");
    printf("    v = (r(a) + d) & m; w(a, v); return v\n");
    printf("def _mpre_s(r, w, a, d, m, s):\n");
    printf("    v = ((r(a) + d) & m ^ s) - s; w(a, v); return v\n");
    printf("def _mpre_t(r, w, a, d, n):\n");
    printf("    v = _chks(r(a) + d, n); w(a, v); return v\n\n");

    if (!opt_no_asan) {
        printf("def _memcpy(dst, src, n):\n");
        printf("    if n > 0:\n");
        printf("        db, do = _bchk(dst, n, 1)\n");
        printf("        sb, so = _bchk(src, n, 0)\n");
        printf("        db[do:do + n] = sb[so:so + n]\n");
        printf("    return dst\n\n");

        printf("def _memmove(dst, src, n):\n");
        printf("    if n > 0:\n");
        printf("        db, do = _bchk(dst, n, 1)\n");
        printf("        sb, so = _bchk(src, n, 0)\n");
        printf("        db[do:do + n] = _bytes(sb[so:so + n])\n");
        printf("    return dst\n\n");

        printf("def _memset(dst, c, n):\n");
        printf("    if n > 0:\n");
        printf("        db, do = _bchk(dst, n, 1)\n");
        printf("        db[do:do + n] = _bytes([c & 255]) * n\n");
        printf("    return dst\n\n");
    } else {
        printf("def _memcpy(dst, src, n):\n");
        printf("    if n > 0: _M[dst:dst + n] = _M[src:src + n]\n");
        printf("    return dst\n\n");

        printf("def _memmove(dst, src, n):\n");
        printf("    if n > 0: _M[dst:dst + n] = _bytes(_M[src:src + n])\n");
        printf("    return dst\n\n");

        printf("def _memset(dst, c, n):\n");
        printf("    if n > 0: _M[dst:dst + n] = _bytes([c & 255]) * n\n");
        printf("    return dst\n\n");
    }

    printf("def _getchar():\n");
    printf("    global _IN, _INLEN, _IPOS\n");
    printf("    if _IPOS >= _INLEN:\n");
    printf("        if _OUT:\n");
    printf("            _flush_out()\n");
    printf("        b = _sys.stdin.buffer\n");
    printf("        _IN = b.read1(65536) if _hasattr(b, 'read1') else b.read(65536)\n");
    printf("        _INLEN = _len(_IN)\n");
    printf("        _IPOS = 0\n");
    printf("        if _INLEN == 0:\n");
    printf("            return -1\n");
    printf("    c = _IN[_IPOS]\n");
    printf("    _IPOS += 1\n");
    printf("    return c\n\n");

    printf("def _cstr(p):\n");
    printf("    if _isinstance(p, _str_t):\n");
    printf("        return p\n");
    if (!opt_no_asan) {
        printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n");
        printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):\n");
        printf("        _mem_err(p, bid, off, 1, 0)\n");
        printf("    buf = _BLK[bid]\n");
        printf("    z = buf.find(0, off)\n");
        printf("    if z < 0:\n");
        printf("        _mem_err(p, bid, _len(buf), 1, 0)\n");
        printf("    return _bytes(buf[off:z]).decode('latin1')\n\n");
    } else {
        printf("    z = _M.find(0, p)\n");
        printf("    if z < 0: z = _len(_M)\n");
        printf("    return _bytes(_M[p:z]).decode('latin1')\n\n");
    }

    printf("def _atoi(p):\n");
    printf("    s = _cstr(p)\n");
    printf("    i = 0; n = _len(s)\n");
    printf("    while i < n and s[i] in ' \\t\\n\\r': i += 1\n");
    printf("    sg = 1\n");
    printf("    if i < n and s[i] == '-': sg = -1; i += 1\n");
    printf("    elif i < n and s[i] == '+': i += 1\n");
    printf("    v = 0\n");
    printf("    while i < n and '0' <= s[i] <= '9':\n");
    printf("        v = v * 10 + (_ord(s[i]) - 48)\n");
    printf("        i += 1\n");
    printf("    return sg * v\n\n");

    printf("def ___fopen_r(p):\n");
    if (!opt_no_asan) {
        printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n");
        printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):\n");
        printf("        _mem_err(p, bid, off, 1, 0)\n");
        printf("    buf = _BLK[bid]\n");
        printf("    z = buf.find(0, off)\n");
        printf("    if z < 0: z = _len(buf)\n");
        printf("    raw = _bytes(buf[off:z])\n");
    } else {
        printf("    z = _M.find(0, p)\n");
        printf("    if z < 0: z = _len(_M)\n");
        printf("    raw = _bytes(_M[p:z])\n");
    }
    printf("    try:\n");
    printf("        f = _open(raw, 'rb')\n");
    printf("        fid = _len(_FILES)\n");
    printf("        _FILES.append(f)\n");
    printf("        return fid\n");
    printf("    except _OSError:\n");
    printf("        return 0\n\n");

    printf("def ___fgetc(f):\n");
    printf("    b = _FILES[f].read(1)\n");
    printf("    return b[0] if b else -1\n\n");

    printf("def ___fclose(f):\n");
    printf("    _FILES[f].close()\n");
    printf("    _FILES[f] = None\n\n");
    printf("_RUN_FD1 = -1\n");
    printf("_RUN_TMP = ''\n\n");
    printf("def ___out_to(p):\n");
    printf("    _flush_out()\n");
    if (!opt_no_asan) {
        printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n");
        printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):\n");
        printf("        _mem_err(p, bid, off, 1, 0)\n");
        printf("    buf = _BLK[bid]\n");
        printf("    z = buf.find(0, off)\n");
        printf("    if z < 0: z = _len(buf)\n");
        printf("    raw = _bytes(buf[off:z])\n");
    } else {
        printf("    z = _M.find(0, p)\n");
        printf("    if z < 0: z = _len(_M)\n");
        printf("    raw = _bytes(_M[p:z])\n");
    }
    printf("    try:\n");
    printf("        fd = _os.open(raw, _os.O_WRONLY | _os.O_CREAT | _os.O_TRUNC, 438)\n");
    printf("        _os.dup2(fd, 1)\n");
    printf("        _os.close(fd)\n");
    printf("        return 1\n");
    printf("    except _OSError:\n");
    printf("        return 0\n\n");
    printf("def ___run_bg():\n");
    printf("    global _RUN_FD1, _RUN_TMP\n");
    printf("    _flush_out()\n");
    printf("    try:\n");
    printf("        _RUN_FD1 = _os.dup(1)\n");
    printf("        _RUN_TMP = '/tmp/otcc_run_' + _str_t(_os.getpid()) + '.py'\n");
    printf("        fd = _os.open(_RUN_TMP, _os.O_WRONLY | _os.O_CREAT | _os.O_TRUNC, 384)\n");
    printf("        _os.dup2(fd, 1)\n");
    printf("        _os.close(fd)\n");
    printf("        return 1\n");
    printf("    except _OSError:\n");
    printf("        return 0\n\n");
    printf("def ___run_go(argc, argv, first_arg, do_exec):\n");
    printf("    global _RUN_FD1, _RUN_TMP\n");
    printf("    _flush_out()\n");
    printf("    if _RUN_FD1 >= 0:\n");
    printf("        _os.dup2(_RUN_FD1, 1)\n");
    printf("        _os.close(_RUN_FD1)\n");
    printf("        _RUN_FD1 = -1\n");
    printf("    if not do_exec:\n");
    printf("        try: _os.unlink(_RUN_TMP)\n");
    printf("        except _OSError: pass\n");
    printf("        return 1\n");
    printf("    import subprocess as _sp\n");
    printf("    prog_args = _sys.argv[first_arg:] if first_arg >= 0 else []\n");
    printf("    try:\n");
    printf("        r = _sp.run([_sys.executable, _RUN_TMP] + prog_args)\n");
    printf("        rc = r.returncode\n");
    printf("    finally:\n");
    printf("        try: _os.unlink(_RUN_TMP)\n");
    printf("        except _OSError: pass\n");
    printf("    return rc\n\n");

    printf("def _linebuf_on():\n");
    printf("    global _LINEBUF\n");
    printf("    _LINEBUF = 1\n\n");

    printf("def _flush_out():\n");
    printf("    if _OUT:\n");
    printf("        try:\n");
    printf("            _sys.stdout.buffer.write(_OUT)\n");
    printf("            _sys.stdout.buffer.flush()\n");
    printf("        except _BrokenPipeError:\n");
    printf("            del _OUT[:]\n");
    printf("            try:\n");
    printf("                fd = _sys.stdout.fileno()\n");
    printf("                dn = _os.open(_os.devnull, _os.O_WRONLY)\n");
    printf("                _os.dup2(dn, fd)\n");
    printf("                _os.close(dn)\n");
    printf("            except _Exception:\n");
    printf("                pass\n");
    printf("            _sys.exit(141)\n");
    printf("        del _OUT[:]\n\n");

    printf("def _putchar(c):\n");
    printf("    b = c & 255\n");
    printf("    _OUT.append(b)\n");
    printf("    if (_LINEBUF == 1 and b == 10) or _len(_OUT) >= _OUTBS:\n");
    printf("        _flush_out()\n");
    printf("    return b\n\n");

    if (opt_use_libpy) {
        printf("from libpy.stdio import format_c as _crt_format_c\n");
        printf("def _cstr_b(p): return p if _isinstance(p, _bytes) else _cstr(p).encode('latin1')\n");
        printf("def _fmt_c(fmt, args): return _crt_format_c(fmt, args, _cstr_b)\n");
    } else {
        emit_crt_stdio_fmt();
    }

    printf("def _printf(fmt, *args):\n");
    printf("    data = _fmt_c(fmt, args)\n");
    printf("    _OUT.extend(data)\n");
    printf("    if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= _OUTBS:\n");
    printf("        _flush_out()\n");
    printf("    return _len(data)\n\n");

    printf("def _fprintf(stream, fmt, *args):\n");
    printf("    data = _fmt_c(fmt, args)\n");
    printf("    if stream == 2:\n");
    printf("        _flush_out()\n");
    printf("        _sys.stderr.buffer.write(data)\n");
    printf("        _sys.stderr.buffer.flush()\n");
    printf("    else:\n");
    printf("        _OUT.extend(data)\n");
    printf("        if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= _OUTBS:\n");
    printf("            _flush_out()\n");
    printf("    return _len(data)\n\n");

    printf("def _scanf(fmt, *args):\n");
    printf("    global _IPOS\n");
    printf("    if not _isinstance(fmt, _str_t):\n");
    printf("        fmt = _cstr(fmt)\n");
    printf("    ai = 0\n");
    printf("    cnt = 0\n");
    printf("    i = 0\n");
    printf("    n = _len(fmt)\n");
    printf("    while i < n:\n");
    printf("        fc = fmt[i]\n");
    printf("        if fc in ' \\t\\n\\r\\f\\v':\n");
    printf("            while i < n and fmt[i] in ' \\t\\n\\r\\f\\v':\n");
    printf("                i += 1\n");
    printf("            while True:\n");
    printf("                ch = _getchar()\n");
    printf("                if ch < 0:\n");
    printf("                    break\n");
    printf("                if ch not in (32, 9, 10, 13, 12, 11):\n");
    printf("                    _IPOS -= 1\n");
    printf("                    break\n");
    printf("            continue\n");
    printf("        if fc != '%%':\n");
    printf("            ch = _getchar()\n");
    printf("            if ch < 0:\n");
    printf("                return cnt if cnt > 0 else -1\n");
    printf("            if ch != _ord(fc):\n");
    printf("                _IPOS -= 1\n");
    printf("                return cnt\n");
    printf("            i += 1\n");
    printf("            continue\n");
    printf("        i += 1\n");
    printf("        if i >= n:\n");
    printf("            break\n");
    printf("        if fmt[i] == '%%':\n");
    printf("            ch = _getchar()\n");
    printf("            if ch < 0:\n");
    printf("                return cnt if cnt > 0 else -1\n");
    printf("            if ch != 37:\n");
    printf("                _IPOS -= 1\n");
    printf("                return cnt\n");
    printf("            i += 1\n");
    printf("            continue\n");
    printf("        sup = False\n");
    printf("        if i < n and fmt[i] == '*':\n");
    printf("            sup = True\n");
    printf("            i += 1\n");
    printf("        ws = i\n");
    printf("        while i < n and '0' <= fmt[i] <= '9':\n");
    printf("            i += 1\n");
    printf("        mw = _int(fmt[ws:i]) if i > ws else 0\n");
    printf("        ls = i\n");
    printf("        while i < n and fmt[i] in 'hlLzjt':\n");
    printf("            i += 1\n");
    printf("        lm = fmt[ls:i]\n");
    printf("        if i >= n:\n");
    printf("            break\n");
    printf("        c = fmt[i]\n");
    printf("        i += 1\n");
    printf("        if c == 'c':\n");
    printf("            k = mw if mw > 0 else 1\n");
    printf("            p = 0 if sup else args[ai]\n");
    printf("            if not sup:\n");
    printf("                ai += 1\n");
    printf("            got = 0\n");
    printf("            while got < k:\n");
    printf("                ch = _getchar()\n");
    printf("                if ch < 0:\n");
    printf("                    return cnt if cnt > 0 else -1\n");
    printf("                if not sup:\n");
    printf("                    _wB(p + got, ch)\n");
    printf("                got += 1\n");
    printf("            if not sup:\n");
    printf("                cnt += 1\n");
    printf("            continue\n");
    printf("        while True:\n");
    printf("            ch = _getchar()\n");
    printf("            if ch < 0:\n");
    printf("                return cnt if cnt > 0 else -1\n");
    printf("            if ch not in (32, 9, 10, 13, 12, 11):\n");
    printf("                _IPOS -= 1\n");
    printf("                break\n");
    printf("        if c == 's':\n");
    printf("            p = 0 if sup else args[ai]\n");
    printf("            if not sup:\n");
    printf("                ai += 1\n");
    printf("            got = 0\n");
    printf("            while mw == 0 or got < mw:\n");
    printf("                ch = _getchar()\n");
    printf("                if ch < 0:\n");
    printf("                    break\n");
    printf("                if ch in (32, 9, 10, 13, 12, 11):\n");
    printf("                    _IPOS -= 1\n");
    printf("                    break\n");
    printf("                if not sup:\n");
    printf("                    _wB(p + got, ch)\n");
    printf("                got += 1\n");
    printf("            if got == 0:\n");
    printf("                return cnt\n");
    printf("            if not sup:\n");
    printf("                _wB(p + got, 0)\n");
    printf("                cnt += 1\n");
    printf("            continue\n");
    printf("        if c in 'diuxXo':\n");
    printf("            rem = mw if mw > 0 else 1000000\n");
    printf("            sg = 1\n");
    printf("            ch = _getchar()\n");
    printf("            if ch < 0:\n");
    printf("                return cnt if cnt > 0 else -1\n");
    printf("            if ch == 45 and rem > 0:\n");
    printf("                sg = -1; rem -= 1; ch = _getchar() if rem > 0 else -1\n");
    printf("            elif ch == 43 and rem > 0:\n");
    printf("                rem -= 1; ch = _getchar() if rem > 0 else -1\n");
    printf("            base = 10\n");
    printf("            if c in 'xX':\n");
    printf("                base = 16\n");
    printf("            elif c == 'o':\n");
    printf("                base = 8\n");
    printf("            elif c == 'i':\n");
    printf("                base = 0\n");
    printf("            val = 0\n");
    printf("            nd = 0\n");
    printf("            if ch == 48 and (base == 0 or base == 16):\n");
    printf("                nd = 1; rem -= 1\n");
    printf("                ch2 = _getchar() if rem > 0 else -1\n");
    printf("                if ch2 in (120, 88):\n");
    printf("                    base = 16; rem -= 1; ch = _getchar() if rem > 0 else -1\n");
    printf("                else:\n");
    printf("                    if base == 0:\n");
    printf("                        base = 8\n");
    printf("                    ch = ch2\n");
    printf("            elif base == 0:\n");
    printf("                base = 10\n");
    printf("            while ch >= 0 and rem > 0:\n");
    printf("                if 48 <= ch <= 57:\n");
    printf("                    d = ch - 48\n");
    printf("                elif 97 <= ch <= 102:\n");
    printf("                    d = ch - 87\n");
    printf("                elif 65 <= ch <= 70:\n");
    printf("                    d = ch - 55\n");
    printf("                else:\n");
    printf("                    d = 99\n");
    printf("                if d >= base:\n");
    printf("                    _IPOS -= 1\n");
    printf("                    break\n");
    printf("                val = val * base + d\n");
    printf("                nd += 1; rem -= 1\n");
    printf("                ch = _getchar() if rem > 0 else -1\n");
    printf("            if nd == 0:\n");
    printf("                return cnt\n");
    printf("            v = sg * val\n");
    printf("            if not sup:\n");
    printf("                p = args[ai]; ai += 1\n");
    printf("                if lm == 'hh':\n");
    printf("                    if c in 'uxXo': _wB(p, v & 255)\n");
    printf("                    else: _wb(p, ((v & 255) ^ 128) - 128)\n");
    printf("                elif lm == 'h':\n");
    printf("                    if c in 'uxXo': _wH(p, v & 65535)\n");
    printf("                    else: _wh(p, ((v & 65535) ^ 32768) - 32768)\n");
    printf("                elif lm == 'l' or lm == 'll' or lm == 'j' or lm == 'z' or lm == 't':\n");
    printf("                    if c in 'uxXo': _wQ(p, v & 18446744073709551615)\n");
    printf("                    else: _wq(p, ((v & 18446744073709551615) ^ 9223372036854775808) - 9223372036854775808)\n");
    printf("                else:\n");
    printf("                    if c in 'uxXo': _wI(p, v & 4294967295)\n");
    printf("                    else: _wi(p, ((v & 4294967295) ^ 2147483648) - 2147483648)\n");
    printf("                cnt += 1\n");
    printf("            continue\n");
    printf("        return cnt\n");
    printf("    return cnt\n\n");

    printf("def _exit(code):\n");
    printf("    _flush_out()\n");
    if (!opt_no_asan) {
        printf("    if _int(code) == 0:\n");
        printf("        _check_leaks()\n");
    }
    printf("    _sys.exit(_int(code))\n\n");

    printf("def _link(mod, name, cfile, cline):\n");
    printf("    ex = _getattr(mod, '_EXPORTS', None)\n");
    printf("    if (ex is not None and name not in ex) or not _hasattr(mod, name):\n");
    printf("        _sys.stderr.write(f\"{cfile}:{cline}: link error: undefined reference to '{name}'\\n\")\n");
    printf("        _sys.exit(1)\n");
    printf("    return _getattr(mod, name)\n\n");

    printf("def _run_main(fn, nparams):\n");
    printf("    global _LINEBUF\n");
    printf("    if _LINEBUF < 0:\n");
    printf("        _LINEBUF = 1 if (_hasattr(_sys.stdout, 'isatty') and _sys.stdout.isatty()) else 0\n");
    printf("    try:\n");
    printf("        if nparams == 2:\n");
    printf("            _ac, _av = _init_argv()\n");
    printf("            rc = fn(_ac, _av)\n");
    printf("        else:\n");
    printf("            rc = fn()\n");
    printf("    except _BaseException as e:\n");
    printf("        if _isinstance(e, _SystemExit):\n");
    printf("            raise\n");
    printf("        if _isinstance(e, _KeyboardInterrupt):\n");
    printf("            if _LINEBUF == 1:\n");
    printf("                _flush_out()\n");
    printf("            _sys.exit(130)\n");
    printf("        tb = e.__traceback__\n");
    printf("        frames = []\n");
    printf("        while tb is not None:\n");
    printf("            frames.append((tb.tb_frame, tb.tb_lineno))\n");
    printf("            tb = tb.tb_next\n");
    printf("        cfile = '<unknown>'\n");
    printf("        cline = 0\n");
    printf("        cfunc = '<module>'\n");
    printf("        for fr, ln in _reversed(frames):\n");
    printf("            g = fr.f_globals\n");
    printf("            if '_CFILE' in g and '_LMAP' in g and '_LBASE' in g and ln > g['_LBASE']:\n");
    printf("                cfile = g['_CFILE']\n");
    printf("                cfunc = fr.f_code.co_name\n");
    printf("                lmap = g['_LMAP']\n");
    printf("                rel = ln - g['_LBASE']\n");
    printf("                if lmap:\n");
    printf("                    idx = _bisect.bisect_right(lmap, (rel, 1000000000)) - 1\n");
    printf("                    if idx >= 0:\n");
    printf("                        cline = lmap[idx][1]\n");
    printf("                break\n");
    printf("        if _isinstance(e, _IndexError):\n");
    printf("            msg = _str_t(e) if '[ASan]' in _str_t(e) else f'out-of-bounds memory access ({e})'\n");
    printf("        elif _isinstance(e, _ValueError):\n");
    printf("            if 'released' in _str_t(e).lower():\n");
    printf("                msg = f'use-after-free ({e})'\n");
    printf("            else:\n");
    printf("                msg = f'value out of range for typed memory ({e})'\n");
    printf("        elif _isinstance(e, _ZeroDivisionError):\n");
    printf("            msg = 'integer division by zero'\n");
    printf("        elif _isinstance(e, _OverflowError):\n");
    printf("            msg = _str_t(e)\n");
    printf("        elif _isinstance(e, _RecursionError):\n");
    printf("            msg = 'stack overflow'\n");
    printf("        else:\n");
    printf("            msg = _str_t(e)\n");
    printf("        if msg.startswith('out of memory:'):\n");
    printf("            _sys.stderr.write(f'{msg} at {cfile}:{cline}\\n')\n");
    printf("        else:\n");
    printf("            _sys.stderr.write(f'{cfile}:{cline}: in {cfunc}(): runtime error: {msg}\\n')\n");
    printf("        _sys.exit(1)\n");
    printf("    _flush_out()\n");
    printf("    if _isinstance(rc, _int) and rc != 0:\n");
    printf("        _sys.exit(rc)\n");
    if (!opt_no_asan) {
        printf("    _check_leaks(fn.__globals__.get('_CFILE', '<unknown>'))\n\n");
        printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_memoryview','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_HEAP_USED','_MEM_RES','_MEM_SINCE','_MEM_AV','_MEM_AV0','_mem_avail','_asan_mem_chk','_STK_SZ','_STK_USED','_BLK','_STRS','_BKIND','_BINFO','_BREL','_BVb','_BVh','_BVH','_BVi','_BVI','_BVq','_BVQ','_BVf','_BVd','_BVMAP','_get_bv','_rel_blk','_LIVE','_mem_err','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_sfree','_slot','_str','_malloc','_calloc','_realloc','_free','_check_leaks','_pchk2','_plt','_ple','_pgt','_pge','_pdiff_t','_bchk','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']\n\n");
    } else if (has_heap) {
        printf("\n");
        printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_memoryview','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_VBASE','_VSL','_VCS','_Vb','_VB','_Vh','_VH','_Vi','_VI','_Vq','_VQ','_Vf','_Vd','_rel_views','_build_views','_SP','_BRK','_FB','_BM','_FS','_FE','_STRS','_fbin','_fadd','_fdel','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']\n\n");
    } else {
        printf("\n");
        printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_memoryview','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_VBASE','_VSL','_VCS','_Vb','_VB','_Vh','_VH','_Vi','_VI','_Vq','_VQ','_Vf','_Vd','_rel_views','_build_views','_SP','_BRK','_STRS','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_galloc','_salloc','_slot','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']\n\n");
    }
}


/* dead_to[p] = end of the dead function body covering output byte p, or -1.
   Built once per liveness result: O(out_len + n_fn) instead of O(n_fn) per byte. */
void build_dead_to() {
    if (dead_ready) free(dead_to);
    dead_to = malloc((out_len + 1) * sizeof(int));
    int p = 0;
    while (p <= out_len) { dead_to[p] = -1; p++; }
    int i = n_fn - 1;
    while (i >= 0) {
        if (fn_out_s[i] >= 0 && !fn_live[i]) {
            p = fn_out_s[i];
            while (p < fn_out_e[i] && p < out_len) { dead_to[p] = fn_out_e[i]; p++; }
        }
        i--;
    }
    dead_ready = 1;
}

int is_pos_dead(int pos) {
    if (!dead_ready) build_dead_to();
    if (pos < 0 || pos > out_len) return -1;
    return dead_to[pos];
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
    if (dead_ready) { free(dead_to); dead_ready = 0; }
}

int emit_compact_runtime() {
    int u_str = obuf_has_live("_str");
    int u_i8 = obuf_has_live("_i8");
    int u_u32 = obuf_has_live("_u32");
    int u_i32 = obuf_has_live("_i32");
    int u_cdiv = obuf_has_live("_cdiv");
    int u_cmod = obuf_has_live("_cmod");
    int u_wu = obuf_has_live("_wu");
    int u_ws = obuf_has_live("_ws");
    int u_minc = obuf_has_live("_minc");
    int u_minc_u = obuf_has_live("_minc_u");
    int u_minc_s = obuf_has_live("_minc_s");
    int u_mpre = obuf_has_live("_mpre");
    int u_mpre_u = obuf_has_live("_mpre_u");
    int u_mpre_s = obuf_has_live("_mpre_s");
    int u_rb = obuf_has_live("_rb");
    int u_wb = obuf_has_live("_wb");
    int u_rB = obuf_has_live("_rB");
    int u_wB = obuf_has_live("_wB");
    int u_rh = obuf_has_live("_rh");
    int u_wh = obuf_has_live("_wh");
    int u_rH = obuf_has_live("_rH");
    int u_wH = obuf_has_live("_wH");
    int u_ri = obuf_has_live("_ri");
    int u_wi = obuf_has_live("_wi");
    int u_rI = obuf_has_live("_rI");
    int u_wI = obuf_has_live("_wI");
    int u_rq = obuf_has_live("_rq");
    int u_wq = obuf_has_live("_wq");
    int u_rQ = obuf_has_live("_rQ");
    int u_wQ = obuf_has_live("_wQ");
    int u_galloc = obuf_has_live("_galloc");
    int u_salloc = obuf_has_live("_salloc");
    int u_slot = obuf_has_live("_slot");
    int u_malloc = obuf_has_live("_malloc");
    int u_calloc = obuf_has_live("_calloc");
    int u_realloc = obuf_has_live("_realloc");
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
    int u_scanf = obuf_has_live("_scanf");
    int u_exit = obuf_has_live("_exit");
    int u_argv = (obuf_has_live("_ARGV") || main_nparams == 2) ? 1 : 0;
    int u_stdout = obuf_has_live("stdout");
    int u_stderr = obuf_has_live("stderr");

    int u_cstr = 0;
    int u_fmt_c = 0;
    int u_out = 0;
    int u_mem = 0;
    if (u_printf || u_fprintf) { u_fmt_c = 1; u_cstr = 1; u_out = 1; }
    if (u_scanf) { u_getchar = 1; u_cstr = 1; u_mem = 1; }
    if (u_atoi) u_cstr = 1;
    if (u_putchar || u_exit || opt_linebuf) u_out = 1;
    if (u_str || u_rb || u_wb || u_rB || u_wB || u_rh || u_wh || u_rH || u_wH || u_ri || u_wi || u_rI || u_wI || u_rq || u_wq || u_rQ || u_wQ || u_galloc || u_salloc || u_slot || u_malloc || u_calloc || u_realloc || u_memcpy || u_memmove || u_memset || u_cstr || u_fopen || u_argv || has_fp || obuf_has_live("_M") || obuf_has_live("_Vb") || obuf_has_live("_Vh") || obuf_has_live("_VH") || obuf_has_live("_Vi") || obuf_has_live("_VI") || obuf_has_live("_Vq") || obuf_has_live("_VQ") || obuf_has_live("_Vf") || obuf_has_live("_Vd")) u_mem = 1;

    printf("#!/usr/bin/env python3\n");
    if (u_mem) {
        if (u_fmt_c) printf("import math as _math,os as _os,struct as _struct,sys as _sys\n");
        else printf("import os as _os,struct as _struct,sys as _sys\n");
    } else {
        if (u_out || u_argv) printf("import os as _os,sys as _sys\n");
        else printf("import sys as _sys\n");
    }
    printf("_len,_int,_float_t,_str_t,_bytes,_bytearray,_memoryview,_any,_tuple,_isinstance,_hasattr,_chr,_ord,_format,_open,_frozenset,_min,_enumerate,_RuntimeError,_OSError,_ValueError,_IndexError,_BrokenPipeError,_KeyboardInterrupt,_TypeError,_Exception=len,int,float,str,bytes,bytearray,memoryview,any,tuple,isinstance,hasattr,chr,ord,format,open,frozenset,min,enumerate,RuntimeError,OSError,ValueError,IndexError,BrokenPipeError,KeyboardInterrupt,TypeError,Exception\n");
    { int rlim = opt_stack_mb * 4096; if (rlim < 20000) rlim = 20000; if (rlim > 100000) rlim = 100000; printf("_sys.setrecursionlimit(%d)\n", rlim); }
    if (u_mem) {
        printf("_I32='i';_U32='I';_FMTSZ={'b':1,'B':1,'h':2,'H':2,'i':4,'I':4,'q':8,'Q':8}\n");
        printf("_pb=_struct.Struct('<b').pack_into;_ub=_struct.Struct('<b').unpack_from;_ph=_struct.Struct('<h').pack_into;_uh=_struct.Struct('<h').unpack_from;_pH=_struct.Struct('<H').pack_into;_uH=_struct.Struct('<H').unpack_from;_pi=_struct.Struct('<i').pack_into;_ui=_struct.Struct('<i').unpack_from;_pI=_struct.Struct('<I').pack_into;_uI=_struct.Struct('<I').unpack_from;_pq=_struct.Struct('<q').pack_into;_uq=_struct.Struct('<q').unpack_from;_pQ=_struct.Struct('<Q').pack_into;_uQ=_struct.Struct('<Q').unpack_from\n");
        int u_heap = u_malloc || u_calloc || u_free || u_realloc;
        printf("_HEAP_MAX=%d*1048576;_STK_SZ=%d*1048576;_STK_END=4096+_STK_SZ;_MEM_MAX=(_STK_END+_HEAP_MAX) if _HEAP_MAX else 0;_MEM_RES=%d;_MEM_NO=[0];_MEM_AV0=[-2];_M=_bytearray(65536);_Z256=_bytes(262144);_VBASE=[None];_VSL=[];_VCS=[];_Vb=[];_VB=[];_Vh=[];_VH=[];_Vi=[];_VI=[];_Vq=[];_VQ=[];_Vf=[];_Vd=[];_SP=[4096];_BRK=_STK_END;_STRS={}\n", opt_heap_mb, opt_stack_mb, opt_mem_reserve_mb >= 0 ? opt_mem_reserve_mb * 1048576 : -1);
        printf("def _rel_views():\n for mv in _VCS:mv.release()\n _VCS.clear()\n for mv in _VSL:mv.release()\n _VSL.clear()\n if _VBASE[0] is not None:_VBASE[0].release();_VBASE[0]=None\n");
        printf("def _build_views():\n base=_memoryview(_M);_VBASE[0]=base\n for lst,f in ((_Vb,'b'),(_VB,'B'),(_Vh,'h'),(_VH,'H'),(_Vi,'i'),(_VI,'I'),(_Vq,'q'),(_VQ,'Q'),(_Vf,'f'),(_Vd,'d')):\n  lst.clear();cv=base.cast(f);_VCS.append(cv);lst.append(cv)\n_build_views()\n");
        printf("def _mem_avail():\n p=_os.environ.get('OTCC_MEMINFO','/proc/meminfo')\n if not p:return -1\n try:\n  with _open(p,'r') as f:\n   for l in f:\n    if l.startswith('MemAvailable:'):return _int(l.split()[1])*1024\n except (_OSError,_ValueError,_IndexError):pass\n return -1\n");
        printf("def _grow(nd):\n global _MEM_RES\n if _MEM_MAX and nd>_MEM_MAX:return 0\n c=_len(_M)\n if nd<=c:return 1\n g=c+(c>>1);nl=(nd if nd>g else g);nl=(nl+65535)&~65535\n if _MEM_MAX and nl>_MEM_MAX:nl=_MEM_MAX\n if not _MEM_NO[0]:\n  av=_mem_avail()\n  if av<0:_MEM_NO[0]=1\n  else:\n   if _MEM_AV0[0]==-2:_MEM_AV0[0]=av\n   if _MEM_RES<0:r=av//10;_MEM_RES=r if r>33554432 else 33554432\n   ef=av-(c-65536) if ('OTCC_MEMINFO' in _os.environ and av==_MEM_AV0[0]) else av\n   if ef-(nl-c)<_MEM_RES:\n    nd8=(nd+7)&~7\n    if ef-(nd8-c)<_MEM_RES:return 0\n    nl=nd8\n _rel_views();r=nl-c\n while r>=262144:_M.extend(_Z256);r-=262144\n if r:_M.extend(_bytes(r))\n _build_views();return 1\n");
        if (u_heap) {
            printf("_FB={};_BM=0;_FS={};_FE={}\n");
            printf("def _fbin(sz):\n if sz<256:return(sz>>4)-2\n fl=sz.bit_length()-1;return 14+((fl-8)<<3)+((sz>>(fl-3))&7)\n");
            printf("def _fadd(blk,tot):\n global _BM\n _FS[blk]=tot;_FE[blk+tot]=blk;i=_fbin(tot);b=_FB.get(i)\n if b is None:_FB[i]={blk:1}\n else:b[blk]=1\n _BM|=1<<i\n");
            printf("def _fdel(blk,tot):\n global _BM\n del _FS[blk];del _FE[blk+tot];i=_fbin(tot);b=_FB[i];del b[blk]\n if not b:_BM&=~(1<<i)\n");
            printf("def _alloc(n):\n global _BRK,_BM\n tot=((n+15)&~15)+16 if n>0 else 32\n si=(tot>>4)-2 if tot<256 else _fbin(tot+(1<<(tot.bit_length()-4))-1)\n m=_BM>>si\n if m:\n  bi=si+(m&-m).bit_length()-1;b=_FB[bi];blk=b.popitem()[0]\n  if not b:_BM&=~(1<<bi)\n  ftot=_FS.pop(blk);del _FE[blk+ftot];rem=ftot-tot\n  if rem>=32:_fadd(blk+tot,rem);ftot=tot\n  _pq(_M,blk,ftot);return blk+16\n nd=_BRK+tot\n if not _grow(nd):return 0\n blk=_BRK;_pq(_M,blk,tot);_BRK=nd;return blk+16\n");
        }
        printf("def _galloc(n):\n global _BRK\n tot=((n+15)&~15)+16 if n>0 else 32;nd=_BRK+tot\n if not _grow(nd):return 0\n blk=_BRK;_pq(_M,blk,tot);_BRK=nd;return blk+16\n");
        if (u_salloc || u_slot) printf("def _salloc(n,_x=None):\n p=_SP[0];np=p+(((n+15)&~15) if n>0 else 16)\n if np>_STK_END:raise _Exception('stack overflow')\n if np>_len(_M) and not _grow(np):raise _Exception('stack overflow')\n _SP[0]=np\n if n>0:_M[p:p+n]=_bytes(n)\n return p\n");
        printf("def _rb(p):return _Vb[0][p]\n");
        printf("def _wb(p,v):_M[p]=v&255;return v\n");
        printf("def _rB(p):return _M[p]\n");
        printf("def _wB(p,v):_M[p]=v&255;return v\n");
        printf("def _rh(p):return _uh(_M,p)[0]\n");
        printf("def _wh(p,v):_pH(_M,p,v&65535);return v\n");
        printf("def _rH(p):return _uH(_M,p)[0]\n");
        printf("def _wH(p,v):_pH(_M,p,v&65535);return v\n");
        printf("def _ri(p):return _ui(_M,p)[0]\n");
        printf("def _wi(p,v):_pI(_M,p,v&4294967295);return v\n");
        printf("def _rI(p):return _uI(_M,p)[0]\n");
        printf("def _wI(p,v):_pI(_M,p,v&4294967295);return v\n");
        printf("def _rq(p):return _uq(_M,p)[0]\n");
        printf("def _wq(p,v):_pQ(_M,p,v&18446744073709551615);return v\n");
        printf("def _rQ(p):return _uQ(_M,p)[0]\n");
        printf("def _wQ(p,v):_pQ(_M,p,v&18446744073709551615);return v\n");
    }
    if (u_stdout) printf("stdout=1\n");
    if (u_stderr) printf("stderr=2\n");
    if (u_getchar) printf("_IN=b''\n_INLEN=0\n_IPOS=0\n");
    if (u_out) printf("_OUT=_bytearray()\n_LINEBUF=-1\ntry:_OUTBS=_os.fstat(_sys.stdout.fileno()).st_blksize or 8192\nexcept _Exception:_OUTBS=8192\n");
    if (u_fopen || u_fgetc || u_fclose) printf("_FILES=[None]\n");
    if (u_argv) printf("def _init_argv():\n n=_len(_sys.argv);ap=_galloc((n+1)*8)\n for i,a in _enumerate(_sys.argv):bs=_os.fsencode(a)+b'\\x00';sp=_galloc(_len(bs));_M[sp:sp+_len(bs)]=bs;_wq(ap+i*8,sp)\n return n,ap\n_ARGC,_ARGV=_init_argv()\n");
    if (u_str) printf("def _str(b):\n p=_STRS.get(b)\n if p is not None:return p\n buf=b+b'\\x00';n=_len(buf);p=_galloc(n);_M[p:p+n]=buf;_STRS[b]=p;return p\n");
    if (u_slot) printf("def _slot(f,v=0,_s=None):\n p=_salloc(_FMTSZ[f]) if _s is not None else _galloc(_FMTSZ[f])\n if v:\n  if f=='b':_wb(p,v)\n  elif f=='B':_wB(p,v)\n  elif f=='h':_wh(p,v)\n  elif f=='H':_wH(p,v)\n  elif f=='i':_wi(p,v)\n  elif f=='I':_wI(p,v)\n  elif f=='q':_wq(p,v)\n  elif f=='Q':_wQ(p,v)\n  elif f=='f':_wf(p,v)\n  elif f=='d':_wF(p,v)\n return p\n");
    if (u_i8) printf("def _i8(v):return((v&255)^128)-128\n");
    if (u_u32) printf("def _u32(v):return v&4294967295\n");
    if (u_i32) printf("def _i32(v):return((v&4294967295)^2147483648)-2147483648\n");
    if (u_cdiv) printf("def _cdiv(a,b):\n if a>=0 and b>0:return a//b\n q=a//b;return q+1 if q<0 and a%%b else q\n");
    if (u_cmod) printf("def _cmod(a,b):\n if a>=0 and b>0:return a%%b\n r=a%%b;return r-b if r and((a<0)!=(b<0)) else r\n");
    if (u_wu) printf("def _wu(v,m):return v&m\n");
    if (u_ws) printf("def _ws(v,m,s):return((v&m)^s)-s\n");
    if (u_minc) printf("def _minc(r,w,a,d):o=r(a);w(a,o+d);return o\n");
    if (u_minc_u) printf("def _minc_u(r,w,a,d,m):o=r(a);w(a,(o+d)&m);return o\n");
    if (u_minc_s) printf("def _minc_s(r,w,a,d,m,s):o=r(a);w(a,((o+d)&m^s)-s);return o\n");
    if (u_mpre) printf("def _mpre(r,w,a,d):v=r(a)+d;w(a,v);return v\n");
    if (u_mpre_u) printf("def _mpre_u(r,w,a,d,m):v=(r(a)+d)&m;w(a,v);return v\n");
    if (u_mpre_s) printf("def _mpre_s(r,w,a,d,m,s):v=((r(a)+d)&m^s)-s;w(a,v);return v\n");
    if (u_malloc || u_calloc) printf("def _malloc(n,_ln=0):return _alloc(n)\n");
    if (u_calloc) printf("def _calloc(n,s,_ln=0):\n t=n*s;p=_alloc(t)\n if p and t>0:_M[p:p+t]=_bytes(t)\n return p\n");
    if (u_free || u_realloc) printf("def _free(p,_ln=0):\n global _BRK\n if p==0:return\n blk=p-16;tot=_uq(_M,blk)[0];pb=_FE.get(blk)\n if pb is not None:pt=_FS[pb];_fdel(pb,pt);blk=pb;tot+=pt\n nb=blk+tot;nt=_FS.get(nb)\n if nt is not None:_fdel(nb,nt);tot+=nt\n if blk+tot==_BRK:_BRK=blk\n else:_fadd(blk,tot)\n");
    if (u_realloc) printf("def _realloc(p,n,_ln=0):\n global _BRK\n if p==0:return _alloc(n)\n if n<=0:_free(p);return 0\n blk=p-16;otot=_uq(_M,blk)[0];ntot=((n+15)&~15)+16\n if ntot<=otot:\n  rem=otot-ntot\n  if rem>=32:_pq(_M,blk,ntot);_pq(_M,blk+ntot,rem);_free(blk+ntot+16)\n  return p\n end=blk+otot;nt=_FS.get(end)\n if nt is not None and otot+nt>=ntot:\n  _fdel(end,nt);ctot=otot+nt;rem=ctot-ntot\n  if rem>=32:_fadd(blk+ntot,rem);ctot=ntot\n  _pq(_M,blk,ctot);return p\n if end==_BRK:\n  nd=blk+ntot\n  if _grow(nd):_BRK=nd;_pq(_M,blk,ntot);return p\n np=_alloc(n)\n if np==0:return 0\n _M[np:np+otot-16]=_M[p:p+otot-16];_free(p);return np\n");
    if (u_memcpy) printf("def _memcpy(d,s,n):\n if n>0:_M[d:d+n]=_M[s:s+n]\n return d\n");
    if (u_memmove) printf("def _memmove(d,s,n):\n if n>0:_M[d:d+n]=_bytes(_M[s:s+n])\n return d\n");
    if (u_memset) printf("def _memset(d,c,n):\n if n>0:_M[d:d+n]=_bytes([c&255])*n\n return d\n");
    if (u_out) {
        printf("def _flush_out():\n if _OUT:\n  try:_sys.stdout.buffer.write(_OUT);_sys.stdout.buffer.flush()\n  except _BrokenPipeError:\n   del _OUT[:]\n   try:fd=_sys.stdout.fileno();dn=_os.open(_os.devnull,_os.O_WRONLY);_os.dup2(dn,fd);_os.close(dn)\n   except _Exception:pass\n   _sys.exit(141)\n  del _OUT[:]\n");
    }
    if (u_getchar) {
        printf("def _getchar():\n global _IN,_INLEN,_IPOS\n if _IPOS>=_INLEN:\n");
        if (u_out) printf("  if _OUT:_flush_out()\n");
        printf("  b=_sys.stdin.buffer;_IN=b.read1(65536) if _hasattr(b,'read1') else b.read(65536);_INLEN=_len(_IN);_IPOS=0\n  if _INLEN==0:return -1\n c=_IN[_IPOS];_IPOS+=1;return c\n");
    }
    if (u_cstr) printf("def _cstr(p):\n if _isinstance(p,_str_t):return p\n z=_M.find(0,p)\n return _bytes(_M[p:z if z>=0 else _len(_M)]).decode('latin1')\n");
    if (u_atoi) printf("def _atoi(p):\n s=_cstr(p);i=0;n=_len(s)\n while i<n and s[i] in ' \\t\\n\\r':i+=1\n sg=1\n if i<n and s[i]=='-':sg=-1;i+=1\n elif i<n and s[i]=='+':i+=1\n v=0\n while i<n and '0'<=s[i]<='9':v=v*10+_ord(s[i])-48;i+=1\n return sg*v\n");
    if (u_fopen) printf("def ___fopen_r(p):\n z=_M.find(0,p)\n try:f=_open(_bytes(_M[p:z if z>=0 else _len(_M)]),'rb');i=_len(_FILES);_FILES.append(f);return i\n except _OSError:return 0\n");
    if (u_fgetc) printf("def ___fgetc(f):b=_FILES[f].read(1);return b[0] if b else -1\n");
    if (u_fclose) printf("def ___fclose(f):_FILES[f].close();_FILES[f]=None\n");
    if (u_putchar) printf("def _putchar(c):\n b=c&255;_OUT.append(b)\n if(_LINEBUF==1 and b==10)or _len(_OUT)>=_OUTBS:_flush_out()\n return b\n");
    if (u_fmt_c) {
        if (opt_use_libpy) {
            printf("from libpy.stdio import format_c as _crt_format_c\n");
            printf("def _cstr_b(p): return p if _isinstance(p,_bytes) else _cstr(p).encode('latin1')\n");
            printf("def _fmt_c(f,a): return _crt_format_c(f,a,_cstr_b)\n");
        } else {
            emit_crt_stdio_fmt();
        }
    }
    if (u_printf) printf("def _printf(f,*a):\n d=_fmt_c(f,a);_OUT.extend(d)\n if(_LINEBUF==1 and 10 in d)or _len(_OUT)>=_OUTBS:_flush_out()\n return _len(d)\n");
    if (u_fprintf) printf("def _fprintf(s,f,*a):\n d=_fmt_c(f,a)\n if s==2:_flush_out();_sys.stderr.buffer.write(d);_sys.stderr.buffer.flush()\n else:\n  _OUT.extend(d)\n  if(_LINEBUF==1 and 10 in d)or _len(_OUT)>=_OUTBS:_flush_out()\n return _len(d)\n");
    if (u_scanf) printf("def _scanf(f,*a):\n global _IPOS\n if not _isinstance(f,_str_t):f=_cstr(f)\n ai=0;cnt=0;i=0;n=_len(f)\n while i<n:\n  fc=f[i]\n  if fc in ' \\t\\n\\r\\f\\v':\n   while i<n and f[i] in ' \\t\\n\\r\\f\\v':i+=1\n   while 1:\n    ch=_getchar()\n    if ch<0:break\n    if ch not in (32,9,10,13,12,11):_IPOS-=1;break\n   continue\n  if fc!='%%':\n   ch=_getchar()\n   if ch<0:return cnt if cnt>0 else -1\n   if ch!=_ord(fc):_IPOS-=1;return cnt\n   i+=1;continue\n  i+=1\n  if i>=n:break\n  if f[i]=='%%':\n   ch=_getchar()\n   if ch<0:return cnt if cnt>0 else -1\n   if ch!=37:_IPOS-=1;return cnt\n   i+=1;continue\n  sup=0\n  if i<n and f[i]=='*':sup=1;i+=1\n  ws=i\n  while i<n and '0'<=f[i]<='9':i+=1\n  mw=_int(f[ws:i]) if i>ws else 0\n  ls=i\n  while i<n and f[i] in 'hlLzjt':i+=1\n  lm=f[ls:i]\n  if i>=n:break\n  c=f[i];i+=1\n  if c=='c':\n   k=mw if mw>0 else 1;p=0 if sup else a[ai]\n   if not sup:ai+=1\n   g=0\n   while g<k:\n    ch=_getchar()\n    if ch<0:return cnt if cnt>0 else -1\n    if not sup:_wB(p+g,ch)\n    g+=1\n   if not sup:cnt+=1\n   continue\n  while 1:\n   ch=_getchar()\n   if ch<0:return cnt if cnt>0 else -1\n   if ch not in (32,9,10,13,12,11):_IPOS-=1;break\n  if c=='s':\n   p=0 if sup else a[ai]\n   if not sup:ai+=1\n   g=0\n   while mw==0 or g<mw:\n    ch=_getchar()\n    if ch<0:break\n    if ch in (32,9,10,13,12,11):_IPOS-=1;break\n    if not sup:_wB(p+g,ch)\n    g+=1\n   if g==0:return cnt\n   if not sup:_wB(p+g,0);cnt+=1\n   continue\n  if c in 'diuxXo':\n   rem=mw if mw>0 else 1000000;sg=1;ch=_getchar()\n   if ch<0:return cnt if cnt>0 else -1\n   if ch==45 and rem>0:sg=-1;rem-=1;ch=_getchar() if rem>0 else -1\n   elif ch==43 and rem>0:rem-=1;ch=_getchar() if rem>0 else -1\n   base=16 if c in 'xX' else (8 if c=='o' else (0 if c=='i' else 10));val=0;nd=0\n   if ch==48 and (base==0 or base==16):\n    nd=1;rem-=1;ch2=_getchar() if rem>0 else -1\n    if ch2 in (120,88):base=16;rem-=1;ch=_getchar() if rem>0 else -1\n    else:\n     if base==0:base=8\n     ch=ch2\n   elif base==0:base=10\n   while ch>=0 and rem>0:\n    d=ch-48 if 48<=ch<=57 else (ch-87 if 97<=ch<=102 else (ch-55 if 65<=ch<=70 else 99))\n    if d>=base:_IPOS-=1;break\n    val=val*base+d;nd+=1;rem-=1;ch=_getchar() if rem>0 else -1\n   if nd==0:return cnt\n   v=sg*val\n   if not sup:\n    p=a[ai];ai+=1\n    if lm=='hh':_wB(p,v&255) if c in 'uxXo' else _wb(p,((v&255)^128)-128)\n    elif lm=='h':_wH(p,v&65535) if c in 'uxXo' else _wh(p,((v&65535)^32768)-32768)\n    elif lm=='l' or lm=='ll' or lm=='j' or lm=='z' or lm=='t':_wQ(p,v&18446744073709551615) if c in 'uxXo' else _wq(p,((v&18446744073709551615)^9223372036854775808)-9223372036854775808)\n    else:_wI(p,v&4294967295) if c in 'uxXo' else _wi(p,((v&4294967295)^2147483648)-2147483648)\n    cnt+=1\n   continue\n  return cnt\n return cnt\n");
    if (u_exit) printf("def _exit(c):_flush_out();_sys.exit(_int(c))\n");
    if (has_fp) {
        emit_float_runtime();
    }
    return u_out;
}

void print_otcc_help(void) {
    printf("usage: otcc_py [options] [file.c | -] [-o out.py] [-- program args]\n\n");
    printf("Input / output:\n");
    printf("  file.c | -                Input C source file (default or '-': stdin)\n");
    printf("  -o FILE                   Write generated Python to FILE (default: stdout)\n");
    printf("  --run                     Compile and run immediately (pass args after '--')\n");
    printf("  -E                        Preprocess only (not supported in single-pass otcc_py)\n");
    printf("  --src NAME                Source filename for diagnostics when reading stdin\n\n");
    printf("Safety / sanitizer modes (default: fast mode, memory checks OFF):\n");
    printf("  -fsanitize=address        Enable ASan/LSan memory checks (alias: --asan)\n");
    printf("  --asan                    Alias for -fsanitize=address\n");
    printf("  --no-asan                 Disable memory checks (default, compatibility)\n");
    printf("  -ftrapv                   Trap signed integer overflow and invalid shifts (alias: --trap)\n");
    printf("  --trap                    Alias for -ftrapv\n\n");
    printf("Optimization (default: -O0):\n");
    printf("  -O0, -O, -O1, -O2         Optimization level (accepted; single-pass codegen)\n");
    printf("  --no-inline               Disable static-inline expansion\n\n");
    printf("Target & memory options:\n");
    printf("  --float-eval=float|double Floating-point evaluation precision (default: float)\n");
    printf("  -mlong=64                 Size of C 'long' in bits (64 only in otcc_py)\n");
    printf("  --heap=MiB                Fixed heap cap in MiB (default: dynamic with OOM guard)\n");
    printf("  --stack=MiB               Stack size in MiB (default: 8)\n");
    printf("  --mem-reserve=MiB         RAM reserve in MiB before OOM (default: auto)\n\n");
    printf("Preprocessor & diagnostics:\n");
    printf("  -D NAME[=VAL]             Define preprocessor macro (attached or separated)\n");
    printf("  -U NAME                   Undefine preprocessor macro\n");
    printf("  -I DIR                    Add include search directory\n");
    printf("  --pedantic                Strict dialect checks\n");
    printf("  -Werror, --Werror         Treat warnings as errors\n");
    printf("  -Wall                     Accepted for compatibility\n\n");
    printf("Output style & modules:\n");
    printf("  --strip                   Omit _LMAP line-number table\n");
    printf("  --indent=N                Indentation width in spaces (default: 4)\n");
    printf("  --compact                 Compact minified output\n");
    printf("  --line-buffered           Flush stdout on every newline\n");
    printf("  --standalone              Standalone executable Python (default)\n");
    printf("  -c                        Compile module without main (alias: --mod NAME)\n");
    printf("  --mod NAME                Compile named module without main\n");
    printf("  --emit-rt                 Emit shared otcc_rt.py runtime\n");
    printf("  --use-rt                  Import shared otcc_rt.py runtime\n");
    printf("  --use-libpy               Dynamically import shared LibPy runtime\n\n");
    printf("Info:\n");
    printf("  -h, --help                Show this help and exit\n");
    printf("  --version                 Show version and ABI triplet (any-cpython-any-f64)\n");
}

int main(int argc, char **argv) {
    out_mode = 0;
    obj_mode = 0;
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

    opt_no_asan = 1;
    opt_heap_mb = 0;
    opt_stack_mb = 8;
    opt_mem_reserve_mb = -1;
    opt_indent = 4;
    opt_compact = 0;
    opt_float_eval_double = 0;
    has_float = 0;
    inc_stdint = 0; inc_inttypes = 0;
    has_fp = 0;
    has_heap = 0;
    cur_fn_idx = -1;
    out_len = 0;
    n_cg = 0;
    if (argc >= 2 && argv[1][0] == '-' && argv[1][1] == '-' && argv[1][2] == 'e') {
        int ei = 2;
        has_heap = 1;
        while (ei < argc) {
            if (argv[ei][0] == '-' && argv[ei][1] == '-' && argv[ei][2] == 'n') opt_no_asan = 1;
            else if (argv[ei][0] == '-' && argv[ei][1] == '-' && argv[ei][2] == 'a' && argv[ei][3] == 's' && argv[ei][4] == 'a' && argv[ei][5] == 'n' && argv[ei][6] == 0) opt_no_asan = 0;
            else if (argv[ei][0] == '-' && argv[ei][1] == 'f' && argv[ei][2] == 's' && argv[ei][3] == 'a' && argv[ei][4] == 'n' && argv[ei][5] == 'i' && argv[ei][6] == 't' && argv[ei][7] == 'i' && argv[ei][8] == 'z' && argv[ei][9] == 'e' && argv[ei][10] == '=' && argv[ei][11] == 'a') opt_no_asan = 0;
            else if (argv[ei][0] == '-' && argv[ei][1] == '-' && argv[ei][2] == 'h' && argv[ei][3] == 'e' && argv[ei][4] == 'a' && argv[ei][5] == 'p' && argv[ei][6] == '=') {
                int hv = 0; int hk = 7;
                while (argv[ei][hk] >= '0' && argv[ei][hk] <= '9') { hv = hv * 10 + (argv[ei][hk] - '0'); hk++; }
                if (hv >= 1 && argv[ei][hk] == 0) opt_heap_mb = hv;
            }
            else if (argv[ei][0] == '-' && argv[ei][1] == '-' && argv[ei][2] == 's' && argv[ei][3] == 't' && argv[ei][4] == 'a' && argv[ei][5] == 'c' && argv[ei][6] == 'k' && argv[ei][7] == '=') {
                int sv = 0; int sk = 8;
                while (argv[ei][sk] >= '0' && argv[ei][sk] <= '9') { sv = sv * 10 + (argv[ei][sk] - '0'); sk++; }
                if (sv >= 1 && argv[ei][sk] == 0) opt_stack_mb = sv;
            }
            else if (argv[ei][0] == '-' && argv[ei][1] == '-' && argv[ei][2] == 'm' && argv[ei][3] == 'e' && argv[ei][4] == 'm' && argv[ei][5] == '-' && argv[ei][6] == 'r' && argv[ei][7] == 'e' && argv[ei][8] == 's' && argv[ei][9] == 'e' && argv[ei][10] == 'r' && argv[ei][11] == 'v' && argv[ei][12] == 'e' && argv[ei][13] == '=') {
                int rv = 0; int rk = 14;
                if (argv[ei][rk] >= '0' && argv[ei][rk] <= '9') {
                    while (argv[ei][rk] >= '0' && argv[ei][rk] <= '9') { rv = rv * 10 + (argv[ei][rk] - '0'); rk++; }
                    if (argv[ei][rk] == 0) opt_mem_reserve_mb = rv;
                }
            }
            ei++;
        }
        emit_runtime();
        return 0;
    }

    src_cap = 262144;
    src = malloc(src_cap * 4);
    pool_cap = 262144;
    pool = malloc(pool_cap * 4);
    ebuf_cap = 262144;
    ebuf = malloc(ebuf_cap * 4);
    str_cap = 16384;
    str_buf = malloc(str_cap * 4);
    loc_cap = 512;
    loc_name = malloc(loc_cap * 4);
    loc_ptr = malloc(loc_cap * 4);
    loc_bt = malloc(loc_cap * 4);
    loc_arr = malloc(loc_cap * 4);
    loc_parr = malloc(loc_cap * 4);
    loc_dim = malloc(loc_cap * 4);
    loc_pta = malloc(loc_cap * 4);
    loc_esc = malloc(loc_cap * 4);
    loc_py = malloc(loc_cap * 4);
    loc_has_rng = malloc(loc_cap * 4);
    loc_rlo = malloc(loc_cap * 4);
    loc_rhi = malloc(loc_cap * 4);
    ssa_loc_cap = 128;
    ssa_loc_name = malloc(ssa_loc_cap * 4);
    n_ssa_loc = 0;
    seen_loc_cap = 128;
    seen_loc = malloc(seen_loc_cap * 4);
    n_seen_loc = 0;
    loc_uid = 0;
    stat_loc_uid = 0;
    last_decl_stat = 0;
    block_depth = 0;
    sl_cap = 1024; sl_len = 0;
    sl_buf = malloc(sl_cap);
    glb_cap = 512;
    glb_name = malloc(glb_cap * 4);
    glb_hnext = malloc(glb_cap * 4);
    glb_hhead = malloc(4096 * 4);
    fn_hhead = malloc(4096 * 4);
    id_hhead = malloc(4096 * 4);
    { int hi = 0; while (hi < 4096) { glb_hhead[hi] = -1; fn_hhead[hi] = -1; id_hhead[hi] = -1; hi++; } }
    id_cap = 1024; n_id = 0;
    id_hnext = malloc(id_cap * 4);
    id_off = malloc(id_cap * 4);
    id_len = malloc(id_cap * 4);
    id_tok = malloc(id_cap * 4);
    id_mac = malloc(id_cap * 4);
    ca_cap = 512; ca_sp = 0;
    ca_e = malloc(ca_cap * 4); ca_prec = malloc(ca_cap * 4); ca_bt = malloc(ca_cap * 4); ca_ptr = malloc(ca_cap * 4);
    ca_c = malloc(ca_cap * 4); ca_cv = malloc(ca_cap * 4); ca_hr = malloc(ca_cap * 4);
    ca_rlo = malloc(ca_cap * 4); ca_rhi = malloc(ca_cap * 4); ca_nn = malloc(ca_cap * 4); ca_var = malloc(ca_cap * 4);
    scan_hhead = malloc(256 * 4);
    { int hi = 0; while (hi < 256) { scan_hhead[hi] = -1; hi++; } }
    ch_cls = malloc(256 * 4);
    {
        int ci = 0;
        while (ci < 256) {
            if (ci == ' ' || ci == 9 || ci == 10 || ci == 13) ch_cls[ci] = 1;
            else if (ci >= '0' && ci <= '9') ch_cls[ci] = 2;
            else if ((ci >= 'a' && ci <= 'z') || (ci >= 'A' && ci <= 'Z') || ci == '_') ch_cls[ci] = 3;
            else ch_cls[ci] = 0;
            ci++;
        }
    }
    glb_ptr = malloc(glb_cap * 4);
    glb_bt = malloc(glb_cap * 4);
    glb_arr = malloc(glb_cap * 4);
    glb_parr = malloc(glb_cap * 4);
    glb_dim = malloc(glb_cap * 4);
    glb_pta = malloc(glb_cap * 4);
    glb_file = malloc(glb_cap * 4);
    glb_line = malloc(glb_cap * 4);
    glb_stat = malloc(glb_cap * 4);
    glb_written = malloc(glb_cap * 4);
    glb_esc = malloc(glb_cap * 4);
    gesc_cap = 64; n_gesc = 0;
    gesc_name = malloc(gesc_cap * 4);
    fn_cap = 512;
    fn_name = malloc(fn_cap * 4);
    fn_hnext = malloc(fn_cap * 4);
    fn_ret = malloc(fn_cap * 4);
    fn_ret_bt = malloc(fn_cap * 4);
    fn_def = malloc(fn_cap * 4);
    fn_file = malloc(fn_cap * 4);
    fn_line = malloc(fn_cap * 4);
    fn_stat = malloc(fn_cap * 4);
    fn_called = malloc(fn_cap * 4);
    fn_cfile = malloc(fn_cap * 4);
    fn_cline = malloc(fn_cap * 4);
    fn_is_inl = malloc(fn_cap * 4);
    fn_inl_pos = malloc(fn_cap * 4);
    fn_inl_end = malloc(fn_cap * 4);
    fn_inl_np = malloc(fn_cap * 4);
    fn_inl_pbase = malloc(fn_cap * 4);
    fn_inl_busy = malloc(fn_cap * 4);
    fn_has_rng = malloc(fn_cap * 4);
    fn_rlo = malloc(fn_cap * 4);
    fn_rhi = malloc(fn_cap * 4);
    fn_is_empty = malloc(fn_cap * 4);
    f32_lit_cap = 64; n_f32_lit = 0;
    f32_lit_off = malloc(f32_lit_cap * 4);
    td_cap = 128; n_td = 0;
    td_name = malloc(td_cap * 4);
    td_bt = malloc(td_cap * 4);
    td_ptr = malloc(td_cap * 4);
    td_dim = malloc(td_cap * 4);
    td_pta = malloc(td_cap * 4);
    last_td_ptr = 0;
    last_td_dim = 0;
    last_td_pta = 0;
    dim_cap = 256;
    dim_len = malloc(dim_cap * 4);
    dim_stride = malloc(dim_cap * 4);
    dim_next = malloc(dim_cap * 4);
    dim_len[0] = 0; dim_stride[0] = 1; dim_next[0] = 0;
    n_dim = 1;
    iv_cap = 256; iv_len = 0;
    iv_buf = malloc(iv_cap * 4);
    stmt_elided = 0;
    esc_cap = 128;
    opt_no_inline = 0;
    inl_cap = 1024;
    inl_tok = malloc(inl_cap * 4);
    inl_num = malloc(inl_cap * 4);
    inl_id = malloc(inl_cap * 4);
    inl_uns = malloc(inl_cap * 4);
    inl_nstr = malloc(inl_cap * 4);
    inl_line = malloc(inl_cap * 4);
    inl_len = 0;
    inl_pcap = 128;
    inl_pname = malloc(inl_pcap * 4);
    inl_pptr = malloc(inl_pcap * 4);
    inl_pbt = malloc(inl_pcap * 4);
    inl_pdim = malloc(inl_pcap * 4);
    inl_ppta = malloc(inl_pcap * 4);
    inl_plen = 0;
    inl_sp = 0;
    inl_pos_st = malloc(16 * 4);
    inl_end_st = malloc(16 * 4);
    inl_sbase_st = malloc(16 * 4);
    inl_np_st = malloc(16 * 4);
    inl_uid = 0;
    sub_cap = 128;
    sub_name = malloc(sub_cap * 4);
    sub_ebuf = malloc(sub_cap * 4);
    sub_first = malloc(sub_cap * 4);
    sub_prec = malloc(sub_cap * 4);
    sub_bt = malloc(sub_cap * 4);
    sub_ptr = malloc(sub_cap * 4);
    sub_dim = malloc(sub_cap * 4);
    sub_pta = malloc(sub_cap * 4);
    sub_nn = malloc(sub_cap * 4);
    sub_c = malloc(sub_cap * 4);
    sub_cv = malloc(sub_cap * 4);
    sub_hr = malloc(sub_cap * 4);
    sub_rlo = malloc(sub_cap * 4);
    sub_rhi = malloc(sub_cap * 4);
    sub_len = 0;
    esc_name = malloc(esc_cap * 4);
    n_esc = 0;
    nn_loc_cap = 128;
    nn_loc_name = malloc(nn_loc_cap * 4);
    n_nn_loc = 0;
    mac_cap = 512;
    mac_name = malloc(mac_cap * 4);
    mac_body = malloc(mac_cap * 4);
    mac_blen = malloc(mac_cap * 4);
    mac_def = malloc(mac_cap * 4);
    mac_busy = malloc(mac_cap * 4);
    n_mac = 0;
    pp_active = malloc(64 * 4);
    pp_taken = malloc(64 * 4);
    pp_sp = 0;
    cur_in_pool = 0;
    cur_mac = -1;
    in_is_pool = malloc(32 * 4);
    in_pos = malloc(32 * 4);
    in_end = malloc(32 * 4);
    in_mac = malloc(32 * 4);
    in_sp = 0;
    ft_mode = 0;
    ft_cap = 65536;
    ft_tok = malloc(ft_cap * 4);
    ft_num = malloc(ft_cap * 4);
    ft_id = malloc(ft_cap * 4);
    ft_uns = malloc(ft_cap * 4);
    ft_nstr = malloc(ft_cap * 4);
    ft_line = malloc(ft_cap * 4);
    ft_scap = 131072;
    ft_sbuf = malloc(ft_scap * 4);
    n_ft = 0;
    ft_pos = 0;
    ft_slen = 0;
    if_exp_buf = 0;
    if_exp_len = 0;
    if_exp_cap = 0;
    ext_cap = 256;
    ext_name = malloc(ext_cap * 4);
    ext_mod = malloc(ext_cap * 4);
    ext_ptr = malloc(ext_cap * 4);
    ext_bt = malloc(ext_cap * 4);
    n_ext = 0;
    imp_mod = malloc(64 * 4);
    n_imp = 0;
    lmap_cap = 32768;
    lmap_py = malloc(lmap_cap * 4);
    lmap_c = malloc(lmap_cap * 4);
    n_lmap = 0;
    inc_dirs = malloc(64 * 4);
    n_inc = 0;
    eu_calls = malloc(128 * 4);
    eu_mod = malloc(128 * 4);
    eu_read = malloc(128 * 4);
    sw_st = malloc(64 * 4);
    sw_has_c = malloc(64 * 4);
    sw_sp = 0;
    sw_inner_loop = 0;
    sw_uid = 0;
    eu_reset();

    /* Predefined dialect macros & built-in types (user definitions override) */
    def_mac_cstr("__OTCC_PY__", "9");
    def_mac_cstr("__OTCC_PY_VERSION__", "910");
    def_mac_cstr("EOF", "-1");
    def_mac_cstr("BITINT_MAXWIDTH", "64");
    def_mac_cstr("NULL", "((void *)0)");
    add_td_cstr("size_t", 2064);
    add_td_cstr("ptrdiff_t", 1064);

    int arg_src_idx = -1;
    int arg_file_idx = -1;
    int n_files = 0;
    int arg_mod_idx = -1;
    int arg_out_idx = -1;
    int arg_out_off = 0;
    int opt_run = 0;
    int run_argv_idx = -1;
    int ai = 1;
    while (ai < argc) {
        if (argv[ai][0] == '-' && argv[ai][1] == '-' && argv[ai][2] == 0) {
            run_argv_idx = ai + 1;
            break;
        }
        if (argv[ai][0] == '-' && argv[ai][1] == '-') {
            if (argv[ai][2] == 'h' && argv[ai][3] == 'e' && argv[ai][4] == 'l' && argv[ai][5] == 'p' && argv[ai][6] == 0) {
                print_otcc_help();
                return 0;
            } else if (argv[ai][2] == 'v' && argv[ai][3] == 'e' && argv[ai][4] == 'r' && argv[ai][5] == 's' && argv[ai][6] == 'i' && argv[ai][7] == 'o' && argv[ai][8] == 'n' && argv[ai][9] == 0) {
                printf("otcc_py 9.10 (ABI: any-cpython-any-f64)\n");
                return 0;
            } else if (argv[ai][2] == 'r' && argv[ai][3] == 'u' && argv[ai][4] == 'n' && argv[ai][5] == 0) {
                opt_run = 1;
            } else if (argv[ai][2] == 'o' && argv[ai][3] == 'b' && argv[ai][4] == 'j' && argv[ai][5] == 0) {
                out_mode = 1;
                obj_mode = 1;
            } else if (argv[ai][2] == 'm' && argv[ai][3] == 'o') {
                out_mode = 1;
                if (ai + 1 < argc) { ai++; arg_mod_idx = ai; }
            } else if (argv[ai][2] == 'm' && argv[ai][3] == 'e' && argv[ai][4] == 'm' && argv[ai][5] == '-' && argv[ai][6] == 'r' && argv[ai][7] == 'e' && argv[ai][8] == 's' && argv[ai][9] == 'e' && argv[ai][10] == 'r' && argv[ai][11] == 'v' && argv[ai][12] == 'e' && argv[ai][13] == '=') {
                int rv = 0;
                int rk = 14;
                if (argv[ai][rk] < '0' || argv[ai][rk] > '9') {
                    fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", argv[ai]);
                    return 2;
                }
                while (argv[ai][rk] >= '0' && argv[ai][rk] <= '9') {
                    rv = rv * 10 + (argv[ai][rk] - '0');
                    rk++;
                }
                if (argv[ai][rk] != 0) {
                    fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", argv[ai]);
                    return 2;
                }
                opt_mem_reserve_mb = rv;
            } else if (argv[ai][2] == 'u' && argv[ai][3] == 's' && argv[ai][4] == 'e' && argv[ai][5] == '-' && argv[ai][6] == 'l') {
                opt_use_libpy = 1;
            } else if (argv[ai][2] == 'u') {
                out_mode = 2;
            } else if (argv[ai][2] == 's' && argv[ai][3] == 'r') {
                if (ai + 1 < argc) { ai++; arg_src_idx = ai; }
            } else if (argv[ai][2] == 's' && argv[ai][3] == 't' && argv[ai][4] == 'r') {
                opt_strip = 1;
            } else if (argv[ai][2] == 's' && argv[ai][3] == 't' && argv[ai][4] == 'a' && argv[ai][5] == 'n' && argv[ai][6] == 'd' && argv[ai][7] == 'a' && argv[ai][8] == 'l' && argv[ai][9] == 'o' && argv[ai][10] == 'n' && argv[ai][11] == 'e' && argv[ai][12] == 0) {
                /* default standalone mode */
            } else if (argv[ai][2] == 't' && argv[ai][3] == 'r' && argv[ai][4] == 'a' && argv[ai][5] == 'p' && argv[ai][6] == 0) {
                opt_trap = 1;
            } else if (argv[ai][2] == 'W') {
                opt_werror = 1;
            } else if (argv[ai][2] == 'p') {
                opt_pedantic = 1;
            } else if (argv[ai][2] == 'l') {
                opt_linebuf = 1;   /* --line-buffered: stdout flushed at each newline */
            } else if (argv[ai][2] == 'c' && argv[ai][3] == 'o') {
                opt_compact = 1;
            } else if (argv[ai][2] == 'a' && argv[ai][3] == 's' && argv[ai][4] == 'a' && argv[ai][5] == 'n' && argv[ai][6] == 0) {
                opt_no_asan = 0;
            } else if (argv[ai][2] == 'n' && argv[ai][3] == 'o' && argv[ai][4] == '-' && argv[ai][5] == 'a') {
                opt_no_asan = 1;
            } else if (argv[ai][2] == 'n' && argv[ai][3] == 'o' && argv[ai][4] == '-' && argv[ai][5] == 'i') {
                opt_no_inline = 1;
            } else if (argv[ai][2] == 'f' && argv[ai][3] == 'l' && argv[ai][4] == 'o' && argv[ai][5] == 'a' && argv[ai][6] == 't' && argv[ai][7] == '-' && argv[ai][8] == 'e' && argv[ai][9] == 'v' && argv[ai][10] == 'a' && argv[ai][11] == 'l' && argv[ai][12] == '=') {
                if (argv[ai][13] == 'd' && argv[ai][14] == 'o' && argv[ai][15] == 'u' && argv[ai][16] == 'b' && argv[ai][17] == 'l' && argv[ai][18] == 'e' && argv[ai][19] == 0) {
                    opt_float_eval_double = 1;
                } else if (argv[ai][13] == 'f' && argv[ai][14] == 'l' && argv[ai][15] == 'o' && argv[ai][16] == 'a' && argv[ai][17] == 't' && argv[ai][18] == 0) {
                    opt_float_eval_double = 0;
                } else {
                    fprintf(stderr, "error: invalid --float-eval value '%s' (expected float or double)\n", argv[ai]);
                    return 2;
                }
            } else if (argv[ai][2] == 'h' && argv[ai][3] == 'e' && argv[ai][4] == 'a' && argv[ai][5] == 'p' && argv[ai][6] == '=') {
                int hv = 0;
                int hk = 7;
                if (argv[ai][hk] < '0' || argv[ai][hk] > '9') {
                    fprintf(stderr, "error: invalid --heap value '%s'\n", argv[ai]);
                    return 2;
                }
                while (argv[ai][hk] >= '0' && argv[ai][hk] <= '9') {
                    hv = hv * 10 + (argv[ai][hk] - '0');
                    hk++;
                }
                if (argv[ai][hk] != 0 || hv < 1) {
                    fprintf(stderr, "error: --heap must be >= 1\n");
                    return 2;
                }
                opt_heap_mb = hv;
            } else if (argv[ai][2] == 's' && argv[ai][3] == 't' && argv[ai][4] == 'a' && argv[ai][5] == 'c' && argv[ai][6] == 'k' && argv[ai][7] == '=') {
                int sv = 0;
                int sk = 8;
                if (argv[ai][sk] < '0' || argv[ai][sk] > '9') {
                    fprintf(stderr, "error: invalid --stack value '%s'\n", argv[ai]);
                    return 2;
                }
                while (argv[ai][sk] >= '0' && argv[ai][sk] <= '9') {
                    sv = sv * 10 + (argv[ai][sk] - '0');
                    sk++;
                }
                if (argv[ai][sk] != 0 || sv < 1) {
                    fprintf(stderr, "error: --stack must be >= 1\n");
                    return 2;
                }
                opt_stack_mb = sv;
            } else if (argv[ai][2] == 'i' && argv[ai][3] == 'n' && argv[ai][4] == 'd' && argv[ai][5] == 'e' && argv[ai][6] == 'n' && argv[ai][7] == 't' && argv[ai][8] == '=') {
                int iv = 0;
                int k = 9;
                if (argv[ai][k] < '0' || argv[ai][k] > '9') {
                    fprintf(stderr, "error: invalid --indent value '%s'\n", argv[ai]);
                    return 2;
                }
                while (argv[ai][k] >= '0' && argv[ai][k] <= '9') {
                    iv = iv * 10 + (argv[ai][k] - '0');
                    k++;
                }
                if (argv[ai][k] != 0 || iv < 1) {
                    fprintf(stderr, "error: --indent must be >= 1\n");
                    return 2;
                }
                opt_indent = iv;
            } else {
                fprintf(stderr, "otcc_py: error: unknown option '%s' (try --help)\n", argv[ai]);
                return 2;
            }
        } else if (argv[ai][0] == '-' && argv[ai][1] == 0) {
            /* '-' means stdin */
            n_files++;
            if (n_files > 1) {
                fprintf(stderr, "otcc_py: error: multiple input files are not yet supported\n");
                return 1;
            }
            arg_file_idx = -1;
        } else if (argv[ai][0] == '-' && argv[ai][1] != 0) {
            int opt = argv[ai][1];
            if (opt == 'h' && argv[ai][2] == 0) {
                print_otcc_help();
                return 0;
            } else if (opt == 'c' && argv[ai][2] == 0) {
                out_mode = 1;
            } else if (opt == 'E' && argv[ai][2] == 0) {
                fprintf(stderr, "otcc_py: error: -E (preprocess-only) is not supported in single-pass otcc_py\n");
                return 1;
            } else if (opt == 'o') {
                if (argv[ai][2] == 0) {
                    if (ai + 1 >= argc) {
                        fprintf(stderr, "otcc_py: error: missing argument after '-o' (try --help)\n");
                        return 2;
                    }
                    ai++;
                    arg_out_idx = ai;
                    arg_out_off = 0;
                } else {
                    arg_out_idx = ai;
                    arg_out_off = 2;
                }
            } else if (opt == 'O' && (argv[ai][2] == 0 || ((argv[ai][2] == '0' || argv[ai][2] == '1' || argv[ai][2] == '2') && argv[ai][3] == 0))) {
                /* -O, -O0, -O1, -O2 accepted */
            } else if (opt == 'W' && argv[ai][2] == 'a' && argv[ai][3] == 'l' && argv[ai][4] == 'l' && argv[ai][5] == 0) {
                /* -Wall accepted */
            } else if (opt == 'W' && argv[ai][2] == 'e' && argv[ai][3] == 'r' && argv[ai][4] == 'r' && argv[ai][5] == 'o' && argv[ai][6] == 'r' && argv[ai][7] == 0) {
                opt_werror = 1;
            } else if (opt == 'f' && argv[ai][2] == 't' && argv[ai][3] == 'r' && argv[ai][4] == 'a' && argv[ai][5] == 'p' && argv[ai][6] == 'v' && argv[ai][7] == 0) {
                opt_trap = 1;
            } else if (opt == 'f' && argv[ai][2] == 's' && argv[ai][3] == 'a' && argv[ai][4] == 'n' && argv[ai][5] == 'i' && argv[ai][6] == 't' && argv[ai][7] == 'i' && argv[ai][8] == 'z' && argv[ai][9] == 'e' && argv[ai][10] == '=' && argv[ai][11] == 'a' && argv[ai][12] == 'd' && argv[ai][13] == 'd' && argv[ai][14] == 'r' && argv[ai][15] == 'e' && argv[ai][16] == 's' && argv[ai][17] == 's' && argv[ai][18] == 0) {
                opt_no_asan = 0;
            } else if (opt == 'm' && argv[ai][2] == 'l' && argv[ai][3] == 'o' && argv[ai][4] == 'n' && argv[ai][5] == 'g' && argv[ai][6] == '=') {
                if (argv[ai][7] == '6' && argv[ai][8] == '4' && argv[ai][9] == 0) {
                    /* LP64 supported */
                } else if (argv[ai][7] == '3' && argv[ai][8] == '2' && argv[ai][9] == 0) {
                    fprintf(stderr, "otcc_py: error: -mlong=32 is not supported in otcc_py (LP64 only)\n");
                    return 1;
                } else {
                    fprintf(stderr, "otcc_py: error: invalid -mlong value '%s' (expected 32 or 64)\n", argv[ai]);
                    return 2;
                }
            } else if (opt == 'D' || opt == 'U' || opt == 'I') {
                int arg_i = ai;
                int off = 2;
                if (argv[ai][2] == 0) {
                    if (ai + 1 >= argc) {
                        fprintf(stderr, "error: missing argument after '-%c'\n", opt);
                        return 2;
                    }
                    ai++;
                    arg_i = ai;
                    off = 0;
                }
                if (opt == 'I') {
                    if (n_inc >= 64) {
                        fprintf(stderr, "error: too many -I include directories (limit 64)\n");
                        return 1;
                    }
                    int ds = pool_len;
                    while (argv[arg_i][off] != 0) pool_push(argv[arg_i][off++] & 255);
                    pool_push(0);
                    inc_dirs[n_inc++] = ds;
                } else if (opt == 'U') {
                    int ns = pool_len;
                    while (argv[arg_i][off] != 0) pool_push(argv[arg_i][off++]);
                    pool_push(0);
                    undef_mac(ns);
                } else {
                    int ns = pool_len;
                    int nlen = 0;
                    int bad_name = 0;
                    while (argv[arg_i][off] != 0 && argv[arg_i][off] != '=') {
                        int ch = argv[arg_i][off] & 255;
                        if (nlen == 0 && !is_alpha(ch)) bad_name = 1;
                        if (nlen > 0 && !is_alpha(ch) && !is_digit(ch)) bad_name = 1;
                        pool_push(ch);
                        nlen++;
                        off++;
                    }
                    pool_push(0);
                    if (nlen == 0 || bad_name) {
                        fprintf(stderr, "error: invalid -D macro name '%s'\n", argv[arg_i]);
                        return 1;
                    }
                    int bs = pool_len;
                    int bl = 0;
                    if (argv[arg_i][off] == '=') {
                        off++;
                        while (argv[arg_i][off] != 0) {
                            pool_push(argv[arg_i][off] & 255);
                            bl++;
                            off++;
                        }
                    } else {
                        pool_push('1');
                        bl = 1;
                    }
                    pool_push(0);
                    def_mac_text(ns, bs, bl);
                }
            } else {
                fprintf(stderr, "otcc_py: error: unknown option '%s' (try --help)\n", argv[ai]);
                return 2;
            }
        } else {
            n_files++;
            if (n_files > 1) {
                fprintf(stderr, "otcc_py: error: multiple input files are not yet supported\n");
                return 1;
            }
            arg_file_idx = ai;
        }
        ai++;
    }

    if (arg_mod_idx >= 0) {
        self_mod = pool_len;
        int k = 0;
        while (argv[arg_mod_idx][k] != 0) {
            pool_push(argv[arg_mod_idx][k++]);
        }
        pool_push(0);
    } else if (out_mode == 1 && arg_file_idx >= 0) {
        self_mod = pool_len;
        int k = 0;
        int last_sl = -1;
        int last_dot = -1;
        while (argv[arg_file_idx][k] != 0) {
            if (argv[arg_file_idx][k] == '/') last_sl = k;
            k++;
        }
        int start = last_sl + 1;
        int j = start;
        while (j < k) {
            if (argv[arg_file_idx][j] == '.') last_dot = j;
            j++;
        }
        int end = (last_dot > start) ? last_dot : k;
        j = start;
        while (j < end) pool_push(argv[arg_file_idx][j++]);
        pool_push(0);
    }

    /* Set cur_file from --src, positional file, --mod <name>.c, or <stdin> */
    cur_file = pool_len;
    if (arg_src_idx >= 0) {
        int k = 0;
        while (argv[arg_src_idx][k] != 0) pool_push(argv[arg_src_idx][k++]);
        pool_push(0);
    } else if (arg_file_idx >= 0) {
        int k = 0;
        while (argv[arg_file_idx][k] != 0) pool_push(argv[arg_file_idx][k++]);
        pool_push(0);
    } else if (self_mod >= 0) {
        int k = self_mod;
        while (pool[k] != 0) pool_push(pool[k++]);
        pool_push('.'); pool_push('c'); pool_push(0);
    } else {
        pool_push('<'); pool_push('s'); pool_push('t');
        pool_push('d'); pool_push('i'); pool_push('n');
        pool_push('>'); pool_push(0);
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
            if (src_len >= src_cap) { src_cap = src_cap * 2; src = grow_i32(src, src_len, src_cap); }
            src[src_len++] = ch;
        }
        __fclose(fp);
    } else {
        while (1) {
            int ch = getchar();
            if (ch < 0) break;
            if (src_len >= src_cap) { src_cap = src_cap * 2; src = grow_i32(src, src_len, src_cap); }
            src[src_len++] = ch;
        }
    }
    src_pos = 0;
    src_line = 1;
    if (src_len >= 3 && src[0] == 239 && src[1] == 187 && src[2] == 191) {
        src_pos = 3;
    }

    if (opt_run) {
        if (!__run_bg()) {
            fprintf(stderr, "otcc_py: error: cannot create temporary file for --run\n");
            return 1;
        }
    } else if (arg_out_idx >= 0) {
        if (!__out_to((unsigned char *)(argv[arg_out_idx] + arg_out_off))) {
            fprintf(stderr, "otcc_py: error: cannot open output file '%s'\n", argv[arg_out_idx] + arg_out_off);
            return 1;
        }
    }

    if (opt_compact) {
        opt_strip = 1;
        opt_no_asan = 1;
        opt_trap = 0;
        opt_no_asan = 1;
        opt_indent = 1;
        out_cap = 1048576;
        out_buf = malloc(out_cap);
        fn_out_s = malloc(fn_cap * 4);
        fn_out_e = malloc(fn_cap * 4);
        fn_live = malloc(fn_cap * 4);
        cg_cap = 8192;
        cg_from = malloc(cg_cap * 4);
        cg_to = malloc(cg_cap * 4);
        int ci = 0;
        while (ci < fn_cap) { fn_out_s[ci] = -1; fn_out_e[ci] = -1; fn_live[ci] = 0; ci++; }
    } else {
        prescan_float_usage();
        if (out_mode == 0) {
            emit_runtime();
        } else {
            printf("#!/usr/bin/env python3\n");
            printf("import sys as _sys\n");
            printf("from otcc_rt import *\n");
            printf("if _ASAN != %d:\n", opt_no_asan ? 0 : 1);
            printf("    raise _RuntimeError('otcc_rt.py ASan mode mismatch; rebuild otcc_rt.py with matching --asan')\n\n");
        }
        if (has_fp) emit_float_runtime();
        printf("_CFILE = '");
        print_pool(cur_file);
        printf("'\n");
        printf("_LBASE = _sys._getframe().f_lineno\n");
    }
    out_line = 0;
    n_lmap = 0;

    prescan_addr_of();
    next_tok();
    parse_program();

    /* Check for declared-but-undefined functions that were called (not in -c / --obj / --mod) */
    int fi = 0;
    if (out_mode != 1) {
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
    }

    if ((out_mode == 0 || out_mode == 2) && err_count == 0) {
        int has_main = 0;
        fi = 0;
        while (fi < n_fn) {
            if (fn_def[fi] == 1 && pool_eq_lit(fn_name[fi], 'm', 'a', 'i', 'n', 0, 0, 0, 0)) { has_main = 1; break; }
            fi++;
        }
        if (!has_main) {
            err_str(cur_file);
            fprintf(stderr, ": error: undefined reference to 'main'\n");
            err_count++;
        }
    }

    if (err_count == 0) {
        if (opt_compact) {
            compute_fn_live();
            int c_uout = 0;
            if (out_mode == 0) {
                c_uout = emit_compact_runtime();
            } else {
                printf("#!/usr/bin/env python3\nimport sys as _sys\nfrom otcc_rt import *\n");
                c_uout = 1;
            }
            dump_live_obuf();
            if (out_mode == 1) {
                int saved_c = opt_compact;
                opt_compact = 0;
                printf("_EXPORTS=_frozenset([");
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
                printf("_IMPORTS=_frozenset([");
                int first_im = 1;
                fi = 0;
                while (fi < n_fn) {
                    if (fn_def[fi] == 0) {
                        if (!first_im) putchar(',');
                        putchar('\''); print_py_ident(fn_name[fi]); putchar('\'');
                        first_im = 0;
                    }
                    fi++;
                }
                int ei = 0;
                while (ei < n_ext) {
                    if (ext_mod[ei] < 0 && find_glb(ext_name[ei]) < 0) {
                        if (!first_im) putchar(',');
                        putchar('\''); print_py_ident(ext_name[ei]); putchar('\'');
                        first_im = 0;
                    }
                    ei++;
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
                        else printf(" _LINEBUF=1 if _hasattr(_sys.stdout,'isatty') and _sys.stdout.isatty() else 0\n");
                    }
                    printf(" try:\n");
                    if (main_nparams == 2) printf("  _r=main(_ARGC,_ARGV)\n");
                    else printf("  _r=main()\n");
                    if (c_uout) printf(" except _KeyboardInterrupt:\n  if _LINEBUF==1:_flush_out()\n  _sys.exit(130)\n _flush_out()\n");
                    else printf(" except _KeyboardInterrupt:_sys.exit(130)\n");
                    printf(" if _isinstance(_r,_int) and _r:_sys.exit(_r)\n");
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
                printf("_EXPORTS = _frozenset([");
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
                printf("_IMPORTS = _frozenset([");
                int first_im = 1;
                fi = 0;
                while (fi < n_fn) {
                    if (fn_def[fi] == 0) {
                        if (!first_im) putchar(',');
                        putchar('\''); print_py_ident(fn_name[fi]); putchar('\'');
                        first_im = 0;
                    }
                    fi++;
                }
                int ei = 0;
                while (ei < n_ext) {
                    if (ext_mod[ei] < 0 && find_glb(ext_name[ei]) < 0) {
                        if (!first_im) putchar(',');
                        putchar('\''); print_py_ident(ext_name[ei]); putchar('\'');
                        first_im = 0;
                    }
                    ei++;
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
    if (dead_ready) { free(dead_to); dead_ready = 0; }
    if (opt_compact) { free(out_buf); free(fn_out_s); free(fn_out_e); free(fn_live); free(cg_from); free(cg_to); }
    free(src); free(pool); free(ebuf); free(str_buf);
    free(loc_name); free(loc_ptr); free(loc_bt); free(loc_arr); free(loc_parr); free(loc_dim); free(loc_pta); free(loc_esc); free(loc_py);
    free(loc_has_rng); free(loc_rlo); free(loc_rhi); free(ssa_loc_name); free(seen_loc);
    free(glb_name); free(glb_hnext); free(glb_hhead); free(fn_hhead);
    free(id_hhead); free(id_hnext); free(id_off); free(id_len); free(id_tok); free(id_mac); free(ch_cls); free(scan_hhead);
    free(ca_e); free(ca_prec); free(ca_bt); free(ca_ptr); free(ca_c); free(ca_cv); free(ca_hr); free(ca_rlo); free(ca_rhi); free(ca_nn); free(ca_var);
    free(sl_buf); free(glb_ptr); free(glb_bt); free(glb_arr); free(glb_parr); free(glb_dim); free(glb_pta); free(glb_file); free(glb_line); free(glb_stat); free(glb_written); free(glb_esc); free(gesc_name);
    free(sw_st); free(sw_has_c);
    free(fn_name); free(fn_hnext); free(fn_ret); free(fn_ret_bt); free(fn_def); free(fn_file); free(fn_line); free(fn_stat);
    free(fn_called); free(fn_cfile); free(fn_cline);
    free(fn_is_inl); free(fn_inl_pos); free(fn_inl_end); free(fn_inl_np); free(fn_inl_pbase); free(fn_inl_busy);
    free(fn_has_rng); free(fn_rlo); free(fn_rhi); free(fn_is_empty);
    free(f32_lit_off);
    free(td_name); free(td_bt); free(td_ptr); free(td_dim); free(td_pta);
    free(dim_len); free(dim_stride); free(dim_next); free(iv_buf);
    free(inl_tok); free(inl_num); free(inl_id); free(inl_uns); free(inl_nstr); free(inl_line);
    free(inl_pname); free(inl_pptr); free(inl_pbt); free(inl_pdim); free(inl_ppta);
    free(inl_pos_st); free(inl_end_st); free(inl_sbase_st); free(inl_np_st);
    free(sub_name); free(sub_ebuf); free(sub_first); free(sub_prec); free(sub_bt); free(sub_ptr); free(sub_dim); free(sub_pta); free(sub_nn); free(sub_c); free(sub_cv); free(sub_hr); free(sub_rlo); free(sub_rhi);
    free(esc_name); free(nn_loc_name);
    free(mac_name); free(mac_body); free(mac_blen); free(mac_def); free(mac_busy);
    free(pp_active); free(pp_taken);
    free(in_is_pool); free(in_pos); free(in_end); free(in_mac);
    free(ft_tok); free(ft_num); free(ft_id); free(ft_uns); free(ft_nstr); free(ft_line); free(ft_sbuf);
    free(ext_name); free(ext_mod); free(ext_ptr); free(ext_bt); free(imp_mod);
    free(lmap_py); free(lmap_c); free(inc_dirs); free(eu_calls); free(eu_mod); free(eu_read);
    if (opt_run) {
        return __run_go(argc, argv, run_argv_idx, err_count == 0 ? 1 : 0);
    }
    if (err_count > 0) return 1;
    return 0;
}
