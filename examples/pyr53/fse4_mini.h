/* fse4_mini.h - Self-contained scalar FSE4 + reverse bitstream (bit-exact with third_party/fse) */

int fse_bwv(int v);
int fse_opt_tl(int max_tl, int src_size, int max_sym);
int fse_norm_count(short *norm, int tl, int *cnt, int total, int max_sym);
int fse_write_ncount(unsigned char *dst, int dst_cap, short *norm, int max_sym, int tl);
int fse_read_ncount(short *norm, int *max_sym_out, int *tl_out, unsigned char *src, int src_len);
int fse_build_ctable(unsigned short *st_tab, int *sym_dfs, int *sym_dnb, short *norm, int max_sym, int tl);
int fse_build_dtable(int *T, short *norm, int max_sym, int tl, int do_unzz);

/* Reverse LSB-first bitstream writer (exact BIT_CStream layout) */
void bc_init(unsigned char *buf);
void bc_add(int val, int nb);
int bc_close();

/* Reverse bitstream reader (exact BIT_DStream layout) */
int bd_init(unsigned char *buf, int slen);
int bd_read(int nb);
