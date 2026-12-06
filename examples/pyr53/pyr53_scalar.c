/*
 * pyr53_scalar.c - Portable scalar pyr53 (.p53 v1) codec for otcc_py v6 & gcc -O2.
 *
 * Modular build (shared otcc_rt.py + ASan/LSan):
 *   python3 otcc_py.py --emit-rt             > otcc_rt.py
 *   python3 otcc_py.py --mod fse4_mini       < fse4_mini.c    > fse4_mini.py
 *   python3 otcc_py.py --mod xf16_scalar     < xf16_scalar.c  > xf16_scalar.py
 *   python3 otcc_py.py --use-rt              < pyr53_scalar.c > pyr53_scalar.py
 *
 * CLI (stdin -> stdout):
 *   Auto-detects "P6"/"P5" (encode -> .p53 v1) or "P53\x01"/"P53G" (decode -> PPM/PGM).
 *   -a <bits> : partial decode stopping at pyramid level with area >= 2^bits (bits >= 12; 12 = LL ~64x64)
 *   -s        : strong detail mode (tableLog <= 12)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "fse4_mini.h"
#include "xf16_scalar.h"

/* --- Input/Output Byte Streams --- */
unsigned char *g_in;
int g_inlen;
int g_ipos;

unsigned char *g_out;
int g_olen;
int g_ocap;

void out_init(int cap) {
    g_ocap = cap;
    g_out = malloc(cap);
    g_olen = 0;
}

void out_grow(int need) {
    if (g_olen + need <= g_ocap) return;
    int nc = g_ocap * 2;
    while (nc < g_olen + need) nc = nc * 2;
    unsigned char *nb = malloc(nc);
    memcpy(nb, g_out, g_olen);
    free(g_out);
    g_out = nb;
    g_ocap = nc;
}

void out_u8(int v) {
    out_grow(1);
    g_out[g_olen] = v & 255;
    g_olen++;
}

void out_u16(int v) {
    out_grow(2);
    g_out[g_olen] = v & 255;
    g_out[g_olen + 1] = (v >> 8) & 255;
    g_olen = g_olen + 2;
}

void out_u32(int v) {
    out_grow(4);
    g_out[g_olen] = v & 255;
    g_out[g_olen + 1] = (v >> 8) & 255;
    g_out[g_olen + 2] = (v >> 16) & 255;
    g_out[g_olen + 3] = (v >> 24) & 255;
    g_olen = g_olen + 4;
}

void out_var(int v) {
    while (v >= 128) {
        out_u8((v & 127) | 128);
        v = v >> 7;
    }
    out_u8(v & 127);
}

void out_raw(unsigned char *p, int n) {
    if (n <= 0) return;
    out_grow(n);
    memcpy(g_out + g_olen, p, n);
    g_olen = g_olen + n;
}

int in_u8() {
    if (g_ipos >= g_inlen) exit(2);
    int v = g_in[g_ipos];
    g_ipos++;
    return v;
}

int in_u16_at(int at) {
    return g_in[at] | (g_in[at + 1] << 8);
}

int in_u32_at(int at) {
    return (int)((unsigned int)g_in[at] | ((unsigned int)g_in[at + 1] << 8) | ((unsigned int)g_in[at + 2] << 16) | ((unsigned int)g_in[at + 3] << 24));
}

int in_var() {
    int v = 0;
    int s = 0;
    while (1) {
        int c = in_u8();
        v = (int)((unsigned int)v | ((unsigned int)(c & 127) << s));
        if ((c & 128) == 0) return v;
        s = s + 7;
    }
    return v;
}

/* --- Bit helpers & e25 table --- */
int imin(int a, int b) { if (a < b) return a; return b; }
int imax(int a, int b) { if (a > b) return a; return b; }
int iabs(int v) { if (v < 0) return -v; return v; }

int zz16(int v) { return (int)((((unsigned int)v << 1) ^ (unsigned int)(v >> 15)) & 65535u); }
int unzz16(int z) { if (z & 1) return -((z + 1) >> 1); return z >> 1; }

unsigned short *g_e25_base;
unsigned char *g_e25_bits;
unsigned char *g_e25_lut;

void e25_init() {
    g_e25_base = malloc(25 * sizeof(unsigned short));
    g_e25_bits = malloc(25 * sizeof(unsigned char));
    g_e25_lut = malloc(2048 * sizeof(unsigned char));
    int i = 0;
    while (i <= 4) {
        g_e25_base[i] = i;
        g_e25_bits[i] = 0;
        i++;
    }
    int b = 5;
    int c = 5;
    while (c < 25) {
        int nb = (c == 24) ? 16 : ((c - 3) >> 1);
        g_e25_base[c] = b;
        g_e25_bits[c] = nb;
        b = b + (1 << nb);
        c++;
    }
    int v = 0;
    while (v < 2048) {
        c = 0;
        while (c + 1 < 25 && v >= g_e25_base[c + 1]) c++;
        g_e25_lut[v] = c;
        v++;
    }
}

int e25_get(int z) {
    if (z < 2048) return g_e25_lut[z];
    int c = 17;
    while (c + 1 < 25 && z >= g_e25_base[c + 1]) c++;
    return c;
}

/* --- Forward LSB-first mantissa BitW / BitR --- */
unsigned char *g_mw_buf;
int g_mw_len;
int g_mw_acc;
int g_mw_cnt;

void mw_init(unsigned char *p) {
    g_mw_buf = p; g_mw_len = 0; g_mw_acc = 0; g_mw_cnt = 0;
}

void mw_put(int val, int nb) {
    if (nb == 0) return;
    g_mw_acc = (int)((unsigned int)g_mw_acc | ((unsigned int)val << g_mw_cnt));
    g_mw_cnt = g_mw_cnt + nb;
    while (g_mw_cnt >= 8) {
        g_mw_buf[g_mw_len] = g_mw_acc & 255;
        g_mw_len++;
        g_mw_acc = (g_mw_acc >> 8) & 16777215;
        g_mw_cnt = g_mw_cnt - 8;
    }
}

void mw_flush() {
    if (g_mw_cnt > 0) {
        g_mw_buf[g_mw_len] = g_mw_acc & 255;
        g_mw_len++;
        g_mw_acc = 0;
        g_mw_cnt = 0;
    }
}

unsigned char *g_mr_buf;
int g_mr_pos;
int g_mr_end;
int g_mr_acc;
int g_mr_cnt;

void mr_init(unsigned char *p, int len) {
    g_mr_buf = p; g_mr_pos = 0; g_mr_end = len; g_mr_acc = 0; g_mr_cnt = 0;
}

int mr_get(int nb) {
    if (nb == 0) return 0;
    while (g_mr_cnt < nb) {
        int b = 0;
        if (g_mr_pos < g_mr_end) { b = g_mr_buf[g_mr_pos]; g_mr_pos++; }
        g_mr_acc = g_mr_acc | (b << g_mr_cnt);
        g_mr_cnt = g_mr_cnt + 8;
    }
    int v = g_mr_acc & ((1 << nb) - 1);
    g_mr_acc = (g_mr_acc >> nb) & 16777215;
    g_mr_cnt = g_mr_cnt - nb;
    return v;
}

/* --- Pyramid & Band Geometry --- */
int g_L;
int *g_lw;
int *g_lh;
int g_nbands;
int *g_bl;
int *g_bx0;
int *g_bw;
int *g_bh;
int *g_br0;
int *g_brs;

void make_pyramid_and_bands(int W, int H) {
    g_lw[0] = W;
    g_lh[0] = H;
    int nlev = 1;
    while (g_lw[nlev - 1] * g_lh[nlev - 1] > 4096 && imin(g_lw[nlev - 1], g_lh[nlev - 1]) > 4 && nlev < 8) {
        g_lw[nlev] = (g_lw[nlev - 1] + 1) >> 1;
        g_lh[nlev] = (g_lh[nlev - 1] + 1) >> 1;
        nlev++;
    }
    g_L = nlev - 1;

    g_nbands = 0;
    g_bl[0] = g_L; g_bx0[0] = 0; g_bw[0] = g_lw[g_L]; g_bh[0] = g_lh[g_L]; g_br0[0] = 0; g_brs[0] = 1 << g_L;
    g_nbands = 1;

    int l = g_L - 1;
    while (l >= 0) {
        int w0 = (g_lw[l] + 1) >> 1;
        int w1 = g_lw[l] >> 1;
        int h0 = (g_lh[l] + 1) >> 1;
        int h1 = g_lh[l] >> 1;
        int s = 1 << l;
        int s2 = s << 1;
        g_bl[g_nbands] = l; g_bx0[g_nbands] = w0; g_bw[g_nbands] = w1; g_bh[g_nbands] = h0; g_br0[g_nbands] = 0; g_brs[g_nbands] = s2; g_nbands++;
        g_bl[g_nbands] = l; g_bx0[g_nbands] = 0;  g_bw[g_nbands] = w0; g_bh[g_nbands] = h1; g_br0[g_nbands] = s; g_brs[g_nbands] = s2; g_nbands++;
        g_bl[g_nbands] = l; g_bx0[g_nbands] = w0; g_bw[g_nbands] = w1; g_bh[g_nbands] = h1; g_br0[g_nbands] = s; g_brs[g_nbands] = s2; g_nbands++;
        l--;
    }
}

/* --- FSE4 Decoder State --- */
int *g_dtab;
int *g_dst;
int g_dtl;
int g_di;

void dec_ctxsw_init(int nc, int do_unzz) {
    int mode = in_u8();
    if (mode != 8) exit(3);
    int len = in_var();
    unsigned char *src = g_in + g_ipos;
    g_ipos = g_ipos + len;
    int h = 0;
    int tl = src[h]; h++;
    int present = src[h] | (src[h + 1] << 8); h = h + 2;
    g_dtl = tl;

    short *norm = malloc(1024 * sizeof(short));
    int *mx_p = malloc(sizeof(int));
    int *tk_p = malloc(sizeof(int));

    int k = 0;
    while (k < nc) {
        if ((present >> k) & 1) {
            mx_p[0] = 1023;
            tk_p[0] = 0;
            int hh = fse_read_ncount(norm, mx_p, tk_p, src + h, len - h);
            if (hh < 0 || tk_p[0] != tl) exit(4);
            h = h + hh;
            if (fse_build_dtable(g_dtab + (k << tl), norm, mx_p[0], tl, do_unzz) < 0) exit(5);
        }
        k++;
    }
    free(norm); free(mx_p); free(tk_p);

    if (bd_init(src + h, len - h) < 0) exit(6);
    k = 0;
    while (k < 4) {
        g_dst[k] = bd_read(tl);
        k++;
    }
    g_di = 0;
}

/* --- LL Thumbnail Encode / Decode (5/3<=4 + Haar->1x1 + 2B DC + e25 1-cls FSE4) --- */
void enc_e25_1cls(unsigned short *s, int n) {
    int *cnt = calloc(32, sizeof(int));
    int i = 0;
    while (i < n) { cnt[s[i]] = cnt[s[i]] + 1; i++; }
    int mx = 0;
    int dist = 0;
    int v = 0;
    while (v < 25) {
        if (cnt[v]) { mx = v; dist++; }
        v++;
    }
    int nk = n;
    if (dist == 1) {
        int alt = mx ? 0 : 1;
        cnt[alt] = 1;
        nk++;
        mx = imax(mx, alt);
    }
    int bwn = fse_bwv(n);
    int tcap = imin(8, imax(6, bwn > 4 ? bwn - 4 : 6));
    int tl = imax(5, fse_opt_tl(tcap, nk, mx));

    int cap = n * 2 + 1024;
    unsigned char *dst = malloc(cap);
    int h = 0;
    dst[h] = tl; h++;
    dst[h] = 1; h++;
    dst[h] = 0; h++;

    short *norm = malloc(32 * sizeof(short));
    fse_norm_count(norm, tl, cnt, nk, mx);
    int hh = fse_write_ncount(dst + h, cap - h, norm, mx, tl);
    h = h + hh;

    int ts = 1 << tl;
    unsigned short *st_tab = malloc(ts * sizeof(unsigned short));
    int *sym_dfs = malloc(32 * sizeof(int));
    int *sym_dnb = malloc(32 * sizeof(int));
    fse_build_ctable(st_tab, sym_dfs, sym_dnb, norm, mx, tl);

    bc_init(dst + h);
    int *st = malloc(4 * sizeof(int));
    int L = imin(n, 4);
    i = n;
    int j = 0;
    while (j < L) {
        i--;
        int sym = s[i];
        int nb = (sym_dnb[sym] + (1 << 15)) >> 16;
        int val = (nb << 16) - sym_dnb[sym];
        st[i & 3] = st_tab[(val >> nb) + sym_dfs[sym]];
        j++;
    }
    while (i > 0) {
        i--;
        int lane = i & 3;
        int sym = s[i];
        int sv = st[lane];
        int nb = (sv + sym_dnb[sym]) >> 16;
        bc_add(sv, nb);
        st[lane] = st_tab[(sv >> nb) + sym_dfs[sym]];
    }
    j = L - 1;
    while (j >= 0) {
        bc_add(st[j], tl);
        j--;
    }
    int cs = bc_close();
    out_u8(8);
    out_var(h + cs);
    out_raw(dst, h + cs);

    free(cnt); free(dst); free(norm);
    free(st_tab); free(sym_dfs); free(sym_dnb); free(st);
}

void enc_ll(short *P, int W, short *tE, short *tO) {
    int bw = g_bw[0];
    int bh = g_bh[0];
    int br0 = g_br0[0];
    int brs = g_brs[0];
    int sw = bw + ((bw & 63) == 0 ? 8 : 0);
    short *buf = malloc(sw * bh * sizeof(short));
    int y = 0;
    while (y < bh) {
        memcpy(buf + y * sw, P + (br0 + y * brs) * W, bw * sizeof(short));
        y++;
    }
    if (bw == 1 && bh == 1) {
        out_u16(buf[0] & 65535);
        free(buf);
        return;
    }

    int *lw = malloc(8 * sizeof(int));
    int *lh = malloc(8 * sizeof(int));
    int L4 = 0;
    int cw = bw;
    int ch = bh;
    while (imin(cw, ch) > 4 && L4 < 8) {
        lw[L4] = cw; lh[L4] = ch;
        cw = (cw + 1) >> 1; ch = (ch + 1) >> 1;
        L4++;
    }
    int l = 0;
    while (l < L4) {
        xf16_fwd2_ip(buf, sw << l, lw[l], lh[l], tE, tO);
        l++;
    }

    short *hcur = malloc(cw * ch * sizeof(short));
    y = 0;
    while (y < ch) {
        memcpy(hcur + y * cw, buf + (y << L4) * sw, cw * sizeof(short));
        y++;
    }
    int nh = cw * ch - 1;
    unsigned short *hdet = malloc((nh + 4) * sizeof(unsigned short));
    int dc = haar_2d_fwd(hcur, cw, ch, hdet);
    out_u16(dc & 65535);
    free(hcur);

    int n = bw * bh - 1;
    unsigned short *e25 = malloc((n + 4) * sizeof(unsigned short));
    unsigned char *mbytes = malloc(n * 2 + 16);
    mw_init(mbytes);
    int pos = 0;
    int i = 0;
    while (i < nh) {
        int z = hdet[i];
        int e = e25_get(z);
        e25[pos] = e; pos++;
        mw_put(z - g_e25_base[e], g_e25_bits[e]);
        i++;
    }
    free(hdet);

    l = L4 - 1;
    while (l >= 0) {
        int w0 = (lw[l] + 1) >> 1; int w1 = lw[l] >> 1;
        int h0 = (lh[l] + 1) >> 1; int h1 = lh[l] >> 1;
        int s = 1 << l; int s2 = s << 1;
        int pass = 0;
        while (pass < 3) {
            int sbw = (pass == 1) ? w0 : w1;
            int sbh = (pass == 0) ? h0 : h1;
            int sbx = (pass == 1) ? 0 : w0;
            int sbr = (pass == 0) ? 0 : s;
            y = 0;
            while (y < sbh) {
                short *row = buf + (sbr + y * s2) * sw + sbx;
                int x = 0;
                while (x < sbw) {
                    int z = zz16(row[x]);
                    int e = e25_get(z);
                    e25[pos] = e; pos++;
                    mw_put(z - g_e25_base[e], g_e25_bits[e]);
                    x++;
                }
                y++;
            }
            pass++;
        }
        l--;
    }
    mw_flush();

    if (n < 16) {
        out_u8(0);
        i = 0;
        while (i < n) { out_u8(e25[i]); i++; }
    } else {
        enc_e25_1cls(e25, n);
    }
    out_var(g_mw_len);
    if (g_mw_len > 0) out_raw(mbytes, g_mw_len);

    free(buf); free(lw); free(lh); free(e25); free(mbytes);
}

int dec_e25_sym() {
    int lane = g_di & 3;
    int st = g_dst[lane];
    int e = g_dtab[st];
    int sym = (e >> 20) & 31;
    g_dst[lane] = (e & 65535) + bd_read((e >> 16) & 15);
    g_di++;
    return sym;
}

void dec_ll(short *P, int W, short *tE, short *tO) {
    int bw = g_bw[0];
    int bh = g_bh[0];
    int br0 = g_br0[0];
    int brs = g_brs[0];
    int sw = bw + ((bw & 63) == 0 ? 8 : 0);
    short *buf = malloc(sw * bh * sizeof(short));

    int dc_lo = in_u8(); int dc_hi = in_u8(); int dc_u = dc_lo | (dc_hi << 8);
    int dc = (short)dc_u;
    if (bw == 1 && bh == 1) {
        P[br0 * W] = dc;
        free(buf);
        return;
    }

    int *lw = malloc(8 * sizeof(int));
    int *lh = malloc(8 * sizeof(int));
    int L4 = 0;
    int cw = bw;
    int ch = bh;
    while (imin(cw, ch) > 4 && L4 < 8) {
        lw[L4] = cw; lh[L4] = ch;
        cw = (cw + 1) >> 1; ch = (ch + 1) >> 1;
        L4++;
    }

    int n = bw * bh - 1;
    int is_raw = (n < 16);
    int raw_off = 0;
    if (is_raw) {
        if (in_u8() != 0) exit(7);
        raw_off = g_ipos;
        g_ipos = g_ipos + n;
    } else {
        dec_ctxsw_init(1, 0);
    }
    int mlen = in_var();
    mr_init(g_in + g_ipos, mlen);
    g_ipos = g_ipos + mlen;

    int raw_i = 0;
    int nh = cw * ch - 1;
    short *hdet = malloc((nh + 4) * sizeof(short));
    int i = 0;
    while (i < nh) {
        int sym = is_raw ? g_in[raw_off + raw_i++] : dec_e25_sym();
        int z = g_e25_base[sym] + mr_get(g_e25_bits[sym]);
        hdet[i] = unzz16(z);
        i++;
    }
    short *hcur = malloc(cw * ch * sizeof(short));
    haar_2d_inv(hcur, dc, hdet, cw, ch);
    free(hdet);

    int y = 0;
    while (y < ch) {
        memcpy(buf + (y << L4) * sw, hcur + y * cw, cw * sizeof(short));
        y++;
    }
    free(hcur);

    int l = L4 - 1;
    while (l >= 0) {
        int w0 = (lw[l] + 1) >> 1; int w1 = lw[l] >> 1;
        int h0 = (lh[l] + 1) >> 1; int h1 = lh[l] >> 1;
        int s = 1 << l; int s2 = s << 1;
        int pass = 0;
        while (pass < 3) {
            int sbw = (pass == 1) ? w0 : w1;
            int sbh = (pass == 0) ? h0 : h1;
            int sbx = (pass == 1) ? 0 : w0;
            int sbr = (pass == 0) ? 0 : s;
            y = 0;
            while (y < sbh) {
                short *row = buf + (sbr + y * s2) * sw + sbx;
                int x = 0;
                while (x < sbw) {
                    int sym = is_raw ? g_in[raw_off + raw_i++] : dec_e25_sym();
                    int z = g_e25_base[sym] + mr_get(g_e25_bits[sym]);
                    row[x] = unzz16(z);
                    x++;
                }
                y++;
            }
            pass++;
        }
        l--;
    }

    l = L4 - 1;
    while (l >= 0) {
        xf16_inv2_ip(buf, sw << l, lw[l], lh[l], tE, tO);
        l--;
    }
    y = 0;
    while (y < bh) {
        memcpy(P + (br0 + y * brs) * W, buf + y * sw, bw * sizeof(short));
        y++;
    }
    free(buf); free(lw); free(lh);
}

/* --- Parent Activity Cache & QUADCTX=1 --- */
int g_pc_pi;
int g_pc_pg;
int g_pc_pw;
int g_pc_ph;
short *g_pm0;
short *g_pm1;
short *g_pm2;
short *g_ptmp;

int act1_to_cls(int a, int nt) {
    if (a <= 1) return (a > 0) ? imin(1, nt) : 0;
    int b = fse_bwv(a);
    int c = (b == 2) ? a : (2 * b - 2 + ((a >> (b - 2)) & 1));
    return imin(c, nt);
}

int detail_nc(int n) {
    if (n < 4096) return 4;
    if (n < 16384) return 6;
    return 8;
}

void pc_smooth(short *m, int pw, int ph) {
    int y = 0;
    while (y < ph) {
        short *u = m + imax(0, y - 1) * pw;
        short *c = m + y * pw;
        short *d = m + imin(ph - 1, y + 1) * pw;
        short *o = g_ptmp + y * pw;
        int x1 = (pw > 1) ? 1 : 0;
        o[0] = (5 * c[0] + u[0] + d[0] + c[x1] + 4) >> 3;
        int x = 1;
        while (x < pw) {
            int xr = imin(pw - 1, x + 1);
            o[x] = (4 * c[x] + u[x] + d[x] + c[x - 1] + c[xr] + 4) >> 3;
            x++;
        }
        y++;
    }
    memcpy(m, g_ptmp, pw * ph * sizeof(short));
}

void pc_ensure(short *P, int W, int pi, int pg) {
    if (g_pc_pi == pi && g_pc_pg == pg) return;
    g_pc_pi = pi;
    g_pc_pg = pg;
    int w0 = g_bw[pg]; int h0 = g_bh[pg]; int x0 = g_bx0[pg]; int r0 = g_br0[pg]; int rs0 = g_brs[pg];
    int w1 = g_bw[pg + 1]; int h1 = g_bh[pg + 1]; int x1 = g_bx0[pg + 1]; int r1 = g_br0[pg + 1]; int rs1 = g_brs[pg + 1];
    int w2 = g_bw[pg + 2]; int h2 = g_bh[pg + 2]; int x2 = g_bx0[pg + 2]; int r2 = g_br0[pg + 2]; int rs2 = g_brs[pg + 2];
    int pw = imax(w0, imax(w1, w2));
    int ph = imax(h0, imax(h1, h2));
    g_pc_pw = pw;
    g_pc_ph = ph;

    int y = 0;
    while (y < ph) {
        short *p0 = P + (r0 + imin(y, h0 - 1) * rs0) * W + x0;
        short *p1 = P + (r1 + imin(y, h1 - 1) * rs1) * W + x1;
        short *p2 = P + (r2 + imin(y, h2 - 1) * rs2) * W + x2;
        short *d0 = g_pm0 + y * pw;
        short *d1 = g_pm1 + y * pw;
        short *d2 = g_pm2 + y * pw;
        int x = 0;
        while (x < pw) {
            int a0 = imin(iabs(p0[imin(x, w0 - 1)]), 2047);
            int a1 = imin(iabs(p1[imin(x, w1 - 1)]), 2047);
            int a2 = imin(iabs(p2[imin(x, w2 - 1)]), 2047);
            int s = a0 + a1 + a2 + 2;
            d0[x] = (s + a0) >> 2;
            d1[x] = (s + a1) >> 2;
            d2[x] = (s + a2) >> 2;
            x++;
        }
        y++;
    }
    pc_smooth(g_pm0, pw, ph);
    pc_smooth(g_pm1, pw, ph);
    pc_smooth(g_pm2, pw, ph);
}

void fill_par_kc(short *P, int W, int pi, int bi, int nc, unsigned char *kcp, int *pw_out, int *ph_out) {
    int ori = (bi - 1) % 3;
    int grp = bi - ori;
    int nt = nc - 1;
    if (grp < 4) {
        int pw = (g_bw[bi] + 1) >> 1;
        int ph = (g_bh[bi] + 1) >> 1;
        pw_out[0] = pw;
        ph_out[0] = ph;
        memset(kcp, 0, pw * ph + 32);
        return;
    }
    pc_ensure(P, W, pi, grp - 3);
    pw_out[0] = g_pc_pw;
    ph_out[0] = g_pc_ph;
    int n = g_pc_pw * g_pc_ph;
    short *src = g_pm0;
    if (ori == 1) src = g_pm1;
    else if (ori == 2) src = g_pm2;
    int i = 0;
    while (i < n) {
        kcp[i] = act1_to_cls(src[i], nt);
        i++;
    }
}

/* --- Detail Band Encode / Decode / Skip --- */
void enc_detail(short *P, int W, int pi, int bi, unsigned char *kcp, int strong) {
    int w = g_bw[bi]; int h = g_bh[bi];
    int bx0 = g_bx0[bi]; int br0 = g_br0[bi]; int brs = g_brs[bi];
    int n = w * h;
    int nc = detail_nc(n);

    if (n < 4) {
        out_u8(0);
        int y = 0;
        while (y < h) {
            short *r = P + (br0 + y * brs) * W + bx0;
            int x = 0;
            while (x < w) { out_u16(zz16(r[x])); x++; }
            y++;
        }
        return;
    }

    int *pwp = malloc(sizeof(int));
    int *php = malloc(sizeof(int));
    fill_par_kc(P, W, pi, bi, nc, kcp, pwp, php);
    int pw = pwp[0]; int ph = php[0];
    free(pwp); free(php);

    unsigned short *zp = malloc((n + 8) * sizeof(unsigned short));
    unsigned char *kc = malloc(n + 8);
    int *ex = malloc((n + 8) * sizeof(int));
    int nex = 0;
    int *cnt = calloc(nc * 1024, sizeof(int));
    int *nk = calloc(16, sizeof(int));
    int *mx = calloc(16, sizeof(int));

    int k = 0;
    int y = 0;
    while (y + 2 <= h) {
        short *r0 = P + (br0 + y * brs) * W + bx0;
        short *r1 = P + (br0 + (y + 1) * brs) * W + bx0;
        unsigned char *kr = kcp + imin(y >> 1, ph - 1) * pw;
        int x = 0;
        while (x + 2 <= w) {
            int c = kr[imin(x >> 1, pw - 1)];
            int s0 = zz16(r0[x]);
            int s1 = zz16(r0[x + 1]);
            int s2 = zz16(r1[x]);
            int s3 = zz16(r1[x + 1]);
            if (s0 >= 1023) { ex[nex++] = s0 - 1023; s0 = 1023; }
            if (s1 >= 1023) { ex[nex++] = s1 - 1023; s1 = 1023; }
            if (s2 >= 1023) { ex[nex++] = s2 - 1023; s2 = 1023; }
            if (s3 >= 1023) { ex[nex++] = s3 - 1023; s3 = 1023; }
            zp[k] = s0; kc[k] = c;
            zp[k + 1] = s1; kc[k + 1] = c;
            zp[k + 2] = s2; kc[k + 2] = c;
            zp[k + 3] = s3; kc[k + 3] = c;
            int off = c * 1024;
            cnt[off + s0]++; cnt[off + s1]++; cnt[off + s2]++; cnt[off + s3]++;
            nk[c] = nk[c] + 4;
            k = k + 4;
            x = x + 2;
        }
        if (x < w) {
            int c = kr[imin(x >> 1, pw - 1)];
            int s0 = zz16(r0[x]);
            int s1 = zz16(r1[x]);
            if (s0 >= 1023) { ex[nex++] = s0 - 1023; s0 = 1023; }
            if (s1 >= 1023) { ex[nex++] = s1 - 1023; s1 = 1023; }
            zp[k] = s0; kc[k] = c; k++;
            zp[k] = s1; kc[k] = c; k++;
            int off = c * 1024;
            cnt[off + s0]++; cnt[off + s1]++;
            nk[c] = nk[c] + 2;
        }
        y = y + 2;
    }
    if (y < h) {
        short *r0 = P + (br0 + y * brs) * W + bx0;
        unsigned char *kr = kcp + imin(y >> 1, ph - 1) * pw;
        int x = 0;
        while (x < w) {
            int c = kr[imin(x >> 1, pw - 1)];
            int s0 = zz16(r0[x]);
            if (s0 >= 1023) { ex[nex++] = s0 - 1023; s0 = 1023; }
            zp[k] = s0; kc[k] = c; k++;
            cnt[c * 1024 + s0]++;
            nk[c]++;
            x++;
        }
    }

    out_var(nex);
    int i = 0;
    while (i < nex) { out_var(ex[i]); i++; }

    int present = 0;
    int tl = 5;
    int max_tl = strong ? 12 : 10;
    int bwn = fse_bwv(n);
    int tcap = imin(max_tl, imax(9, bwn > 5 ? bwn - 5 : 9));
    int c = 0;
    while (c < nc) {
        if (nk[c] > 0) {
            present = present | (1 << c);
            int off = c * 1024;
            int dist = 0;
            int v = 0;
            while (v < 1024) {
                if (cnt[off + v]) { mx[c] = v; dist++; }
                v++;
            }
            if (dist == 1) {
                int alt = mx[c] ? 0 : 1;
                cnt[off + alt] = 1;
                nk[c]++;
                mx[c] = imax(mx[c], alt);
            }
            int otl = fse_opt_tl(tcap, nk[c], mx[c]);
            tl = imax(tl, otl);
        }
        c++;
    }

    int cap = n * 2 + 1024 + nc * 600;
    unsigned char *dst = malloc(cap);
    int hd = 0;
    dst[hd] = tl; hd++;
    dst[hd] = present & 255; hd++;
    dst[hd] = (present >> 8) & 255; hd++;

    int ts = 1 << tl;
    unsigned short *st_tabs = malloc(nc * ts * sizeof(unsigned short));
    int *dfs_tabs = malloc(nc * 1024 * sizeof(int));
    int *dnb_tabs = malloc(nc * 1024 * sizeof(int));
    short *norm = malloc(1024 * sizeof(short));

    c = 0;
    while (c < nc) {
        if ((present >> c) & 1) {
            fse_norm_count(norm, tl, cnt + c * 1024, nk[c], mx[c]);
            int hh = fse_write_ncount(dst + hd, cap - hd, norm, mx[c], tl);
            hd = hd + hh;
            fse_build_ctable(st_tabs + c * ts, dfs_tabs + c * 1024, dnb_tabs + c * 1024, norm, mx[c], tl);
        }
        c++;
    }

    bc_init(dst + hd);
    int *st = malloc(4 * sizeof(int));
    i = n;
    int j = 0;
    while (j < 4) {
        i--;
        int cls = kc[i];
        int sym = zp[i];
        int dnb = dnb_tabs[cls * 1024 + sym];
        int dfs = dfs_tabs[cls * 1024 + sym];
        int nb = (dnb + (1 << 15)) >> 16;
        int val = (nb << 16) - dnb;
        st[i & 3] = st_tabs[cls * ts + (val >> nb) + dfs];
        j++;
    }
    while (i > 0) {
        i--;
        int lane = i & 3;
        int cls = kc[i];
        int sym = zp[i];
        int sv = st[lane];
        int dnb = dnb_tabs[cls * 1024 + sym];
        int dfs = dfs_tabs[cls * 1024 + sym];
        int nb = (sv + dnb) >> 16;
        bc_add(sv, nb);
        st[lane] = st_tabs[cls * ts + (sv >> nb) + dfs];
    }
    j = 3;
    while (j >= 0) {
        bc_add(st[j], tl);
        j--;
    }
    int cs = bc_close();
    out_u8(8);
    out_var(hd + cs);
    out_raw(dst, hd + cs);

    free(zp); free(kc); free(ex); free(cnt); free(nk); free(mx);
    free(dst); free(st_tabs); free(dfs_tabs); free(dnb_tabs); free(norm); free(st);
}

void skip_detail(int bi) {
    int n = g_bw[bi] * g_bh[bi];
    if (n < 4) {
        in_u8();
        g_ipos = g_ipos + n * 2;
        return;
    }
    int ne = in_var();
    int i = 0;
    while (i < ne) { in_var(); i++; }
    in_u8(); /* mode = 8 */
    int len = in_var();
    g_ipos = g_ipos + len;
}

void dec_detail(short *P, int W, int pi, int bi, unsigned char *kcp) {
    int w = g_bw[bi]; int h = g_bh[bi];
    int bx0 = g_bx0[bi]; int br0 = g_br0[bi]; int brs = g_brs[bi];
    int n = w * h;
    int nc = detail_nc(n);

    if (n < 4) {
        if (in_u8() != 0) exit(8);
        int y = 0;
        while (y < h) {
            short *r = P + (br0 + y * brs) * W + bx0;
            int x = 0;
            while (x < w) {
                int v_lo = in_u8(); int v_hi = in_u8(); int v = v_lo | (v_hi << 8);
                r[x] = unzz16(v);
                x++;
            }
            y++;
        }
        return;
    }

    int ne = in_var();
    int *ex = malloc((ne + 4) * sizeof(int));
    int i = 0;
    while (i < ne) { ex[i] = in_var(); i++; }
    int je = 0;

    int *pwp = malloc(sizeof(int));
    int *php = malloc(sizeof(int));
    fill_par_kc(P, W, pi, bi, nc, kcp, pwp, php);
    int pw = pwp[0]; int ph = php[0];
    free(pwp); free(php);

    dec_ctxsw_init(nc, 1);
    int tl = g_dtl;
    int pos = 0;
    int y = 0;
    while (y + 2 <= h) {
        short *r0 = P + (br0 + y * brs) * W + bx0;
        short *r1 = P + (br0 + (y + 1) * brs) * W + bx0;
        unsigned char *kr = kcp + imin(y >> 1, ph - 1) * pw;
        int x = 0;
        while (x + 2 <= w) {
            int toff = kr[imin(x >> 1, pw - 1)] << tl;
            int q = 0;
            while (q < 4) {
                int lane = pos & 3;
                int e = g_dtab[toff + g_dst[lane]];
                g_dst[lane] = (e & 65535) + bd_read((e >> 16) & 15);
                int val = e >> 20;
                if (val == -512 && je < ne) { val = unzz16(1023 + ex[je]); je++; }
                if (q == 0) r0[x] = val;
                else if (q == 1) r0[x + 1] = val;
                else if (q == 2) r1[x] = val;
                else r1[x + 1] = val;
                pos++;
                q++;
            }
            x = x + 2;
        }
        if (x < w) {
            int toff = kr[imin(x >> 1, pw - 1)] << tl;
            int q = 0;
            while (q < 2) {
                int lane = pos & 3;
                int e = g_dtab[toff + g_dst[lane]];
                g_dst[lane] = (e & 65535) + bd_read((e >> 16) & 15);
                int val = e >> 20;
                if (val == -512 && je < ne) { val = unzz16(1023 + ex[je]); je++; }
                if (q == 0) r0[x] = val;
                else r1[x] = val;
                pos++;
                q++;
            }
        }
        y = y + 2;
    }
    if (y < h) {
        short *r0 = P + (br0 + y * brs) * W + bx0;
        unsigned char *kr = kcp + imin(y >> 1, ph - 1) * pw;
        int x = 0;
        while (x < w) {
            int toff = kr[imin(x >> 1, pw - 1)] << tl;
            int lane = pos & 3;
            int e = g_dtab[toff + g_dst[lane]];
            g_dst[lane] = (e & 65535) + bd_read((e >> 16) & 15);
            int val = e >> 20;
            if (val == -512 && je < ne) { val = unzz16(1023 + ex[je]); je++; }
            r0[x] = val;
            pos++;
            x++;
        }
    }
    free(ex);
}

/* --- PPM / PGM Header & Stdin I/O --- */
int g_hpos;

int is_sp(int c) {
    return c == 32 || c == 9 || c == 10 || c == 13 || c == 11 || c == 12;
}

int hdr_num() {
    while (g_hpos < g_inlen) {
        int c = g_in[g_hpos];
        if (c == 35) {
            while (g_hpos < g_inlen && g_in[g_hpos] != 10) g_hpos++;
        } else if (is_sp(c)) {
            g_hpos++;
        } else {
            int v = 0;
            while (g_hpos < g_inlen && g_in[g_hpos] >= 48 && g_in[g_hpos] <= 57) {
                v = v * 10 + (g_in[g_hpos] - 48);
                g_hpos++;
            }
            return v;
        }
    }
    return -1;
}

void read_stdin() {
    int cap = 65536;
    g_in = malloc(cap);
    g_inlen = 0;
    while (1) {
        int c = getchar();
        if (c < 0) break;
        if (g_inlen == cap) {
            unsigned char *nb = malloc(cap * 2);
            memcpy(nb, g_in, cap);
            free(g_in);
            g_in = nb;
            cap = cap * 2;
        }
        g_in[g_inlen] = c;
        g_inlen++;
    }
}

/* --- Encode & Decode (with partial decode -a <bits> >= 12) --- */
int do_encode(int channels, int strong) {
    g_hpos = 2;
    int W = hdr_num();
    int H = hdr_num();
    int mv = hdr_num();
    g_hpos++;
    if (W < 1 || H < 1 || mv != 255) return 1;
    int n = W * H;
    if (g_inlen - g_hpos < n * channels) return 1;

    make_pyramid_and_bands(W, H);
    int par_n = ((W + 3) >> 2) * ((H + 3) >> 2) + 64;
    g_pm0 = malloc(par_n * sizeof(short));
    g_pm1 = malloc(par_n * sizeof(short));
    g_pm2 = malloc(par_n * sizeof(short));
    g_ptmp = malloc(par_n * sizeof(short));
    unsigned char *kcp = malloc(par_n + 64);
    short *tE = malloc((W + 32) * sizeof(short));
    short *tO = malloc((W + 32) * sizeof(short));

    short *p0 = malloc(n * sizeof(short));
    short *p1 = 0;
    short *p2 = 0;
    if (channels == 3) {
        p1 = malloc(n * sizeof(short));
        p2 = malloc(n * sizeof(short));
        xf16_rct(g_in + g_hpos, n, p0, p1, p2);
    } else {
        int i = 0;
        while (i < n) { p0[i] = g_in[g_hpos + i]; i++; }
    }

    xf16_fwd_pyramid(p0, W, g_L, g_lw, g_lh, tE, tO);
    if (channels == 3) {
        xf16_fwd_pyramid(p1, W, g_L, g_lw, g_lh, tE, tO);
        xf16_fwd_pyramid(p2, W, g_L, g_lw, g_lh, tE, tO);
    }

    out_init(n * channels + 4096);
    out_u8('P'); out_u8('5'); out_u8('3');
    out_u8(channels == 3 ? 1 : 'G');
    out_u32(W);
    out_u32(H);
    out_u16(0); /* tile_size = 0 (whole image) */

    g_pc_pi = -1;
    int pi = 0;
    while (pi < channels) {
        short *P = p0;
        if (pi == 1) P = p1;
        else if (pi == 2) P = p2;
        enc_ll(P, W, tE, tO);
        int bi = 1;
        while (bi < g_nbands) {
            enc_detail(P, W, pi, bi, kcp, strong);
            bi++;
        }
        pi++;
    }

    int i = 0;
    while (i < g_olen) { putchar(g_out[i]); i++; }

    free(g_out); free(p0); free(p1); free(p2);
    free(g_pm0); free(g_pm1); free(g_pm2); free(g_ptmp);
    free(kcp); free(tE); free(tO);
    return 0;
}

int do_decode(int area_bits) {
    if (g_inlen < 14) return 1;
    int channels = 0;
    if (g_in[0] == 'P' && g_in[1] == '5' && g_in[2] == '3' && g_in[3] == 1) channels = 3;
    else if (g_in[0] == 'P' && g_in[1] == '5' && g_in[2] == '3' && g_in[3] == 'G') channels = 1;
    else return 1;

    int W = in_u32_at(4);
    int H = in_u32_at(8);
    int ts = in_u16_at(12);
    if (ts != 0) {
        printf("pyr53_scalar: tiled mode not supported in partial-decode prototype\n");
        return 1;
    }
    g_ipos = 14;

    make_pyramid_and_bands(W, H);
    int target_l = 0;
    if (area_bits >= 12) {
        target_l = g_L;
        if (area_bits > 12) {
            int min_area = 1 << area_bits;
            while (target_l > 0 && g_lw[target_l] * g_lh[target_l] < min_area) {
                target_l--;
            }
        }
    }

    int n = W * H;
    int par_n = ((W + 3) >> 2) * ((H + 3) >> 2) + 64;
    g_pm0 = malloc(par_n * sizeof(short));
    g_pm1 = malloc(par_n * sizeof(short));
    g_pm2 = malloc(par_n * sizeof(short));
    g_ptmp = malloc(par_n * sizeof(short));
    unsigned char *kcp = malloc(par_n + 64);
    short *tE = malloc((W + 32) * sizeof(short));
    short *tO = malloc((W + 32) * sizeof(short));
    g_dtab = malloc(8 * 4096 * sizeof(int));
    g_dst = malloc(4 * sizeof(int));

    short *p0 = calloc(n, sizeof(short));
    short *p1 = 0;
    short *p2 = 0;
    if (channels == 3) {
        p1 = calloc(n, sizeof(short));
        p2 = calloc(n, sizeof(short));
    }

    g_pc_pi = -1;
    int pi = 0;
    while (pi < channels) {
        short *P = p0;
        if (pi == 1) P = p1;
        else if (pi == 2) P = p2;
        dec_ll(P, W, tE, tO);
        int bi = 1;
        while (bi < g_nbands) {
            if (g_bl[bi] >= target_l) dec_detail(P, W, pi, bi, kcp);
            else skip_detail(bi);
            bi++;
        }
        pi++;
    }

    xf16_inv_pyramid_to(p0, W, g_L, g_lw, g_lh, target_l, tE, tO);
    if (channels == 3) {
        xf16_inv_pyramid_to(p1, W, g_L, g_lw, g_lh, target_l, tE, tO);
        xf16_inv_pyramid_to(p2, W, g_L, g_lw, g_lh, target_l, tE, tO);
    }

    int ow = g_lw[target_l];
    int oh = g_lh[target_l];
    int stride = W << target_l;
    if (channels == 3) printf("P6\n%d %d\n255\n", ow, oh);
    else printf("P5\n%d %d\n255\n", ow, oh);

    unsigned char *row_out = malloc(ow * 3 + 16);
    int y = 0;
    while (y < oh) {
        int roff = y * stride;
        if (channels == 3) {
            if (target_l == 0) xf16_irct(p0 + roff, p1 + roff, p2 + roff, ow, row_out);
            else xf16_irct_clamp(p0 + roff, p1 + roff, p2 + roff, ow, row_out);
            int i = 0;
            while (i < ow * 3) { putchar(row_out[i]); i++; }
        } else {
            int x = 0;
            while (x < ow) {
                int v = p0[roff + x];
                if (target_l > 0) { if (v < 0) v = 0; if (v > 255) v = 255; }
                putchar(v);
                x++;
            }
        }
        y++;
    }

    free(row_out); free(p0); free(p1); free(p2);
    free(g_pm0); free(g_pm1); free(g_pm2); free(g_ptmp);
    free(kcp); free(tE); free(tO); free(g_dtab); free(g_dst);
    return 0;
}

int main(int argc, char **argv) {
    int area_bits = 0;
    int strong = 0;
    int ai = 1;
    while (ai < argc) {
        if (argv[ai][0] == '-' && argv[ai][1] == 'a' && ai + 1 < argc) {
            area_bits = atoi(argv[ai + 1]);
            ai = ai + 2;
            continue;
        }
        if (argv[ai][0] == '-' && argv[ai][1] == 's') {
            strong = 1;
        }
        ai++;
    }

    e25_init();
    g_lw = malloc(16 * sizeof(int));
    g_lh = malloc(16 * sizeof(int));
    g_bl = malloc(32 * sizeof(int));
    g_bx0 = malloc(32 * sizeof(int));
    g_bw = malloc(32 * sizeof(int));
    g_bh = malloc(32 * sizeof(int));
    g_br0 = malloc(32 * sizeof(int));
    g_brs = malloc(32 * sizeof(int));

    read_stdin();
    int rc = 1;
    if (g_inlen >= 4 && g_in[0] == 'P' && g_in[1] == '5' && g_in[2] == '3') rc = do_decode(area_bits);
    else if (g_inlen >= 2 && g_in[0] == 'P' && g_in[1] == '6') rc = do_encode(3, strong);
    else if (g_inlen >= 2 && g_in[0] == 'P' && g_in[1] == '5') rc = do_encode(1, strong);

    free(g_in);
    free(g_e25_base); free(g_e25_bits); free(g_e25_lut);
    free(g_lw); free(g_lh);
    free(g_bl); free(g_bx0); free(g_bw); free(g_bh); free(g_br0); free(g_brs);
    return rc;
}
