#include <stdlib.h>
#include <string.h>
#include "xf16_scalar.h"

int xf_asr(int v, int s) {
    /* Exact arithmetic right shift matching C/Python for any int */
    return v >> s;
}

int xf_clamp8(int v) {
    if (v < 0) return 0;
    if (v > 255) return 255;
    return v;
}

int xf_zz16(int v) {
    return (int)((((unsigned int)v << 1) ^ (unsigned int)(v >> 15)) & 65535u);
}

void xf16_rct(unsigned char *rgb, int n, short *Y, short *U, short *V) {
    int i = 0;
    while (i < n) {
        int R = rgb[3 * i];
        int G = rgb[3 * i + 1];
        int B = rgb[3 * i + 2];
        Y[i] = (R + 2 * G + B) >> 2;
        U[i] = B - G;
        V[i] = R - G;
        i++;
    }
}

void xf16_irct(short *Y, short *U, short *V, int n, unsigned char *rgb) {
    int i = 0;
    while (i < n) {
        int u = U[i];
        int v = V[i];
        int g = Y[i] - ((u + v) >> 2);
        rgb[3 * i]     = v + g;
        rgb[3 * i + 1] = g;
        rgb[3 * i + 2] = u + g;
        i++;
    }
}

void xf16_irct_clamp(short *Y, short *U, short *V, int n, unsigned char *rgb) {
    int i = 0;
    while (i < n) {
        int u = U[i];
        int v = V[i];
        int g = Y[i] - ((u + v) >> 2);
        rgb[3 * i]     = xf_clamp8(v + g);
        rgb[3 * i + 1] = xf_clamp8(g);
        rgb[3 * i + 2] = xf_clamp8(u + g);
        i++;
    }
}

void xf16_fwd_row(short *x, int n, short *tE, short *tO) {
    if (n < 2) return;
    int ne = (n + 1) >> 1;
    int no = n >> 1;
    int i = 0;
    while (i < n) {
        if (i & 1) tO[i >> 1] = x[i];
        else tE[i >> 1] = x[i];
        i++;
    }
    i = 0;
    while (i < no) {
        int b = (i + 1 < ne) ? tE[i + 1] : tE[i];
        int p = (tE[i] + b) >> 1;
        x[ne + i] = tO[i] - p;
        i++;
    }
    i = 0;
    while (i < ne) {
        int dl = x[ne + (i > 0 ? i - 1 : 0)];
        int dc = x[ne + (i < no ? i : no - 1)];
        int u = (dl + dc + 2) >> 2;
        x[i] = tE[i] + u;
        i++;
    }
}

void xf16_inv_row(short *x, int n, short *tE, short *tO) {
    if (n < 2) return;
    int ne = (n + 1) >> 1;
    int no = n >> 1;
    int i = 0;
    while (i < ne) {
        int dl = x[ne + (i > 0 ? i - 1 : 0)];
        int dc = x[ne + (i < no ? i : no - 1)];
        int u = (dl + dc + 2) >> 2;
        tE[i] = x[i] - u;
        i++;
    }
    i = 0;
    while (i < no) {
        int b = (i + 1 < ne) ? tE[i + 1] : tE[i];
        int p = (tE[i] + b) >> 1;
        tO[i] = x[ne + i] + p;
        i++;
    }
    i = 0;
    while (i < n) {
        if (i & 1) x[i] = tO[i >> 1];
        else x[i] = tE[i >> 1];
        i++;
    }
}

void xf16_vrow_pred(short *o, short *a, short *b, int w, int sign) {
    int x = 0;
    while (x < w) {
        int p = (a[x] + b[x]) >> 1;
        o[x] = (sign > 0) ? (o[x] - p) : (o[x] + p);
        x++;
    }
}

void xf16_vrow_upd(short *e, short *a, short *b, int w, int sign) {
    int x = 0;
    while (x < w) {
        int u = (a[x] + b[x] + 2) >> 2;
        e[x] = (sign > 0) ? (e[x] + u) : (e[x] - u);
        x++;
    }
}

void xf16_fwd2_ip(short *P, int S, int w, int h, short *tE, short *tO) {
    int y = 0;
    while (y < h) {
        xf16_fwd_row(P + y * S, w, tE, tO);
        y++;
    }
    if (h < 2) return;
    int ne = (h + 1) >> 1;
    int no = h >> 1;
    int i = 0;
    while (i < no) {
        int r2 = (2 * i + 2 < h) ? (2 * i + 2) : (2 * i);
        xf16_vrow_pred(P + (2 * i + 1) * S, P + (2 * i) * S, P + r2 * S, w, 1);
        i++;
    }
    i = 0;
    while (i < ne) {
        int r1 = (i > 0 ? i - 1 : 0) * 2 + 1;
        int r2 = (i < no ? i : no - 1) * 2 + 1;
        xf16_vrow_upd(P + (2 * i) * S, P + r1 * S, P + r2 * S, w, 1);
        i++;
    }
}

void xf16_inv2_ip(short *P, int S, int w, int h, short *tE, short *tO) {
    if (h >= 2) {
        int ne = (h + 1) >> 1;
        int no = h >> 1;
        int i = 0;
        while (i < ne) {
            int r1 = (i > 0 ? i - 1 : 0) * 2 + 1;
            int r2 = (i < no ? i : no - 1) * 2 + 1;
            xf16_vrow_upd(P + (2 * i) * S, P + r1 * S, P + r2 * S, w, -1);
            i++;
        }
        i = 0;
        while (i < no) {
            int r2 = (2 * i + 2 < h) ? (2 * i + 2) : (2 * i);
            xf16_vrow_pred(P + (2 * i + 1) * S, P + (2 * i) * S, P + r2 * S, w, -1);
            i++;
        }
    }
    int y = 0;
    while (y < h) {
        xf16_inv_row(P + y * S, w, tE, tO);
        y++;
    }
}

void xf16_fwd_pyramid(short *P, int W, int L, int *lw, int *lh, short *tE, short *tO) {
    int l = 0;
    while (l < L) {
        xf16_fwd2_ip(P, W << l, lw[l], lh[l], tE, tO);
        l++;
    }
}

void xf16_inv_pyramid_to(short *P, int W, int L, int *lw, int *lh, int target_l, short *tE, short *tO) {
    int l = L - 1;
    while (l >= target_l) {
        xf16_inv2_ip(P, W << l, lw[l], lh[l], tE, tO);
        l--;
    }
}

/* --- 2D Reversible Integer Haar (exact match to pyr53.cpp) --- */
void haar_fwd_1d(short *in, int n, short *lo, short *hi) {
    int nh = n >> 1;
    int i = 0;
    while (i < nh) {
        int a = in[2 * i];
        int b = in[2 * i + 1];
        int d = b - a;
        lo[i] = a + (d >> 1);
        hi[i] = d;
        i++;
    }
    if (n & 1) lo[nh] = in[n - 1];
}

void haar_inv_1d(short *lo, short *hi, int n, short *out) {
    int nh = n >> 1;
    int i = 0;
    while (i < nh) {
        int d = hi[i];
        int a = lo[i] - (d >> 1);
        out[2 * i] = a;
        out[2 * i + 1] = a + d;
        i++;
    }
    if (n & 1) out[n - 1] = lo[nh];
}

/* Transforms cur (w*h) in-place to 1x1 DC, writes (w*h - 1) zigzagged details to det_out */
int haar_2d_fwd(short *cur_in, int w, int h, unsigned short *det_out) {
    int max_n = w * h + 16;
    short *cur = malloc(max_n * sizeof(short));
    short *nxt = malloc(max_n * sizeof(short));
    short *tmpL = malloc(max_n * sizeof(short));
    short *tmpH = malloc(max_n * sizeof(short));
    short *col = malloc((h + 16) * sizeof(short));
    short *clo = malloc((h + 16) * sizeof(short));
    short *chi = malloc((h + 16) * sizeof(short));
    memcpy(cur, cur_in, w * h * sizeof(short));

    int dpos = 0;
    while (w > 1 || h > 1) {
        int lw = (w + 1) >> 1;
        int hw = w >> 1;
        int lh = (h + 1) >> 1;
        int hh = h >> 1;
        if (w > 1) {
            int y = 0;
            while (y < h) {
                haar_fwd_1d(cur + y * w, w, tmpL + y * lw, tmpH + y * hw);
                y++;
            }
        } else {
            memcpy(tmpL, cur, h * lw * sizeof(short));
        }
        if (h > 1) {
            int x = 0;
            while (x < lw) {
                int y = 0;
                while (y < h) { col[y] = tmpL[y * lw + x]; y++; }
                haar_fwd_1d(col, h, clo, chi);
                y = 0;
                while (y < lh) { nxt[y * lw + x] = clo[y]; y++; }
                y = 0;
                while (y < hh) { det_out[dpos] = xf_zz16(chi[y]); dpos++; y++; }
                x++;
            }
            x = 0;
            while (x < hw) {
                int y = 0;
                while (y < h) { col[y] = tmpH[y * hw + x]; y++; }
                haar_fwd_1d(col, h, clo, chi);
                y = 0;
                while (y < lh) { det_out[dpos] = xf_zz16(clo[y]); dpos++; y++; }
                y = 0;
                while (y < hh) { det_out[dpos] = xf_zz16(chi[y]); dpos++; y++; }
                x++;
            }
        } else {
            memcpy(nxt, tmpL, lh * lw * sizeof(short));
            int x = 0;
            while (x < hw) { det_out[dpos] = xf_zz16(tmpH[x]); dpos++; x++; }
        }
        short *sw = cur; cur = nxt; nxt = sw;
        w = lw; h = lh;
    }
    int dc = cur[0];
    free(cur); free(nxt); free(tmpL); free(tmpH);
    free(col); free(clo); free(chi);
    return dc;
}

void haar_2d_inv(short *out, int dc, short *det, int W, int H) {
    int *sw = malloc(32 * sizeof(int));
    int *sh = malloc(32 * sizeof(int));
    int *soff = malloc(32 * sizeof(int));
    int ns = 0;
    int w = W;
    int h = H;
    int off = 0;
    while (w > 1 || h > 1) {
        int lw = (w + 1) >> 1;
        int hw = w >> 1;
        int lh = (h + 1) >> 1;
        int hh = h >> 1;
        sw[ns] = w; sh[ns] = h; soff[ns] = off;
        ns++;
        if (h > 1) off = off + lw * hh + hw * (lh + hh);
        else off = off + hw;
        w = lw; h = lh;
    }

    int max_n = W * H + 16;
    short *cur = malloc(max_n * sizeof(short));
    short *nxt = malloc(max_n * sizeof(short));
    short *tmpL = malloc(max_n * sizeof(short));
    short *tmpH = malloc(max_n * sizeof(short));
    short *col = malloc((H + 16) * sizeof(short));
    short *clo = malloc((H + 16) * sizeof(short));
    short *chi = malloc((H + 16) * sizeof(short));
    cur[0] = dc;

    int s = ns - 1;
    while (s >= 0) {
        w = sw[s]; h = sh[s];
        int lw = (w + 1) >> 1;
        int hw = w >> 1;
        int lh = (h + 1) >> 1;
        int hh = h >> 1;
        int p = soff[s];
        if (h > 1) {
            int x = 0;
            while (x < lw) {
                int y = 0;
                while (y < lh) { clo[y] = cur[y * lw + x]; y++; }
                y = 0;
                while (y < hh) { chi[y] = det[p]; p++; y++; }
                haar_inv_1d(clo, chi, h, col);
                y = 0;
                while (y < h) { tmpL[y * lw + x] = col[y]; y++; }
                x++;
            }
            x = 0;
            while (x < hw) {
                int y = 0;
                while (y < lh) { clo[y] = det[p]; p++; y++; }
                y = 0;
                while (y < hh) { chi[y] = det[p]; p++; y++; }
                haar_inv_1d(clo, chi, h, col);
                y = 0;
                while (y < h) { tmpH[y * hw + x] = col[y]; y++; }
                x++;
            }
        } else {
            memcpy(tmpL, cur, h * lw * sizeof(short));
            int x = 0;
            while (x < hw) { tmpH[x] = det[p]; p++; x++; }
        }
        if (w > 1) {
            int y = 0;
            while (y < h) {
                haar_inv_1d(tmpL + y * lw, tmpH + y * hw, w, nxt + y * w);
                y++;
            }
        } else {
            memcpy(nxt, tmpL, h * w * sizeof(short));
        }
        short *t = cur; cur = nxt; nxt = t;
        s--;
    }
    memcpy(out, cur, W * H * sizeof(short));
    free(sw); free(sh); free(soff);
    free(cur); free(nxt); free(tmpL); free(tmpH);
    free(col); free(clo); free(chi);
}
