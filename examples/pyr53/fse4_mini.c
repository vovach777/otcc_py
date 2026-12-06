#include <stdlib.h>
#include <string.h>
#include "fse4_mini.h"

#ifndef __OTCC_PY__
int __bitwidth(int x) {
    return x ? (32 - __builtin_clz((unsigned int)x)) : 0;
}
#endif

int fse_bwv(int v) {
    return __bitwidth(v);
}

int fse_highbit(int v) {
    return __bitwidth(v) - 1;
}

int fse_unzz16(int z) {
    if (z & 1) return -((z + 1) >> 1);
    return z >> 1;
}

int fse_min_tl(int src_size, int max_sym) {
    int a = fse_highbit(src_size) + 1;
    int b = fse_highbit(max_sym) + 2;
    if (a < b) return a;
    return b;
}

int fse_opt_tl(int max_tl, int src_size, int max_sym) {
    int max_bits = fse_highbit(src_size - 1) - 2;
    int tl = max_tl;
    int min_bits = fse_min_tl(src_size, max_sym);
    if (tl == 0) tl = 11;
    if (max_bits < tl) tl = max_bits;
    if (min_bits > tl) tl = min_bits;
    if (tl < 5) tl = 5;
    if (tl > 12) tl = 12;
    return tl;
}

/* Exact integer normalization summing to (1 << tl), compatible with FSE_writeNCount / FSE_readNCount */
int fse_norm_count(short *norm, int tl, int *cnt, int total, int max_sym) {
    int ts = 1 << tl;
    int low_thr = total >> tl;
    int still = ts;
    int largest = 0;
    int largest_p = 0;
    int s = 0;

    while (s <= max_sym) {
        int c = cnt[s];
        if (c == 0) {
            norm[s] = 0;
        } else if (c <= low_thr) {
            norm[s] = -1;
            still = still - 1;
        } else {
            /* Compute floor(c * ts / total) without 32-bit overflow */
            int q = total / ts;
            int p = 0;
            if (q > 0 && c < 500000) {
                p = (c * ts + (total >> 1)) / total;
            } else {
                p = (c / total) * ts + ((c % total) * ts) / total;
            }
            if (p < 1) p = 1;
            if (p > largest_p) { largest_p = p; largest = s; }
            norm[s] = p;
            still = still - p;
        }
        s++;
    }

    if (still != 0) {
        if (norm[largest] + still >= 1) {
            norm[largest] = norm[largest] + still;
        } else {
            /* Distribute deficit/surplus across positive entries */
            s = 0;
            while (still < 0) {
                if (norm[s] > 1) {
                    norm[s] = norm[s] - 1;
                    still = still + 1;
                }
                s++;
                if (s > max_sym) s = 0;
            }
            while (still > 0) {
                if (norm[s] > 0) {
                    norm[s] = norm[s] + 1;
                    still = still - 1;
                }
                s++;
                if (s > max_sym) s = 0;
            }
        }
    }
    return tl;
}

int fse_write_ncount(unsigned char *dst, int dst_cap, short *norm, int max_sym, int tl) {
    int ts = 1 << tl;
    int remaining = ts + 1;
    int threshold = ts;
    int nb_bits = tl + 1;
    int bs = tl - 5;
    int bc = 4;
    int sym = 0;
    int alpha = max_sym + 1;
    int prev0 = 0;
    int out_pos = 0;

    while (sym < alpha && remaining > 1) {
        if (prev0) {
            int start = sym;
            while (sym < alpha && norm[sym] == 0) sym++;
            if (sym == alpha) break;
            while (sym >= start + 24) {
                start = start + 24;
                int ubs = (int)((unsigned int)bs + (65535u << bc));
                if (out_pos + 2 > dst_cap) return -1;
                dst[out_pos] = ubs & 255;
                dst[out_pos + 1] = (ubs >> 8) & 255;
                out_pos = out_pos + 2;
                bs = (int)((unsigned int)ubs >> 16);
            }
            while (sym >= start + 3) {
                start = start + 3;
                bs = (int)((unsigned int)bs + (3u << bc));
                bc = bc + 2;
            }
            bs = (int)((unsigned int)bs + ((unsigned int)(sym - start) << bc));
            bc = bc + 2;
            if (bc > 16) {
                if (out_pos + 2 > dst_cap) return -1;
                dst[out_pos] = bs & 255;
                dst[out_pos + 1] = (bs >> 8) & 255;
                out_pos = out_pos + 2;
                bs = (int)((unsigned int)bs >> 16);
                bc = bc - 16;
            }
        }
        int count = norm[sym];
        sym++;
        int maxv = (2 * threshold - 1) - remaining;
        if (count < 0) remaining = remaining + count;
        else remaining = remaining - count;
        count = count + 1;
        if (count >= threshold) count = count + maxv;
        bs = (int)((unsigned int)bs + ((unsigned int)count << bc));
        bc = bc + nb_bits;
        if (count < maxv) bc = bc - 1;
        prev0 = (count == 1) ? 1 : 0;
        if (remaining < 1) return -1;
        while (remaining < threshold) {
            nb_bits = nb_bits - 1;
            threshold = threshold >> 1;
        }
        if (bc > 16) {
            if (out_pos + 2 > dst_cap) return -1;
            dst[out_pos] = bs & 255;
            dst[out_pos + 1] = (bs >> 8) & 255;
            out_pos = out_pos + 2;
            bs = (int)((unsigned int)bs >> 16);
            bc = bc - 16;
        }
    }
    if (remaining != 1) return -1;
    if (out_pos + 2 > dst_cap) return -1;
    dst[out_pos] = bs & 255;
    dst[out_pos + 1] = (bs >> 8) & 255;
    out_pos = out_pos + ((bc + 7) >> 3);
    return out_pos;
}

int fse_nc_peek(unsigned char *src, int slen, int ip, int bc) {
    int b0 = (ip < slen) ? src[ip] : 0;
    int b1 = (ip + 1 < slen) ? src[ip + 1] : 0;
    int b2 = (ip + 2 < slen) ? src[ip + 2] : 0;
    int b3 = (ip + 3 < slen) ? src[ip + 3] : 0;
    int lo = b0 | (b1 << 8) | (b2 << 16);
    if (bc == 0) return lo | ((b3 & 127) << 24);
    return (lo >> bc) | ((b3 << (24 - bc)) & 16777215);
}

int fse_read_ncount(short *norm, int *max_sym_out, int *tl_out, unsigned char *src, int src_len) {
    int max_sv = max_sym_out[0];
    memset(norm, 0, (max_sv + 1) * sizeof(short));
    if (src_len < 1) return -1;

    int ip = 0;
    int bc = 0;
    int bs = fse_nc_peek(src, src_len, ip, bc);
    int tl = (bs & 15) + 5;
    if (tl > 13) return -1;
    tl_out[0] = tl;
    bc = 4;
    int remaining = (1 << tl) + 1;
    int threshold = 1 << tl;
    int nb_bits = tl + 1;
    int charnum = 0;
    int prev0 = 0;

    while (remaining > 1 && charnum <= max_sv) {
        if (prev0) {
            int n0 = charnum;
            bs = fse_nc_peek(src, src_len, ip, bc);
            while ((bs & 65535) == 65535) {
                n0 = n0 + 24;
                ip = ip + 2;
                bs = fse_nc_peek(src, src_len, ip, bc);
            }
            while ((bs & 3) == 3) {
                n0 = n0 + 3;
                bc = bc + 2;
                ip = ip + (bc >> 3);
                bc = bc & 7;
                bs = fse_nc_peek(src, src_len, ip, bc);
            }
            n0 = n0 + (bs & 3);
            bc = bc + 2;
            ip = ip + (bc >> 3);
            bc = bc & 7;
            if (n0 > max_sv) return -1;
            while (charnum < n0) { norm[charnum] = 0; charnum++; }
        }
        bs = fse_nc_peek(src, src_len, ip, bc);
        int maxv = (2 * threshold - 1) - remaining;
        int count = 0;
        if ((bs & (threshold - 1)) < maxv) {
            count = bs & (threshold - 1);
            bc = bc + nb_bits - 1;
        } else {
            count = bs & (2 * threshold - 1);
            if (count >= threshold) count = count - maxv;
            bc = bc + nb_bits;
        }
        count = count - 1;
        if (count < 0) remaining = remaining + count;
        else remaining = remaining - count;
        norm[charnum] = count;
        charnum++;
        prev0 = (count == 0) ? 1 : 0;
        while (remaining < threshold) {
            nb_bits = nb_bits - 1;
            threshold = threshold >> 1;
        }
        ip = ip + (bc >> 3);
        bc = bc & 7;
    }
    if (remaining != 1) return -1;
    max_sym_out[0] = charnum - 1;
    ip = ip + ((bc + 7) >> 3);
    return ip;
}

int fse_build_ctable(unsigned short *st_tab, int *sym_dfs, int *sym_dnb, short *norm, int max_sym, int tl) {
    int ts = 1 << tl;
    int mask = ts - 1;
    int step = (ts >> 1) + (ts >> 3) + 3;
    int hi = ts - 1;
    int *cumul = malloc((max_sym + 3) * sizeof(int));
    unsigned short *tsym = malloc(ts * sizeof(unsigned short));

    cumul[0] = 0;
    int u = 1;
    while (u <= max_sym + 1) {
        if (norm[u - 1] == -1) {
            cumul[u] = cumul[u - 1] + 1;
            tsym[hi] = u - 1;
            hi = hi - 1;
        } else {
            cumul[u] = cumul[u - 1] + norm[u - 1];
        }
        u++;
    }
    cumul[max_sym + 1] = ts + 1;

    int pos = 0;
    int s = 0;
    while (s <= max_sym) {
        int freq = norm[s];
        int k = 0;
        while (k < freq) {
            tsym[pos] = s;
            pos = (pos + step) & mask;
            while (pos > hi) pos = (pos + step) & mask;
            k++;
        }
        s++;
    }
    if (pos != 0) { free(cumul); free(tsym); return -1; }

    u = 0;
    while (u < ts) {
        int sym = tsym[u];
        st_tab[cumul[sym]] = ts + u;
        cumul[sym] = cumul[sym] + 1;
        u++;
    }

    int total = 0;
    s = 0;
    while (s <= max_sym) {
        int n = norm[s];
        if (n == 0) {
            sym_dnb[s] = ((tl + 1) << 16) - ts;
            sym_dfs[s] = 0;
        } else if (n == -1 || n == 1) {
            sym_dnb[s] = (tl << 16) - ts;
            sym_dfs[s] = total - 1;
            total = total + 1;
        } else {
            int max_out = tl - fse_highbit(n - 1);
            int min_st = n << max_out;
            sym_dnb[s] = (max_out << 16) - min_st;
            sym_dfs[s] = total - n;
            total = total + n;
        }
        s++;
    }
    free(cumul);
    free(tsym);
    return 0;
}

/* Pack decode table entry into signed int32:
   bits 0..15: newStateBase (0..4095)
   bits 16..19: nbBits (0..12)
   bits 20..31: signed value (unzz16(s) in -512..511, or s in 0..1023 -> signed 12-bit via arithmetic >> 20!)
   Note: for do_unzz==0 (e25, s in 0..24), s << 20 is positive; for do_unzz==1 (s in 0..1023, unzz in -512..511),
   (val << 20) >> 20 recovers exact signed value! */
int fse_build_dtable(int *T, short *norm, int max_sym, int tl, int do_unzz) {
    int ts = 1 << tl;
    int mask = ts - 1;
    int step = (ts >> 1) + (ts >> 3) + 3;
    int hi = ts - 1;
    unsigned short *nxt = malloc((max_sym + 2) * sizeof(unsigned short));

    int s = 0;
    while (s <= max_sym) {
        if (norm[s] == -1) {
            T[hi] = s;
            hi = hi - 1;
            nxt[s] = 1;
        } else {
            nxt[s] = norm[s];
        }
        s++;
    }

    int pos = 0;
    s = 0;
    while (s <= max_sym) {
        int freq = norm[s];
        int k = 0;
        while (k < freq) {
            T[pos] = s;
            pos = (pos + step) & mask;
            while (pos > hi) pos = (pos + step) & mask;
            k++;
        }
        s++;
    }
    if (pos != 0) { free(nxt); return -1; }

    int u = 0;
    while (u < ts) {
        int sym = T[u];
        int ns = nxt[sym];
        nxt[sym] = ns + 1;
        int nb = tl - fse_bwv(ns) + 1;
        int val = do_unzz ? fse_unzz16(sym) : sym;
        int base = ((ns << nb) - ts) & 65535;
        /* Store signed value in upper bits via arithmetic shift */
        T[u] = (int)((unsigned int)base | ((unsigned int)nb << 16) | ((unsigned int)val << 20));
        u++;
    }
    free(nxt);
    return 0;
}

/* --- Reverse LSB-first bitstream writer (exact BIT_CStream layout) --- */
unsigned char *g_bc_buf;
int g_bc_len;
int g_bc_acc;
int g_bc_cnt;

void bc_init(unsigned char *buf) {
    g_bc_buf = buf;
    g_bc_len = 0;
    g_bc_acc = 0;
    g_bc_cnt = 0;
}

void bc_add(int val, int nb) {
    if (nb == 0) return;
    int mask = (1 << nb) - 1;
    g_bc_acc = (int)((unsigned int)g_bc_acc | ((unsigned int)(val & mask) << g_bc_cnt));
    g_bc_cnt = g_bc_cnt + nb;
    while (g_bc_cnt >= 8) {
        g_bc_buf[g_bc_len] = g_bc_acc & 255;
        g_bc_len = g_bc_len + 1;
        g_bc_acc = (g_bc_acc >> 8) & 16777215;
        g_bc_cnt = g_bc_cnt - 8;
    }
}

int bc_close() {
    bc_add(1, 1);
    if (g_bc_cnt > 0) {
        g_bc_buf[g_bc_len] = g_bc_acc & 255;
        g_bc_len = g_bc_len + 1;
        g_bc_acc = 0;
        g_bc_cnt = 0;
    }
    return g_bc_len;
}

/* --- Reverse bitstream reader (exact BIT_DStream layout) --- */
unsigned char *g_bd_buf;
int g_bd_pos;
int g_bd_acc;
int g_bd_cnt;

int bd_init(unsigned char *buf, int slen) {
    if (slen < 1) return -1;
    int last = buf[slen - 1];
    if (last == 0) return -1;
    int hb = fse_bwv(last) - 1;
    g_bd_buf = buf;
    g_bd_pos = slen - 1;
    g_bd_acc = last & ((1 << hb) - 1);
    g_bd_cnt = hb;
    return slen;
}

int bd_read(int nb) {
    if (nb == 0) return 0;
    while (g_bd_cnt < nb) {
        int b = 0;
        if (g_bd_pos > 0) {
            g_bd_pos = g_bd_pos - 1;
            b = g_bd_buf[g_bd_pos];
        }
        g_bd_acc = (g_bd_acc << 8) | b;
        g_bd_cnt = g_bd_cnt + 8;
    }
    g_bd_cnt = g_bd_cnt - nb;
    int v = (g_bd_acc >> g_bd_cnt) & ((1 << nb) - 1);
    g_bd_acc = g_bd_acc & ((1 << g_bd_cnt) - 1);
    return v;
}
