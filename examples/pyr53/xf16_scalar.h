/* xf16_scalar.h - Reversible integer 5/3 wavelet pyramid, RCT/iRCT, and 2D integer Haar */

void xf16_rct(unsigned char *rgb, int n, short *Y, short *U, short *V);
void xf16_irct(short *Y, short *U, short *V, int n, unsigned char *rgb);
void xf16_irct_clamp(short *Y, short *U, short *V, int n, unsigned char *rgb);

void xf16_fwd2_ip(short *P, int S, int w, int h, short *tE, short *tO);
void xf16_inv2_ip(short *P, int S, int w, int h, short *tE, short *tO);

void xf16_fwd_pyramid(short *P, int W, int L, int *lw, int *lh, short *tE, short *tO);
void xf16_inv_pyramid_to(short *P, int W, int L, int *lw, int *lh, int target_l, short *tE, short *tO);

int haar_2d_fwd(short *cur, int w, int h, unsigned short *det_out);
void haar_2d_inv(short *out, int dc, short *det, int W, int H);
