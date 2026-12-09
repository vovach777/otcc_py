#!/usr/bin/env python3
"""Deterministic 1000x333 PPM for the palic89 speed metric (gradients, texture, noise, flat areas)."""
import random, sys
W, H = 1000, 333
rng = random.Random(20261209)
px = bytearray()
for y in range(H):
    for x in range(W):
        if x < 300:   r, g, b = (x * 255 // 299, y * 255 // 332, (x ^ y) & 255)
        elif x < 600: v = (x * 7 + y * 13 + rng.randrange(24)) & 255; r, g, b = (v, v // 2 + 40, 255 - v)
        elif x < 800: r, g, b = (rng.randrange(256), rng.randrange(256), rng.randrange(256))
        else:         r, g, b = ((200, 30, 90) if (x // 25 + y // 25) & 1 else (20, 180, 220))
        px += bytes((r, g, b))
sys.stdout.buffer.write(b'P6\n%d %d\n255\n' % (W, H) + bytes(px))
