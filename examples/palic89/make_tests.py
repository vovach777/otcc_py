"""Generate edge-size PPM test images (noise, gradients, flat) for palic89."""
import os
import random
import sys

out = sys.argv[1] if len(sys.argv) > 1 else "tests"
os.makedirs(out, exist_ok=True)
rng = random.Random(1)


def write(name, w, h, pix):
    with open(os.path.join(out, name), "wb") as f:
        f.write(b"P6\n%d %d\n255\n" % (w, h))
        f.write(bytes(pix))


def noise(w, h):
    return [rng.randrange(256) for _ in range(w * h * 3)]


def gradient(w, h):
    p = []
    for y in range(h):
        for x in range(w):
            p += [(x * 7 + y) & 255, (y * 5) & 255, (x ^ y) & 255]
    return p


sizes = [(1, 1), (1, 37), (37, 1), (63, 65), (64, 64), (65, 63), (513, 7), (97, 101), (128, 3), (3, 130)]
for w, h in sizes:
    write(f"noise_{w}x{h}.ppm", w, h, noise(w, h))
    write(f"grad_{w}x{h}.ppm", w, h, gradient(w, h))
write("flat_70x70.ppm", 70, 70, [200, 10, 99] * (70 * 70))
write("black_64x64.ppm", 64, 64, [0] * (64 * 64 * 3))
write("white_65x129.ppm", 65, 129, [255] * (65 * 129 * 3))
# extremes of the RCT: alternate saturated colours
p = []
for i in range(80 * 80):
    p += [[255, 0, 255], [0, 255, 0], [255, 255, 0], [0, 0, 255]][(i * 7 + i // 80) % 4]
write("extreme_80x80.ppm", 80, 80, p)
print("ok", len(os.listdir(out)))
