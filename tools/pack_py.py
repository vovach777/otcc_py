#!/usr/bin/env python3
"""Pack a Python file (standalone or module) into a self-extracting lzma+base85 .py.

Usage:
    python3 tools/pack_py.py < in.py > out.py
    python3 tools/pack_py.py in.py > out.py
    python3 tools/pack_py.py in.py -o out.py
    python3 tools/pack_py.py in.py out.py
"""
import base64
import lzma
import sys


def pack_bytes(src: bytes) -> bytes:
    comp = lzma.compress(src, preset=6)
    b85 = base64.b85encode(comp).decode("ascii")
    # Pick a quote delimiter not present in b85 (base85 alphabet excludes both ' and " wait: b85 has no quotes!)
    # RFC1924/Python b85 alphabet: 0-9A-Za-z!#$%&()*+-;<=>?@^_`{|}~ (no ' or " or \)
    header = "#!/usr/bin/env python3\n" if src.startswith(b"#!") else ""
    body = (
        f"{header}import base64,lzma;"
        f"exec(compile(lzma.decompress(base64.b85decode(b'{b85}')),__file__,'exec'))\n"
    )
    return body.encode("ascii")


def main(argv=None):
    args = sys.argv[1:] if argv is None else list(argv)
    in_path = None
    out_path = None
    i = 0
    while i < len(args):
        a = args[i]
        if a == "-o" and i + 1 < len(args):
            out_path = args[i + 1]
            i += 2
        elif a in ("-h", "--help"):
            sys.stdout.write(__doc__)
            return 0
        elif in_path is None:
            in_path = a
            i += 1
        elif out_path is None:
            out_path = a
            i += 1
        else:
            sys.stderr.write(f"error: unexpected argument '{a}'\n")
            return 2

    if in_path is not None:
        with open(in_path, "rb") as f:
            src = f.read()
    else:
        src = sys.stdin.buffer.read()

    packed = pack_bytes(src)
    if out_path is not None:
        with open(out_path, "wb") as f:
            f.write(packed)
    else:
        sys.stdout.buffer.write(packed)
    return 0


if __name__ == "__main__":
    sys.exit(main())
