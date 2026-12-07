"""--line-buffered: stdout goes out at each newline (C line buffering), so a
program that never returns from main (an animation like the IOCCC donut)
shows its output; Ctrl+C exits 130 quietly instead of a 'runtime error'.
Without the flag stdout is still written once, when main returns."""
import os
import signal
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")

FOREVER = r"""
int main() {
    int i;
    i = 0;
    while (1) {
        printf("frame %d\n", i);
        putchar('#'); putchar('\n');
        i = i + 1;
    }
    return 0;
}
"""

THEN_CRASH = r"""
int div(int a, int b) { return a / b; }
int main() {
    printf("before\n");
    putchar('x'); putchar('\n');
    return div(1, 0);
}
"""

NO_NEWLINE = r"""
int main() {
    int i;
    i = 0;
    while (i < 70000) { putchar('.'); i = i + 1; }
    return 0;
}
"""


def build(td, name, src, flags):
    with open(os.path.join(td, name + ".c"), "w") as f:
        f.write(src)
    r = subprocess.run([sys.executable, OTCC] + flags + ["--src", name + ".c"],
                       input=src.encode(), capture_output=True, check=True)
    p = os.path.join(td, name + ("_lb" if flags else "") + ".py")
    with open(p, "wb") as f:
        f.write(r.stdout)
    return p


def main():
    n = 0
    with tempfile.TemporaryDirectory() as td:
        # 1. output that precedes a runtime error is already out with --line-buffered
        lb = build(td, "crash", THEN_CRASH, ["--line-buffered"])
        r = subprocess.run([sys.executable, lb], capture_output=True)
        assert r.returncode == 1 and r.stdout == b"before\nx\n", (r.returncode, r.stdout)
        assert b"integer division by zero" in r.stderr, r.stderr
        plain = build(td, "crash", THEN_CRASH, [])
        r = subprocess.run([sys.executable, plain], capture_output=True)
        assert r.returncode == 1 and r.stdout == b"", (r.returncode, r.stdout)
        n += 2

        # 2. same bytes as the default mode when the program ends normally
        lb = build(td, "nonl", NO_NEWLINE, ["--line-buffered"])
        plain = build(td, "nonl", NO_NEWLINE, [])
        a = subprocess.run([sys.executable, lb], capture_output=True, check=True).stdout
        b = subprocess.run([sys.executable, plain], capture_output=True, check=True).stdout
        assert a == b == b"." * 70000, (len(a), len(b))
        n += 1

        # 3. main never returns: lines stream; Ctrl+C -> exit 130, nothing on stderr
        if hasattr(subprocess, "Popen"):           # not in the sandbox shim
            lb = build(td, "forever", FOREVER, ["--line-buffered"])
            p = subprocess.Popen([sys.executable, lb], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            lines = [p.stdout.readline() for _ in range(6)]
            assert lines[:2] == [b"frame 0\n", b"#\n"] and lines[4] == b"frame 2\n", lines
            p.send_signal(signal.SIGINT)
            try:
                rc = p.wait(timeout=10)
            finally:
                if p.poll() is None:
                    p.kill()
            err = p.stderr.read()
            p.stdout.close()
            p.stderr.close()
            assert rc == 130 and err == b"", (rc, err[-300:])
            n += 1

            plain = build(td, "forever", FOREVER, [])
            p = subprocess.Popen([sys.executable, plain], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            time.sleep(1.0)
            p.send_signal(signal.SIGINT)
            rc = p.wait(timeout=10)
            out, err = p.stdout.read(), p.stderr.read()
            p.stdout.close()
            p.stderr.close()
            assert rc == 130 and out == b"" and err == b"", (rc, out[:60], err[-300:])
            n += 1
    print(f"line-buffered stdout: {n} checks passed")


if __name__ == "__main__":
    main()
