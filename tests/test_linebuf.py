"""C-like stdio buffering & signals in otcc_py runtime:
- Default: line-buffered on TTY (isatty), 64 KiB block-buffered on pipe/file.
- --line-buffered: force line buffering even on pipes/files.
- exit(nonzero) flushes stdout (matching C stdio).
- getchar() reads chunks (read1) so interactive line-by-line input works.
- BrokenPipeError exits 141 quietly (SIGPIPE), Ctrl+C exits 130 quietly.
"""
import os
import signal
import subprocess
import sys
import tempfile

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

EXIT_NONZERO = r"""
#include <stdio.h>
#include <stdlib.h>
int main() {
    printf("bye %d\n", 7);
    putchar('!');
    exit(3);
    return 0;
}
"""

INTERACTIVE_ECHO = r"""
#include <stdio.h>
int main() {
    int c;
    printf("ready:");
    while (1) {
        c = getchar();
        if (c < 0 || c == '\n') break;
        putchar(c);
    }
    putchar('\n');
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
        # 1. output before a runtime error: flushed with --line-buffered, buffered (<64K) in pipe without it
        lb = build(td, "crash", THEN_CRASH, ["--line-buffered"])
        r = subprocess.run([sys.executable, lb], capture_output=True)
        assert r.returncode == 1 and r.stdout == b"before\nx\n", (r.returncode, r.stdout)
        assert b"integer division by zero" in r.stderr, r.stderr
        plain = build(td, "crash", THEN_CRASH, [])
        r = subprocess.run([sys.executable, plain], capture_output=True)
        assert r.returncode == 1 and r.stdout == b"", (r.returncode, r.stdout)
        n += 2

        # 2. exit(nonzero) flushes stdout in both modes (matching C stdio)
        for flags in ([], ["--line-buffered"]):
            ex = build(td, "exitnz", EXIT_NONZERO, flags)
            r = subprocess.run([sys.executable, ex], capture_output=True)
            assert r.returncode == 3 and r.stdout == b"bye 7\n!", (flags, r.returncode, r.stdout)
        n += 1

        # 3. same bytes as default mode when the program ends normally (>64 KiB without newline)
        lb = build(td, "nonl", NO_NEWLINE, ["--line-buffered"])
        plain = build(td, "nonl", NO_NEWLINE, [])
        a = subprocess.run([sys.executable, lb], capture_output=True, check=True).stdout
        b = subprocess.run([sys.executable, plain], capture_output=True, check=True).stdout
        assert a == b == b"." * 70000, (len(a), len(b))
        n += 1

        if hasattr(subprocess, "Popen"):           # not in the sandbox shim
            # 4. --line-buffered on pipe: streams lines; Ctrl+C -> 130, empty stderr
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

            # 5. default on pipe: 64 KiB block-buffered (streams blocks, no unbounded RAM growth)
            plain = build(td, "forever", FOREVER, [])
            p = subprocess.Popen([sys.executable, plain], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            chunk = p.stdout.read(65536)
            assert len(chunk) == 65536 and chunk.startswith(b"frame 0\n#\n"), len(chunk)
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

            # 6. BrokenPipeError (prog | head): quiet exit 141, empty stderr
            p = subprocess.Popen([sys.executable, lb], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            first = p.stdout.readline()
            assert first == b"frame 0\n", first
            p.stdout.close()
            rc = p.wait(timeout=10)
            err = p.stderr.read()
            p.stderr.close()
            assert rc == 141 and err == b"", (rc, err[-300:])
            n += 1

            # 7. interactive getchar() does not wait for EOF, flushes prompt when line-buffered
            echo = build(td, "echo", INTERACTIVE_ECHO, ["--line-buffered"])
            p = subprocess.Popen([sys.executable, echo],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            prompt = p.stdout.read(6)
            assert prompt == b"ready:", prompt
            p.stdin.write(b"hello\n")
            p.stdin.flush()
            # Intentionally do NOT close p.stdin before reading response!
            reply = p.stdout.readline()
            assert reply == b"hello\n", reply
            rc = p.wait(timeout=10)
            err = p.stderr.read()
            p.stdin.close()
            p.stdout.close()
            p.stderr.close()
            assert rc == 0 and err == b"", (rc, err)
            n += 1

            # 8. default on TTY (no --line-buffered flag): auto line-buffered via isatty()
            try:
                import pty
                m_fd, s_fd = pty.openpty()
            except Exception:
                m_fd = s_fd = -1
            if m_fd >= 0:
                p = subprocess.Popen([sys.executable, plain], stdout=s_fd, stderr=subprocess.PIPE)
                os.close(s_fd)
                buf = b""
                while b"frame 1" not in buf and len(buf) < 4096:
                    buf += os.read(m_fd, 256)
                assert b"frame 0" in buf and b"frame 1" in buf, buf
                p.send_signal(signal.SIGINT)
                try:
                    rc = p.wait(timeout=10)
                finally:
                    if p.poll() is None:
                        p.kill()
                os.close(m_fd)
                err = p.stderr.read()
                p.stderr.close()
                assert rc == 130 and err == b"", (rc, err[-300:])
                n += 1

    print(f"stdio buffering: {n} checks passed")


if __name__ == "__main__":
    main()
