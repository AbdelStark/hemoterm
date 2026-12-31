#!/usr/bin/env python3
import os
import re
import signal
import struct
import subprocess
import tempfile
import time

import terminal

ROOT = terminal.ROOT


def expect(cond, message):
    terminal.expect(cond, message)


def build_probe(path):
    terminal.build_probe(path)


def set_winsize(fd, rows, cols):
    terminal.fcntl.ioctl(fd, terminal.termios.TIOCSWINSZ, struct.pack("HHHH", rows, cols, 0, 0))


def rss_kb(pid):
    out = subprocess.check_output(["ps", "-o", "rss=", "-p", str(pid)], text=True)
    return int(out.strip() or "0")


def last_fresh(data):
    mark = data.rfind(b"\x1b[m\x1b[H\x1b[2J")
    if mark < 0:
        return data
    prefix = b"\x1b[?2026h"
    if mark >= len(prefix) and data[mark - len(prefix) : mark] == prefix:
        return data[mark - len(prefix) :]
    return data[mark:]


def vt_screen(probe, rows, cols, data):
    data = last_fresh(data)
    with tempfile.NamedTemporaryFile(delete=False) as tmp:
        tmp.write(data)
        path = tmp.name
    try:
        run = subprocess.run(
            [probe, "vtcheck", str(rows), str(cols), path],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
    finally:
        os.unlink(path)
    expect(run.returncode == 0, f"vtcheck failed: {run.stderr!r}")
    return run.stdout.decode("utf-8", "replace")


def expect_words(screen, what):
    """The stream is `word1 word2 ..`. A frame that is lost leaves cells of older frames between them."""
    numbers = [int(n) for n in re.findall(r"word(\d+)", "".join(screen.split("\n")[:-2]))]
    # The first and the last one may be cut.
    numbers = numbers[1:-1]
    expect(len(numbers) > 20, f"stream text missing {what}:\n{screen}")
    expect(numbers == list(range(numbers[0], numbers[0] + len(numbers))), f"torn screen {what}:\n{screen}")


def whole_frames(data):
    return data[: data.rfind(b"\x1b[?2026l") + len(b"\x1b[?2026l")]


def start_demo(probe):
    session = terminal.spawn(probe, ["demo"])
    fd = session["master"]
    set_winsize(fd, 24, 80)
    out = terminal.read_until(fd, lambda b: terminal.ENTER in b, 2.0)
    expect(terminal.ENTER in out, f"setup bytes missing: {out!r}")
    os.write(fd, terminal.QUERY_REPLY)
    out = terminal.read_until(fd, lambda b: b"streaming" in b and b"demo" in b, 3.0)
    expect(b"streaming" in out and b"demo" in out, f"demo produced no frame: {out!r}")
    expect(b"\x1b[2J" in out, f"first frame was not fresh: {out!r}")
    return session, out


def stop_demo(session, out):
    os.kill(session["pid"], signal.SIGTERM)
    out, status = terminal.wait_exit(session, out)
    terminal.finish(session)
    return out, status


def test_resize(probe):
    session, out = start_demo(probe)
    fd = session["master"]
    rows, cols = 24, 80
    for i in range(100):
        rows = 20 + (i % 12)
        cols = 60 + (i % 30)
        set_winsize(fd, rows, cols)
        os.kill(session["pid"], signal.SIGWINCH)
        time.sleep(0.01)
        chunk = terminal.read_some(fd, 0.01)
        if chunk:
            out += chunk
    marker = len(out)
    deadline = time.time() + 2.0
    while time.time() < deadline:
        chunk = terminal.read_some(fd, 0.05)
        if chunk:
            out += chunk
        if b"\x1b[2J" in out[marker:]:
            break
    out = terminal.drain(fd, out, 0.3)
    screen = vt_screen(probe, rows, cols, whole_frames(out))
    expect("demo" in screen, f"status model missing after resizes:\n{screen}")
    expect("streaming" in screen, f"status mode missing after resizes:\n{screen}")
    expect_words(screen, "after resizes")
    stop_demo(session, out)


def test_stall(probe):
    session, out = start_demo(probe)
    fd = session["master"]
    before = rss_kb(session["pid"])
    # The terminal does not read, so only part of what the demo draws can be sent.
    time.sleep(2.0)
    after = rss_kb(session["pid"])
    expect(after < before + 16384, f"rss grew from {before} KiB to {after} KiB during a 2s stall")
    out = terminal.drain(fd, out, 0.6)
    screen = vt_screen(probe, 24, 80, whole_frames(out))
    expect("streaming" in screen, f"last frame missing after stall:\n{screen}")
    expect_words(screen, "after stall")
    stop_demo(session, out)


def test_key(probe):
    session, out = start_demo(probe)
    fd = session["master"]
    os.write(fd, b"x")
    deadline = time.time() + 2.0
    seen = False
    while time.time() < deadline:
        chunk = terminal.read_some(fd, 0.05)
        if chunk:
            out += chunk
        screen = vt_screen(probe, 24, 80, out)
        if "x" in screen:
            seen = True
            break
    expect(seen, f"key was not handled while the stream ran:\n{vt_screen(probe, 24, 80, out)}")
    stop_demo(session, out)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        probe = os.path.join(tmp, "termprobe")
        build_probe(probe)
        test_resize(probe)
        test_stall(probe)
        test_key(probe)
    print("loop: ok")


if __name__ == "__main__":
    main()
