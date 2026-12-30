#!/usr/bin/env python3
import errno
import fcntl
import os
import pty
import select
import signal
import struct
import subprocess
import sys
import tempfile
import termios
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
ENTER = b"\x1b[?1049h\x1b[?7l\x1b[?2004h\x1b[?2026$p"
EXIT = b"\x1b[?2026l\x1b[m\x1b[?2004l\x1b[?7h\x1b[?25h\x1b[?1049l"
QUERY_REPLY = b"\x1b[?2026;2$y"


def fail(message):
    print(message, file=sys.stderr)
    sys.exit(1)


def build_probe(path):
    subprocess.check_call(
        ["blood", "build", "hemoterm.termprobe.main", "-o", path],
        cwd=ROOT,
    )


def set_winsize(fd):
    fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0))


def is_cooked(fd):
    attrs = termios.tcgetattr(fd)
    return bool(attrs[3] & termios.ICANON) and bool(attrs[3] & termios.ECHO)


def read_some(fd, timeout):
    ready, _, _ = select.select([fd], [], [], timeout)
    if fd not in ready:
        return b""
    try:
        return os.read(fd, 4096)
    except OSError as err:
        if err.errno in (errno.EIO, errno.EBADF):
            return b""
        raise


def read_until(fd, pred, timeout):
    out = b""
    deadline = time.time() + timeout
    while time.time() < deadline:
        chunk = read_some(fd, 0.05)
        if chunk:
            out += chunk
            if pred(out):
                return out
        elif pred(out):
            return out
    return out


def drain(fd, out, timeout=0.3):
    deadline = time.time() + timeout
    while time.time() < deadline:
        chunk = read_some(fd, 0.05)
        if not chunk:
            continue
        out += chunk
    return out


def attach_slave(slave):
    if hasattr(os, "login_tty"):
        os.login_tty(slave)
        return
    os.setsid()
    fcntl.ioctl(slave, termios.TIOCSCTTY, 0)
    os.dup2(slave, 0)
    os.dup2(slave, 1)
    os.dup2(slave, 2)
    if slave > 2:
        os.close(slave)


def spawn(probe, args):
    master, slave = pty.openpty()
    set_winsize(slave)
    pid = os.fork()
    if pid == 0:
        os.close(master)
        attach_slave(slave)
        os.execv(probe, [probe] + args)
        os._exit(127)
    return pid, master, slave


def close_pty(master, slave):
    os.close(master)
    os.close(slave)


def wait_exit(pid, fd, out, timeout=3.0):
    deadline = time.time() + timeout
    status = None
    while time.time() < deadline:
        chunk = read_some(fd, 0.05)
        if chunk:
            out += chunk
        waited, st = os.waitpid(pid, os.WNOHANG)
        if waited:
            status = st
            out = drain(fd, out)
            break
    if status is None:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        fail("probe did not exit")
    return out, status


def expect(cond, message):
    if not cond:
        fail(message)


def test_not_terminal(probe):
    run = subprocess.run(
        [probe],
        cwd=ROOT,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    err = run.stderr.decode("utf-8", "replace")
    expect(run.returncode == 1, f"non-terminal exit {run.returncode}, want 1")
    expect("error[HT703]:" in err, f"non-terminal stderr missing HT703: {err!r}")
    expect("run" in err, f"non-terminal stderr does not suggest run: {err!r}")


def test_unanswered(probe):
    start = time.time()
    pid, fd, slave = spawn(probe, ["once"])
    out = read_until(fd, lambda b: ENTER in b, 2.0)
    expect(ENTER in out, f"setup bytes missing: {out!r}")
    expect(not is_cooked(fd), "terminal stayed cooked after open")
    out, status = wait_exit(pid, fd, out)
    elapsed = time.time() - start
    expect(os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0, f"unanswered status {status}")
    expect(b"SYNC=0" in out, f"unanswered query set sync: {out!r}")
    expect(EXIT in out, f"exit bytes missing: {out!r}")
    expect(is_cooked(fd), "terminal not restored after normal exit")
    expect(elapsed >= 0.08, f"query returned too quickly: {elapsed:.3f}s")
    expect(elapsed < 2.0, f"query waited too long: {elapsed:.3f}s")
    close_pty(fd, slave)


def test_answered(probe):
    pid, fd, slave = spawn(probe, ["once"])
    out = read_until(fd, lambda b: ENTER in b, 2.0)
    expect(ENTER in out, f"setup bytes missing: {out!r}")
    os.write(fd, QUERY_REPLY)
    out, status = wait_exit(pid, fd, out)
    expect(os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0, f"answered status {status}")
    expect(b"SYNC=1" in out, f"supported reply did not set sync: {out!r}")
    expect(EXIT in out, f"exit bytes missing: {out!r}")
    expect(is_cooked(fd), "terminal not restored after answered query")
    close_pty(fd, slave)


def test_present(probe):
    pid, fd, slave = spawn(probe, ["present"])
    out, status = wait_exit(pid, fd, b"")
    expect(os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0, f"present status {status}")
    expect(b"FRAME" in out, f"TtyRender did not write the frame: {out!r}")
    expect(EXIT in out, f"exit bytes missing after present: {out!r}")
    expect(is_cooked(fd), "terminal not restored after present")
    close_pty(fd, slave)


def test_trap(probe):
    pid, fd, slave = spawn(probe, ["trap"])
    out, status = wait_exit(pid, fd, b"")
    expect(os.WIFEXITED(status) and os.WEXITSTATUS(status) == 101, f"trap status {status}")
    expect(EXIT in out, f"exit bytes missing after trap: {out!r}")
    expect(is_cooked(fd), "terminal not restored after trap")
    close_pty(fd, slave)


def test_signal(probe, sig, name):
    pid, fd, slave = spawn(probe, ["hold"])
    out = read_until(fd, lambda b: b"SYNC=" in b, 2.0)
    expect(b"SYNC=" in out, f"{name}: open did not finish: {out!r}")
    expect(not is_cooked(fd), f"{name}: terminal stayed cooked after open")
    os.kill(pid, sig)
    out, status = wait_exit(pid, fd, out)
    expect(os.WIFSIGNALED(status) and os.WTERMSIG(status) == sig, f"{name} status {status}")
    expect(EXIT in out, f"exit bytes missing after {name}: {out!r}")
    expect(is_cooked(fd), f"terminal not restored after {name}")
    close_pty(fd, slave)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        probe = os.path.join(tmp, "termprobe")
        build_probe(probe)
        test_not_terminal(probe)
        test_unanswered(probe)
        test_answered(probe)
        test_present(probe)
        test_trap(probe)
        test_signal(probe, signal.SIGTERM, "SIGTERM")
        test_signal(probe, signal.SIGHUP, "SIGHUP")
    print("terminal: ok")


if __name__ == "__main__":
    main()
