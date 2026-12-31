#!/usr/bin/env python3
"""Kills a process that changes files, 200 times, and checks that the next start repairs what it left.

On macOS it also fills a small disk image.
"""
import os
import random
import signal
import subprocess
import sys
import tempfile
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
RUNS = 200
# A log keeps every version of every file, so it does not serve all runs.
RUNS_PER_SESSION = 20


def fail(message):
    print(message, file=sys.stderr)
    sys.exit(1)


def temporary_files(work):
    return [name for _, _, names in os.walk(work) for name in names if name.startswith(".hemoterm-")]


def left_open(work, state):
    """Whether the killed process was in the middle of a change."""
    with open(os.path.join(state, "s.jsonl"), "rb") as log:
        lines = log.read().split(b"\n")
    torn = lines[-1] != b""
    is_open = len(lines) > 1 and b'"kind":"intent"' in lines[-2]
    return torn or is_open or bool(temporary_files(work))


def start(probe, work, state, seed):
    child = subprocess.Popen([probe, "change", work, state, str(seed)], stderr=subprocess.PIPE)
    if child.stderr.readline() != b"ready\n":
        fail(f"run {seed}: did not start")
    return child


def recover(probe, work, state, what):
    done = subprocess.run([probe, "recover", work, state], capture_output=True, text=True, timeout=60)
    if done.returncode != 0:
        fail(f"{what}: {done.stderr.strip()}")
    if temporary_files(work):
        fail(f"{what}: temporary files are left")


def kill_runs(probe, base, rng):
    hit = 0
    for run in range(RUNS):
        if run % RUNS_PER_SESSION == 0:
            work = os.path.join(base, f"work{run}")
            state = os.path.join(base, f"state{run}")
            os.mkdir(work)
        child = start(probe, work, state, run)
        time.sleep(rng.uniform(0, 0.06))
        child.send_signal(signal.SIGKILL)
        if child.wait() != -signal.SIGKILL:
            fail(f"run {run}: ended by itself: {child.stderr.read().decode()}")
        child.stderr.close()
        hit += left_open(work, state)
        recover(probe, work, state, f"run {run}")
    # Otherwise the kills came between the changes and tested nothing.
    if hit < RUNS // 10:
        fail(f"only {hit} of {RUNS} kills hit a change")
    print(f"kill: ok, {hit} of {RUNS} kills hit a change")


def full_disk(probe, base):
    image = os.path.join(base, "small.dmg")
    work = os.path.join(base, "small")
    state = os.path.join(base, "small-state")
    os.mkdir(work)
    subprocess.check_call(["hdiutil", "create", "-quiet", "-size", "8m", "-fs", "HFS+", image])
    subprocess.check_call(["hdiutil", "attach", "-quiet", "-nobrowse", "-mountpoint", work, image])
    try:
        free = os.statvfs(work)
        with open(os.path.join(work, "filler"), "wb") as filler:
            filler.write(b"x" * (free.f_bavail * free.f_frsize - 300_000))
        child = start(probe, work, state, 1)
        _, error = child.communicate(timeout=60)
        if child.returncode != 1 or b"Full" not in error:
            fail(f"full disk: exit {child.returncode}: {error.decode()}")
        recover(probe, work, state, "full disk")
    finally:
        subprocess.check_call(["hdiutil", "detach", "-quiet", "-force", work])
    print("full disk: ok")


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else random.randrange(1 << 32)
    print(f"seed {seed}", flush=True)
    with tempfile.TemporaryDirectory() as base:
        base = os.path.realpath(base)
        probe = os.path.join(base, "termprobe")
        subprocess.check_call(["blood", "build", "hemoterm.termprobe.main", "-o", probe], cwd=ROOT)
        kill_runs(probe, base, random.Random(seed))
        if sys.platform == "darwin":
            full_disk(probe, base)


if __name__ == "__main__":
    main()
