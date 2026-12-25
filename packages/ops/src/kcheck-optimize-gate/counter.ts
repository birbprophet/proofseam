export const COUNTER = `import ctypes, json, os, platform, struct, sys, tempfile, time

uid, gid, argv = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3:]
linux = sys.platform == "linux"
libc = ctypes.CDLL(None, use_errno=True)
flags = 1 << 0 | 1 << 1 | 1 << 5 | 1 << 6 | 1 << 12
attr = ctypes.create_string_buffer(struct.pack("IIQQQQQ", 0, 128, 1, 0, 0, 3, flags), 128)
gate, release = os.pipe()
files = [tempfile.TemporaryFile(), tempfile.TemporaryFile()]
child = os.fork()
if child == 0:
    try:
        os.close(release)
        os.read(gate, 1)
        if os.geteuid() == 0:
            os.setgroups([gid])
            os.setresgid(gid, gid, gid)
            os.setresuid(uid, uid, uid)
        if linux:
            libc.prctl(1, 9, 0, 0, 0)
        os.dup2(files[0].fileno(), 1)
        os.dup2(files[1].fileno(), 2)
        os.execv(argv[0], argv)
    finally:
        os._exit(127)
fd, count, reason = -1, None, "instruction counting needs Linux"
if linux:
    fd = libc.syscall({"x86_64": 298, "aarch64": 241}[platform.machine()], attr, child, -1, -1, 0)
    reason = None if fd >= 0 else os.strerror(ctypes.get_errno())
start = time.perf_counter_ns()
os.write(release, b"x")
_, status, usage = os.wait4(child, 0)
report = {"wallMs": (time.perf_counter_ns() - start) / 1e6, "code": os.waitstatus_to_exitcode(status)}
if fd >= 0:
    count, enabled, running = struct.unpack("QQQ", os.read(fd, 24))
    if count == 0 or enabled != running:
        count, reason = None, "counter was not scheduled for the whole run"
for name, handle in zip(("stdout", "stderr"), files):
    handle.seek(0)
    report[name] = handle.read().decode("utf-8", "replace")
report["cpuMs"] = (usage.ru_utime + usage.ru_stime) * 1e3
print(json.dumps({**report, "peakRssKiB": usage.ru_maxrss // (1024 if sys.platform == "darwin" else 1), "instructions": count, "reason": reason}))
`;
