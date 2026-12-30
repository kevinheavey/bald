"""Linker shim. provision.sh installs it as Apple's `ld` in a guest, with the original beside it as `ld-apple`.

/opt/corpus/mode selects:
  (absent)  run Apple ld only
  capture   Apple ld's result is used; bald, if there is one, links the same inputs beside it
  bald      bald's result is used; Apple ld is not run

Each link adds records/ID.json, its inputs by SHA-256 in store/, and both
outputs in out/ID/. Configure probes keep files only when the linkers disagree.
"""
import ctypes, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__ if not os.environ.get("CORPUS_LD") else os.environ["CORPUS_LD"]))
APPLE = os.path.join(HERE, "ld-apple")
# capture_here.py, which builds without a guest, has its own places.
OPT = os.environ.get("CORPUS_OPT", "/opt/corpus")
BALD = f"{OPT}/ld64.lld"
WORK = os.environ.get("CORPUS_WORK", "/private/tmp/corpus")
PROBE = re.compile(r"conftest|cmTC_|CMakeScratch|CMakeTmp|meson-private|/configure\.|try_compile")
SYSTEM = ("/Library/Developer/", "/Applications/Xcode", "/System/", "/usr/lib/")
# Options naming a file the linker writes, so that the second linker does not overwrite the first's.
WRITES = ("-map", "-dependency_info", "-object_path_lto", "-cache_path_lto", "-order_file_statistics", "-trace_file")


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def store(path, sha):
    dest = f"{WORK}/store/{sha}"
    if not os.path.exists(dest):
        tmp = f"{WORK}/store/.{sha}.{os.getpid()}"
        # A clone takes no space, and no time to write.
        if ctypes.CDLL(None).clonefile(os.fsencode(path), os.fsencode(tmp), 0):
            shutil.copyfile(path, tmp)
        os.replace(tmp, dest)


def words(text):
    """Response file words, as LLVM's GNU tokenizer splits them."""
    out, cur, have, quote, i = [], [], False, None, 0
    while i < len(text):
        c = text[i]
        if c == "\\" and i + 1 < len(text):
            i += 1; cur.append(text[i]); have = True
        elif quote:
            if c == quote: quote = None
            else: cur.append(c)
        elif c in "'\"":
            quote, have = c, True
        elif c.isspace():
            if have: out.append("".join(cur)); cur, have = [], False
        else:
            cur.append(c); have = True
        i += 1
    if have: out.append("".join(cur))
    return out


def expand(args, files):
    """Inline @files and -filelist, whose files the build may delete; note them in `files`."""
    out, i = [], 0
    while i < len(args):
        a = args[i]
        if a.startswith("@") and not a.startswith(("@rpath", "@loader_path", "@executable_path")) and os.path.isfile(a[1:]):
            files.append(a[1:])
            with open(a[1:], errors="surrogateescape") as f:
                out += expand(words(f.read()), files)
        elif a == "-filelist" and i + 1 < len(args):
            name, _, folder = args[i + 1].partition(",")
            if os.path.isfile(name):
                files.append(name)
                with open(name, errors="surrogateescape") as f:
                    out += [os.path.join(folder, l) if folder else l for l in f.read().splitlines() if l]
            else:
                out += [a, args[i + 1]]
            i += 1
        else:
            out.append(a)
        i += 1
    return out


def dependency_inputs(path):
    """Inputs in Apple's -dependency_info format: opcode byte, then a NUL-terminated string."""
    try:
        with open(path, "rb") as f:
            data = f.read()
    except OSError:
        return []
    return [os.fsdecode(e[1:]) for e in data.split(b"\0") if e[:1] == b"\x10"]


def named(args, output):
    """Files that the arguments name: Apple's list lacks those of options, such as -exported_symbols_list."""
    names = ("-o", "-install_name", "-dylib_install_name", "-final_output", "-rpath", "-dylib_file", *WRITES)
    return [a for before, a in zip(["", *args], args) if before not in names and a != output and os.path.isfile(a)]


def searched(args):
    """The files that `-l` options mean, by the names that they are looked up with: Apple's list has the target of a symbolic link."""
    folders, out = [a[2:] for a in args if a.startswith("-L") and a != "-L"], []
    for a in args:
        name = re.match(r"-(?:l|(?:weak|hidden|needed|reexport|upward|delay|merge)-l)(.+)", a)
        if name and not a.startswith("-lto"):
            places = (os.path.join(folder, f"lib{name[1]}{end}") for folder in folders for end in (".tbd", ".dylib", ".a"))
            out += [path for path in places if os.path.isfile(path)][:1]
    return out


def redirect(args, output, scratch):
    out, i, seen = [], 0, False
    while i < len(args):
        a = args[i]
        if a == "-o" and i + 1 < len(args):
            out += [a, output]; seen = True; i += 1
        elif a in WRITES and i + 1 < len(args):
            if a in ("-map", "-object_path_lto"):
                out += [a, os.path.join(scratch, a[1:])]
            i += 1
        else:
            out.append(a)
        i += 1
    return out if seen else out + ["-o", output]


def timed(command, env=None, **kwargs):
    start = time.monotonic()
    p = subprocess.run(command, env=env, stderr=subprocess.PIPE, **kwargs)
    return p.returncode, p.stderr, round(time.monotonic() - start, 4)


def main():
    argv = sys.argv[1:]
    try:
        with open(f"{OPT}/mode") as f:
            mode = f.read().strip()
    except OSError:
        mode = ""
    query = not argv or argv[0] in ("-v", "-help", "--help", "-version_details", "--version") and len(argv) == 1
    if mode not in ("capture", "bald") or query:
        os.execv(APPLE, [APPLE, *argv])

    for d in ("records", "store", "out"):
        os.makedirs(f"{WORK}/{d}", exist_ok=True)
    listed = []
    args = expand(argv, listed)
    output = args[args.index("-o") + 1] if "-o" in args[:-1] else "a.out"
    cwd = os.getcwd()
    scratch = tempfile.mkdtemp(prefix="corpus-ld-", dir="/private/tmp")
    env = {k: v for k, v in os.environ.items() if not k.startswith("BALD_")}
    bald_env = dict(env, BALD_CACHE="0")
    record = {"mode": mode, "cwd": cwd, "argv": argv, "args": args, "output": output,
              "probe": bool(PROBE.search(f"{cwd}/{output}")),
              "env": {k: v for k, v in env.items() if k in ("MACOSX_DEPLOYMENT_TARGET", "SDKROOT", "ZERO_AR_DATE", "LD_TRACE_FILE", "RC_ARCHS")}}
    ident = f"{time.time_ns():x}-{os.getpid()}"
    try:
        if mode == "bald":
            code, err, record["bald_seconds"] = timed([BALD, *argv], bald_env)
            record.update(bald_exit=code, bald_stderr=err[-20000:].decode(errors="replace"))
            if code:
                record["inputs"] = keep([a for a in args if os.path.isfile(a) and a != output], cwd)
        else:
            deps, extra = os.path.join(scratch, "deps"), []
            if "-dependency_info" in args[:-1]:
                deps = args[args.index("-dependency_info") + 1]
            else:
                extra = ["-dependency_info", deps]
            code, err, record["apple_seconds"] = timed([APPLE, *argv, *extra], env)
            theirs = os.path.join(scratch, "bald", os.path.basename(output))
            os.makedirs(os.path.dirname(theirs))
            bald, bald_err = None, b""
            try:
                if os.path.exists(BALD):  # without it, only Apple's ld is recorded
                    bald, bald_err, record["bald_seconds"] = timed(
                        [BALD, *redirect(args, theirs, os.path.dirname(theirs))], bald_env,
                        stdout=subprocess.DEVNULL, timeout=600)
            except subprocess.TimeoutExpired:
                bald = "timeout"
            record.update(apple_exit=code, apple_stderr=err[-20000:].decode(errors="replace"),
                          bald_exit=bald, bald_stderr=bald_err[-20000:].decode(errors="replace"))
            agree = bald is None or (code == 0) == (bald == 0)
            if not record["probe"] or not agree:
                found = dependency_inputs(deps) + named(args, output) + searched(args)
                record["inputs"] = keep(found, cwd)
                folder = f"{WORK}/out/{ident}"
                os.makedirs(folder)
                if code == 0 and os.path.isfile(output):
                    shutil.copy2(output, f"{folder}/apple")
                if bald == 0 and os.path.isfile(theirs):
                    shutil.copy2(theirs, f"{folder}/bald")
    except Exception as e:  # keep the build going, but leave evidence
        record["shim_error"] = repr(e)
        if "code" not in locals():
            code, err = 1, repr(e).encode()
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    with open(f"{WORK}/records/{ident}.json", "w") as f:
        json.dump(record, f)
    sys.stderr.buffer.write(err)
    sys.stderr.flush()
    if code < 0:
        os.kill(os.getpid(), -code)
    sys.exit(code)


def keep(paths, cwd):
    out = []
    for path in dict.fromkeys(paths):
        real = os.path.realpath(os.path.join(cwd, path))
        if not os.path.isfile(real):
            out.append({"path": path, "missing": True})
            continue
        sha = digest(real)
        entry = {"path": path, "sha256": sha, "size": os.path.getsize(real)}
        if real != os.path.normpath(os.path.join(cwd, path)):
            entry["real"] = real
        if real.startswith(SYSTEM):
            entry["system"] = True  # Apple's files: matched by hash, never copied
        else:
            store(real, sha)
        out.append(entry)
    return out


main()
