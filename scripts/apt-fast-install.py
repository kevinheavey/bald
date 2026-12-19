#!/usr/bin/env python3
"""Stream-download .deb packages and unpack eligible ones in parallel.

Given an apt --print-uris list (URI FILENAME SIZE SHA256), downloads missing
archives via `curl --parallel` (tuned to avoid TCP congestion collapse while
feeding CPU unpack workers within the first second), verifies SHA-256 digests,
and unpacks eligible fresh packages concurrently across all CPU cores into `/`,
updating `/var/lib/dpkg/info/*`, `/var/lib/dpkg/status`, and
`/var/lib/dpkg/triggers/File`.

Any package with non-trivial install semantics (upgrades, non-noop preinst,
conffiles, named interest triggers, usrmerge top-level paths, diversions, file
trigger hits, unsatisfied Pre-Depends, version-matching Replaces/Breaks/
Conflicts, doc-only metapackages, or file collisions) is written to REM_OUT
for standard `dpkg --unpack`. Exit code 0 means all URIs downloaded & verified
cleanly (caller may run `dpkg --configure -a`); exit code 2 means at least one
download or digest failed (caller should fall back to `apt-get install`).
"""

import concurrent.futures
import fnmatch
import hashlib
import io
import os
import subprocess
import sys
import tarfile
import threading
import time
import urllib.parse

STATUS_PATH = "/var/lib/dpkg/status"
INFO_DIR = "/var/lib/dpkg/info"
TRIGGERS_DIR = "/var/lib/dpkg/triggers"
TRIGGERS_FILE = "/var/lib/dpkg/triggers/File"
DIVERSIONS_FILE = "/var/lib/dpkg/diversions"

TAR_EXCLUDES = [
    "--exclude=./usr/share/doc/*",
    "--exclude=./usr/share/man/*",
    "--exclude=./usr/share/locale/*",
    "--exclude=./usr/share/info/*",
    "--exclude=./usr/lib/llvm-22/lib/libLLVM*.a",
]


def is_excluded_rel(rel: str) -> bool:
    if rel.startswith(
        ("usr/share/doc/", "usr/share/man/", "usr/share/locale/", "usr/share/info/")
    ):
        return True
    return fnmatch.fnmatch(rel, "usr/lib/llvm-22/lib/libLLVM*.a")


def parse_rel_clauses(val: str) -> list[tuple[str, str, str]]:
    out: list[tuple[str, str, str]] = []
    if not val:
        return out
    for alt_group in val.split(","):
        for item in alt_group.split("|"):
            s = item.strip()
            if not s:
                continue
            if "(" in s and ")" in s:
                name_part, rest = s.split("(", 1)
                ver_part = rest.split(")", 1)[0].strip()
                parts = ver_part.split(None, 1)
                op = parts[0] if len(parts) == 2 else ""
                ver = parts[1] if len(parts) == 2 else ""
                out.append((name_part.strip().split(":")[0], op, ver))
            else:
                out.append((s.split()[0].split(":")[0], "", ""))
    return out


def is_noop_install_preinst(script_bytes: bytes) -> bool:
    """Return True only when preinst is strictly guarded for upgrade/configure."""
    txt = script_bytes.decode("utf-8", errors="replace")
    lines = [
        line.strip()
        for line in txt.splitlines()
        if line.strip() and not line.strip().startswith("#")
    ]
    if not lines:
        return True
    body = [line for line in lines if line not in ("set -e", "exit 0")]
    if (
        len(body) >= 2
        and (
            body[0].startswith('if [ "$1" = "upgrade" ]')
            or body[0].startswith('if [ "$1" = upgrade ]')
        )
        and body[-1] == "fi"
        and not any(line.startswith(("else", "elif")) for line in body[1:-1])
    ):
        return True
    return False


def main() -> int:
    if len(sys.argv) < 5:
        print(
            "usage: apt-fast-install.py URIS_FILE ARCHIVE_DIR STAGE_DIR REM_OUT [PARALLEL_MAX]",
            file=sys.stderr,
        )
        return 1

    uris_file, archive_dir, stage_dir, rem_out = sys.argv[1:5]
    parallel_max = sys.argv[5] if len(sys.argv) > 5 else "6"

    installed_any_name: dict[str, set[str]] = {}
    installed_any_arch: dict[tuple[str, str], set[str]] = {}
    installed_ok: set[str] = set()
    with open(STATUS_PATH, "r", errors="replace") as f:
        for stanza in f.read().strip().split("\n\n"):
            if not stanza.strip():
                continue
            fields: dict[str, str] = {}
            for line in stanza.splitlines():
                if line and not line[0].isspace() and ":" in line:
                    k, v = line.split(":", 1)
                    fields[k.strip()] = v.strip()
            pkg = fields.get("Package")
            arch = fields.get("Architecture", "")
            ver = fields.get("Version", "")
            st = fields.get("Status", "")
            if not pkg:
                continue
            if not st.endswith("not-installed"):
                installed_any_name.setdefault(pkg, set()).add(ver)
                installed_any_arch.setdefault((pkg, arch), set()).add(ver)
            if st == "install ok installed":
                installed_ok.add(pkg)
                for prov in fields.get("Provides", "").split(","):
                    p = prov.strip().split()[0] if prov.strip() else ""
                    if p:
                        installed_ok.add(p.split(":")[0])

    diverted: set[str] = set()
    if os.path.exists(DIVERSIONS_FILE):
        with open(DIVERSIONS_FILE, "r", errors="replace") as f:
            lines = [line.strip() for line in f if line.strip()]
        for i in range(0, len(lines), 3):
            diverted.add(lines[i])

    file_triggers: list[str] = []
    if os.path.exists(TRIGGERS_FILE):
        with open(TRIGGERS_FILE, "r", errors="replace") as f:
            for line in f:
                parts = line.strip().split()
                if parts:
                    file_triggers.append(parts[0])

    entries: list[tuple[int, str, str, str]] = []
    seen_fnames: set[str] = set()
    batch_vers: dict[str, set[str]] = {}
    with open(uris_file, "r", errors="replace") as f:
        for line in f:
            parts = line.strip().split()
            if len(parts) >= 4:
                uri, fname, sz_s, sha = parts[0], parts[1], parts[2], parts[3]
                sz = int(sz_s) if sz_s.isdigit() else 0
            elif len(parts) == 3:
                uri, fname, sha = parts[0], parts[1], parts[2]
                sz = 0
            else:
                continue
            if fname in seen_fnames:
                continue
            seen_fnames.add(fname)
            if fname.endswith(".deb"):
                stem = fname[:-4]
                p = stem.split("_")
                if len(p) >= 3:
                    b_pkg = urllib.parse.unquote(p[0])
                    b_ver = urllib.parse.unquote(p[1])
                    b_arch = urllib.parse.unquote(p[2])
                    # Skip packages already installed at this exact version (e.g. by Wave 1).
                    if b_ver in installed_any_arch.get((b_pkg, b_arch), set()):
                        continue
                    batch_vers.setdefault(b_pkg, set()).add(b_ver)
            entries.append((sz, uri, fname, sha))

    # Sweet-spot scheduling:
    # 1. Start with ~30 MiB of 1-15 MiB archives (smallest first) so unpacking
    #    starts within <1s across all CPU cores.
    # 2. Download the largest archives (>15 MiB) next so they unpack mid-stream
    #    with no long post-download tail.
    # 3. Finish with remaining medium and small (<1 MiB) archives.
    starter: list[tuple[int, str, str, str]] = []
    starter_bytes = 0
    rest: list[tuple[int, str, str, str]] = []
    for e in sorted(entries, key=lambda x: x[0], reverse=True):
        if 1_000_000 <= e[0] <= 15_000_000 and starter_bytes < 30_000_000:
            starter.append(e)
            starter_bytes += e[0]
        else:
            rest.append(e)
    starter.reverse()
    entries = starter + rest
    expected_sha = {fname: sha for _, _, fname, sha in entries}

    cmp_lock = threading.Lock()
    cmp_cache: dict[tuple[str, str, str], bool] = {}

    def dpkg_ver_matches(actual_ver: str, op: str, req_ver: str) -> bool:
        if not op or not req_ver or not actual_ver:
            return True
        key = (actual_ver, op, req_ver)
        with cmp_lock:
            res = cmp_cache.get(key)
        if res is None:
            r = subprocess.run(["dpkg", "--compare-versions", actual_ver, op, req_ver])
            res = r.returncode == 0
            with cmp_lock:
                cmp_cache[key] = res
        return res

    def predeps_satisfied(val: str) -> bool:
        if not val:
            return True
        for alt_group in val.split(","):
            alts = []
            for item in alt_group.split("|"):
                tok = item.strip().split()[0] if item.strip() else ""
                if tok:
                    alts.append(tok.split(":")[0])
            if alts and not any(a in installed_ok for a in alts):
                return False
        return True

    state_lock = threading.Lock()
    pkg_locks: dict[str, threading.Lock] = {}
    claimed_files: dict[str, tuple[str, str]] = {}
    stanzas: list[str] = []
    new_triggers: list[str] = []
    remaining_debs: list[str] = []
    stats = {
        "elig": 0,
        "elig_bytes": 0,
        "skip": 0,
        "skip_bytes": 0,
        "bad_sha": 0,
        "curl_fail": 0,
    }

    def get_pkg_lock(pkg: str) -> threading.Lock:
        with state_lock:
            lk = pkg_locks.get(pkg)
            if lk is None:
                lk = threading.Lock()
                pkg_locks[pkg] = lk
            return lk

    def record_skip(deb_path: str, sz: int) -> None:
        with state_lock:
            remaining_debs.append(deb_path)
            stats["skip"] += 1
            stats["skip_bytes"] += sz

    def process_deb(deb_path: str, need_verify_sha: str | None = None) -> None:
        if not os.path.isfile(deb_path):
            return
        sz = os.path.getsize(deb_path)
        if need_verify_sha is not None:
            h = hashlib.sha256()
            with open(deb_path, "rb") as fh:
                for chunk in iter(lambda: fh.read(1 << 20), b""):
                    h.update(chunk)
            if h.hexdigest() != need_verify_sha:
                try:
                    os.remove(deb_path)
                except OSError:
                    pass
                with state_lock:
                    stats["bad_sha"] += 1
                return
            fname = os.path.basename(deb_path)
            if fname.endswith(".prefetch"):
                fname = fname[: -len(".prefetch")]
            final_path = os.path.join(archive_dir, fname)
            os.replace(deb_path, final_path)
            deb_path = final_path

        try:
            proc = subprocess.run(
                ["dpkg-deb", "--ctrl-tarfile", deb_path],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                check=True,
            )
            members: dict[str, tuple[bytes, int]] = {}
            with tarfile.open(fileobj=io.BytesIO(proc.stdout), mode="r:*") as tf:
                for m in tf.getmembers():
                    if not m.isfile():
                        continue
                    extracted = tf.extractfile(m)
                    if extracted is None:
                        continue
                    name = m.name.lstrip("./")
                    members[name] = (extracted.read(), m.mode & 0o777)
        except Exception:
            record_skip(deb_path, sz)
            return

        if "control" not in members:
            record_skip(deb_path, sz)
            return
        if "preinst" in members and not is_noop_install_preinst(members["preinst"][0]):
            record_skip(deb_path, sz)
            return
        if "conffiles" in members:
            record_skip(deb_path, sz)
            return

        ctrl_txt = members["control"][0].decode("utf-8", errors="replace")
        fields: dict[str, str] = {}
        for line in ctrl_txt.splitlines():
            if line and not line[0].isspace() and ":" in line:
                k, v = line.split(":", 1)
                fields[k.strip()] = v.strip()
        pkg = fields.get("Package", "")
        arch = fields.get("Architecture", "")
        ver = fields.get("Version", "")
        multiarch = fields.get("Multi-Arch", "")
        if not pkg or not arch:
            record_skip(deb_path, sz)
            return
        if multiarch == "same":
            if (pkg, arch) in installed_any_arch:
                record_skip(deb_path, sz)
                return
            if pkg in installed_any_name and ver not in installed_any_name[pkg]:
                record_skip(deb_path, sz)
                return
        elif pkg in installed_any_name:
            record_skip(deb_path, sz)
            return
        if not predeps_satisfied(fields.get("Pre-Depends", "")):
            record_skip(deb_path, sz)
            return

        interest_file_triggers: list[tuple[str, str]] = []
        if "triggers" in members:
            for line in members["triggers"][0].decode("utf-8", errors="replace").splitlines():
                s = line.strip()
                if not s or s.startswith("#"):
                    continue
                parts = s.split()
                if parts[0] in ("interest", "interest-await", "interest-noawait") and len(parts) >= 2:
                    target = parts[1]
                    if target.startswith("/"):
                        suffix = "/noawait" if parts[0] == "interest-noawait" else ""
                        interest_file_triggers.append((target, suffix))
                    else:
                        record_skip(deb_path, sz)
                        return

        if "md5sums" not in members:
            record_skip(deb_path, sz)
            return

        non_excluded_paths: list[str] = []
        for line in members["md5sums"][0].decode("utf-8", errors="replace").splitlines():
            parts = line.split(None, 1)
            if len(parts) == 2:
                rel = parts[1].lstrip("./")
                abs_p = "/" + rel
                top = rel.split("/", 1)[0]
                if top in ("bin", "sbin", "lib", "lib32", "lib64", "libo32"):
                    record_skip(deb_path, sz)
                    return
                if abs_p in diverted:
                    record_skip(deb_path, sz)
                    return
                for ft in file_triggers:
                    if abs_p == ft or abs_p.startswith(ft.rstrip("/") + "/"):
                        record_skip(deb_path, sz)
                        return
                if not is_excluded_rel(rel):
                    non_excluded_paths.append(abs_p)
        if not non_excluded_paths:
            record_skip(deb_path, sz)
            return

        rels = (
            parse_rel_clauses(fields.get("Replaces", ""))
            + parse_rel_clauses(fields.get("Breaks", ""))
            + parse_rel_clauses(fields.get("Conflicts", ""))
        )
        for name, op, req_ver in rels:
            if name == pkg:
                continue
            vers = installed_any_name.get(name, set()) | batch_vers.get(name, set())
            if any(dpkg_ver_matches(v, op, req_ver) for v in vers):
                record_skip(deb_path, sz)
                return

        with state_lock:
            for p in non_excluded_paths:
                owner = claimed_files.get(p)
                if owner is not None:
                    o_pkg, o_ma = owner
                    if not (multiarch == "same" and o_ma == "same" and o_pkg == pkg):
                        remaining_debs.append(deb_path)
                        stats["skip"] += 1
                        stats["skip_bytes"] += sz
                        return
            for p in non_excluded_paths:
                claimed_files[p] = (pkg, multiarch)

        def do_tar() -> tuple[int, int, str]:
            p1 = subprocess.Popen(
                ["dpkg-deb", "--fsys-tarfile", deb_path],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
            )
            p2 = subprocess.Popen(
                [
                    "tar",
                    "-xvf",
                    "-",
                    "-C",
                    "/",
                    "--keep-directory-symlink",
                    "--no-overwrite-dir",
                    "--quoting-style=literal",
                ]
                + TAR_EXCLUDES,
                stdin=p1.stdout,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
            )
            assert p1.stdout is not None
            p1.stdout.close()
            out, _ = p2.communicate()
            return p1.wait(), p2.returncode, out

        if multiarch == "same":
            with get_pkg_lock(pkg):
                rc1, rc2, out = do_tar()
        else:
            rc1, rc2, out = do_tar()
        if rc1 != 0 or rc2 != 0:
            record_skip(deb_path, sz)
            return

        paths = ["/."]
        seen = {"/."}
        for line in out.splitlines():
            p = line.rstrip("/")
            if p.startswith("./"):
                p = p[1:]
            elif p == ".":
                continue
            elif not p.startswith("/"):
                p = "/" + p
            if p and p not in seen:
                seen.add(p)
                paths.append(p)

        prefix = f"{pkg}:{arch}" if multiarch == "same" else pkg
        with open(os.path.join(INFO_DIR, prefix + ".list"), "w") as lf:
            lf.write("\n".join(paths) + "\n")
        for name, (data, mode) in members.items():
            if name == "control":
                continue
            dst = os.path.join(INFO_DIR, f"{prefix}.{name}")
            with open(dst, "wb") as cf:
                cf.write(data)
            os.chmod(dst, mode)

        out_lines = []
        inserted = False
        for line in ctrl_txt.strip().splitlines():
            out_lines.append(line)
            if not inserted and line.startswith("Package:"):
                out_lines.append("Status: install ok unpacked")
                inserted = True
        stanza = "\n".join(out_lines)
        trigs = [f"{path} {prefix}{suffix}" for path, suffix in interest_file_triggers]

        with state_lock:
            stanzas.append(stanza)
            new_triggers.extend(trigs)
            stats["elig"] += 1
            stats["elig_bytes"] += sz

    t0 = time.monotonic()
    cfg_path = os.path.join(stage_dir, f"curl-stream-{os.getpid()}.cfg")
    already_present: list[str] = []
    to_download = 0
    with open(cfg_path, "w") as cfg:
        for _, uri, fname, _ in entries:
            dest = os.path.join(archive_dir, fname)
            if os.path.isfile(dest):
                already_present.append(dest)
                continue
            to_download += 1
            part = os.path.join(stage_dir, fname + ".prefetch")
            cfg.write(f'url = "{uri}"\noutput = "{part}"\n')

    workers = os.cpu_count() or 4
    futures: list[concurrent.futures.Future[None]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for p in already_present:
            futures.append(ex.submit(process_deb, p, None))
        if to_download > 0:
            curl_cmd = [
                "curl",
                "-sSL",
                "--parallel",
                "--parallel-max",
                parallel_max,
                "--retry",
                "1",
                "--connect-timeout",
                "10",
                "--speed-time",
                "10",
                "--speed-limit",
                "25000",
                "--max-time",
                "90",
                "-w",
                "%{filename_effective}\t%{exitcode}\n",
                "-K",
                cfg_path,
            ]
            cp = subprocess.Popen(
                curl_cmd,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                bufsize=1,
            )
            assert cp.stdout is not None
            for line in cp.stdout:
                parts = line.rstrip("\n").split("\t")
                if len(parts) != 2:
                    continue
                path, ec = parts[0], parts[1]
                if ec != "0":
                    with state_lock:
                        stats["curl_fail"] += 1
                    try:
                        os.remove(path)
                    except OSError:
                        pass
                    continue
                fname = os.path.basename(path)
                if fname.endswith(".prefetch"):
                    fname = fname[: -len(".prefetch")]
                sha = expected_sha.get(fname)
                if sha:
                    futures.append(ex.submit(process_deb, path, sha))
            cp.wait()
            t_curl = time.monotonic() - t0
        else:
            t_curl = 0.0
        for fut in futures:
            fut.result()

    try:
        os.remove(cfg_path)
    except OSError:
        pass

    t_total = time.monotonic() - t0

    if stanzas:
        with open(STATUS_PATH, "r", errors="replace") as f:
            orig = f.read().rstrip("\n")
        tmp_status = STATUS_PATH + ".bald-tmp"
        with open(tmp_status, "w") as f:
            f.write(orig + "\n\n" + "\n\n".join(stanzas) + "\n\n")
        os.replace(tmp_status, STATUS_PATH)

    if new_triggers:
        os.makedirs(TRIGGERS_DIR, exist_ok=True)
        orig_t = ""
        if os.path.exists(TRIGGERS_FILE):
            with open(TRIGGERS_FILE, "r", errors="replace") as f:
                orig_t = f.read()
        existing = set(orig_t.splitlines())
        to_add = [t for t in new_triggers if t not in existing]
        if to_add:
            with open(TRIGGERS_FILE, "a") as f:
                if orig_t and not orig_t.endswith("\n"):
                    f.write("\n")
                f.write("\n".join(to_add) + "\n")

    with open(rem_out, "w") as f:
        for d in remaining_debs:
            f.write(d + "\n")

    tot_b = stats["elig_bytes"] + stats["skip_bytes"]
    if tot_b > 0:
        pct = 100.0 * stats["elig_bytes"] / tot_b
        print(
            f"==> fast-apt: unpacked {stats['elig']}/{stats['elig'] + stats['skip']} debs "
            f"({stats['elig_bytes'] / 1048576:.1f}/{tot_b / 1048576:.1f} MiB, {pct:.0f}%) "
            f"in {t_total:.1f}s (download {t_curl:.1f}s)"
        )

    if (
        stats["bad_sha"] > 0
        or stats["curl_fail"] > 0
        or (stats["elig"] + stats["skip"]) < len(entries)
    ):
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
