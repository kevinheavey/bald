#!/usr/bin/env python3
"""Change a zlib minigzip import and verify three frozen GNU full or ThinLTO links."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from lean_checker import compare
from script_support import load_script, save_json, sha256_file
from static_elf_verification import require

zlib = load_script("verify-validator-minigzip.py")
TRANSCRIPT = "app.resolution.txt"
LIBRARY = "libpolicy.a"
LIMITS = "liblimits.a"
BOUND = f"{LIMITS}(bound.o)"


def archive_units(policy):
    return ["strategy.o", f"{LIBRARY}({policy}.o)", BOUND]


def sidecars(archive, policy):
    if archive == "full":
        return [TRANSCRIPT, "app.lto.o"]
    units = archive_units(policy) if archive else ["strategy.o", "fixed.o", "huffman.o"]
    objects = [f"app.lto.o{i + 1}" for i in range(len(units))]
    return [TRANSCRIPT, *objects, *(f"{unit}.3.import.bc" for unit in units)]


def compare_native(args, link, argv, policy, first=None, reason=None):
    """Compare the program with a link that has the compiler's native objects in the place of the
    files that it compiled. `first` replaces the first object."""
    objects = [f for f in sidecars(args.archive, policy)[1:] if not f.endswith(".bc")]
    if first:
        objects[0] = first
    bitcode = ["strategy.o", *([LIBRARY, LIMITS] if args.archive else ["fixed.o", "huffman.o"])]
    at = argv.index("strategy.o")
    require(argv[at:at + len(bitcode)] == bitcode, "unexpected order of bitcode")
    words = [*argv[:at], *objects, *argv[at + len(bitcode):]]
    # The compiler's plugin has nothing left to do.
    words = [w for i, w in enumerate(words)
             if not w.startswith("-plugin") and w != "--save-temps" and (i == 0 or words[i - 1] != "-plugin")]
    return compare(args.validator, link, "app", *words, reason=reason)


def backend_sources(link, policy):
    # This fixture has one call chain: strategy -> selected policy -> bound.
    # Pin the actual member bytes rather than the entire archive, since the
    # unselected policy must not explain a cache hit.
    def member(archive, name):
        data = subprocess.check_output(["llvm-ar", "p", archive, name], cwd=link, timeout=30)
        require(data.startswith(b"BC\xc0\xde"), f"missing IR member {name}")
        return hashlib.sha256(data).hexdigest()

    units = archive_units(policy)
    return dict(zip(units, (sha256_file(link / "strategy.o"), member(LIBRARY, f"{policy}.o"),
                            member(LIMITS, "bound.o")), strict=True))


def check_hit(origin, producer, sources, native):
    require(origin["producer"] == producer, "cached backend from another producer")
    require(origin["inputs"] == sources, "stale backend import chain")
    require(origin["native"] == native, "substituted backend object")


def cached_link(link, env, root, inputs, command, stage, policy, origins, producer):
    # LLVMgold skips import dumps on cache hits. Require an earlier
    # miss with matching IR closure and producer before the fresh check.
    # Start with an empty working directory so a previous backend cannot
    # supply a missing output.
    cache = root / "cache"
    cache.mkdir(exist_ok=True)
    previous = {p.name: sha256_file(p) for p in cache.glob("llvmcache-*")}
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        fresh = link.rename(Path(tmp) / "fresh")
        link.mkdir()
        for obj in inputs:
            os.link(fresh / obj, link / obj)
        subprocess.run(["clang", "-B", root, f"-Wl,-plugin-opt=cache-dir={cache}", *command],
                       env=env, cwd=link, check=True, timeout=120)
        after = {p.name: sha256_file(p) for p in cache.glob("llvmcache-*")}
        require(previous.items() <= after.items(), "backend cache entry changed")
        created = set(after) - set(previous)
        evidence = {}
        hits = []
        sources = backend_sources(link, policy)
        units = archive_units(policy)
        if stage == "edit":
            # The obsolete object is still in the cache. Rule it out from
            # the new IR and old cache evidence alone, without a fresh image.
            old = next(v for v in origins.values() if "strategy.o" in v["inputs"])
            try:
                check_hit(old, producer, sources, old["native"])
            except ValueError as error:
                require(str(error) == "stale backend import chain", "wrong stale cache diagnosis")
            else:
                raise ValueError("accepted stale strategy import")
        for name in ("app", TRANSCRIPT):
            require(sha256_file(link / name) == sha256_file(fresh / name), f"cached link changed {name}")
        for i, module in enumerate(units, 1):
            native = f"app.lto.o{i}"
            digest = sha256_file(link / native)
            chain = {name: sources[name] for name in units[i - 1:]}
            post = f"{module}.3.import.bc"
            # Digest matches may be ambiguous when two modules generate
            # identical objects. Never assign those to an arbitrary key.
            keys = [key for key in after if after[key] == digest]
            require(len(keys) == 1, f"ambiguous or absent backend object for {module}")
            key = keys[0]
            if (link / post).exists():
                require(key in created, f"unexpected backend miss for {module}")
                created.remove(key)
                origins[key] = dict(stage=stage, producer=producer, inputs=chain, native=digest,
                                    post_import=sha256_file(link / post))
            else:
                require(key in previous and key in origins, f"no recorded backend for {module}")
                check_hit(origins[key], producer, chain, digest)
                hits.append(module)
            evidence[module] = dict(key=key, **origins[key])
            require(origins[key]["post_import"] == sha256_file(fresh / post), f"changed import {post}")
            require(digest == sha256_file(fresh / native), f"wrong cached backend {module}")
        require(not created, "unaccounted backend cache entries")
        expected = {"cold": [], "edit": [BOUND], "restore": archive_units(policy)}
        require(hits == expected[stage], f"{stage} unexpected cache hits {hits}")
        return hits, evidence


def build(args, temp):
    # Keep zlib's ordinary objects native. Extract the gzip stream's initial
    # compression strategy. The selected policy calls a bounds check
    # in a second archive that stays cacheable when the policy changes.
    root = temp / "build"
    work = zlib.setup(args, "clang", root)
    zlib.edit(work / "gzlib.c", zlib.DEFAULT,
              "extern int strategy(void); state->strategy = strategy();")
    shim = root / "shim" / "ld.bfd"
    shim.write_text('#!/bin/sh\nexec "$CAPTURE" run "$DEST" "$DRIVER" "$@" >pin\n')
    env = zlib.environment()
    subprocess.run(["make", "-s", "-j2", "minigzip.o", "libz.a"], env=env, cwd=work, check=True, timeout=120)
    # Link the native objects directly. The archive supplies the build order
    # only. Native archive extraction is outside the LTO profile.
    members = subprocess.check_output(["ar", "t", "libz.a"], cwd=work, text=True, timeout=30).split()
    units = ["strategy.o", "fixed.o", "huffman.o"]
    for name, option in [("fixed", "Z_FIXED"), ("huffman", "Z_HUFFMAN_ONLY")]:
        value = f"bounded({option})" if args.archive else option
        (work / f"{name}.c").write_text(
            f'#include "zlib.h"\nint bounded(int); int {name}(void) {{return {value};}}\n')
    mode = "-flto=" + (args.archive or "thin")
    compile_ir = ["clang", "-O2", mode, "-c"]
    subprocess.run([*compile_ir, "fixed.c", "huffman.c"], env=env, cwd=work, check=True, timeout=30)
    if args.archive:
        subprocess.run(["llvm-ar", "rcs", LIBRARY, *units[1:]], env=env, cwd=work, check=True, timeout=30)
        (work / "bound.c").write_text(
            '#include "zlib.h"\nint bounded(int strategy) {return strategy > Z_FIXED ? Z_DEFAULT_STRATEGY : strategy;}\n')
        subprocess.run([*compile_ir, "bound.c"], env=env, cwd=work, check=True, timeout=30)
        subprocess.run(["llvm-ar", "rcs", LIMITS, "bound.o"], env=env, cwd=work, check=True, timeout=30)
        units = ["strategy.o", LIBRARY, LIMITS]
    if "BALD_LLVM_PLUGIN" in os.environ:
        env["BALD_LLVM_PLUGIN"] = os.environ["BALD_LLVM_PLUGIN"]
    driver = root / "ld.bfd"
    results = []
    origins = {}
    compiler = sha256_file(Path(shutil.which("clang")))
    for stage, policy in [("cold", "fixed"), ("edit", "huffman"), ("restore", "fixed")]:
        (work / "strategy.c").write_text(
            f"extern int {policy}(void); int strategy(void) {{return {policy}();}}\n")
        if args.archive and stage == "restore":
            # A front-end cache hit. Re-run the linker and backends with
            # the original module and the unchanged IR archives.
            shutil.copyfile(work / "cold.o", work / "strategy.o")
        else:
            subprocess.run([*compile_ir, "strategy.c"], cwd=work, env=env, check=True, timeout=30)
            if args.archive and stage == "cold":
                shutil.copyfile(work / "strategy.o", work / "cold.o")
        # Reuse paths and command line, but no backend files or old images.
        link = temp / "link"
        link.mkdir()
        inputs = ["minigzip.o", *members, *units]
        for obj in inputs:
            os.link(work / obj, link / obj)
        dest = args.destination / stage
        command = ["-fuse-ld=bfd", mode, "-pie",
                   "-Wl,--no-incremental,--no-fork,--save-temps,--build-id=0x1234abcd", *inputs, "-o", "app"]
        subprocess.run(["clang", "-B", shim.parent, *command], cwd=link, check=True, timeout=120,
                       env=dict(env, CAPTURE=str(args.capture), DEST=str(dest), DRIVER=str(driver)))
        pin = (link / "pin").read_text().strip()
        require(pin == sha256_file(dest / "manifest.json"), "unsealed compiler link")
        manifest = json.loads((dest / "manifest.json").read_bytes())
        require(manifest["output_sha256"] == sha256_file(link / "app"), "wrong application")
        compressed = subprocess.check_output([link / "app"], input=zlib.PAYLOAD, env={}, timeout=10)
        require(gzip.decompress(compressed) == zlib.PAYLOAD, "invalid gzip stream")
        decoded = subprocess.check_output([link / "app", "-d"], input=compressed, env={}, timeout=10)
        require(decoded == zlib.PAYLOAD, "minigzip round trip failed")
        argv = manifest["record"]["argv"]
        native = [compare_native(args, link, argv, policy)]
        backend = sidecars(args.archive, policy)[1]
        if stage == "cold":
            shutil.copyfile(link / backend, work / "cold-native.o")
        elif stage == "edit":
            # The importer's code from before the edit.
            shutil.copyfile(work / "cold-native.o", link / "cold-native.o")
            native.append(compare_native(args, link, argv, policy, "cold-native.o", "changed "))
        results.append(dict(stage=stage, policy=policy, pin=pin, native=native,
                            compressed_sha256=hashlib.sha256(compressed).hexdigest()))
        plugins = {entry["sha256"] for entry in manifest["files"] if Path(entry["path"]).name == "LLVMgold.so"}
        require(len(plugins) == 1, "expected one pinned LLVMgold producer")
        producer = dict(clang=compiler, llvmgold=plugins.pop())
        results[-1]["producer"] = producer
        if args.archive == "thin":
            hits, evidence = cached_link(link, env, root, inputs, command, stage, policy, origins, producer)
            results[-1].update(backend_hits=hits, backend_evidence=evidence)
        shutil.rmtree(link)
    return results


def replay(args, directory, pin, reason=None):
    run = subprocess.run([args.capture, "replay", directory, pin], capture_output=True, text=True, timeout=120)
    if reason:
        require(run.returncode == 1 and "Contradiction(" in run.stderr and reason in run.stderr,
                f"expected contradiction for {reason}, got {run.stdout} {run.stderr}")
        return run.stderr.strip()
    decisions, imports = (5 if args.archive else 4), {None: 1, "full": 0, "thin": 3}[args.archive]
    require(run.returncode == 0 and run.stdout.startswith(f"verified {decisions} LLVM decisions, {imports} imported "),
            f"{directory}: {run.stdout} {run.stderr}")
    return run.stdout.strip()


def file_entry(manifest, name):
    entry, = (f for f in manifest["files"] if Path(f["path"]).name == name)
    return entry


def unchanged_inputs(manifest, expected):
    # The capture binds auxiliary outputs in producer order. Ignore only
    # these outputs, the executable and the edited policy input.
    manifest.pop("output_sha256")
    sidecars = manifest["files"][-len(expected):]
    require([Path(f["path"]).name for f in sidecars] == expected, "unexpected compiler output order")
    del manifest["files"][-len(expected):]
    file_entry(manifest, "strategy.o")["sha256"] = None
    return manifest


def stale(args, name, reason, source=None):
    # Reseal the valid cold sidecar into the edited link. A digest mismatch
    # cannot masquerade as detection by the semantic checks.
    current = args.destination / "edit"
    cold = args.destination / "cold"
    previous = json.loads((cold / "manifest.json").read_bytes())
    manifest = json.loads((current / "manifest.json").read_bytes())
    old = file_entry(previous, source or name)["sha256"]
    new = file_entry(manifest, name)
    require(new["sha256"] != old, f"unchanged sidecar {name}")
    new["sha256"] = old
    with tempfile.TemporaryDirectory(dir=args.destination) as tmp:
        dest = Path(tmp)
        # Hard links would change the originals' times while another check reads them.
        for blob in current.iterdir():
            if blob.name != "manifest.json":
                shutil.copyfile(blob, dest / blob.name)
        shutil.copyfile(cold / old, dest / old)
        record = dest / "manifest.json"
        save_json(record, manifest)
        return replay(args, dest, sha256_file(record), reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "capture", "validator", "zlib", "destination"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--archive", choices=("full", "thin"), help="extract only the selected bitcode policy")
    args = parser.parse_args()
    args.linker = args.linker.resolve(strict=True)
    args.capture = args.capture.resolve(strict=True)
    args.validator = args.validator.resolve(strict=True)
    args.destination = args.destination.resolve()
    args.destination.mkdir()
    with tempfile.TemporaryDirectory(dir=args.destination) as temp:
        stages = build(args, Path(temp))
    inputs = []
    for stage in stages:
        dest = args.destination / stage["stage"]
        manifest = json.loads((dest / "manifest.json").read_bytes())
        stage["image_sha256"] = manifest["output_sha256"]
        saved = sidecars(args.archive, stage["policy"])
        stage["sha256"] = {name: file_entry(manifest, name)["sha256"] for name in ["strategy.o", *saved]}
        inputs.append(unchanged_inputs(manifest, saved))
        transcript = (dest / stage["sha256"][TRANSCRIPT]).read_text().splitlines()
        policy = stage["policy"]
        require(f"-r=strategy.o,{policy},l" in transcript, "wrong cross-unit reference")
        if args.archive:
            selected = f"{LIBRARY}({policy}.o)"
            require([line for line in transcript if line.startswith(LIBRARY)] == [selected]
                    and f"-r={selected},{policy},pl" in transcript, "wrong prevailing archive member")
            require(f"-r={selected},bounded,l" in transcript and f"-r={BOUND},bounded,pl" in transcript,
                    "missing transitive archive demand")
            stage["archives"] = {lib: file_entry(manifest, lib)["sha256"] for lib in (LIBRARY, LIMITS)}
    cold, edit, restored = stages
    require(inputs[0] == inputs[1] == inputs[2], "unexpected build input or command change")
    require(cold["sha256"]["strategy.o"] != edit["sha256"]["strategy.o"] and
            cold["image_sha256"] != edit["image_sha256"], "expected changed IR and application")
    require(cold["pin"] == restored["pin"], "restored build differs from initial capture")
    require(cold["compressed_sha256"] == restored["compressed_sha256"] != edit["compressed_sha256"],
            "compression behavior did not change and return")
    controls = {}
    stale_files = [(TRANSCRIPT, "wrong plugin resolution")]
    if args.archive != "full":
        stale_files.append(("strategy.o.3.import.bc", "unrelated post-import symbol"))
    provider = f"{LIBRARY}(huffman.o).3.import.bc" if args.archive == "thin" else None
    with ThreadPoolExecutor(max_workers=min(3, os.cpu_count() or 3)) as pool:
        replay_futures = [
            pool.submit(replay, args, args.destination / stage["stage"], stage["pin"])
            for stage in stages
        ]
        provider_future = (
            pool.submit(stale, args, provider, "wrong post-import module 1", f"{LIBRARY}(fixed.o).3.import.bc")
            if provider else None
        )
        stale_futures = [(file, pool.submit(stale, args, file, why)) for file, why in stale_files]
        for stage, future in zip(stages, replay_futures, strict=True):
            stage["validation"] = future.result()
            print(stage["stage"], stage["policy"], stage["validation"], flush=True)
            if "backend_hits" in stage:
                print("  LLVM backend cache hits", stage["backend_hits"], flush=True)
        if provider_future is not None:
            controls[provider] = provider_future.result()
        for file, future in stale_futures:
            controls[file] = future.result()
            print("stale", file, controls[file], flush=True)
    save_json(args.destination / "results.json",
              dict(archive=args.archive, zlib_sha256=zlib.ZLIB_SHA256, linker_sha256=sha256_file(args.linker),
                   capture_sha256=sha256_file(args.capture), stages=stages, controls=controls))


if __name__ == "__main__":
    main()
