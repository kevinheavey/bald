"""Run the original and generated bindings against the same two Cargo archives."""
from collections import Counter
import ctypes as c
from functools import lru_cache
from hashlib import sha256
import itertools
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import zlib

from research import bazel
from verified import TARGET, WORKSPACE, package, release_probe, tree_hash

CLIENT = Path(__file__).with_suffix(".rs")
SIZES = (0, 1, 2, 3, 7, 8, 9, 16, 31, 32, 33, 63, 64, 65, 255, 256, 1023, 4096, 32768, 65536,
         131071, 131072, 131073, 262144)
LEVELS = (0, 1, 6, 12)
HEADER = struct.Struct("<9I")
VERSIONS = {"libdeflate_sys": "libdeflate-sys@1.27.1", "libdeflater": "libdeflater@1.27.1",
            "zstd_sys": "zstd-sys@2.1.0+zstd.1.5.7", "zstd_safe": "zstd-safe@8.0.0"}


def inventory(native, name):
    info = native["inventory"]
    bindings, checks = native["bindings"], native["type_checks"]
    methods = set(native["definitions"])
    objects, labels = set(info["data_objects"]), set(info["internal_code_labels"])
    defined = methods | objects | labels
    zstd = name == "zstd_sys"
    imports = {"_GLOBAL_OFFSET_TABLE_", "free", "malloc", "memcpy", "memmove", "memset",
               "calloc" if zstd else "memcmp"}
    weak = [f"ZSTD_trace_{op}_{step}" for op in ("compress", "decompress") for step in ("begin", "end")]
    if (native["requires_review"] is not True or set(checks) != set(bindings)
            or not set(bindings) <= methods or native["unbound_functions"] != sorted(methods - set(bindings))
            or len(defined) != len(methods) + len(objects) + len(labels)
            or info["hidden"] != (sorted(defined) if zstd else [])
            or info["weak_undefined"] != (weak if zstd else [])
            or native["undefined"] != sorted(imports) or not defined.isdisjoint(imports | set(info["weak_undefined"]))
            or info["members_with_debug_info"] != sorted(set(info["members_with_debug_info"]))):
        raise ValueError("unexpected set of native definitions")
    for key, proof in checks.items():
        if (proof["source"] != "C DWARF and Rust" or proof["size"] <= 0
                or proof["member"] != native["definitions"][key] or proof["member"] not in info["members_with_debug_info"]
                or bindings[key]["safety"] != "unsafe"):
            raise ValueError(f"missing C definition evidence for {key}")
    found = (len(bindings), len(native["unbound_functions"]), len(info["data_objects"]),
             len(info["internal_code_labels"]), len(info["weak_undefined"]))
    if found != {"libdeflate_sys": (21, 4, 3, 0, 0), "zstd_sys": (68, 272, 2, 4, 4)}[name]:
        raise ValueError(f"review changed C symbol inventory for {name}")
    return dict(archive=native["sha256"], imports=len(bindings), unbound=len(native["unbound_functions"]),
                weak=info["weak_undefined"], external=native["undefined"])


def byte_sinks(staged, entry=None):
    """Resolve only aliases checked in this exact release package."""
    record = json.loads((staged / "byte_sinks.json").read_bytes())
    source = (staged / "src/lib.rs").read_bytes()
    if (record["unit"] != "zstd_safe" or not record["package_id"].endswith("#" + VERSIONS["zstd_safe"])
            or record["features"] != ["std"] or len(record["methods"]) != 2):
        raise ValueError("changed byte sink provider")
    if entry is not None:
        export, forward = entry["transformations"][7:]
        if (record["package_id"] != entry["package_id"] or record["methods"] != export["copies"]
                or export["rule"] != "public byte sink delegates" or export["checked"] != ["library", "test"]
                or forward["rule"] != "resolved method forwarding" or forward["native"] is not None
                or forward["missing_test_dependencies"] or forward["files"]
                or forward["concrete"] != forward["original_concrete"]
                or forward["test_graph"] != entry["transformations"][4]["test_graph"]
                or json.loads((staged / "dispatch.json").read_bytes()) != {}):
            raise ValueError("changed Rust byte sink checks")
    names = {}
    for item in record["methods"]:
        name, key, at = item["source"], item["identity"], item["source_byte"]
        alias = "__rattle_sink_" + key
        if (item["file"] != "lib.rs" or name not in ("compress", "decompress") or name in names
                or not all(re.fullmatch("[0-9a-f]{32}", k) for k in (key, item["test_identity"]))
                or key == item["test_identity"] or alias != item["generated"]
                or at < 7 or not source[at - 7:].startswith(("pub fn " + name + "<").encode())):
            raise ValueError(("changed output function", name))
        marker = ("pub fn " + alias + " (").encode()
        lines = [line for line in source.split(b"\n") if marker in line]
        if (len(lines) != 1 or sha256(b"\n" + lines[0]).hexdigest() != item["body_sha256"]
                or b"< [u8] as WriteBuf >:: write_from" not in lines[0]
                or ("ZSTD_" + name + " (").encode() not in lines[0]):
            raise ValueError(("changed generated output body", name))
        names[name] = alias
    return names


def slice_calls(source, names, *, encode=False):
    """Focused clients are projections. Bind only the measured slice calls.

    The release translator uses Rustc-resolved imports, never this helper.
    Keep the sized Vec entry points on the generic function.
    """
    sites = {"decompress": "(&mut *bytes, frame)"}
    if encode:
        sites["compress"] = "(&mut *bytes, src, level)"
    for key, args in sites.items():
        call = "zstd_safe::" + key + args
        if source.count(call) != 1 or names[key] in source:
            raise ValueError(("review focused byte slice", key))
        source = source.replace(call, "zstd_safe::" + names[key] + args)
    return source


def safe_wrapper(entry, src, staged, provider):
    sample, *rest = entry["transformations"]
    unused, second, aliases, body, vector, special, *extra = rest
    # Archived reports predate the public byte-output specialization.
    # The shard and slice clients additionally require the new manifest.
    if extra or (staged / "byte_sinks.json").exists():
        byte_sinks(staged, entry)
    graph = body["test_graph"]
    witness = graph["supplemental_feature"]
    expected = ["std", "zdict_builder"]
    binding = graph["test_binding"]
    definition = (staged / "BUILD.bazel").read_text()
    fields = [line.strip() for line in definition.splitlines()
              if line.strip().startswith(("crate_features ", "deps ", "test_deps "))]
    if (entry["build_script"] != dict(cfgs=[], env_keys=[]) or entry["test"] is not False
            or fields != ['crate_features = ["std"],', f'deps = ["//library/std","{provider["label"]}"],',
                          'test_deps = [],'] or '"zdict_builder"' in definition
            or graph["features"] != ["std"]
            or graph["package_id"] != entry["package_id"] or graph["source_sha256"] != tree_hash(src)
            or graph["cargo_source_sha256"] != graph["source_sha256"]
            or graph["lock_sha256"] != sha256((src.parent / "Cargo.lock").read_bytes()).hexdigest()
            or graph["manifest_sha256"] != sha256((src.parent / "Cargo.toml").read_bytes()).hexdigest()
            or graph["normal_dependencies"] != ["zstd_sys"] or graph["dev_names"]
            or witness["feature"] != "zdict_builder" or witness["test_features"] != expected
            or witness["selected_test_status"] != "blocked" or witness["diagnostic"]["code"] != "E0425"
            or witness["diagnostic"]["test"] != "test_dictionary"
            or binding["features"] != expected or binding["selected_features"] != ["std"]
            or binding["crate"] != "zstd_sys" or binding["package_id"] != provider["package_id"]
            or binding["test_package_id"] != provider["package_id"]
            or binding["test_source_sha256"] != binding["source_sha256"]):
        raise ValueError("mixed release inputs and supplemental test features")
    if (sample["rule"] != "relocate-input" or sample["source_text_modes"] != ["test"]
            or sample["input"] != "lib.rs" or sample["output"] != "__ri/0"
            or sample["sha256"] != sha256((src / "lib.rs").read_bytes()).hexdigest()
            or (src / "lib.rs").read_bytes() != (staged / "src/__ri/0").read_bytes()
            or any(e["rule"] != "inactive table include" or e["checked"] != ["library", "test"]
                   or e["retained_coordinates"] is not True for e in (unused, second))
            or [unused["input"], second["input"]] != ["constants_experimental.rs", "constants_seekable.rs"]
            or aliases["rule"] != "include constant aliases" or aliases["aliases"] != 13
            or aliases["checked"] != ["library", "test"] or aliases["retained_coordinates"] is not True
            or aliases["sha256"] != sha256((src / "constants.rs").read_bytes()).hexdigest()
            or body["rule"] != "slice and str defaults" or vector["rule"] != "mutable vector pointer forwarding"
            or sorted(s["references"] for s in vector["sites"]) != [1, 2]
            or special["rule"] != "concrete mutable slice calls" or special["calls"] != 3
            or special["checked"] != ["library", "test"]
            or special["unmodified"] != dict(same_file_library=0, same_file_test_only=0, cross_file_library=0,
                                              cross_file_test=7)
            or sorted((s["source"], s["input"], s["element"]) for s in special["copies"]) != [
                ("compress_using_cdict", 1, "u8"), ("decompress_using_ddict", 1, "u8"), ("ptr_mut_void", 0, "u8")]):
        raise ValueError("unexpected Zstd wrapper translation")


def inputs(path, root):
    manifest, read = release_probe(path, VERSIONS[root])
    entries = read("plan.json")["packages"]
    units = read("cargo-units.json")
    build = read("cargo-build.json")
    provider = "zstd_sys" if root in ("zstd_sys", "zstd_safe") else "libdeflate_sys"
    names = {provider, root}
    if (manifest["status"] != "succeeded" or not build["checked"] or set(entries) != names
            or read("probes.json") != {n: {"stage": "passed MIR"} for n in names}):
        raise ValueError(f"incomplete {root} release graph")
    index, = units["roots"]
    if units["units"][index]["target"]["name"] != root:
        raise ValueError("unexpected Cargo root")
    original, staged, labels = {}, {}, {}
    for name, entry in entries.items():
        unit, = (u for u in units["units"] if u["target"]["kind"] == ["lib"] and u["target"]["name"] == name)
        features = ["std"] if provider == "zstd_sys" else []
        edges = unit["dependencies"]
        if name == "zstd_safe":
            script, = (e for e in edges if e["extern_crate_name"] == "build_script_build")
            build_unit = units["units"][script["index"]]
            if build_unit["pkg_id"] != entry["package_id"] or build_unit["mode"] != "run-custom-build":
                raise ValueError("unexpected wrapper build script")
            edges = [e for e in edges if e != script]
        edge, = edges
        expected = [] if name == provider else [provider]
        target = "build-script-build" if name == provider else provider
        dependency = units["units"][edge["index"]]
        if (unit["platform"] != TARGET or unit["profile"]["name"] != "release"
                or unit["profile"]["debug_assertions"] or unit["profile"]["overflow_checks"]
                or unit["features"] != features or entry["features"] != features or entry["edition"] != "2018"
                or unit["pkg_id"] != entry["package_id"] or not unit["pkg_id"].endswith("#" + VERSIONS[name])
                or entry["dependencies"] != expected or edge["extern_crate_name"] != target.replace("-", "_")
                or dependency["target"]["name"] != target or dependency["pkg_id"] != entries[provider]["package_id"]):
            raise ValueError(f"changed Cargo inputs for {name}")
        original[name] = Path(unit["target"]["src_path"]).parent
        labels[name] = entry["label"]
        staged[name] = package(entry["label"], name)
        if name == "zstd_safe":
            safe_wrapper(entry, original[name], staged[name], entries[provider])
        elif name != provider and (entry["transformations"] or tree_hash(original[name]) != tree_hash(staged[name] / "src")
                                 or entries[provider]["label"] not in (staged[name] / "BUILD.bazel").read_text()):
            raise ValueError("unexpected edits or dependency for the compression wrapper")
    entry = entries[provider]
    if root == "zstd_safe":
        binding = entries[root]["transformations"][4]["test_graph"]["test_binding"]
        if binding["source_sha256"] != tree_hash(original[provider]):
            raise ValueError("wrong Zstd dependency for the supplemental test graph")
    cfg = entry["build_script"]
    native = json.loads((staged[provider] / "native.json").read_bytes())
    archive = staged[provider] / "native.a"
    script, = (s for s in build["scripts"] if s["linked_libs"])
    name, suffix = ("zstd", "") if provider == "zstd_sys" else ("deflate", "/lib")
    if (cfg["cfgs"] or cfg["env_keys"] or script["package_id"] != entry["package_id"]
            or script["linked_libs"] != ["static=" + name] or script["linked_paths"] != ["native=$OUT_DIR" + suffix]
            or native["name"] != name or native["inventory"]["relative_search_path"] != suffix.lstrip("/")
            or cfg["native_archive"] != {k: v for k, v in native.items()
                                        if k not in ("type_checks", "bindings", "unbound_functions")}
            or sha256(archive.read_bytes()).hexdigest() != native["sha256"]):
        raise ValueError("Cargo archive evidence differs from staged copy")
    changes = list(entry["transformations"])
    if provider == "zstd_sys":
        include = changes.pop(0)
        digest = sha256((original[provider] / "bindings_zstd.rs").read_bytes()).hexdigest()
        if (include["rule"] != "selected binding includes" or include["inactive"] != 5
                or include["inputs"] != [dict(input="bindings_zstd.rs", sha256=digest)]):
            raise ValueError("unexpected Zstd bindings")
    blocks, saved = changes
    if (blocks["rule"] != "explicit unsafe C blocks" or blocks["count"] != (68 if provider == "zstd_sys" else 1)
            or saved["rule"] != "Cargo static archive" or saved["native"] != native):
        raise ValueError("review changed C imports")
    report = dict(inventory(native, provider), labels=labels, sources={k: tree_hash(v) for k, v in original.items()})
    return original, {k: v / "src" for k, v in staged.items()}, archive, report


def rust(where, roots, archives, source):
    # These are ordinary 2018 libraries. Pass precisely the recorded features
    # and link the two staged .a files, without rerunning a C compiler.
    where.mkdir()
    base = ["rustc", "--target", TARGET, "-Copt-level=3", "-Cpanic=abort", "-Cdebug-assertions=no",
            "-Coverflow-checks=no", "-L", f"dependency={where}"]
    deps = []
    for name in VERSIONS:
        if name not in roots:
            continue
        output = where / ("lib" + name + ".rlib")
        flags = ["--cfg", 'feature="std"'] if name in ("zstd_sys", "zstd_safe") else []
        if name in ("libdeflater", "zstd_safe"):
            provider = "zstd_sys" if name == "zstd_safe" else "libdeflate_sys"
            flags.extend(["--extern", f"{provider}={where}/lib{provider}.rlib"])
        subprocess.run([*base, "--edition=2018", "--crate-type=rlib", "--crate-name", name, *flags,
                        roots[name] / "lib.rs", "-o", output], check=True)
        deps.extend(["--extern", f"{name}={output}"])
    exe = where / "compression"
    subprocess.run([*base, "--edition=2024", *deps, *(f"-Clink-arg={a}" for a in archives),
                    "-", "-o", exe], input=source, check=True)
    return exe


def translated(folder, labels, source):
    rendered = json.dumps(["//library/std", *labels])
    (folder / "src").mkdir()
    (folder / "src/main.rs").write_bytes(source)
    (folder / "BUILD.bazel").write_text('load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="compression", crate_edition="2024", debug_assertions=False, '
        f'const_eval=True, proved=False, fallback=False, o3=True, cc_deps=[], deps={rendered})\n')
    stamp = tree_hash(folder)
    result = bazel(f"//{folder.name}:compression", check=False)
    exe = WORKSPACE / "bazel-bin" / folder.name / "compression"
    if (result.returncode or not exe.with_suffix(".unproved").is_file() or exe.with_suffix(".verdict").exists()
            or tree_hash(folder) != stamp):
        raise RuntimeError(result.stderr[-3200:])
    return exe, stamp


@lru_cache(maxsize=72)
def original(size, pattern):
    if pattern == 0:
        return bytes(size)
    if pattern == 1:
        return bytes((i * 17 + (i >> 7) * 31) % 256 for i in range(size))
    state = 0x32c417e5
    data = bytearray()
    for _ in range(size):
        state ^= (state << 13) & 0xffffffff
        state ^= state >> 17
        state ^= (state << 5) & 0xffffffff
        data.append(state & 255)
    return bytes(data)


def validate(transcript):
    # Use the system decoder, independently of Cargo's statically linked Zstd.
    decode = c.CDLL("libzstd.so.1").ZSTD_decompress
    decode.argtypes = (c.c_void_p, c.c_size_t, c.c_char_p, c.c_size_t)
    decode.restype = c.c_size_t
    off = 0
    statuses = Counter()
    for key in itertools.product(LEVELS, SIZES, range(3), range(4)):
        if off + HEADER.size > len(transcript):
            raise ValueError("incomplete compression record")
        row = HEADER.unpack_from(transcript, off)
        off += HEADER.size
        _, n, pattern, mode = key
        crc, adler, status, bound, written = row[4:]
        expected = original(n, pattern)
        if (row[:4] != key or crc != zlib.crc32(expected) or adler != zlib.adler32(expected)
                or not 0 < written <= bound < 2 * n + 4096 or off + written > len(transcript)):
            raise ValueError(f"invalid compression metadata for {key}")
        statuses[mode, status] += 1
        data = transcript[off:off + written]
        off += written
        if mode == 3:
            out = c.create_string_buffer(max(1, n))
            if decode(out, n, data, len(data)) != n:
                raise ValueError(f"invalid Zstd frame for {key}")
            plain = out.raw[:n]
        else:
            decoder = zlib.decompressobj((-15, 15, 31)[mode])
            plain = decoder.decompress(data, n + 1)
            if not decoder.eof or decoder.unconsumed_tail or decoder.unused_data:
                raise ValueError(f"inexact member for {key}")
        if plain != expected:
            raise ValueError(f"wrong decompressed bytes for {key}")
    expected = {(mode, 1): 253 for mode in range(3)} | {(mode, 2): 35 for mode in range(3)} | {(3, 72): 288}
    if statuses != expected or off != len(transcript):
        raise ValueError("unexpected truncation errors or extra output")
    return sum(statuses.values())


def compare(capture, client, check):
    a, b = capture()
    archives = [a[2], b[2]]
    labels = list((a[3]["labels"] | b[3]["labels"]).values())
    source = client()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="native_compression_") as stage):
        base = Path(tmp)
        exe, stamp = translated(Path(stage), labels, source)
        clients = [rust(base / "reference", a[0] | b[0], archives, source),
                   rust(base / "generated", a[1] | b[1], archives, source), exe]
        first = None
        for _ in range(2):
            for program in clients:
                result = subprocess.run([program], capture_output=True, check=True, timeout=120)
                if result.stderr or (first is not None and first != result.stdout):
                    raise ValueError(f"compression transcript changed in {program}")
                if first is None:
                    first = result.stdout
                    cases = check(first)
        if tree_hash(Path(stage)) != stamp:
            raise ValueError("changed runtime target")
    if capture() != (a, b) or client() != source:
        raise ValueError("changed compression inputs")
    return dict(deflate=a[3], zstd=b[3], unproved=True, proof_attempted=False,
                cases=cases, bytes=len(first), sha256=sha256(first).hexdigest(), repetitions=2,
                callers=["original Rust", "generated Rust", "Rattle"], client=sha256(source).hexdigest(),
                runtime_build=stamp)


def run(deflate, zstd):
    def capture():
        return inputs(deflate, "libdeflater"), inputs(zstd, "zstd_sys")

    print(json.dumps(compare(capture, CLIENT.read_bytes, validate)))


if __name__ == "__main__":
    run(*(Path(arg).resolve(strict=True) for arg in sys.argv[1:]))
