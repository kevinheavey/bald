"""Build checked Rust callers in a private copy of the complete release linker."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import exports
import joined
import link_build as link
from integration import REPO
from measure import digest
from verified import ROOT, TARGET, WORKSPACE, tree_hash

TEMPLATE = ROOT / "audit/exports/shadow.c"
IMAGES = ["native", "rust", "rattle", "joined", "trace"]


def record(path):
    return json.loads(path.read_bytes())


def shadow(work, functions):
    definitions, resolve = [], []
    for symbol, (name, extra, ret) in sorted(functions.items()):
        arguments = ", ".join(["const uint8_t *p", "size_t n", *(f"{t} a{i}" for i, t in enumerate(extra))])
        values = ", ".join(["p", "n", *(f"a{i}" for i in range(len(extra)))])
        definitions.append(f"""
static {ret} (*rust_{name})({arguments}), (*rattle_{name})({arguments});
{ret} {symbol}({arguments}) {{
    static _Atomic int seen;
    int prior = errno;
    {ret} expected = rust_{name}({values});
    errno = prior;
    {ret} actual = rattle_{name}({values});
    int saved = errno;
    if (expected != actual) {{
        fprintf(stderr, "different {name} result for %zu input bytes\\n", n);
        abort();
    }}
    observed(&seen, "{name}");
    errno = saved;
    return actual;
}}
""")
        resolve.append(f"""
    rust_{name} = dlsym(native, "{symbol}");
    rattle_{name} = dlsym(producer, "{symbol}");
    if (!rust_{name} || !rattle_{name} || rust_{name} == rattle_{name}) abort();
""")
    source = TEMPLATE.read_text().replace("@DEFINITIONS@", "".join(definitions)).replace("@RESOLVE@", "".join(resolve))
    path = work / "shadow.c"
    path.write_text(source)
    library = work / "trace" / exports.SONAME
    subprocess.run(["cc", "-std=c11", "-O2", "-fPIC", "-shared", "-Wall", "-Wextra", "-Werror", path,
                    "-Wl,-z,nodelete", "-ldl", "-o", library], check=True)
    if exports.visible(library, True) != functions.keys():
        raise ValueError("incorrect diagnostic exports")
    client = work / "trace/client"
    shutil.copy2(work / "rust/client", client)
    events = work / "shadow.log"
    env = dict(os.environ, BALD_AUDIT_EVENTS=str(events))
    result = subprocess.run([client], env=env, check=True, timeout=90, capture_output=True)
    hits = [line.split()[0] for line in events.read_text().splitlines()]
    if (sorted(hits) != sorted(v[0] for v in functions.values()) or result.stderr
            or result.stdout != subprocess.check_output([work / "direct/client"], timeout=90)):
        raise ValueError(f"incomplete comparison {hits}")
    print("Checked both implementations for every argument in the client", sorted(hits), flush=True)


def prepare(root, run):
    if os.getenv("LD_PRELOAD"):
        raise ValueError("use the ordinary loader environment")
    report = record(run / "exports.json")
    symbols = exports.signatures(run, report["dependencies"])
    _, _, evidence = exports.prepare(root, run)
    if not evidence["producer_theorem"]:
        raise ValueError("the library's own theorem check must succeed")
    (root / "control").rename(root / "rust")
    (root / "trace").mkdir()
    shadow(root, symbols)
    label = report["label"]
    args, home = joined.link_action(label[2:], "rt_exports")
    closure = joined.closure(args, home)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        image = Path(tmp) / "reference"
        joined.apply(args, home / "libshared_image.so", image)
        if digest(image) != evidence["sha256"]:
            raise ValueError("the reviewed link action failed to reproduce the shared library")
    return args, home, closure, evidence


def install(work, run):
    link.workspace(work)
    data = record(run / "exports.json")
    for lib, source in exports.overlay(data).items():
        dest = work / "crates" / lib / "src/lib.rs"
        if digest(dest) != data["source_sha256"][lib] or tree_hash(dest.parent) != data["trees_sha256"][lib]:
            raise ValueError("source mismatch for " + lib)
        shutil.copyfile(source, dest)
    return tree_hash(work / "crates")


def selected(log, host, run):
    original = record(run / "exports.json")
    expected = record(run / "plan.json")["packages"]
    paths = {str(host / "crates" / k / "src/lib.rs"): k for k in expected}
    found = {}
    for line in log.read_text().splitlines():
        item = json.loads(line)
        if item["reason"] != "compiler-artifact":
            continue
        target = item["target"]
        name = paths.get(target["src_path"])
        if name is None:
            continue
        profile = item["profile"]
        unit = expected[name]
        key = item["package_id"].replace(host.as_uri() + "/", REPO.as_uri() + "/")
        if (name in found or target["kind"] != ["lib"] or target["name"] != name.replace("-", "_")
                or unit["features"] != item["features"] or key != unit["package_id"]
                or profile["opt_level"] != unit["cargo_profile"]["opt_level"]
                or profile["debug_assertions"] != unit["cargo_profile"]["debug_assertions"]
                or profile["overflow_checks"] != unit["cargo_profile"]["overflow_checks"]):
            raise ValueError(("changed release selection", name, profile, key, item["features"]))
        found[name] = dict(profile=profile, features=item["features"], package_id=key)
    if found.keys() != original["trees_sha256"].keys():
        raise ValueError(f"missing release libraries {found.keys()}")
    return found


def build(root, run, host, target, args, home):
    # Keep Bald's ThinLTO, codegen units, baseline ISA and symbol order.
    # Remove debug sections in the research consumers to reduce scratch usage.
    cargo = ["cargo", "rustc", "--locked", "--offline", "--release", "-j2", "--target", TARGET,
             "-p", "bald", "--bin", "bald", "--message-format=json-render-diagnostics", "--"]
    env = dict(os.environ, CARGO_INCREMENTAL="0", CARGO_TARGET_DIR=str(target))
    image = target / TARGET / "release/bald"
    selections = {}
    for variant in ("rust", "joined"):
        if variant == "rust":
            flags = ["-L", f"native={root}/rust", "-ldylib=calls", link.RPATH, "-Clink-arg=-Wl,--strip-debug"]
        else:
            shutil.copyfile(home / "libexports.lo", target / "libcalls.a")
            flags = ["-L", f"native={target}", "-lstatic=calls", "-Clink-arg=-Wl,--strip-debug,--build-id=none"]
        log = root / (variant + ".jsonl")
        with log.open("x") as stream:
            subprocess.run([*cargo, *flags], cwd=host, env=env, stdout=stream, check=True)
        selections[variant] = selected(log, host, run)
        if variant == "rust":
            shutil.copy2(image, root / "rust/bald")
            for other in ["rattle", "trace"]:
                os.link(root / "rust/bald", root / other / "bald")
        else:
            # The stub executable must never be run.
            stub = link.file_hash(image)
            (root / "joined").mkdir()
            joined.apply(args, image, root / "joined/bald")
            if link.file_hash(image) != stub:
                raise ValueError("stub image changed")
    if selections["rust"] != selections["joined"]:
        raise ValueError("different selected Cargo inputs")
    return dict(selection=selections["rust"], stub=stub)


def identity(root, symbols):
    if os.getenv("LD_PRELOAD"):
        raise ValueError("unexpected loader interposition")
    state = {}
    for name in IMAGES:
        path = root / name / "bald"
        version = subprocess.check_output([path, "--version"], env=dict(os.environ, BALD_AUDIT_EVENTS=os.devnull))
        state[name] = dict(program=link.file_hash(path), version=version.decode().strip())
        if name in ("rust", "rattle", "trace"):
            library = root / name / exports.SONAME
            loaded = subprocess.check_output(["ldd", path], text=True)
            loaders = [Path(line.split()[2]) for line in loaded.splitlines()
                       if line.strip().startswith(exports.SONAME + " => ")]
            if (not path.samefile(root / "rust/bald") or "Library rpath: [$ORIGIN]" not in link.dynamic(path)
                    or loaders != [library] or exports.visible(library, True) != symbols
                    or exports.visible(path, False) != symbols):
                raise ValueError(f"unexpected dynamic resolution {loaded}")
            state[name]["library"] = digest(library)
        elif exports.SONAME in link.dynamic(path) or exports.visible(path, False):
            raise ValueError("unexpected external functions")
    joined.identity(root / "joined/bald")
    if (len({v["version"] for v in state.values()}) != 1
            or len({state[n]["program"] for n in ("rust", "rattle", "trace")}) != 1
            or len({v["program"] for v in state.values()}) != 3):
        raise ValueError("inconsistent linker versions or caller images")
    return state


def inputs(run):
    return dict(workspace=link.inputs()["workspace"], caller=digest(run / "invocation.json"),
                client=digest(exports.CLIENT), shadow=digest(TEMPLATE))


def construct(root, run, reference):
    if REPO in root.parents or root == REPO:
        raise ValueError("use a private directory outside this workspace")
    root.mkdir(mode=0o700)
    start = inputs(run)
    native = link.verify(reference)["images"]["native"]["program"]
    args, home, closure, evidence = prepare(root, run)
    scratch = Path(tempfile.mkdtemp(dir=root, prefix="building-"))
    work = scratch / "workspace"
    tree = install(work, run)
    cargo = build(root, run, work, scratch / "target", args, home)
    if tree_hash(work / "crates") != tree:
        raise ValueError("changed Cargo inputs")
    (root / "native").mkdir()
    if reference.stat().st_dev == root.stat().st_dev:
        os.link(reference / "native/bald", root / "native/bald")
    else:
        shutil.copy2(reference / "native/bald", root / "native/bald")
    actual = identity(root, set(evidence["symbols"]))
    if (inputs(run) != start or joined.closure(args, home) != closure
            or link.file_hash(reference / "native/bald") != native or actual["native"]["program"] != native
            or actual["rust"]["library"] != evidence["libraries"]["control"]
            or actual["rattle"]["library"] != evidence["libraries"]["rattle"]):
        raise ValueError("changed release evidence")
    exports.validated(run)
    report = dict(inputs=start, run=str(run), consumer_sha256=tree, images=actual,
                  closure=closure, producer=evidence, cargo=cargo, joined="unproved")
    (root / "owners.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    (root / "harnesses").symlink_to((reference / "harnesses").resolve(strict=True))
    shutil.rmtree(scratch)
    print("Complete release consumers", json.dumps(actual), flush=True)


def verify(root):
    report = record(root / "owners.json")
    run = Path(report["run"])
    label, _, symbols, _ = exports.validated(run)
    evidence = report["producer"]
    images = report["images"]
    folder = WORKSPACE / "bazel-bin" / label[2:]
    theory = {p.name: digest(p) for p in (folder / ("rt_exports." + ext)
                                        for ext in ("theorem", "contracts", "typing"))}
    if (inputs(run) != report["inputs"] or report["images"] != identity(root, symbols)
            or not evidence["producer_theorem"] or report["joined"] != "unproved"
            or evidence["image"] != "unproved" or evidence["artifacts"] != theory
            or evidence["symbols"] != sorted(symbols) or images["rattle"]["library"] != evidence["sha256"]
            or images["rust"]["library"] != evidence["libraries"]["control"]
            or evidence["sha256"] != evidence["libraries"]["rattle"]
            or evidence["sha256"] != digest(folder / "shared.unproved")
            or evidence["sha256"] != digest(folder / "shared")):
        raise ValueError("changed build or assurance")
    for path, expected in report["closure"].items():
        if (not Path(path).is_relative_to("bazel-out/k8-fastbuild/bin") or ".." in Path(path).parts
                or link.file_hash(WORKSPACE / path) != expected):
            raise ValueError("changed joined input " + path)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("reference", type=Path, help="checked native and RELR images")
    parser.add_argument("output", type=Path, help="fresh directory on a build volume")
    options = parser.parse_args()
    construct(options.output.resolve(), options.run.resolve(strict=True), options.reference.resolve(strict=True))
