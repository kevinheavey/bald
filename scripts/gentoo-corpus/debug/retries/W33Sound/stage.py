"""Fetch W33Sound inputs anonymously or stage exact CPVs from an offline cache."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORPUS = HERE.parent.parent.parent
ROOT = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus"
RELEASE = ROOT + "/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
SOURCES = ROOT + "-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/"
PILOT = RELEASE + "gentoo-debug/recovery-20261230/w001/part-01/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
RUNTIME = "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff"
PLAN = "c1dca449d8e7a65d2cbd64a9ae34abd88fb6e46737f06d8cce6218b0ade902f3"
CAPTURE = "0e40e38d861d3ac44e6afd183bed9fed53f0daf55201693b419dc1e34ab8025e"
HORGAND = "media-sound/horgand-1.14-r3"
TARGETS = (
    "media-sound/alsamixergui-0.9.0.1.2-r5",
    "media-sound/aqualung-2.0-r1",
    "media-sound/gmorgan-0.79-r4",
    HORGAND,
    "media-sound/wavbreaker-0.16",
)
GTK = "x11-libs/gtk+-3.24.52"
GLVND = "media-libs/libglvnd-1.7.0"
MIME = "x11-misc/shared-mime-info-2.5.1"
UTILS = "media-sound/alsa-utils-1.2.16"
SAMPLERATE = "media-libs/libsamplerate-0.2.2"
PROTO = "x11-base/xorg-proto-2025.1"
PROTO_FILE = "xorgproto-2025.1.tar.xz"
PROTO_SHA = "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"
PROTO_EBUILD = "7f72b797ef0b2e7992cea6924eada9dcacaea6e41cbbc83ac828957cf7fccef8"


def check(path, digest, algorithm="sha256"):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, algorithm).hexdigest() != digest:
            raise ValueError(f"{path}: {algorithm} mismatch")
    return path


def obtain(path, url, digest, online, location=None):
    if online and not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_name(path.name + ".part")
        curl = ["curl", "-q", "-fsSL", "--proto", "=https", "--retry", "3",
                "--connect-timeout", "30", "--max-time", "1200", url]
        env = {k: v for k, v in os.environ.items()
               if k.upper() in ("PATH", "HTTPS_PROXY", "NO_PROXY", "SSL_CERT_FILE", "CURL_CA_BUNDLE")}
        if location:
            start, length = location["offset"], location["stored_size"]
            blob = path.with_name(path.name + ".zst")
            subprocess.run([*curl, "-r", f"{start}-{start + length - 1}", "--max-filesize",
                            str(length), "-o", blob], env=env, check=True)
            if blob.stat().st_size != length:
                raise ValueError(f"short range for {path}")
            with tmp.open("wb") as stream:
                subprocess.run(["zstd", "-dc", "--long=27", blob], stdout=stream, check=True)
            blob.unlink()
        else:
            subprocess.run([*curl, "-o", tmp], env=env, check=True)
        check(tmp, digest).replace(path)
    else:
        check(path, digest)
    if location and path.stat().st_size != location["size"]:
        raise ValueError(f"wrong size for {path}")
    return path


def generate(work, pilot, online):
    """Reconstruct the lock from the release, keeping the two Pango builds separate."""
    import pyarrow.parquet as pq

    def rows(name, urls=RELEASE, filters=None, columns=None):
        key = ("src/" if urls == SOURCES else "") + name + ".parquet"
        digest = RUNTIME if name == "runtime" else pilot["release_files"][key]
        path = obtain(work / key, urls + name + ".parquet", digest, online)
        return pq.read_table(path, filters=filters or [("cpv", "in", TARGETS)],
                             columns=columns).to_pylist()

    def one(table, cpv, **keys):
        found, = [r for r in table if r["cpv"] == cpv and all(r[k] == v for k, v in keys.items())]
        return found

    packages = rows("packages")
    base = pilot["base_tar_sha256"]
    donor = "media-sound/rhythmbox-3.4.9-r2"
    runtime = rows("runtime", filters=[("cpv", "in", [*TARGETS, UTILS, donor]),
                                       ("base_sha256", "=", base)])
    selected = [("cpv", "in", [*TARGETS, MIME, UTILS])]
    configs = rows("configurations", SOURCES, selected)
    sources = rows("sources", SOURCES, selected)
    # GTK's private epoxy requirements need egl.pc and gl.pc at configure time.
    # Pick the matching GPKG from a job that also uses it at runtime.
    gl = one(one(runtime, donor)["dependencies"], GLVND)
    samplerate = one(one(runtime, UTILS)["dependencies"], SAMPLERATE)
    shipped = rows("invocations", filters=[("cpv", "in", TARGETS), ("origin", "=", "full-build"),
                                          ("role", "=", "shipped"), ("exit", "=", 0)],
                   columns=["cpv", "case_id", "output", "cwd", "args", "inputs"])
    digests = {d["sha256"] for r in runtime if r["cpv"] in TARGETS for d in r["dependencies"]}
    digests.update([gl["sha256"], samplerate["sha256"]])
    locations = rows("objects", filters=[("sha256", "in", [base, *digests])],
                     columns=["sha256", "size", "pack", "offset", "stored_size"])
    objects = {r["sha256"]: r for r in locations}
    if len(locations) != len(objects) or objects.keys() != digests | {base}:
        raise ValueError("missing or ambiguous object location")
    jobs = {}
    for cpv in TARGETS:
        pkg = one(packages, cpv, tree_commit=pilot["tree"], build_ok=True)
        snapshot = dict(json.loads(pkg["dependencies"]))
        rt = one(runtime, cpv, base_sha256=base, equal_use_substitutions=[])
        src = one(sources, cpv)
        config = one(configs, cpv, use=pkg["use"], files=[src["file"]], base_recipe=False)
        binaries = {}
        deps = list(rt["dependencies"])
        support = None
        if any(d["cpv"] == GTK for d in deps):
            support = MIME
            deps.append(gl)
        elif cpv == HORGAND:
            support = UTILS
            deps.append(samplerate)
        if support:
            cfg = one(configs, support, use=snapshot[support]["USE"])
            archive, = cfg["files"]
            support = dict(config=cfg, source=one(sources, support, file=archive))
        for dep in deps:
            name = dep["cpv"]
            info = snapshot[name]
            if dep["use"] != info["USE"] or name in binaries or name in TARGETS:
                raise ValueError(f"{cpv}: inconsistent dependency {name}")
            binaries[name] = dict(info, **objects[dep["sha256"]])
        outputs = {}
        for output in rt["outputs"]:
            name = Path(output["path"]).name
            link = one(shipped, cpv, case_id=output["case_id"], output=name)
            # GNU ld can add indirect inputs. Preserve every release provider
            # plus the package operands and the ordered thin archive members.
            prefix = link["cwd"] + "/"
            outputs[name] = dict(
                operands=sorted(a for a in link["args"] if not a.startswith("/") and a.endswith((".o", ".a"))),
                members=[i["path"][len(prefix):] for i in link["inputs"] if i["path"].startswith(prefix)],
                providers={i["sha256"]: i["owner"] for i in link["inputs"] if i["owner"]},
            )
        jobs[cpv] = dict(source=src, config=config, support=support, binaries=binaries, outputs=outputs,
                         protocol_use=snapshot[PROTO]["USE"], package_use=pkg["package_use"],
                         ldflags=pkg["ldflags"])
    return dict(base=objects[base], jobs=jobs)


def dependency_pins(plan):
    """Reviewable projection of the lock, including distinct builds of the same CPV."""
    used = {}
    for cpv, job in sorted(plan["jobs"].items()):
        target = cpv.split("/")[1].split("-")[0]
        for name, spec in job["binaries"].items():
            used.setdefault((name, spec["sha256"]), []).append(target)
    lines = ["cpv\tsha256\ttargets"]
    for (name, digest), targets in sorted(used.items()):
        lines.append(f"{name}\t{digest}\t{','.join(targets)}")
    return "\n".join(lines) + "\n"


def manifest(directory, distfile):
    lines = (directory / "Manifest").read_text().splitlines()
    row, = [line.split() for line in lines if line.startswith(f"DIST {distfile.name} ")]
    if distfile.stat().st_size != int(row[2]):
        raise ValueError(f"wrong DIST size for {distfile}")
    hashes = dict(zip(row[3::2], row[4::2], strict=True))
    for name in ("BLAKE2B", "SHA512"):
        check(distfile, hashes[name], name.lower())


def prepare(work, targets, out, baseline=False):
    online = out is None
    cache = work / "cache"

    def get(name, url, digest, location=None):
        return obtain(cache / name, url, digest, online, location)

    sums = get("SHA256SUMS", PILOT + "SHA256SUMS", SUMS)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}
    pilot = json.loads(get("provenance.json", PILOT + "provenance.json",
                           hashes["provenance.json"]).read_bytes())
    lock = work / "plan.json"
    if online:
        plan = generate(work, pilot, True)
        lock.write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n")
    plan = json.loads(check(lock, PLAN).read_bytes())
    if dependency_pins(plan) != (HERE / "dependencies.tsv").read_text():
        raise ValueError("dependency pins differ from release plan")
    base = plan["base"]
    get("base.tar", RELEASE + base["pack"], pilot["base_tar_sha256"], base)
    tree = get("tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" + pilot["tree"],
               pilot["tree_archive_sha256"])
    scripts = [get(n, PILOT + "build/" + n, hashes["build/" + n])
               for n in ("compile.sh", "configure.sh", "filter.py")]
    scripts.extend(check(CORPUS / n, digest) for n, digest in pilot["bald_scripts"].items())
    proto = get(PROTO_FILE, "https://xorg.freedesktop.org/archive/individual/proto/" + PROTO_FILE,
                PROTO_SHA)
    dirs = {"eclass", "profiles", "licenses", "metadata/layout.conf", "x11-base/xorg-proto"}
    if out:
        out.mkdir()
        shutil.copyfile(cache / "filter.py", out / "filter.py")
        # The repository wrapper scopes compile A to this CPV and checks all observations.
        capture = out / "capture.sh"
        subprocess.run([sys.executable, "-I", CORPUS / "debug/capture_archives.py", "--out", capture],
                       check=True)
        scripts.append(check(capture, CAPTURE))
    for cpv in targets:
        job = plan["jobs"][cpv]
        if baseline and job["support"]:
            # Reproduce the runtime-only failures without changing the lock.
            del job["binaries"][SAMPLERATE if cpv == HORGAND else GLVND]
            job["support"] = None
        files = [proto]
        for recipe in (job, job["support"]):
            if recipe:
                src = recipe["source"]
                path = get(Path(src["file"]).name, SOURCES + src["file"], src["sha256"])
                if path.stat().st_size != src["size"]:
                    raise ValueError(f"wrong source size for {path}")
                files.append(path)
                dirs.add(str(Path(recipe["config"]["ebuild"]).parent.relative_to("gentoo")))
        if out:
            seed = out / cpv.replace("/", "__")
            dist = seed / "distfiles"
            dist.mkdir(parents=True)
            for path in files:
                shutil.copyfile(path, dist / path.name)
            for path in scripts:
                if path.name != "filter.py":
                    shutil.copyfile(path, seed / path.name)
            (seed / "packages").write_text(cpv + "\n")
            (seed / "package.use").write_text(job["package_use"])
            (seed / "recipe.json").write_text(json.dumps(job, indent=2, sort_keys=True) + "\n")
        for name, spec in job["binaries"].items():
            digest = spec["sha256"]
            path = get(digest + ".gpkg", RELEASE + spec["pack"], digest, spec)
            check(path, spec["BINPKGMD5"], "md5")
            dirs.add(re.split(r"-[0-9]", name, maxsplit=1)[0])
            if out:
                destination = seed / "binpkgs" / (name + ".gpkg.tar")
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, destination)
    if out:
        repo = out / "tree"
        repo.mkdir()
        names = [f"gentoo-{pilot['tree']}/{d}" for d in sorted(dirs)]
        subprocess.run(["tar", "-xzf", tree, "--strip-components=1", "-C", repo, *names], check=True)
        check(repo / "x11-base/xorg-proto/xorg-proto-2025.1.ebuild", PROTO_EBUILD)
        manifest(repo / "x11-base/xorg-proto", proto)
        for cpv in targets:
            job = plan["jobs"][cpv]
            for recipe in (job, job["support"]):
                if recipe:
                    config = recipe["config"]
                    ebuild = repo / Path(config["ebuild"]).relative_to("gentoo")
                    check(ebuild, config["ebuild_sha256"])
                    manifest(ebuild.parent, cache / Path(recipe["source"]["file"]).name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("cpv", nargs="*")
    parser.add_argument("--baseline", action="store_true", help="omit build helpers for failure controls")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--fetch", action="store_true")
    action.add_argument("--stage", type=Path)
    args = parser.parse_args()
    if set(args.cpv).difference(TARGETS) or len(set(args.cpv)) != len(args.cpv):
        parser.error("supply distinct exact W33Sound CPVs")
    if args.baseline and args.fetch:
        parser.error("--baseline requires --stage")
    prepare(args.work, args.cpv or TARGETS, args.stage, args.baseline)


if __name__ == "__main__":
    main()
