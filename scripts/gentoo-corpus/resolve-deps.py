#!/usr/bin/python3
"""Work out, without installing anything, the dependencies a corpus job
would install for a package, starting from the current root.

    resolve-deps.py CPV OUT.json LOG

Repeats `emerge --pretend --onlydeps` with install-deps.py's options,
writing the keyword, USE and suggested USE changes Portage asks for (which
--pretend leaves unwritten) until it resolves or stops changing. Then asks
Portage's resolver for the merge list and writes it with each package's
enabled USE and, for binary packages, its build time (which tells binpkgs of
the same version and USE apart). Exits 0 when the dependencies resolve.

run-builds.py runs this in a fresh base root to know exactly what a job
would get, then reuses cached dependency layers holding only packages from
that list (never extras) and checks the installed result against it.
"""

from __future__ import annotations

import json
import os
import re
import shlex
import subprocess
import sys

MAX_ROUNDS = 40
SUGGESTION = re.compile(r"^- (\S+?)::\S+ \(Change USE: ([^)]*)\)", re.M)
BLOCKS = {
    "keyword": ("The following keyword changes are necessary to proceed:",
                "/etc/portage/package.accept_keywords/corpus-deps"),
    "use": ("The following USE changes are necessary to proceed:",
            "/etc/portage/package.use/corpus-autounmask"),
}
SUGGESTED_USE = "/etc/portage/package.use/corpus-deps"
# USE chosen here to satisfy a package's REQUIRED_USE: the target's own
# (`any-of ( X wayland )` with neither on by default), or a dependency's when
# Portage's suggested change would violate it.
REQUIRED_USE_FILE = "/etc/portage/package.use/corpus-required-use"
UNMET = re.compile(r'has unmet requirements\.\n- (\S+?)::\S+ ', re.M)
VIOLATING = re.compile(r"^- (\S+?)::\S+ \(Change USE: ([^,)]*), this change violates", re.M)
# Binary packages whose recorded dependencies demand USE the configuration
# does not have (a Qt module built against qtbase -opengl): build those from
# source instead. In env/ so the job's configuration layer carries it.
EXCLUDE = "/etc/portage/env/corpus-usepkg-exclude"
REQUIRED_BY_BINARY = re.compile(r'^\(dependency required by "([^"]+?)::\S+" \[binary\]\)', re.M)


def excluded() -> list[str]:
    try:
        return open(EXCLUDE).read().split()
    except OSError:
        return []


# The target itself: with a binary package of it on hand (the binhost's, or
# one a corpus job built as a dependency), --onlydeps plans the binary and
# leaves out its build-time dependencies, which the captured source build
# then lacks (ROCm's rocm-cmake). Set in main().
TARGET_KEY = ""


def exclude_args() -> list[str]:
    ex = excluded() + ([TARGET_KEY] if TARGET_KEY else [])
    return [f"--usepkg-exclude={' '.join(ex)}"] if ex else []
EMERGE = ["emerge", "--pretend", "--oneshot", "--onlydeps", "--usepkg", "--getbinpkg",
          "--autounmask=y", "--autounmask-use=y", "--autounmask-license=n",
          "--autounmask-keep-masks=y", "--autounmask-write=n"]


def block_lines(out: str, header: str) -> list[str]:
    """Atom lines of one autounmask block (comments and blanks skipped)."""
    lines, inside = [], False
    for line in out.splitlines():
        if line.startswith(header):
            inside = True
            continue
        if inside:
            if not line.strip():
                if lines:
                    inside = False
                continue
            if line.startswith((" (see", "#")):
                continue
            if re.match(r"^[<>=~]*[\w+-]+/\S+ ", line):
                lines.append(line.strip())
            else:
                inside = False
    return lines


def required_use_fix(cpv: str, wanted: dict[str, bool]) -> dict[str, bool] | None:
    """The fewest USE changes to `cpv` that keep `wanted` and satisfy its
    REQUIRED_USE (earlier flags in REQUIRED_USE first), or None."""
    import itertools
    import portage
    from portage.dep import check_required_use

    portdb = portage.db[portage.root]["porttree"].dbapi
    settings = portage.config(clone=portage.settings)
    try:
        iuse_s, required, eapi = portdb.aux_get(cpv, ["IUSE", "REQUIRED_USE", "EAPI"])
    except KeyError:
        return None
    settings.setcpv(cpv, mydb=portdb)
    use = set(settings["PORTAGE_USE"].split())
    iuse = {f.lstrip("+-") for f in iuse_s.split()}
    forced, masked = set(settings.useforce), set(settings.usemask)
    for flag, on in wanted.items():
        (use.add if on else use.discard)(flag)

    def ok(enabled: set[str]) -> bool:
        return bool(check_required_use(required, enabled, iuse.__contains__, eapi=eapi))

    if ok(use):
        return dict(wanted)
    order: list[str] = []
    for token in required.replace("(", " ").replace(")", " ").split():
        flag = token.lstrip("!").rstrip("?")
        # `test` is the corpus's choice (run-tests.py turns it on for the
        # target, in a package.use file read after this fix's): satisfy
        # `test? ( lzo )` with lzo, never by dropping the tests.
        if flag == "test":
            continue
        if flag in iuse and flag not in wanted and flag not in order:
            if (flag in use and flag in forced) or (flag not in use and flag in masked):
                continue
            order.append(flag)
    # The corpus root is OpenRC: enabling systemd pulls in packages that
    # conflict with it, so try every other flag first (gamemode: elogind).
    order.sort(key=lambda f: f == "systemd")
    for depth in range(1, 5):
        if len(order) ** depth > 2_000_000:
            break
        for flips in itertools.combinations(order, depth):
            trial = use ^ set(flips)
            if ok(trial):
                return {**wanted, **{f: f in trial for f in flips}}
    return None


def configure(cpv: str, log) -> int:
    written: dict[str, list[str]] = {path: [] for _, path in BLOCKS.values()}
    suggested: dict[str, str] = {}
    fixed: dict[str, dict[str, bool]] = {}
    use_changes: dict[str, dict[str, bool]] = {}
    status = 1
    for round_no in range(1, MAX_ROUNDS + 1):
        # After a REQUIRED_USE choice, Portage's own USE autounmask can undo
        # it and flip flags back and forth (obs-vkcapture: `wayland`, then
        # `-wayland`, ...), even with --autounmask-use=n; from then on only
        # its named suggestions ("Change USE: +X") apply.
        emerge = [a for a in EMERGE if not a.startswith("--autounmask")] + ["--autounmask=n"] if fixed else EMERGE
        proc = subprocess.run([*emerge, *exclude_args(), f"={cpv}"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = proc.stdout.decode("utf-8", "replace")
        log.write(f"### round {round_no}\n{out}")
        status = proc.returncode
        changed = False
        for header, path in BLOCKS.values():
            for line in block_lines(out, header):
                if path == BLOCKS["use"][1]:
                    # Latest wins per atom and flag: Portage can ask for
                    # `wayland` and later `-wayland`; keeping both lines
                    # leaves the first answer in force.
                    atom, *flags = line.split()
                    for flag in flags:
                        name = flag.lstrip("+-")
                        if use_changes.setdefault(atom, {}).get(name) != (not flag.startswith("-")):
                            use_changes[atom][name] = not flag.startswith("-")
                            changed = True
                    written[path] = [f"{a} " + " ".join(f if on else f"-{f}" for f, on in fl.items())
                                     for a, fl in use_changes.items()]
                elif line not in written[path]:
                    written[path].append(line)
                    changed = True
        for pkg, change in SUGGESTION.findall(out):
            if "violates" in change:
                continue
            flags = " ".join(f.lstrip("+") for f in change.split(",")[0].split())
            if suggested.get(f"={pkg}") != flags:
                suggested[f"={pkg}"] = flags
                changed = True
        wants: dict[str, dict[str, bool]] = {pkg: {} for pkg in UNMET.findall(out)}
        # A change that violates REQUIRED_USE, only when Portage offers no
        # other way (`vulkan-loader +X` beats `obs-vkcapture -X`).
        for chunk in out.split("One of the following packages is required to complete your request:")[1:]:
            head, _, parents = chunk.partition("\n(dependency required by")
            options = re.findall(r"^- .*$", head, re.M)
            # A binary parent is built from source instead (EXCLUDE below).
            binary_parent = parents.split("\n", 1)[0].endswith("[binary])")
            if options and not binary_parent and all("this change violates" in o for o in options):
                for pkg, change in VIOLATING.findall("\n".join(options)):
                    wants[pkg] = {f.lstrip("+-"): not f.startswith("-") for f in change.split()}
        for pkg, wanted in wants.items():
            fix = required_use_fix(pkg, {**fixed.get(pkg, {}), **wanted})
            if fix is not None and fix != fixed.get(pkg):
                fixed[pkg] = fix
                changed = True
                log.write(f"### REQUIRED_USE fix for {pkg}: {fix}\n")
        if fixed:
            with open(REQUIRED_USE_FILE, "w") as f:
                f.write("".join(f"={pkg} " + " ".join(fl if on else f"-{fl}" for fl, on in sorted(flags.items())) + "\n"
                                for pkg, flags in sorted(fixed.items())))
        from portage.versions import cpv_getkey
        for parent in REQUIRED_BY_BINARY.findall(out):
            cp = cpv_getkey(parent)
            if cp and cp not in excluded():
                os.makedirs(os.path.dirname(EXCLUDE), exist_ok=True)
                with open(EXCLUDE, "a") as f:
                    f.write(cp + "\n")
                changed = True
        for path, lines in written.items():
            if lines:
                with open(path, "w") as f:
                    f.write("".join(f"{line}\n" for line in lines))
        if suggested:
            with open(SUGGESTED_USE, "w") as f:
                f.write("".join(f"{atom} {flags}\n" for atom, flags in sorted(suggested.items())))
        if status == 0 and not changed:
            return 0
        if not changed:
            return status
    return status


def merge_list(cpv: str) -> list[dict]:
    from _emerge.actions import load_emerge_config
    from _emerge.create_depgraph_params import create_depgraph_params
    from _emerge.depgraph import backtrack_depgraph
    from _emerge.Package import Package

    from _emerge.main import parse_opts

    config = load_emerge_config()
    settings, trees = config.target_config.settings, config.trees
    # The options the emerge command line would use, EMERGE_DEFAULT_OPTS
    # (--with-bdeps, --binpkg-respect-use) included.
    args = shlex.split(settings.get("EMERGE_DEFAULT_OPTS", "")) + [
        a for a in EMERGE if a.startswith("--") and not a.startswith("--autounmask")] + exclude_args() + ["--autounmask=n"]
    _, opts, _ = parse_opts(args, silent=True)
    for root in trees:
        trees[root]["bintree"].populate(getbinpkgs=True)
    params = create_depgraph_params(opts, "")
    ok, graph, _ = backtrack_depgraph(settings, trees, opts, params, "merge", [f"={cpv}"], None)
    if not ok:
        return None
    out = []
    for pkg in graph.altlist():
        if isinstance(pkg, Package) and pkg.operation == "merge":
            out.append({
                "cpv": str(pkg.cpv),
                "use": sorted(pkg.use.enabled),
                "type": pkg.type_name,
                "build_time": str(pkg._metadata.get("BUILD_TIME", "")) if pkg.type_name == "binary" else "",
            })
    return out


def main() -> int:
    global TARGET_KEY
    cpv, out_path, log_path = sys.argv[1:4]
    from portage.versions import cpv_getkey
    TARGET_KEY = cpv_getkey(cpv) or ""
    # Most packages resolve as configured: one resolver pass. Only when that
    # fails do the emerge rounds work out keyword and USE changes.
    packages = merge_list(cpv)
    status = 0
    if packages is None:
        with open(log_path, "w") as log:
            status = configure(cpv, log)
        packages = merge_list(cpv) if status == 0 else None
        if status == 0 and packages is None:
            status = 1
    result = {"cpv": cpv, "status": status}
    if status == 0:
        result["packages"] = packages
    with open(out_path, "w") as f:
        json.dump(result, f, indent=1)
    return status


if __name__ == "__main__":
    sys.exit(main())
