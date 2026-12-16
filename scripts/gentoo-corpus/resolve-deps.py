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


def exclude_args() -> list[str]:
    ex = excluded()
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


def configure(cpv: str, log) -> int:
    written: dict[str, list[str]] = {path: [] for _, path in BLOCKS.values()}
    suggested: dict[str, str] = {}
    status = 1
    for round_no in range(1, MAX_ROUNDS + 1):
        proc = subprocess.run([*EMERGE, *exclude_args(), f"={cpv}"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = proc.stdout.decode("utf-8", "replace")
        log.write(f"### round {round_no}\n{out}")
        status = proc.returncode
        changed = False
        for header, path in BLOCKS.values():
            for line in block_lines(out, header):
                if line not in written[path]:
                    written[path].append(line)
                    changed = True
        for pkg, change in SUGGESTION.findall(out):
            if "violates" in change:
                continue
            flags = " ".join(f.lstrip("+") for f in change.split(",")[0].split())
            if suggested.get(f"={pkg}") != flags:
                suggested[f"={pkg}"] = flags
                changed = True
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
    cpv, out_path, log_path = sys.argv[1:4]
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
