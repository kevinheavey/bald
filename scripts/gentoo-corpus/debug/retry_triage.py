#!/usr/bin/env python3
"""Classify one local Gentoo debug attempt per log. See retry-triage.md."""

import argparse
import json
import os
from pathlib import Path
import re
import stat


ACTIONS = {
    "timeout": "review_budget_and_last_phase",
    "missing_dependency": "verify_bdepend_depend_and_use",
    "possible_c23": "compare_package_local_gnu17",
    "configure_failure": "inspect_config_log",
    "capture_failure": "inspect_capture_and_collection",
    "build_failure": "inspect_build",
    "probe_only": "no_retry_from_probes",
    "success": "no_retry",
    "unknown": "review_attempt",
}

# Only fixed, reviewed package hints may leave the log by default.
PROVIDERS = {
    "autoconf": "dev-build/autoconf",
    "automake": "dev-build/automake",
    "bison": "sys-devel/bison",
    "cmake": "dev-build/cmake",
    "flex": "sys-devel/flex",
    "gettext": "sys-devel/gettext",
    "msgfmt": "sys-devel/gettext",
    "pkg-config": "dev-build/pkgconf",
    "pkgconf": "dev-build/pkgconf",
    "zlib.h": "sys-libs/zlib",
    "zlib": "sys-libs/zlib",
    "-lz": "sys-libs/zlib",
    "x11/xlib.h": "x11-libs/libX11",
    "x11": "x11-libs/libX11",
    "-lx11": "x11-libs/libX11",
    "ncurses.h": "sys-libs/ncurses",
    "ncurses": "sys-libs/ncurses",
    "-lncurses": "sys-libs/ncurses",
    "readline/readline.h": "sys-libs/readline",
    "-lreadline": "sys-libs/readline",
    "gmp": "dev-libs/gmp",
    "mpfr": "dev-libs/mpfr",
    "gmp.h": "dev-libs/gmp",
    "-lgmp": "dev-libs/gmp",
    "mpfr.h": "dev-libs/mpfr",
    "-lmpfr": "dev-libs/mpfr",
}
NAME = r"([a-z0-9_+.-][a-z0-9_+./-]*)"
MISSING = {
    "header": re.compile(r"fatal error: [<']?" + NAME + r"[>']?:? (?:no such file|file not found)"),
    "library": re.compile(r"cannot find (-l[\w.+-]+)(?:[: ]|$)"),
    "tool": re.compile(r"(?:^|: )/?" + NAME + r": (?:command )?not found$"),
    "module": re.compile(r"(?:no package ['\"]|package ['\"]|package requirements \(|"
                         r"dependency ['\"]|could not find |no module named ')" + NAME),
    "required_tool": re.compile(r"(?:configure: error: |program [\'\"]?)" + NAME +
                                r"['\"]? (?:is required|not found|is missing)"),
    "required_package": re.compile(r"configure: error: (?:cannot find |couldn.t find |missing )" + NAME),
    "perl": re.compile(r"can't locate " + NAME + " in @inc"),
}
C23 = re.compile(
    r"error: (?:too many arguments to function|conflicting types for|"
    r"number of arguments doesn.t match prototype|cannot use keyword .(?:true|false|bool)|"
    r"(?:initialization|assignment) of .*\(\*\)\(void\)|.*(?:c23|c2x)\b)|"
    r"note: .*keyword (?:with|in|since) .*(?:c23|c2x)"
)
PROBE = re.compile(r"\b(?:conftest|cmtrycompile|cmakescratch|cmaketmp|trycompile)\b|"
                   r"\bchecking .*\.\.\. (?:no|not found)$")
CONFIG_ERROR = re.compile(r"configure(?::\d+)?: (?:fatal )?error:|econf failed|"
                          r"(?:src_)?configure(?:\.sh| phase)? (?:failed|exit(?:ed)?(?: with status)? [1-9])|failed \(configure phase\)|"
                          r"cmake error|configure: exit [1-9]|configuring incomplete|meson\.build:.*error:")
CAPTURE = re.compile(r"(?:ld-capture|capture(?:\.sh)?|collect\.py\b|/corpus/).*"
                     r"(?:failed|error|denied|no such file|traceback|exit(?:ed)?(?: with status)? [1-9])|"
                     r"(?:error|failed|denied|no such file).*?(?:/corpus/|ld-capture|collect\.py)|"
                     r"failed to (?:capture|collect links)|no (?:successful )?(?:links captured|captured links|link records)")
TIMEOUT = re.compile(r"\btimed out\b|\btimeoutexpired\b|^timeout: sending signal|^timeout after|"
                     r"^(?:build |capture |configure )?timeout$|\b(?:exit(?: code)?|status|rc)[ :=]+124\b")
SOURCE_ERROR = re.compile(r"\.(?:c|cc|cpp|cxx):\d+:(?:\d+:)? (?:fatal )?error:")
ANSI = re.compile(r"\x1b\[[0-9;?]*[ -/]*[@-~]")


def dependency(line):
    for kind, pattern in MISSING.items():
        if kind == "module" and not any(word in line for word in
                ("not found", "not met", "no package ", "could not find", "no module named", "missing")):
            continue
        if match := pattern.search(line):
            name = match[1]
            return kind, name.rsplit("/", 1)[-1] if kind == "tool" else name
    return None


def classify(lines, exit_code=None, details=False):
    """Use the first cause at the highest priority. Never echo raw diagnostics."""
    best = {}
    wrapper = None
    probes = 0
    phase = "unknown"
    collecting = False
    config_log = False
    probe_link = False
    pending = None
    pending_count = 0
    for number, raw in enumerate(lines, 1):
        line = ANSI.sub("", raw).strip().lower()
        config_error = CONFIG_ERROR.search(line)
        probe = PROBE.search(line)
        source_error = not config_log and not probe and SOURCE_ERROR.search(line)
        if (">>> compiling" in line or ">>> source configured" in line
                or "config.status: creating" in line or source_error):
            # Optional checks can emit real compiler and pkg-config diagnostics.
            probes += pending_count
            pending_count = 0
            pending = None
            phase = "compile"
            config_log = False
        elif config_error or ">>> configuring" in line or line.startswith("checking "):
            phase = "configure"
        if re.match(r"configure:\d+: ", line):
            config_log = True
            phase = "configure"
        probe_error = config_log and ("error:" in line or "cannot find " in line)
        # GCC can print a separate collect2 summary for a failed test link.
        summary = probe_link and line.startswith(("collect2:", "ld:", "/usr/bin/ld:"))
        probe_link = bool(probe or summary)
        if not config_error and (probe or probe_error or summary):
            probes += 1
            continue
        if TIMEOUT.search(line):
            best.setdefault("timeout", (number, phase, "deadline", None))
        if 'file "' in line and ("collect.py" in line or "ld-capture" in line):
            collecting = True
        if re.search(r"\bcapture(?:\.sh)? (?:failed|exit(?:ed)?(?: with status)? [1-9])", line):
            wrapper = number
            continue
        if CAPTURE.search(line) or (collecting and "error:" in line):
            best.setdefault("capture_failure", (number, "capture", "capture", None))
            continue
        if config_error:
            best.setdefault("configure_failure", (number, "configure", "configure", None))
        probing = phase == "configure" and not config_error and "configure_failure" not in best
        if missing := dependency(line):
            kind, name = missing
            where = phase if phase != "unknown" else "build"
            evidence = (number, where, kind, name)
            if probing:
                pending_count += 1
                if kind in ("module", "tool", "required_tool"):
                    pending = evidence
            else:
                best.setdefault("missing_dependency", evidence)
        elif probing and ("error:" in line or "undefined reference to" in line):
            probes += 1
        elif C23.search(line) and not re.search(r"\.(?:cc|cpp|cxx):\d+", line):
            best.setdefault("possible_c23", (number, "compile", "legacy_c", None))
        elif ("error:" in line or "failed (compile phase)" in line or "*** [" in line
              or "undefined reference to" in line):
            best.setdefault("build_failure", (number, phase, "diagnostic", None))

    if pending and "configure_failure" in best and "missing_dependency" not in best:
        best["missing_dependency"] = pending
        pending_count -= 1
    probes += pending_count
    if wrapper and not best:
        best["capture_failure"] = (wrapper, "capture", "wrapper", None)
    if exit_code == 0:
        best = {"success": (None, "unknown", "exit", None)}
    elif exit_code == 124:
        best["timeout"] = (None, phase, "exit", None)
    elif probes and not best and exit_code is None:
        best["probe_only"] = (None, "configure", "probe", None)
    # ACTIONS insertion order defines priority for mixed diagnostics.
    category = next((key for key in ACTIONS if key in best), "unknown")
    number, where, rule, name = best.get(category, (None, phase, "insufficient", None))
    result = dict(category=category, phase=where, line=number, rule=rule,
                  probe_lines=probes, next_step=ACTIONS[category])
    if name:
        result["provider_hint"] = PROVIDERS.get(name)
        if details:
            result["dependency"] = name
    return result


def read_log(path, code, details):
    with open(path, encoding="utf-8", errors="replace",
              opener=lambda p, flags: os.open(p, flags | os.O_NOFOLLOW | os.O_NONBLOCK)) as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise ValueError
        return classify(stream, code, details)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", nargs="+", type=Path)
    parser.add_argument("--exit-code", type=int, help="outer attempt status for a single log")
    parser.add_argument("--details", action="store_true", help="include potentially private dependency names")
    args = parser.parse_args(argv)
    if args.exit_code is not None and (len(args.logs) != 1 or not 0 <= args.exit_code <= 255):
        parser.error("--exit-code requires one log and a status from 0 to 255")
    results = []
    for index, path in enumerate(args.logs, 1):
        try:
            results.append(dict(input=index, **read_log(path, args.exit_code, args.details)))
        except (OSError, ValueError):
            parser.error(f"input {index} must be a readable regular file")
    print(json.dumps(dict(version=1, results=results), sort_keys=True))


if __name__ == "__main__":
    main()
