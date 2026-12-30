#!/usr/bin/env python3
"""Rank missing providers in a private Gentoo debug batch offline. See provider-gaps.md."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import zlib

from plan import VERSION
from retry_plan import DIGESTS, PILOT, REVISION, SOURCES, TREE, identity

CPV = re.compile(r"([\w+][\w+.~-]*/[\w+][\w+-]*)-" + VERSION, re.ASCII)
COLUMNS = ["cpv", "tree_commit", "deps_exit", "build_ok", "dependencies"]
# Uncompressed canonical JSON lines, in packages.parquet row order.
EXPORT_SHA256 = "ef3a7de6fe773beaf4814f149b79ae62c70b4cedae4c686b04334d4809f43e40"

# Exact, case-sensitive module and include names. A name can have several
# providers. Intersect with *this target's* release snapshot before deciding.
LIBRARIES = {
    "dev-libs/glib": "glib-2.0 gobject-2.0 gmodule-2.0 gthread-2.0 gio-2.0 gio-unix-2.0 "
                     "glib.h glib-object.h glib-unix.h glib/gtypes.h gio/gio.h gmodule.h",
    "dev-libs/libgee": "gee-0.8 gee.h",
    "dev-libs/libxml2": "libxml-2.0 libxml/parser.h libxml/tree.h libxml/xmlversion.h",
    "dev-libs/libxslt": "libxslt libxslt/xslt.h",
    "dev-libs/libpcre": "libpcre pcre.h",
    "dev-libs/libpcre2": "libpcre2-8 libpcre2-16 libpcre2-32 pcre2.h",
    "dev-libs/gmp": "gmp gmp.h gmpxx.h",
    "dev-libs/mpfr": "mpfr mpfr.h",
    "dev-libs/openssl": "openssl libssl libcrypto openssl/ssl.h openssl/crypto.h openssl/evp.h",
    "dev-libs/libffi": "libffi ffi.h",
    "dev-libs/libevent": "libevent event.h event2/event.h",
    "dev-libs/libusb": "libusb-1.0 libusb.h libusb-1.0/libusb.h",
    "dev-libs/expat": "expat expat.h",
    "dev-libs/boehm-gc": "bdw-gc gc.h gc/gc.h",
    "dev-db/sqlite": "sqlite3 sqlite3.h",
    "dev-lang/python": "Python.h",
    "dev-scheme/guile:2.2": "guile-2.2 libguile.h",
    "dev-scheme/guile:3.0": "guile-3.0 libguile.h",
    "gnome-extra/libgsf": "libgsf-1 gsf/gsf.h",
    "x11-libs/gtk+:2": "gtk+-2.0 gdk-2.0 gtk/gtk.h gdk/gdk.h",
    "x11-libs/gtk+:3": "gtk+-3.0 gdk-3.0 gtk/gtk.h gdk/gdk.h",
    "gui-libs/gtk": "gtk4 gtk/gtk.h gdk/gdk.h",
    "x11-libs/gdk-pixbuf": "gdk-pixbuf-2.0 gdk-pixbuf/gdk-pixbuf.h",
    "x11-libs/cairo": "cairo cairo-xlib cairo-gobject cairo.h cairo/cairo.h",
    "x11-libs/pango": "pango pangocairo pangoft2 pango/pango.h pango/pangocairo.h",
    "x11-base/xorg-proto": "xproto xextproto inputproto randrproto renderproto xineramaproto "
                           "X11/X.h X11/Xproto.h X11/Xos.h X11/Xatom.h X11/Xfuncproto.h "
                           "X11/Xmd.h X11/keysym.h X11/keysymdef.h X11/XF86keysym.h",
    "x11-libs/libX11": "x11 x11-xcb X11/Xlib.h X11/Xutil.h X11/Xlib-xcb.h",
    "x11-libs/libXpm": "xpm X11/xpm.h",
    "x11-libs/libXext": "xext X11/extensions/Xext.h X11/extensions/shape.h",
    "x11-libs/libXrandr": "xrandr X11/extensions/Xrandr.h",
    "x11-libs/libXrender": "xrender X11/extensions/Xrender.h",
    "x11-libs/libXinerama": "xinerama X11/extensions/Xinerama.h",
    "x11-libs/libXft": "xft X11/Xft/Xft.h",
    "x11-libs/libXt": "xt X11/Intrinsic.h",
    "x11-libs/libICE": "ice X11/ICE/ICElib.h",
    "x11-libs/libSM": "sm X11/SM/SMlib.h",
    "x11-libs/libxcb": "xcb xcb/xcb.h",
    "media-libs/libpng": "libpng libpng16 png.h",
    "media-libs/libjpeg-turbo": "libjpeg jpeglib.h",
    "media-libs/gd": "gdlib gd.h",
    "media-libs/freetype": "freetype2 ft2build.h freetype/freetype.h",
    "media-libs/fontconfig": "fontconfig fontconfig/fontconfig.h",
    "media-libs/harfbuzz": "harfbuzz hb.h",
    "media-libs/alsa-lib": "alsa alsa/asoundlib.h",
    "media-libs/libpulse": "libpulse libpulse-simple pulse/pulseaudio.h",
    "media-libs/libsndfile": "sndfile sndfile.h",
    "media-libs/libogg": "ogg ogg/ogg.h",
    "media-libs/libvorbis": "vorbis vorbisfile vorbisenc vorbis/codec.h vorbis/vorbisfile.h",
    "media-libs/libsdl": "sdl sdl12_compat SDL.h SDL/SDL.h",
    "media-libs/libsdl2": "sdl2 SDL.h SDL2/SDL.h",
    "media-sound/jack2": "jack jack/jack.h",
    "media-sound/jack-audio-connection-kit": "jack jack/jack.h",
    "sci-libs/fftw": "fftw3 fftw3f fftw3.h",
    "sci-libs/gsl": "gsl gsl/gsl_math.h",
    "sci-libs/suitesparseconfig": "suitesparseconfig SuiteSparse_config.h",
    "net-libs/libpcap": "libpcap pcap.h pcap/pcap.h",
    "net-misc/curl": "libcurl curl/curl.h",
    "sys-apps/dbus": "dbus-1 dbus/dbus.h",
    "sys-libs/db": "db.h",
    "sys-libs/readline": "readline readline/readline.h readline/history.h",
    "sys-libs/ncurses": "ncurses ncursesw tinfo curses.h ncurses.h ncursesw/curses.h",
    "sys-libs/zlib": "zlib zlib.h",
    "app-arch/zstd": "libzstd zstd.h",
    "app-arch/xz-utils": "liblzma lzma.h",
}
TOOLS = {
    "dev-util/pkgconf": "pkg-config pkgconf x86_64-pc-linux-gnu-pkg-config",
    "dev-util/intltool": "intltoolize intltool-merge intltool-update",
    "dev-util/gperf": "gperf",
    "dev-build/autoconf-wrapper": "autoconf autoreconf autoheader autom4te",
    "dev-build/autoconf:2.73": "autoconf-2.73 autoreconf-2.73",
    "dev-build/automake-wrapper": "automake aclocal",
    "dev-build/automake:1.19": "automake-1.19 aclocal-1.19",
    "dev-build/libtool": "libtoolize",
    "dev-build/cmake": "cmake",
    "dev-build/meson": "meson",
    "app-alternatives/ninja": "ninja",
    "dev-build/ninja": "ninja-reference",
    "dev-build/make": "make gmake",
    "dev-lang/vala:0.56": "valac-0.56",
    "dev-lang/nasm": "nasm",
    "dev-lang/perl": "perl",
    "dev-lang/python-exec": "python python3",
    "dev-lang/python:3.12": "python3.12",
    "dev-lang/python:3.13": "python3.13",
    "dev-lang/python:3.14": "python3.14",
    "dev-ml/findlib": "ocamlfind",
    "dev-ml/ocamlbuild": "ocamlbuild",
    "sys-apps/help2man": "help2man",
    "sys-apps/texinfo": "makeinfo",
    "sys-devel/m4": "m4",
    "sys-devel/bison": "bison",
    "sys-devel/flex": "flex",
    "sys-devel/gettext": "msgfmt gettext xgettext msgmerge autopoint",
    "app-text/dos2unix": "dos2unix",
    "app-text/doxygen": "doxygen",
    "x11-misc/imake": "imake xmkmf",
}

# Some reviewed names are present only with a particular release USE flag.
REQUIRES_USE = {
    "cairo-xlib": "X", "cairo-gobject": "glib", "gmpxx.h": "cxx",
    "libpcre2-16": "pcre16", "libpcre2-32": "pcre32",
    "python": "native-symlinks", "python3": "native-symlinks",
}


def aliases(table):
    result = defaultdict(set)
    for owner, names in table.items():
        for name in names.split():
            result[name].add(owner)
    return dict(result)


LIBRARY = aliases(LIBRARIES)
TOOL = aliases(TOOLS)
PROVIDERS = {
    "tool": TOOL,
    "header": {key: value for key, value in LIBRARY.items() if key.endswith(".h")},
    "pkg-config": {key: value for key, value in LIBRARY.items() if not key.endswith(".h")},
}
PROVIDERS["requirements"] = PROVIDERS["pkg-config"]

ESCAPE = re.compile(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\))")
PROBE = re.compile(r"\b(?:conftest\d*|cmTC_\w+|cmTryCompile|CMakeScratch|CMakeTmp|TryCompile|meson-private|"
                   r"config-tests|_configtest|sanitycheck\w*|optional|warning|skipping|ignored)\b", re.I)
NAME = r"[\w+][\w+.-]*"
HEADER = re.compile(rf"""fatal error:\s*['"<]?((?:{NAME}/)*{NAME}\.(?:h|hpp|hh|hxx))['">]?:?\s+"""
                    r"(?:No such file(?: or directory)?|file not found)$")
NOT_FOUND = re.compile(rf"""Package ['"]?({NAME})['"]?(?:,\s*required by ['"]([^'"]+)['"],)? """
                       r"(?:not found|was not found in the pkg-config search path)\.?$", re.I)
NO_PACKAGE = re.compile(rf"""No package ['"]?({NAME})['"]? found\.?$""", re.I)
MESON = re.compile(rf"""Dependency ['"]({NAME})['"] not found\b""", re.I)
REQUIREMENTS = re.compile(r"^(?:configure: error: )?Package requirements\s*\(([^()]*)\)\s+were not met", re.I)
# A failed cat/stat/open on a file named like a program is not a missing command.
TOOL_ERROR = re.compile(
    r"(?:(?:[\w+./-]+/)?(?:sh|bash|dash|env|configure|[\w.-]+\.sh|g?make(?:\[\d+\])?):\s+"
    r"(?:(?:line )?\d+:\s+)?(?:exec:\s+)?)?"
    rf"""['"]?(?:(?:/usr)?/bin/)?({NAME})['"]?: (?:command not found|not found|No such file or directory)"""
)
REQUIRED_TOOL = re.compile(rf"""(?:error: |Program )['"]?({NAME})['"]? """
                           r"(?:is required|not found|is missing|is not installed)\b", re.I)
VERSION_ERROR = re.compile(r"\b(?:has version|version of \S+ is|could not be satisfied|"
                           r"found unsuitable version|version mismatch)\b", re.I)


@dataclass(frozen=True)
class Failure:
    kind: str
    name: str
    via: str = ""


def diagnostic(line):
    """Recognize actual error forms, not commands, flags or optional checks."""
    if "fatal error:" in line and (match := HEADER.search(line)):
        if match[1] not in {"config.h", "config.hpp", "version.h"}:
            return Failure("header", match[1])
        return None
    if match := NOT_FOUND.fullmatch(line):
        via = match[2] or ""
        return Failure("pkg-config", match[1], "" if via == "virtual:world" else via)
    if match := NO_PACKAGE.fullmatch(line):
        return Failure("pkg-config", match[1])
    if "ERROR:" in line and (match := MESON.search(line)):
        return Failure("pkg-config", match[1])
    if (("Could NOT find PkgConfig" in line and "PKG_CONFIG_EXECUTABLE" in line)
            or re.search("ERROR: pkg-config binary .*not found", line, re.I)):
        return Failure("tool", "pkg-config")
    if match := TOOL_ERROR.fullmatch(line):
        return Failure("tool", match[1])
    if (match := REQUIRED_TOOL.search(line)) and match[1] in TOOL:
        return Failure("tool", match[1])
    return None


def log_lines(lines):
    """Join only wrapped Autoconf requirement lists. Keep physical line numbers."""
    pending = ""
    for number, raw in enumerate(lines, 1):
        line = ESCAPE.sub("", raw).strip().replace("‘", "'").replace("’", "'")
        if pending:
            joined = pending + " " + line
            if REQUIREMENTS.search(joined):
                yield start, joined
                pending = ""
                continue
            if number - start < 12 and re.fullmatch(r"[\w+.,<>=!\s-]*", line):
                pending = joined
                continue
            pending = ""
        if "Package requirements (" in line and ")" not in line:
            start, pending = number, line
        else:
            yield number, line


def diagnostics(lines):
    """Keep the first line per distinct diagnostic. Drop checks the build passed."""
    found = {}
    requirements = {}
    pending = {}
    checking = None
    cmake_list = None
    for number, line in log_lines(lines):
        compiled = line.startswith((">>> Source compiled", ">>> Completed compiling"))
        if compiled or line.startswith((">>> Compiling", ">>> Source configured",
                                        "config.status: creating", "-- Configuring done",
                                        "-- Generating done")):
            found.clear()
            requirements.clear()
            pending.clear()
            checking = "done" if compiled else None
            cmake_list = None
            continue
        if checking == "done" and not line.startswith(">>> Configuring"):
            continue
        if re.match(r"configure:\d+:", line):
            checking = "config.log"
        elif line.startswith(("checking ", ">>> Configuring", "-- Checking for")):
            checking = "probe"
            pending.clear()
        elif re.match(r"(?:g?make(?:\[\d+\])?|ninja): Entering directory", line):
            checking = None
        if "CMake Error" in line and "FindPkgConfig" in line:
            # FindPkgConfig prints the failed lookup before its required check.
            for failure, diagnostic_line in pending.items():
                found.setdefault(failure, diagnostic_line)
            pending.clear()
            cmake_list = "heading"
        elif cmake_list and line:
            if cmake_list == "heading" and line == "The following required packages were not found:":
                cmake_list = "names"
                continue
            if cmake_list == "names" and line.startswith("- "):
                # Versioned queries can fail solely due to an incompatible version.
                if re.fullmatch(NAME, line[2:], re.ASCII):
                    requirements.setdefault((line[2:],), number)
                continue
            cmake_list = None
        if "configure: error:" in line or "CMake Error" in line or "ERROR:" in line:
            checking = None
        if (checking == "config.log" or PROBE.search(line)
                or line.startswith(("checking ", "+ ", "++", "echo ", "printf ", "Program "))):
            continue
        if VERSION_ERROR.search(line):
            requirements.clear()
            continue
        if match := REQUIREMENTS.search(line):
            checking = None
            # A compound check names the entire query, not the missing component.
            names = re.sub(r"\s*[<>=!]+\s*[^\s,]+", "", match[1]).replace(",", " ").split()
            if names and all(re.fullmatch(NAME, name, re.ASCII) for name in names):
                requirements.setdefault(tuple(names), number)
            continue
        if "package" in line.lower():
            line = line.removeprefix("configure: error: ").removeprefix("ERROR: ")
        failure = diagnostic(line.removeprefix("-- ").strip())
        if not failure:
            continue
        if checking and failure.kind != "header":
            if line.startswith("-- "):
                pending.setdefault(failure, number)
            continue
        found.setdefault(failure, number)

    # pkgconf prints both a search-path banner and a more precise "required by".
    for failure in list(found):
        if failure.via:
            found.pop(Failure("pkg-config", failure.name), None)
    if not any(f.kind in ("pkg-config", "tool") for f in found):
        for names, number in requirements.items():
            kind = "pkg-config" if len(names) == 1 else "requirements"
            found.setdefault(Failure(kind, " ".join(names)), number)
    return found


class InputError(ValueError):
    """Safe to print. Never interpolate log lines, paths or metadata."""


def cp(cpv):
    if not isinstance(cpv, str) or not (match := CPV.fullmatch(cpv)):
        raise InputError("expected exact category/package-version")
    return match[1]


def regular(path):
    """The batch must be a static local snapshot. Never follow capture links."""
    if path.resolve(strict=True) != Path(os.path.abspath(path)) or not path.is_file():
        raise InputError("expected regular local file without symlinks")
    return path


def parquet_rows(stream, wanted):
    try:
        import pyarrow.parquet as pq
    except ImportError:
        raise InputError("packages.parquet needs PyArrow or use the pinned .jsonl.gz export") from None

    # One row group expands to over a gigabyte. Materialize only requested VDBs.
    for batch in pq.ParquetFile(stream).iter_batches(batch_size=64, columns=COLUMNS):
        for i, target in enumerate(batch.column("cpv").to_pylist()):
            if target in wanted:
                yield [batch.column(name)[i].as_py() for name in COLUMNS]


def release_rows(path, wanted):
    with regular(path).open("rb") as stream:
        if path.name.endswith(".jsonl.gz"):
            with gzip.GzipFile(fileobj=stream) as source:
                if hashlib.file_digest(source, "sha256").hexdigest() != EXPORT_SHA256:
                    raise InputError("wrong release export SHA-256")
                source.seek(0)
                for line in source:
                    row = json.loads(line)
                    if row[0] in wanted:
                        yield row
        else:
            if hashlib.file_digest(stream, "sha256").hexdigest() != DIGESTS["packages.parquet"]:
                raise InputError("wrong packages.parquet SHA-256")
            stream.seek(0)
            yield from parquet_rows(stream, wanted)


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise InputError("duplicate metadata key or CPV")
        result[key] = value
    return result


def inventory(path, target=None):
    data = json.loads(regular(path).read_bytes(), object_pairs_hook=unique)
    if not isinstance(data, dict) or not isinstance(data.get("packages"), list):
        raise InputError("invalid installed.json packages")
    if "target" in data:
        cp(data["target"])
        if target and data["target"] != target:
            raise InputError("wrong installed.json target")
    rows = unique((p["cpv"], p) for p in data["packages"])
    for name, info in rows.items():
        cp(name)
        if any(not isinstance(info.get(key, ""), str) for key in ("USE", "SLOT")):
            raise InputError("invalid installed USE or SLOT")
    return rows


def local_file(root, *names):
    paths = [root / name for name in names if os.path.lexists(root / name)]
    if len(paths) > 1:
        raise InputError(f"ambiguous {paths[0].name}")
    return regular(paths[0]) if paths else None


def attempts(root):
    if root.is_symlink() or not root.is_dir():
        raise InputError("expected batch directory")
    jobs = {}
    for path in sorted(root.iterdir()):
        if "__" not in path.name:
            continue
        if path.is_symlink():
            raise InputError("symlink in batch")
        if not os.path.lexists(path / "build.log"):
            continue
        target = path.name.replace("__", "/", 1)
        cp(target)
        jobs[target] = path
    if not jobs:
        raise InputError("no category__PF/build.log inputs")
    return jobs


def dependencies(row):
    if row is None:
        return "no_row", None
    target, tree, exit_code, built, raw = row
    if tree != TREE:
        raise InputError("wrong Gentoo tree")
    if exit_code != 0 or not raw or raw == "[]":
        return "no_snapshot", None
    snapshot = unique(json.loads(raw, object_pairs_hook=unique))
    # Failed builds can have a resolved VDB without self. Interrupted merges
    # can instead leave a -MERGING- entry with null metadata.
    if ((built and target not in snapshot)
            or any(not CPV.fullmatch(name) or not info["SLOT"] or info["USE"] is None
                   for name, info in snapshot.items())):
        return "incomplete_snapshot", None
    snapshot.pop(target, None)
    return ("built" if built else "build_failed"), snapshot


def changes(expected, actual):
    different = []
    for field in ("SLOT", "USE", "BUILD_TIME", "BINPKGMD5"):
        if field not in actual:
            continue
        a, b = expected.get(field), actual[field]
        if field == "USE":
            a, b = set(a.split()), set(b.split())
        if a != b:
            different.append(field)
    return different


def matches(owners, dep, info):
    package = cp(dep)
    slot = info.get("SLOT", "").split("/", 1)[0]
    if slot:
        return package in owners or f"{package}:{slot}" in owners
    # An installed CPV without a recorded slot might already supply the name.
    return any(owner.split(":")[0] == package for owner in owners)


def explain(failure, number, snapshot, installed):
    kind, name = failure.kind, failure.name
    role = "build_tool" if kind == "tool" else kind
    if failure.via:
        role = "transitive"
    entry = dict(kind=kind, role=role, line=number)
    # Only disclose reviewed tokens, never arbitrary text from the private log.
    mapping = PROVIDERS[kind]
    if all(token in mapping for token in name.split()):
        entry["name"] = name
    if failure.via in PROVIDERS["pkg-config"]:
        entry["required_by"] = failure.via

    owners = {owner for token in name.split() for owner in mapping.get(token, ())}
    choices = sorted(dep for dep, info in (snapshot or {}).items() if matches(owners, dep, info))
    entry["candidates"] = choices
    required = REQUIRES_USE.get(name)
    if kind == "requirements" or len(choices) > 1:
        reason = "ambiguous"
    elif not owners:
        reason = "unmapped"
    elif snapshot is None:
        reason = "no_snapshot"
    elif not choices:
        reason = "absent_from_release"
    elif required and required not in snapshot[choices[0]]["USE"].split():
        entry["required_use"] = required
        reason = "use_disabled"
    elif installed is None:
        reason = "no_inventory"
    elif choices[0] in installed:
        changed = changes(snapshot[choices[0]], installed[choices[0]])
        if changed:
            entry["different_fields"] = changed
        reason = "installed"
    else:
        present = {cp(dep) for dep, info in installed.items() if matches(owners, dep, info)}
        if cp(choices[0]) in present:
            reason = "other_version"
        elif present:
            reason = "alternative_installed"
        else:
            reason = "missing"
    return dict(entry, reason=reason)


def analyze(target, root, shared, row, groups, signals):
    status = local_file(root, "status", "raw/status")
    code = status.read_text().strip() if status else None
    if code is not None:
        if not re.fullmatch("[0-9]{1,3}", code) or int(code) > 255:
            raise InputError("invalid compile status")
        code = int(code)
    release, snapshot = dependencies(row)
    own = local_file(root, "installed.json", "records/installed.json", "raw/records/installed.json")
    installed = inventory(own, target) if own else shared
    source = "target" if own else "shared" if shared is not None else "missing"
    with regular(root / "build.log").open(encoding="utf-8", errors="replace") as stream:
        findings = {} if code == 0 else diagnostics(stream)
    evidence = []
    for failure, number in sorted(findings.items(), key=lambda pair: pair[1]):
        entry = explain(failure, number, snapshot, installed)
        evidence.append(entry)
        if failure.kind != "requirements":
            signals[failure.kind, failure.name].setdefault(target, number)
        if entry["reason"] == "missing":
            name, = entry["candidates"]
            groups[identity(name, snapshot[name])][target].add(entry["role"])
    # A set difference includes transitive and incidental packages, not just providers.
    absent = None
    if snapshot is not None and installed is not None:
        absent = len(snapshot.keys() - installed.keys())
    return dict(release=release, inventory=source, compile_exit=code, absent_cpvs=absent,
                evidence=evidence)


def report(batch, packages, installed=None):
    jobs = attempts(batch)
    shared = inventory(installed) if installed else None
    groups = defaultdict(lambda: defaultdict(set))
    signals = defaultdict(dict)
    results = {}
    for row in release_rows(packages, jobs):
        target = row[0]
        if target in results:
            raise InputError("duplicate release CPV")
        results[target] = analyze(target, jobs[target], shared, row, groups, signals)
    for target in sorted(jobs.keys() - results.keys()):
        results[target] = analyze(target, jobs[target], shared, None, groups, signals)

    ranked = []
    for key in sorted(groups, key=lambda k: (-len(groups[k]), k)):
        cpv, use, slot, md5, build_time = key
        targets = groups[key]
        roles = {role: sorted(t for t in targets if role in targets[t])
                 for role in sorted(set.union(*targets.values()))}
        ranked.append(dict(cpv=cpv, slot=slot, use=use, binpkgmd5=md5, build_time=build_time,
                           count=len(targets), targets=sorted(targets), roles=roles,
                           dry_run="emerge --pretend --verbose --oneshot --usepkgonly "
                                   f"--getbinpkg=n --autounmask=n '={cpv}'"))
    common = []
    for key in sorted(signals, key=lambda k: (-len(signals[k]), k)):
        kind, name = key
        lines = signals[key]
        if len(lines) > 1:
            known = PROVIDERS[kind]
            common.append(dict(kind=kind, name=name if name in known else None,
                               count=len(lines), targets=sorted(lines), lines=lines))
    return dict(version=1, revision=REVISION, sources_revision=SOURCES, pilot=PILOT,
                tree_commit=TREE, packages_sha256=DIGESTS["packages.parquet"],
                ranked=ranked, shared=common, targets=results)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("batch", type=Path, help="private directory containing category__PF/build.log")
    parser.add_argument("--packages", required=True, type=Path,
                        help="local pinned packages.parquet or packages.jsonl.gz export")
    parser.add_argument("--installed", type=Path,
                        help="shared installed.json for attempts without their own inventory")
    args = parser.parse_args(argv)
    try:
        result = report(args.batch, args.packages, args.installed)
    except InputError as exc:
        parser.error(str(exc))
    except (OSError, EOFError, ValueError, TypeError, KeyError, IndexError, RuntimeError, zlib.error):
        parser.error("unreadable or malformed input")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
