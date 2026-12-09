"""Compare Wasm feature selection, ordered diagnostics and the emitted target_features section."""
import argparse
from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile

from reference_lld import reference_lld_dir
from wasm_gc_support import name, section, vec


def write_object(work, filename, features, symbol=None):
    source = ".text\n"
    if symbol:
        source += f".globl {symbol}\n{symbol}:\n  .functype {symbol} () -> ()\n  end_function\n"
    path = work / filename
    subprocess.run(["clang", "--target=wasm32", "-x", "assembler", "-c", "-o", path, "-"],
                   input=source, text=True, check=True)
    if features:
        with path.open("ab") as out:
            out.write(section(0, name("target_features") + vec([sign.encode() + name(f) for sign, f in features])))


def artifact(path, partial):
    yaml = subprocess.check_output(["obj2yaml", path], text=True)
    if not yaml.startswith("--- !WASM"):
        raise ValueError("expected a Wasm module")
    custom = [part for part in re.split(r"^  - Type:\s+", yaml, flags=re.M) if part.startswith("CUSTOM\n")]
    if any(re.search(r"^    Name:\s+linking$", part, re.M) for part in custom) != partial:
        raise ValueError("unexpected output kind")
    matches = [part for part in custom if re.search(r"^    Name:\s+target_features$", part, re.M)]
    if not matches:
        return frozenset()
    if len(matches) != 1:
        raise ValueError("duplicate target_features section")
    rows = re.findall(r"^      - Prefix:\s+(\S+)\n        Name:\s+(\S+)$", matches[0], re.M)
    names = frozenset(n for _, n in rows)
    if not rows or len(rows) != len(names) or any(prefix != "USED" for prefix, _ in rows):
        raise ValueError(f"unexpected target feature rows: {rows}")
    return names


def outcome(work, driver, flags, inputs, inspect=artifact, success_warnings=()):
    image = work / "out.wasm"
    sentinel = b"previous output"
    image.write_bytes(sentinel)
    run = subprocess.run([driver, "--no-entry", *flags, *inputs, "-o", image.name], cwd=work,
                         capture_output=True, text=True, timeout=15)
    messages = []
    for line in run.stderr.splitlines():
        line = re.sub(r"^.*?: (error|warning)(?:\[[^]]+\])?: ", lambda m: "warning: " if m[1] == "warning" else "", line)
        messages.append(line)
    if run.returncode == 0 and tuple(messages) == success_warnings:
        return inspect(image, "-r" in flags)
    if run.returncode != 1 or not messages or image.read_bytes() != sentinel:
        raise ValueError(f"{driver} {flags} {inputs}: status {run.returncode}, {run.stderr}")
    return tuple(messages)


def cases():
    # The CLI replaces each feature list independently. An absent base infers the used set;
    # an explicit empty base is authoritative. A disabled check still emits the selected features.
    lists = [
        ((), None, set()),
        (("--features=",), set(), set()),
        (("--features=atomics", "--features=sign-ext"), {"sign-ext"}, set()),
        (("--features=sign-ext", "-features=atomics"), {"atomics"}, set()),
        (("--extra-features=bulk-memory",), None, {"bulk-memory"}),
        (("--features=", "--extra-features=atomics", "-extra-features=bulk-memory"), set(), {"bulk-memory"}),
        (("--extra-features=bulk-memory", "--features=", "--extra-features=atomics,,bulk-memory,atomics"),
         set(), {"atomics", "bulk-memory"}),
    ]
    inputs = [
        (("empty.o",), set(), False),
        (("first.o",), {"atomics"}, False),
        (("first.o", "libdeny.a"), {"atomics"}, False),
        (("first.o", "--whole-archive", "libdeny.a", "--no-whole-archive"), {"atomics"}, True),
        (("first.o", "deny2.o", "second.o", "deny.o"), {"atomics"}, True),
        (("deny.o", "second.o", "deny2.o", "first.o"), {"atomics"}, True),
    ]
    checks = [((), True), (("--no-check-features", "--check-features"), True),
              (("--check-features", "--no-check-features"), False)]
    modes = [(), ("-r",), ("--pie",), ("--shared-memory",)]
    for (options, base, extra), (files, used, denied), (check_flags, checking), mode in product(lists, inputs, checks, modes):
        selected = (used if base is None else base) | extra
        if "--pie" in mode:
            selected = selected | {"mutable-globals"}
        shared = "--shared-memory" in mode
        invalid = denied or not used <= selected or (shared and not {"atomics", "bulk-memory"} <= selected)
        yield (*options, *check_flags, *mode), files, None if checking and invalid else selected

    # Intersect shared-memory errors, one unique allow-list violation, and per-input conflicts.
    for order in (("first.o", "deny2.o", "second.o", "deny.o"), ("deny.o", "second.o", "deny2.o", "first.o")):
        for shared, extra, limit in product([(), ("--shared-memory",)], [(), ("--extra-features=bulk-memory",)], [0, 1, 2, 3, 4, 5, 6, 7]):
            yield ("--features=", *shared, *extra, f"--error-limit={limit}"), order, None

    # In one file bulk-memory precedes atomics. The allow-list phase and
    # the per-occurrence conflict phase therefore have different orders.
    for files, shared, extra, limit in product(
        [("pair.o", "first.o", "deny-both.o"), ("first.o", "deny-both.o", "pair.o")],
        [(), ("--shared-memory",)],
        [(), ("--extra-features=bulk-memory",)],
        range(10),
    ):
        yield ("--features=", *shared, *extra, f"--error-limit={limit}"), files, None

    for first, last in ((1, 0), (0, 1), (8, 3), (3, 8)):
        for checking in (True, False):
            flags = (f"--error-limit={first}", "--features=atomics", "--shared-memory", "--no-check-features",
                     "--features=", f"--error-limit={last}", "--check-features" if checking else "--no-check-features")
            yield flags, ("first.o", "deny-both.o", "pair.o"), None if checking else set()


def verify_export_priority(work, drivers):
    feature_error = "Target feature 'atomics' used by first.o is not allowed."
    missing = "symbol exported via --export not found: "
    notice = "too many errors emitted, stopping now (use -error-limit=0 to see all errors)"
    variants = [
        (("--export=zzz", "--export=aaa"), (), (missing + "zzz", missing + "aaa")),
        (("--export=zzz", "--export=zzz"), (), (missing + "zzz", missing + "zzz")),
        (("--export=zzz", "--warn-unresolved-symbols"), ("warning: " + missing + "zzz",), ()),
        (("--export=zzz", "--warn-unresolved-symbols", "--fatal-warnings"), (), (missing + "zzz",)),
        (("--export=zzz", "--allow-undefined"), (), ()),
        (("--export-if-defined=zzz",), (), ()),
    ]
    count = 0
    for mode, (flags, warnings, errors), limit in product(
        ((), ("-r",), ("--pie",), ("--shared",), ("-r", "--shared")), variants, range(4)
    ):
        errors = (*errors, feature_error)
        lines = (*errors[:limit], notice) if 0 < limit < len(errors) else errors
        args = (*mode, *flags, "--features=", f"--error-limit={limit}")
        for driver in drivers:
            actual = outcome(work, driver, args, ("first.o",))
            if actual != (*warnings, *lines):
                raise ValueError(f"{driver} {args}: expected {(*warnings, *lines)}, got {actual}")
        count += 1
    # -error-limit=0 starts with the joined -e entry option in the Wasm grammar.
    for mode, (entry, name) in product(((), ("--pie",), ("--shared",)),
                                      (("--entry=unknown", "unknown"), ("-error-limit=0", "rror-limit=0"))):
        flags = (*mode, "--features=", "--shared-memory", "--export=zzz", entry)
        expected = (f"entry symbol not defined (pass --no-entry to suppress): {name}",)
        for driver in drivers:
            actual = outcome(work, driver, flags, ("first.o",))
            if actual != expected:
                raise ValueError(f"{driver} {flags}: expected {expected}, got {actual}")
        count += 1
    return count


def verify_export_policy(work, reference, bald_drivers):
    # A missing export without a feature conflict can succeed and still warn.
    # Read the resulting module on success and require the old output to survive rejection.
    missing = "symbol exported via --export not found: zzz"
    warning = "warning: " + missing
    hard, soft, silent = (missing,), (warning,), ()
    variants = [
        (("--import-undefined",), hard),
        (("--warn-unresolved-symbols", "--error-unresolved-symbols"), hard),
        (("--error-unresolved-symbols", "--warn-unresolved-symbols"), soft),
        (("--warn-unresolved-symbols", "--fatal-warnings", "--no-fatal-warnings"), soft),
        (("--warn-unresolved-symbols", "--no-fatal-warnings", "--fatal-warnings"), hard),
        (("--unresolved-symbols=import-dynamic", "--warn-unresolved-symbols"), silent),
        (("--warn-unresolved-symbols", "--unresolved-symbols=ignore-all"), silent),
        (("--unresolved-symbols=ignore-all", "--unresolved-symbols=report-all", "--warn-unresolved-symbols"), soft),
        (("--allow-undefined", "--unresolved-symbols=report-all", "--error-unresolved-symbols"), silent),
    ]
    quiet = [
        (("--no-warnings", "--warn-unresolved-symbols", "--fatal-warnings"), silent),
        (("--fatal-warnings", "--no-warnings", "--error-unresolved-symbols"), hard),
    ]
    write_object(work, "present.o", [("+", "atomics")], "present")
    def selected(image, partial):
        return selected_exports(image, partial, ("present", "zzz"))

    links = 0
    for mode in ((), ("-r",), ("--pie",), ("--shared",), ("-r", "--shared")):
        expected_exports = {} if "-r" in mode else {"present": "FUNCTION"}
        for flags, disposition in [*variants, *quiet]:
            args = (*mode, "--export=zzz", "--export=present", "--error-limit=1", *flags)
            for driver in (reference, *bald_drivers):
                if driver == reference and "--no-warnings" in flags:
                    # This spelling is a Bald extension.
                    expected = ("unknown argument: --no-warnings",)
                else:
                    expected = hard if disposition == hard else expected_exports
                warnings = disposition if disposition == soft else ()
                actual = outcome(work, driver, args, ("present.o",), selected, success_warnings=warnings)
                if actual != expected:
                    raise ValueError(f"{driver} {args}: expected {expected}, got {actual}")
                links += 1
    return links


RUNTIME_NAMES = ("__wasm_call_ctors", "__stack_pointer", "__init_stack_pointer", "__tls_base",
                 "__init_tls_base", "__tls_size", "__tls_align", "__wasm_init_tls")


def selected_exports(image, partial, names=RUNTIME_NAMES):
    yaml = subprocess.check_output(["obj2yaml", image], text=True)
    sections = re.split(r"^  - Type:\s+", yaml, flags=re.M)
    if not yaml.startswith("--- !WASM") or any(
        s.startswith("CUSTOM\n") and re.search(r"^    Name:\s+linking$", s, re.M) for s in sections
    ) != partial:
        raise ValueError("unexpected output kind for requested exports")
    exports = {}
    for section_text in sections:
        if section_text.startswith("EXPORT\n"):
            for name, kind in re.findall(r"^      - Name:\s+(\S+)\n        Kind:\s+(\S+)", section_text, re.M):
                if name in names:
                    if name in exports:
                        raise ValueError(f"duplicate export {name}")
                    exports[name] = kind
    return exports


def verify_runtime_exports(work, drivers):
    modes = [(), ("--pie",), ("--shared",), ("-r",), ("-r", "--shared")]
    threads = [(), ("--shared-memory",), ("--cooperative-threading",),
               ("--cooperative-threading", "--shared-memory")]
    for mode, thread in product(modes, threads):
        flags = (*mode, *thread, "--extra-features=atomics,bulk-memory,mutable-globals",
                 *("--export-if-defined=" + name for name in RUNTIME_NAMES))
        if len(thread) == 2:
            expected = ("--cooperative-threading is incompatible with --shared-memory",)
        elif "-r" in mode and "--shared-memory" in thread:
            expected = ("-r and --shared-memory may not be used together",)
        elif "-r" in mode:
            expected = {}
        else:
            cooperative = "--cooperative-threading" in thread
            expected = {"__wasm_call_ctors": "FUNCTION", ("__init_tls_base" if cooperative else "__tls_base"): "GLOBAL"}
            if not mode:
                expected["__init_stack_pointer" if cooperative else "__stack_pointer"] = "GLOBAL"
            if thread:
                expected.update(__tls_size="GLOBAL", __tls_align="GLOBAL", __wasm_init_tls="FUNCTION")
        for driver in drivers:
            actual = outcome(work, driver, flags, ("empty.o",), selected_exports)
            if actual != expected:
                raise ValueError(f"{driver.name} {flags}: expected {expected}, got {actual}")
    return len(modes) * len(threads)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    linker = args.linker.resolve(strict=True)
    ref = reference_lld_dir() / "wasm-ld"
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        write_object(work, "empty.o", [])
        for filename in ("first.o", "second.o"):
            write_object(work, filename, [("+", "atomics")])
        for filename, symbol in (("deny.o", "archive_anchor"), ("deny2.o", "deny2")):
            write_object(work, filename, [("-", "atomics"), ("-", "shared-mem")], symbol)
        subprocess.run(["llvm-ar", "rcs", "libdeny.a", "deny.o"], cwd=work, check=True)
        write_object(work, "pair.o", [("+", "bulk-memory"), ("+", "atomics")])
        write_object(work, "deny-both.o", [("-", "shared-mem"), ("-", "bulk-memory"), ("-", "atomics")])
        named = work / "wasm-ld"
        auto = work / "bald"
        named.symlink_to(linker)
        auto.symlink_to(linker)
        count = 0
        for flags, files, allowed in cases():
            expected = outcome(work, ref, flags, files)
            if (allowed is None) != isinstance(expected, tuple) or (allowed is not None and allowed != expected):
                raise ValueError(f"reference disagrees with predicted features: {flags} {files} {allowed} {expected}")
            for driver in (named, auto):
                actual = outcome(work, driver, flags, files)
                # wasm-ld prints the bare archive member in feature diagnostics.
                # Bald uses its public archive(member) spelling for these files.
                named_expected = expected
                if isinstance(expected, tuple) and "--whole-archive" in files:
                    named_expected = tuple(line.replace("by deny.o", "by libdeny.a(deny.o)") for line in expected)
                if actual != named_expected:
                    raise ValueError(f"{driver.name} {flags} {files}: expected {named_expected}, got {actual}")
            count += 1
        exports = verify_export_priority(work, (ref, named, auto))
        policy_links = verify_export_policy(work, ref, (named, auto))
        runtime = verify_runtime_exports(work, (ref, named, auto))
        total = 3 * (count + exports + runtime) + policy_links
        print(f"Passed {count} feature, {exports} entry/export and {runtime} runtime-export histories, plus "
              f"{policy_links} unresolved-policy links ({total} links with pinned wasm-ld, named Bald and automatic Bald).")


if __name__ == "__main__":
    main()
