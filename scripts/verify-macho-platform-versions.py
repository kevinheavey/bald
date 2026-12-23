"""Check deployment targets, selected input slices and output architectures in Mach-O links."""
from itertools import product
from pathlib import Path
import os
import struct
import subprocess

from macho_verify import CPU_ARM64, CPU_X86_64, DYLIB_COMMANDS, LC_ID_DYLIB, LC_LOAD_DYLIB, MH_BUNDLE, MH_DYLIB, MH_OBJECT, MachO, cstring
from reference_lld import EXE, reference_lld
from linker_survey import linker_alias, linker_survey

# Distinct minimum OS and SDK values expose accidental overwrites of either field.
REQUESTS = (("macos", "12.1", "13.2.3"), ("macos", "13.2", "14.1"),
            ("mac-catalyst", "14.0", "15.3.2"), ("mac-catalyst", "15.2.1", "16.1"))


def packed(version):
    major, minor, patch = (list(map(int, version.split("."))) + [0, 0])[:3]
    return (major << 16) | (minor << 8) | patch


def versions(image):
    data = image.read_bytes()
    magic, = struct.unpack_from("<I", data)
    if magic != 0xfeedfacf:
        raise ValueError("expected a 64-bit little-endian Mach-O image")
    count, length = struct.unpack_from("<II", data, 16)
    start = 32
    result = []
    for _ in range(count):
        kind, size = struct.unpack_from("<II", data, start)
        if size < 8 or start + size > 32 + length:
            raise ValueError("invalid load command")
        if kind == 0x32:
            result.append(struct.unpack_from("<III", data, start + 8))
        start += size
    if start != 32 + length:
        raise ValueError("load commands do not cover sizeofcmds")
    return result


def drivers(bald, work):
    named = work / ("ld64.lld" + EXE)
    linker_alias(bald, named)
    return (([reference_lld("ld64.lld")], True), ([named, "--no-fork"], False), ([bald, "--no-fork"], False))


def survey(commands, work):
    count = 0
    rejected = 0
    for arch in ("arm64", "x86_64"):
        objects = {}
        for platform, target in [("macos", "macos11"), ("mac-catalyst", "ios14-macabi")]:
            obj = work / f"{arch}-{platform}.o"
            subprocess.run(["clang", "-target", f"{arch}-apple-{target}", "-x", "c", "-c", "-", "-o", obj],
                           input=b"int data;", check=True)
            objects[platform] = obj
        for length in (1, 2, 3):
            for history in product(REQUESTS, repeat=length):
                last = {platform: (packed(minos), packed(sdk)) for platform, minos, sdk in history}
                expected = [(identifier, *last[p]) for p, identifier in [("macos", 1), ("mac-catalyst", 6)] if p in last]
                obj = objects["macos" if "macos" in last else "mac-catalyst"]
                flags = [word for request in history for word in ("-platform_version", *request)]
                for mode in ("-dylib", "-bundle"):
                    for command, _ in commands:
                        out = work / "linked"
                        out.unlink(missing_ok=True)
                        args = [*command, "-arch", arch, mode, *flags, obj, "-o", out]
                        status = subprocess.run(args, capture_output=True, text=True, timeout=20)
                        if status.returncode or versions(out) != expected:
                            raise ValueError((args, status.returncode, status.stderr,
                                              versions(out) if out.exists() else None, expected))
                        count += 1
        for platforms in [("macos", "ios"), ("ios", "macos"), ("mac-catalyst", "ios"),
                          ("macos", "mac-catalyst", "ios"), ("ios", "macos", "mac-catalyst")]:
            flags = [word for platform in platforms for word in ("-platform_version", platform, "14", "15")]
            for command, llvm in commands:
                out = work / "rejected"
                out.unlink(missing_ok=True)
                args = [*command, "-arch", arch, "-dylib", *flags, objects["macos"], "-o", out]
                status = subprocess.run(args, capture_output=True, text=True, timeout=20)
                # LLD collects all platform IDs before validation. Bald reports the first incompatible pair.
                expected = ("at most twice" if len(platforms) == 3 and llvm
                            else "only for macos and mac-catalyst")
                if status.returncode <= 0 or expected not in status.stderr or out.exists():
                    raise ValueError((args, status.returncode, status.stderr, expected))
                rejected += 1
    return count, rejected


def architecture_survey(commands, work):
    # Give each slice a unique defined symbol so that a correct CPU header by
    # itself cannot hide selection of an object from the wrong slice.
    arches = {"x86_64": (0x01000007, 3), "x86_64h": (0x01000007, 8),
              "arm64": (0x0100000c, 0), "arm64e": (0x0100000c, 2)}
    baseline = {"x86_64": "x86_64", "x86_64h": "x86_64", "arm64": "arm64", "arm64e": "arm64"}
    for arch in arches:
        subprocess.run(["clang", "-target", arch + "-apple-macos13", "-x", "c", "-c", "-", "-o", work / (arch + ".o")],
                       input=f"int anchor; int variant_{arch};", text=True, check=True)
        subprocess.run(["llvm-ar", "rcs", work / (arch + ".a"), work / (arch + ".o")], check=True)
    count = 0
    for available in [tuple(arches), ("arm64", "x86_64")]:
        for suffix in (".o", ".a"):
            fat = work / "universal"
            subprocess.run(["llvm-lipo", "-create", *(work / (arch + suffix) for arch in available), "-output", fat], check=True)
            for first, last in product(arches, repeat=2):
                for command, llvm in commands:
                    out = work / "selected"
                    out.unlink(missing_ok=True)
                    args = [*command, "-dylib", "-platform_version", "macos", "13", "14",
                            "-arch", first, "-u", "_anchor", fat, "-arch", last, "-o", out]
                    if not llvm and last == "arm64e" and last not in available:
                        # As Apple's ld, Bald refuses arm64 code in an arm64e image.
                        status = subprocess.run(args, capture_output=True, text=True, timeout=20)
                        if status.returncode != 1 or "different arm64 sub-type" not in status.stderr or out.exists():
                            raise ValueError((args, status.returncode, status.stderr))
                        count += 1
                        continue
                    subprocess.run(args, check=True, capture_output=True, text=True, timeout=20)
                    # LLVM chooses the baseline in these files even for a specialized -arch.
                    # Bald retains the explicit output subtype when only a baseline input exists.
                    target = baseline[last] if llvm else last
                    member = target if target in available else baseline[last]
                    cpu, subtype = struct.unpack_from("<II", out.read_bytes(), 4)
                    names = subprocess.check_output(["llvm-nm", "--defined-only", out], text=True).split()
                    selected = [name for name in names if name.startswith("_variant_")]
                    if (cpu, subtype & 0x00ffffff) != arches[target] or selected != ["_variant_" + member]:
                        raise ValueError((args, cpu, subtype, selected, target, member))
                    count += 1
    return count


def link_outcome(command, args, image):
    image.unlink(missing_ok=True)
    run = subprocess.run([*command, *args], text=True, capture_output=True, timeout=20)
    messages = []
    for line in run.stderr.splitlines():
        for prefix in (": error: ", ": error[invalid-invocation]: ", ": error[invalid-input]: "):
            if prefix in line:
                line = line.split(prefix, 1)[1]
                break
        messages.append(line)
    if run.returncode < 0 or (run.returncode and image.exists()):
        raise ValueError((command, args, run.returncode, messages))
    if run.stdout and "-platform_version" not in run.stdout:
        raise ValueError((command, args, "unexpected help", run.stdout[:120]))
    return run.returncode, tuple(messages), bool(run.stdout), MachO(image.read_bytes()) if image.exists() else None


def dylib_version_outcome(command, args, image):
    status, messages, help_printed, macho = link_outcome(command, args, image)
    fields = None
    if macho is not None and macho.filetype == MH_DYLIB:
        [(at, size)] = macho.command(LC_ID_DYLIB)
        if size < 24:
            raise ValueError("truncated dylib identity")
        fields = macho.u32s(at + 16, 2)
    return status, messages, help_printed, fields


# How ld64.lld refuses dylib versions of a bundle or executable.
DYLIB_ONLY = "only valid with -dylib"
NO_LIBSYSTEM = "an executable must link with libSystem (-lSystem); pass -static for a static executable"


def dylib_version_survey(commands, work):
    inventory = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data/macho-option-effects.txt"
    names = [name for line in inventory.read_text().splitlines() if line.startswith("dylib-version separate ")
             for name in line.split()[2:]]
    if not names:
        raise ValueError("missing dylib-version spellings")
    histories = []
    for first, second in product(names, repeat=2):
        for old, new in product(("bad", "1..3"), ("0", "65535.255.255", "oops")):
            histories.append(["-dylib", first, old, second, new])
    for flag in names:
        for value in ("", "+1", "65536", "1.256", "1.2.256", "1.2.3.4", ".2", "1.2.3.."):
            histories.append(["-dylib", flag, value])
        for kind in ("-bundle", "-execute"):
            histories.append([kind, flag, "bad"])
            histories.append(["-dylib", flag, "1", kind])
            histories.append([kind, flag, "bad", "-dylib", flag, "4.5"])
        histories.extend([["-dylib", flag], ["-dylib", "-current_version", "C", flag],
                          ["-dylib", "-help", flag], ["-bundle", "-help", "-current_version", "C", flag],
                          ["-dylib", flag, "bad", "-help"], ["-dylib", "-help", flag, "bad"],
                          ["-dylib", flag, "-help"], ["-dylib", flag, "bad", "-undefined", "suppress"]])
    for mode in ("-dylib", "-bundle"):
        for choices in product(names, repeat=2):
            histories.append([mode, choices[0], "A", choices[1], "B"])
    reference, *candidates = commands
    image = work / "identity.dylib"

    def compare(args):
        expected = dylib_version_outcome(reference[0], args, image)
        refused = any(DYLIB_ONLY in message for message in expected[1])
        for command, _ in candidates:
            actual = dylib_version_outcome(command, args, image)
            if refused:
                # Apple's ld only checks the numbers of another output's versions.
                # An executable without libSystem then fails for that reason in Bald.
                wanted = tuple(message.replace(DYLIB_ONLY, "malformed version") for message in expected[1]
                               if message.split(":")[0].split()[-1] in ("bad", "A", "B", "C"))
                allowed = [(1, wanted)] if wanted else [(0, ())]
                if "-execute" in args and not wanted:
                    allowed = [(1, (NO_LIBSYSTEM,))]
                if actual[:2] not in allowed:
                    raise ValueError((command, args, actual))
                continue
            if actual != expected:
                raise ValueError((command, args, actual, expected))
        return len(candidates)

    # Output kind alone can select Mach-O help before an architecture or input is given.
    count = sum(compare(["-dylib", "-o", image, "-help", *tail]) for tail in ([], ["-current_version"]))
    for arch in ("arm64", "x86_64"):
        obj = work / "version.o"
        subprocess.run(["clang", "-target", f"{arch}-apple-macos11", "-x", "c", "-c", "-", "-o", obj],
                       text=True, input="int main(void) { return 0; }", check=True)
        base = ["-arch", arch, "-platform_version", "macos", "11", "11", obj, "-o", image]
        for history in histories:
            count += compare([*base, *history])
    return count


def target_diagnostic_survey(commands, work):
    image = work / "target-output"
    platform = ["-platform_version", "macos", "11", "11"]
    reference, *candidates = commands
    comparisons = 0
    inferred = 0
    rejected = 0
    for arch, cpu in (("arm64", CPU_ARM64), ("x86_64", CPU_X86_64)):
        obj = work / f"target-{arch}.o"
        subprocess.run(["clang", "-target", f"{arch}-apple-macos11", "-x", "c", "-c", "-", "-o", obj],
                       text=True, input="int main(void) { return 0; }", check=True)
        for mode, target, tail in product(("-dylib", "-bundle"), ([], platform), (
            [], ["-current_version", "-help"], ["-current_version"], ["-undefined", "suppress"],
            ["-current_version", "bad", "-undefined", "suppress"], ["-current_version", "bad", "-help"],
            ["-help", "-dylib_compatibility_version"], ["-current_version", "bad", "-dylib_current_version", "2"],
        )):
            # With a target, this matrix isolates option diagnostics from missing input.
            for inputs in ([obj],) if target else ([], [obj]):
                args = ["-arch", arch, mode, *target, *inputs, "-o", image, *tail]
                # Bald, as Apple's ld, takes a missing platform from the object; ld64.lld needs it
                # stated. Bald still reports the platform before a bad version.
                bad_version = tail[:1] == ["-current_version"] and "-dylib_current_version" not in tail
                stated = target or not inputs or bad_version
                compared = args if stated else ["-arch", arch, mode, *platform, *inputs, "-o", image, *tail]
                status, messages, help_printed, header = link_outcome(reference[0], compared, image)
                if stated and not target and not help_printed:
                    # Pinned ld64 also names this supported CPU as unsupported when the platform is missing.
                    suffix = ("must specify -platform_version", f"missing or unsupported -arch {arch}")
                    if messages[-2:] != suffix:
                        raise ValueError((args, messages))
                    messages = messages[:-1]
                expected = (status, messages, help_printed, (header.cputype, header.filetype) if header else None)
                if any(DYLIB_ONLY in message for message in messages):
                    continue  # Bald follows Apple's ld; see dylib_version_survey.
                for command, _ in candidates:
                    rc, errors, help_seen, output = link_outcome(command, args, image)
                    actual = (rc, errors, help_seen, (output.cputype, output.filetype) if output else None)
                    if actual != expected:
                        raise ValueError((command, args, actual, expected))
                    comparisons += 1
        for command, _ in candidates:
            # Without a target or output selector, the named driver uses the object's
            # platform too and reaches a later check. The automatic one needs the option.
            named = command[0].name == "ld64.lld"
            for flags, message in ((["-undefined", "suppress"], "'-undefined suppress' only valid with '-flat_namespace'"),
                                   (["-current_version", "2"], NO_LIBSYSTEM)):
                args = [*flags, obj, "-o", image]
                expected = message if named else "must specify -platform_version"
                actual = link_outcome(command, args, image)
                if actual != (1, (expected,), False, None):
                    raise ValueError((command, args, actual))
                rejected += 1
            # libtool partial links and older clang drivers use these Bald-supported forms.
            for flags, filetype in ((["-r"], MH_OBJECT), (["-dylib", *platform], MH_DYLIB),
                                    (["-dylib", "-arch", arch, "-macosx_version_min", "11"], MH_DYLIB)):
                args = [*flags, obj, "-o", image]
                rc, errors, help_seen, output = link_outcome(command, args, image)
                if rc or errors or help_seen or not output or (output.cputype, output.filetype) != (cpu, filetype):
                    raise ValueError((command, args, rc, errors, help_seen))
                inferred += 1
    return comparisons, inferred, rejected


def dylib_dependency_survey(commands, work):
    safe_bit, strippable_bit = 0x02000000, 0x00400000
    lc_reexport_dylib = 0x8000001F
    base = ["-arch", "arm64", "-platform_version", "macos", "11", "11"]
    objects = []
    for name, source in (("provider", "int supplied;"), ("unused", "int own;"),
                         ("used", "extern int supplied; int *use = &supplied;")):
        path = work / (name + ".o")
        subprocess.run(["clang", "-target", "arm64-apple-macos11", "-x", "c", "-c", "-", "-o", path],
                       text=True, input=source, check=True)
        objects.append(path)
    provider_obj, unused, used = objects

    def dependencies(image):
        return [(kind, cstring(image.data, at + image.u32s(at + 8, 1)[0], at + size))
                for kind, at, size in image.commands if kind in DYLIB_COMMANDS and kind != LC_ID_DYLIB]

    consumers = 0
    providers = 0
    explicit = 0
    for (command, _), safe, marked in product(commands, (False, True), (False, True)):
        provider = work / "libprovider.dylib"
        enable = ["-application_extension"] if safe else []
        mark = ["-mark_dead_strippable_dylib"] if marked else []
        args = [*base, "-dylib", *enable, *mark, "-install_name", provider, provider_obj, "-o", provider]
        rc, messages, help_seen, image = link_outcome(command, args, provider)
        mask = safe_bit | strippable_bit
        wanted = (safe_bit if safe else 0) | (strippable_bit if marked else 0)
        if rc or messages or help_seen or not image or image.filetype != MH_DYLIB or image.flags & mask != wanted:
            raise ValueError((command, args, rc, messages, wanted))
        providers += 1
        for (consumer, _), mode, enforce, strip, obj in product(
            commands, ("-dylib", "-bundle"), (False, True), (False, True), (unused, used)
        ):
            controls = ["-no_application_extension", "-application_extension"]
            if not enforce:
                controls.reverse()
            flags = ["-dead_strip_dylibs"] if strip else []
            out = work / "client"
            args = [*base, mode, controls[0], obj, *flags, provider, controls[1], "-o", out]
            rc, messages, help_seen, image = link_outcome(consumer, args, out)
            warning = f"using '-application_extension' with unsafe dylib: {provider}"
            expected_messages = (warning,) if enforce and not safe else ()
            # Warning prefixes name the invoking program. Every remaining byte is significant.
            warnings = tuple(line.partition(": warning: ")[2] for line in messages)
            if rc or warnings != expected_messages or help_seen or not image:
                raise ValueError((consumer, args, rc, messages, expected_messages))
            retained = dependencies(image)
            expected = [(LC_LOAD_DYLIB, os.fsencode(provider))] if obj == used or not (marked or strip) else []
            shared = mode == "-dylib"
            if (retained != expected or image.filetype != (MH_DYLIB if shared else MH_BUNDLE)
                    or image.flags & mask != (safe_bit if shared and enforce else 0)):
                raise ValueError((command, consumer, args, retained, expected, image.flags))
            consumers += 1
        for (consumer, llvm), strip, spelling in product(
            commands, (False, True), ("-needed_library", "-reexport_library")
        ):
            out = work / "explicit-client"
            flags = ["-dead_strip_dylibs"] if strip else []
            args = [*base, "-dylib", unused, *flags, spelling, provider, "-o", out]
            rc, messages, help_seen, image = link_outcome(consumer, args, out)
            reexport = spelling == "-reexport_library"
            # Bald preserves an explicit re-export even when this consumer imports no symbol.
            kept = not (llvm and reexport and (strip or marked))
            expected = [(lc_reexport_dylib if reexport else LC_LOAD_DYLIB, os.fsencode(provider))] if kept else []
            if rc or messages or help_seen or not image or dependencies(image) != expected:
                raise ValueError((consumer, args, rc, messages, expected, dependencies(image) if image else None))
            explicit += 1
    # Bald retains libSystem for its initializers even when the consumer imports no symbols.
    system_links = 0
    for install_name in ("/usr/lib/libSystem.B.dylib", "/usr/lib/libSystem.C.dylib"):
        provider = work / "system-fixture.dylib"
        args = [*base, "-dylib", "-mark_dead_strippable_dylib", "-install_name", install_name, provider_obj, "-o", provider]
        rc, messages, help_seen, image = link_outcome(commands[0][0], args, provider)
        if rc or messages or help_seen or not image or not image.flags & strippable_bit:
            raise ValueError((args, rc, messages))
        for consumer, llvm in commands:
            out = work / "system-client"
            args = [*base, "-dylib", "-dead_strip_dylibs", unused, provider, "-o", out]
            rc, messages, help_seen, image = link_outcome(consumer, args, out)
            kept = not llvm and install_name == "/usr/lib/libSystem.B.dylib"
            expected = [(LC_LOAD_DYLIB, install_name.encode())] if kept else []
            if rc or messages or help_seen or not image or dependencies(image) != expected:
                raise ValueError((consumer, args, rc, messages, expected, dependencies(image) if image else None))
            system_links += 1
    return providers, consumers, explicit, system_links


if __name__ == "__main__":
    with linker_survey(__doc__) as (linker, work):
        commands = drivers(linker, work)
        images, errors = survey(commands, work)
        selections = architecture_survey(commands, work)
        print(f"Verified {images} Mach-O deployment targets, {errors} rejected links and {selections} architecture selections.")
        print(f"Verified {dylib_version_survey(commands, work)} Mach-O dylib-version comparisons.")
        comparisons, accepted, rejected = target_diagnostic_survey(commands, work)
        print(f"Verified {comparisons} Mach-O target diagnostic comparisons, {accepted} inferred or legacy links and {rejected} links without selectors.")
        providers, consumers, explicit, system = dylib_dependency_survey(commands, work)
        print(f"Verified {providers} dylib providers, {consumers} cross-linker consumers, "
              f"{explicit} explicit dependency links and {system} system-library cases.")
