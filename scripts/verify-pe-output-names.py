"""Compare PE image, PDB, map and import-library names with pinned lld-link."""
import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from reference_lld import reference_lld


def replace_extension(path, ext):
    parent, slash, leaf = path.rpartition(b"/")
    stem, dot, _ = leaf.rpartition(b".")
    return parent + slash + (stem if dot else leaf) + ext


def expected_names(obj, declaration, out, dll):
    extension = b".dll" if dll else b".exe"
    if declaration:
        keyword, name = declaration
        leaf = name.rsplit(b"/", 1)[-1]
        image = name if b"." in leaf else name + (b".dll" if keyword == b"LIBRARY" else b".exe")
        imported = leaf if b"." in leaf else leaf + extension
        return out or image, imported
    image = out or replace_extension(obj, extension)
    return image, image.rsplit(b"/", 1)[-1]


def run(args, directory):
    result = subprocess.run(args, cwd=directory, capture_output=True, timeout=25)
    if result.returncode:
        raise ValueError((args, result.returncode, result.stderr[:350]))
    return result.stdout


def check_consumer(reference, archive, module, work):
    with tempfile.TemporaryDirectory(dir=work) as directory:
        dest = Path(directory)
        run([reference, "/subsystem:console", "/nodefaultlib", "/entry:start", "/out:read.exe",
             work / "consumer.obj", archive], dest)
        imports = run(["llvm-readobj", "--coff-imports", "read.exe"], dest)
        names = [line.strip()[6:] for line in imports.splitlines() if line.strip().startswith(b"Name: ")]
        if names != [module] or b"Symbol: entry (0)" not in imports:
            raise ValueError(("consumer imported", names, "expected", module, imports[-300:]))


def check_case(driver, reference, work, args, image, library, module, dll, reports, response, import_only=False):
    with tempfile.TemporaryDirectory(dir=work) as directory:
        dest = Path(directory)
        (dest / "p.q").mkdir()
        if response:
            (dest / "case.rsp").write_bytes(b" ".join(args))
            args = [b"@case.rsp"]
        run([driver, *([] if driver == reference else ["--no-fork", "--no-incremental"]), *args], dest)
        files = {os.fsencode(p.relative_to(dest)) for p in dest.rglob("*") if p.is_file() and p.name != "case.rsp"}
        expected = set() if import_only else {image}
        if library is not None:
            expected.add(library)
        if reports:
            expected.update(replace_extension(image, ext) for ext in (b".pdb", b".map"))
        if files != expected:
            raise ValueError(("files", files, "expected", expected))
        if not import_only:
            data = (dest / os.fsdecode(image)).read_bytes()
            pe, = struct.unpack_from("<I", data, 0x3c)
            characteristics, = struct.unpack_from("<H", data, pe + 22)
            if data[pe:pe + 6] != b"PE\0\0\x64\x86" or bool(characteristics & 0x2000) != dll:
                raise ValueError(("PE image", image, characteristics))
        if reports:
            pdb = dest / os.fsdecode(replace_extension(image, b".pdb"))
            if not pdb.read_bytes().startswith(b"Microsoft C/C++ MSF 7.00"):
                raise ValueError(("PDB signature", pdb))
            if not (dest / os.fsdecode(replace_extension(image, b".map"))).stat().st_size:
                raise ValueError("empty map")
        if library is not None:
            check_consumer(reference, dest / os.fsdecode(library), module, work)


def check_native_compatibility(driver, obj, work, accepted, rejected=(), bald=True):
    with tempfile.TemporaryDirectory(dir=work) as directory:
        dest = Path(directory)
        image = dest / "native.exe"
        command = [driver, *(["--no-fork"] if bald else []), "/wx", "/timestamp:0", "/entry:entry", "/subsystem:console",
                   "/nodefaultlib", "/out:native.exe"]
        run([*command, obj], dest)
        baseline = image.read_bytes()
        for flag in (*accepted, *rejected):
            for words in ((flag, obj), (obj, flag)):
                image.unlink(missing_ok=True)
                result = subprocess.run([*command, *words], cwd=dest, capture_output=True, text=True, timeout=25)
                if flag in accepted:
                    if result.returncode or set(dest.iterdir()) != {image} or image.read_bytes() != baseline:
                        raise ValueError((driver, words, result.returncode, result.stderr))
                elif (result.returncode <= 0 or any(dest.iterdir())
                      or "unknown option " + flag.split(":")[0] not in result.stderr.lower()):
                    raise ValueError((driver, words, result.returncode, result.stderr))
    return 1 + 2 * (len(accepted) + len(rejected))


def managed_metadata_options(driver, obj, work):
    accepted = ["/CLRTHREADATTRIBUTE:STA", "/clrimagetype:", "/clrsupportlasterror:SYSTEMDLL",
                "/clrunmanagedcodecheck", "/clrunmanagedcodecheck:NO", "/WINMD:nO"]
    rejected = ["/clrthreadattribute", "/clrimagetype", "/clrsupportlasterror", "/winmd", "/winmd:", "/winmd:yes"]
    return check_native_compatibility(driver, obj, work, accepted, rejected)


def lld_compatibility_options(driver, obj, work, bald):
    accepted = ["/ignoreidl", "/throwingnew", "/editandcontinue", "/fastfail", "/kernel", "/pdbcompress",
                "/emitpogophaseinfo", "/nocoffgrpinfo", "/noexp", "/novcfeature", "/errorreport:prompt",
                "/idlout:a.idl", "/ilk:a.ilk", "/ltcgout:a.obj", "/maxilksize:1048576", "/tlbid:1",
                "/tlbout:a.tlb", "/guardsym:entry", "/ltcg", "/ltcg:status", "/assemblydebug", "/assemblydebug:disable"]
    return check_native_compatibility(driver, obj, work, accepted, bald=bald)


def survey(linker, work):
    reference = reference_lld("lld-link")
    named = work / "lld-link"
    named.symlink_to(linker)
    for path, source in [(work / ".obj", b"int entry(void){return 0;}"),
                         (work / "consumer.obj", b"__declspec(dllimport) int entry(void); int start(void){return entry();}")]:
        subprocess.run(["clang", "--target=x86_64-windows-msvc", "-x", "c", "-c", "-", "-o", path],
                       input=source, check=True)
    shutil.copyfile(work / ".obj", work / ".first.obj")
    layouts = [
        (b".obj", None, None),
        (b".first.obj", None, None),
        (b".obj", None, b"p.q/.image"),
        (b".obj", (b"LIBRARY", b"p.q/.api"), None),
        (b".obj", (b"NAME", b"p.q/n\xfe"), None),
        (b".obj", (b"LIBRARY", b"p.q/n\xff"), b"p.q/.override"),
        (b".obj", (b"NAME", b"p.q/api.v1"), b"p.q/.image.v2"),
    ]
    histories = [((), "default"), ((b"/implib:old.lib", b"-ImPlIb:p.q/custom.a"), "explicit"),
                 ((b"/implib:old.lib", b"/implib:"), "default"),
                 ((b"/noimplib", b"/implib:old.lib"), "none"),
                 ((b"/implib:old.lib", b"/noimplib"), "none")]
    producers = sum(managed_metadata_options(driver, work / ".obj", work) for driver in (named, linker))
    producers += sum(lld_compatibility_options(driver, work / ".obj", work, bald=driver != reference)
                     for driver in (reference, named, linker))
    consumers = 0
    failures = []
    for (obj, declaration, out), dll, (switches, policy), response in product(
            layouts, (False, True), histories, (False, True)):
        args = [b"/nodefaultlib", b"/subsystem:console", b"/entry:entry", b"../" + obj, b"/debug"]
        args.append(b"/lldmap" if response else b"/map")
        if dll:
            args.append(b"/dll")
        if declaration:
            keyword, name = declaration
            (work / "api.def").write_bytes(keyword + b' "' + name + b'"\nEXPORTS\nentry\n')
            args.append(b"/def:../api.def")
        else:
            args.append(b"/export:entry")
        if out:
            args.append(b"/out:" + out)
        image, module = expected_names(obj, declaration, out, dll)
        library = {"default": replace_extension(image, b".lib"), "explicit": b"p.q/custom.a", "none": None}[policy]
        for driver in (reference, named, linker):
            producers += 1
            try:
                check_case(driver, reference, work, [*args, *switches], image, library, module, dll, True, response)
                consumers += int(library is not None)
            except ValueError as error:
                failures.append((str(driver), obj, declaration, out, dll, switches, response, str(error)))
    # A DEF-only invocation produces just the archive. Its member records
    # still identify the DLL when a later link uses a custom archive path.
    (work / "api.def").write_bytes(b"EXPORTS\nentry\n")
    for image, explicit in product((b"p.q/.api", b"api.v1"), (False, True)):
        args = [b"/dll", b"/machine:x64", b"/def:../api.def", b"/out:" + image]
        library = b"custom.a" if explicit else replace_extension(image, b".lib")
        if explicit:
            args.append(b"/implib:" + library)
        module = replace_extension(image.rsplit(b"/", 1)[-1], b".dll")
        for driver in (reference, named):
            producers += 1
            try:
                check_case(driver, reference, work, args, image, library, module, True, False, False, import_only=True)
                consumers += 1
            except ValueError as error:
                failures.append((str(driver), image, explicit, str(error)))
    # Bald already rejects side outputs with the same path as the image.
    # Pinned lld-link succeeds and leaves the PE image at that path.
    for image, driver in product((".lib", ".pdb", ".map", "ordinary.lib"), (reference, named, linker)):
        with tempfile.TemporaryDirectory(dir=work) as directory:
            dest = Path(directory)
            args = [driver, *([] if driver == reference else ["--no-fork", "--no-incremental"]),
                    "/entry:entry", "/nodefaultlib", "/subsystem:console", "/export:entry", "/dll",
                    "/debug", "/map", "/out:" + image, "../.obj"]
            result = subprocess.run(args, cwd=dest, capture_output=True, timeout=25)
            producers += 1
            if driver == reference:
                ok = result.returncode == 0 and (dest / image).read_bytes().startswith(b"MZ")
            else:
                ok = (result.returncode > 0 and not any(dest.iterdir())
                      and b"PE side-output path must differ from the image output path" in result.stderr)
            if not ok:
                failures.append((str(driver), image, "colliding destinations", result.returncode, result.stderr[:200]))
    if failures:
        errors = []
        for driver in (reference, named, linker):
            rows = [row[1:] for row in failures if row[0] == str(driver)]
            if rows:
                errors.append(f"{driver}: {len(rows)} failures, first two: {rows[:2]!r}")
        raise ValueError(f"{len(failures)} of {producers} producer cases failed\n" + "\n".join(errors))
    return producers, consumers


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        producers, consumers = survey(args.linker.resolve(strict=True), Path(directory))
    print(f"Verified {producers} PE output-name cases and {consumers} consumer links.")
