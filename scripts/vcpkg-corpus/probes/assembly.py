"""What link.exe does with options for .NET assemblies if the image is none. libusb links with /ASSEMBLYRESOURCE:libusb-1.0.rc."""
import os
import subprocess
from pathlib import Path

CASES = ["", "/assemblyresource:here.rc", "/assemblyresource:here.rc,name", "/assemblyresource:missing.rc", "/assemblyresource", "/assemblyresource:",
         "/assemblylinkresource:here.rc", "/assemblylinkresource:missing.rc", "/assemblymodule:here.rc", "/assemblymodule:missing.rc",
         "/noassembly", "/delaysign", "/delaysign:no", "/keyfile:missing.snk", "/keycontainer:none"]


def main():
    linkers = {"link": os.environ["REAL_LINK"], "lld": os.environ["LLD"], "bald": os.environ["BALD"]}
    Path("here.rc").write_text("1 RCDATA { 1 }\n<resource>")
    Path("a.c").write_text("__declspec(dllexport) int answer(void) { return 42; }\n")
    subprocess.run(["cl", "/nologo", "/c", "/O2", "a.c"], check=True)
    plain, failed = {}, 0
    for case in CASES:
        print(case or "without an option")
        seen = {}
        for name, linker in linkers.items():
            out = Path("out.dll")
            out.unlink(missing_ok=True)
            words = ["/nologo", "/dll", "/noentry", "/nodefaultlib", "/noimplib", "/brepro", "/out:out.dll", "a.obj", *([case] if case else [])]
            done = subprocess.run([linker, *words], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
            data = out.read_bytes() if out.exists() else None
            plain.setdefault(name, data)
            seen[name] = "no output" if data is None else "the same image" if data == plain[name] else "another image"
            print(f"  {name}: {done.returncode}, {seen[name]} {' '.join(done.stdout.decode(errors='replace').split())}")
        failed += case.startswith("/assemblyresource:here") and seen["bald"] != seen["link"]
    return failed


if __name__ == "__main__":
    raise SystemExit(main())
