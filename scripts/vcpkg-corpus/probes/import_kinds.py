"""Name a DLL's export without dllimport, for each kind of import and way to name it.

ICU's configure script asks so for `__tzname`: Bald and LLD link its test and link.exe does not."""
import os
import subprocess
import sys
from pathlib import Path

HERE = Path.cwd()
DLL = "int thing[2] = {5, 6};\nint call(void) { return 7; }\n"
# An export named three times in the .def file, with each kind of import.
EXPORTS = "LIBRARY d\nEXPORTS\n" + "".join(
    f"  {name}_{kind.lower() or 'code'} = {name} {kind}\n" for name in ("thing", "call") for kind in ("", "DATA", "CONSTANT"))
USES = {
    "variable": "extern int {0}[2];\nint main(void) {{ return {0}[0] == 5 ? 0 : 1; }}\n",
    "function": "int {0}(void);\nint main(void) {{ return {0}() == 7 ? 0 : 1; }}\n",
}
CRT = {
    "tzname": "#include <stdlib.h>\nextern char *tzname[];\nint main(void) { return atoi(*tzname); }\n",
    "_tzname": "#include <stdlib.h>\nextern char *_tzname[];\nint main(void) { return atoi(*_tzname); }\n",
    "__tzname": "#include <stdlib.h>\nextern char *__tzname[];\nint main(void) { return atoi(*__tzname); }\n",
    "timezone": "extern long timezone;\nint main(void) { timezone = 1; return 0; }\n",
    "_timezone": "extern long _timezone;\nint main(void) { _timezone = 1; return 0; }\n",
    "__timezone": "extern long __timezone;\nint main(void) { __timezone = 1; return 0; }\n",
}


def run(*command):
    done = subprocess.run([str(c) for c in command], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    return done.returncode, [r for r in done.stdout.decode(errors="replace").splitlines() if r.strip()]


def main():
    Path("d.c").write_text(DLL)
    Path("d.def").write_text(EXPORTS)
    print(EXPORTS)
    print(run("cl", "/nologo", "/LD", "d.c", "/link", "/def:d.def"))
    linkers = {"link": os.environ["REAL_LINK"], "lld": os.environ["LLD"], "bald": os.environ["BALD"]}
    cases = {f"{use} {name}_{kind}": text.format(f"{name}_{kind}") for use, text in USES.items()
             for name in ("thing", "call") for kind in ("code", "data", "constant") if (use == "variable") == (name == "thing")}
    for i, (case, text) in enumerate({**cases, **CRT}.items()):
        Path(f"{i}.c").write_text(text)
        for crt in ("/MD", "/MT") if case in CRT else ("/MD",):
            code, out = run("cl", "/nologo", "/c", crt, f"{i}.c")
            print(f"{case} {crt}:", *(out if code else ()))
            for name, linker in linkers.items():
                exe = HERE / f"{i}-{name}.exe"
                code, out = run(linker, "/nologo", f"/out:{exe}", f"{i}.obj", *([] if case in CRT else ["d.lib"]))
                print(f"    {name}: {code}", f"runs with {run(exe)[0]}" if code == 0 else "", *out[:4], sep="\n        " if out else " ")
    # How the C runtime's library describes these names.
    rows = run("dumpbin", "/headers", Path(os.environ["UniversalCRTSdkDir"], "Lib", os.environ["UCRTVersion"], "ucrt/x64/ucrt.lib"))[1]
    for i, row in enumerate(rows):
        if "Symbol name" in row and ("tzname" in row or "timezone" in row):
            print(*rows[i-1:i+5], sep="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
