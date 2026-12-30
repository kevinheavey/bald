"""Compare real MSVC selection and execution with both Bald backends."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def check(bald, work):
    def call(*args, expected=0, env=None):
        proc = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=90)
        if expected is not None and proc.returncode != expected:
            raise RuntimeError(f"{args}: {proc!r}")
        return proc

    def compile_unit(name, text, *options):
        (work / (name + ".c")).write_text(text)
        call("cl.exe", "/nologo", "/c", "/O2", *options, name + ".c")

    direct = [bald, "--flavor", "lld-link"]
    staged = [*direct, "--msvc-ltcg=" + shutil.which("link.exe")]
    ms = ["link.exe", "/nologo"]
    drivers = (ms, direct, staged)
    compile_unit("main", "extern volatile int selected; int main(void){ return selected; }", "/GL")
    for i in (1, 2):
        compile_unit(f"pick{i}", f"__declspec(selectany) volatile int selected={40+i};", "/GL")
    cases = [("pick1.obj", "pick2.obj")]
    # Two distinct sizes and an identical definition, all from real /GL
    # objects. Type information, data and initializer bytes differ.
    for size, value in [(1, 41), (8, 42)]:
        compile_unit(f"array{size}", f"__declspec(selectany) volatile int selected[{size}]={{{value}}};", "/GL", "/Gw")
    cases.extend([("array1.obj", "array8.obj"), ("pick1.obj", "array1.obj")])
    for name in ("same_size", "same_contents", "largest", "one_only"):
        (work / "data.s").write_text(f'.section .data$selected,"dw",{name},selected\n.globl selected\nselected:\n.long 41\n')
        call("clang.exe", "--target=x86_64-pc-windows-msvc", "-c", "data.s", "-o", name + ".obj")
        cases.append(("pick1.obj", name + ".obj"))
    for pair in cases:
        for order in (pair, pair[::-1]):
            outcomes = []
            for args in drivers:
                image = work / "test.exe"
                image.unlink(missing_ok=True)
                result = call(*args, "/ltcg", "/out:test.exe", "main.obj", *order, expected=None)
                outcome = "reject" if result.returncode else call(image, expected=None).returncode
                if result.returncode and b"selected" not in result.stderr + result.stdout:
                    raise RuntimeError(f"unexpected rejection: {result!r}")
                outcomes.append(outcome)
            print("COMDAT", order, outcomes, flush=True)
            if outcomes != [outcomes[0]] * 3 or outcomes[0] not in (41, 42, "reject"):
                raise RuntimeError(f"selection mismatch: {order} {outcomes}")

    # Inline definitions are COMDATs in both compiler IR modules.
    (work / "caller.cpp").write_text("int fun(); int main(){return fun();}")
    call("cl.exe", "/nologo", "/GL", "/O2", "/Gy", "/c", "caller.cpp")
    for i in (1, 2):
        (work / f"inline{i}.cpp").write_text(
            f"__declspec(noinline) inline int fun(){{return {40+i};}} int (*const keep{i})() = fun;"
            f"int from{i}(){{return fun();}}")
        call("cl.exe", "/nologo", "/GL", "/O2", "/Gy", "/c", f"inline{i}.cpp")
    for order in [(1, 2), (2, 1)]:
        results = []
        for args in drivers:
            call(*args, "/ltcg", "/out:inline.exe", "caller.obj", *(f"inline{i}.obj" for i in order))
            results.append(call(work / "inline.exe", expected=None).returncode)
        if results[0] not in (41, 42) or results != [results[0]] * 3:
            raise RuntimeError(f"inline COMDAT selection mismatch: {order} {results}")
        print("Inline COMDAT", order, results, flush=True)

    compile_unit("main", "int (*get(void))(void); int main(void) {return get()();}", "/GL")
    compile_unit("cb", "int step(void); int (*get(void))(void){return step;}")
    compile_unit("first", "int fallback(void) {return 42;}", "/GL")
    compile_unit("second", "int fallback(void) {return 41;}", "/GL")
    for name in ("first", "second"):
        call("lib.exe", "/nologo", "/out:" + name + ".lib", "cb.obj", name + ".obj")
    for order in (["first.lib", "second.lib"], ["second.lib", "first.lib"]):
        for args in drivers:
            call(*args, "/ltcg", "/out:callback.exe", "main.obj", *order, "/alternatename:step=fallback")
            call(work / "callback.exe", expected=42 if order[0] == "first.lib" else 41)
    print("Verified weak callbacks in mixed libraries", flush=True)

    compile_unit("main", "int step(void); int main(void) {return step();}", "/GL")
    compile_unit("part", "int step(void) {return 42;}")
    compile_unit("other", "int optional(void) {return 1;}")
    call("llvm-ar.exe", "rcsT", "thin.lib", "part.obj", "other.obj")
    (work / "other.obj").unlink()
    helper = "--msvc-c2-bc26=" + str(bald.with_name("bald-c2.exe"))
    for ltcg in ["/ltcg", "/ltcg:incremental"]:
        for mode in [[], ["/genprofile"], ["/useprofile"]]:
            call(*direct, helper, ltcg, "/out:test.exe", "main.obj", "thin.lib", *mode)
            call(work / "test.exe", expected=42)
        result = call(*direct, helper, ltcg, "/out:test.exe", "main.obj", "thin.lib",
                      "/include:optional", expected=None)
        if not result.returncode or b"other.obj" not in result.stdout + result.stderr:
            raise RuntimeError(f"missing thin member not diagnosed: {result!r}")
    print("Verified explicit BC26 thin profiles", flush=True)
    compile_unit("entry", "void entry(void) {}", "/GL", "/GS-")
    for subsystem in ("native", "posix", "efi_application", "efi_boot_service_driver",
                      "efi_runtime_driver", "efi_rom", "boot_application"):
        flags = ["/ltcg", "/nodefaultlib", "/entry:entry", "/subsystem:" + subsystem, "entry.obj"]
        for label, args in [("vendor", ms), ("bald", staged)]:
            call(*args, *flags, "/out:" + label + ".exe")
        def subsystem_id(image):
            data = (work / image).read_bytes()
            offset = int.from_bytes(data[60:64], "little") + 24 + 68
            return data[offset:offset+2]
        if subsystem_id("bald.exe") != subsystem_id("vendor.exe"):
            raise RuntimeError("different subsystem " + subsystem)
        print("Verified", subsystem, flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
