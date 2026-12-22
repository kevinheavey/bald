"""Retain a C++ exception after pthread exit and rethrow it in a different object."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_dynamic import damaged, frame_index, sections
from link_libc import ARGS
from link_libc_throw import compare
from link_reference_tools import rela_entries, require, run, symbol_name


HEADER = """
#include <exception>
#include <stdexcept>
#include <pthread.h>
struct State { std::exception_ptr saved; int mode, cleaned; };
extern __thread int drops;
struct Guard { ~Guard() { ++drops; } };
void raise_error(int);
void *worker(void *);
"""

THROW = """
__thread int drops = 0;
void raise_error(int n) {
    Guard guard;
    if (n == 1) throw std::out_of_range("outside");
    if (n == 2) throw std::runtime_error("runtime");
    if (n == 3) throw std::invalid_argument("invalid");
    if (n == 4) throw std::range_error("range");
    if (n == 5) throw std::logic_error("logic");
    if (n == 6) throw std::overflow_error("overflow");
    if (n == 7) throw std::length_error("length");
    if (n == 8) throw std::underflow_error("underflow");
    if (n == 9) throw std::domain_error("domain");
}
"""

WORKER = """
void *worker(void *param) {
    State *s = static_cast<State *>(param);
    try {
        Guard guard;
        raise_error(s->mode);
    } catch (...) {
        s->saved = std::current_exception();
    }
    s->cleaned = drops;
    return param;
}
"""

MAIN = """
int main(int argc, char**) {
    State state;
    state.mode = argc;
    pthread_t t;
    void *result;
    if (pthread_create(&t, nullptr, worker, &state) || pthread_join(t, &result)) return 1;
    if (result != &state || state.cleaned != 2 || drops) return 2;
    if (!state.saved) return 64;
    try {
        Guard guard;
        std::rethrow_exception(state.saved);
    } catch (const std::out_of_range &e) {
        return drops == 1 && e.what()[0] == 'o' ? 31 : 3;
    } catch (const std::logic_error &e) {
        return drops == 1 ? e.what()[0] : 4;
    } catch (const std::runtime_error &e) {
        return drops == 1 ? e.what()[0] : 5;
    } catch (...) {
        return 6;
    }
}
"""

MESSAGES = ["runtime", "invalid", "range", "logic", "overflow", "length", "underflow", "domain"]
EXPECTED = [31, *(ord(msg[0]) for msg in MESSAGES), 64]


def inspect(ref, out, options, mutate):
    image = out.read_bytes()
    sec = sections(image)
    frame_index(image, False)
    text = run("readelf", "-Wr", out)
    for name, ver in [("_ZSt17current_exceptionv", "CXXABI_1.3.3"),
                      ("_ZSt17rethrow_exceptionNSt15__exception_ptr13exception_ptrE", "CXXABI_1.3.3"),
                      ("_ZNSt15__exception_ptr13exception_ptr10_M_releaseEv", "CXXABI_1.3.13"),
                      ("_ZNSt15__exception_ptr13exception_ptr9_M_addrefEv", "CXXABI_1.3.13")]:
        require(f"{name}@{ver} " in text, ("missing exception runtime function", name))
    dtors = set()
    for p, _, kind, index, addend in rela_entries(image, sec, ".rela.dyn"):
        name = symbol_name(image, sec, index, True)
        if not name.endswith(b"D1Ev"):
            continue
        require(kind == 6 and addend == 0 and name not in dtors, "wrong destructor operand")
        require(name.decode()+"@GLIBCXX_3.4 " in text, "wrong destructor version")
        ctor = name[:-4].decode()+"C1EPKc"
        require(ctor+"@GLIBCXX_3.4.21 " in text, "wrong constructor version")
        if mutate and not dtors:
            damaged(ref, out, options, ".gnu.version", index*2, "uncaught exception")
            damaged(ref, out, options, ".rela.dyn", p-sec[".rela.dyn"][0]+12, "uncaught exception")
        dtors.add(name)
    require(len(dtors) == 9, ("missing standard exception destructor", dtors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        for key, tool in [("gcc", "g++"), ("clang", args.clang)]:
            for part, src in [("throw", THROW), ("worker", WORKER), ("main", MAIN)]:
                flags = ["-fno-plt"] if part == "worker" else []
                run(tool, "-std=c++17", "-O2", "-fPIE", "-ffunction-sections", "-fdata-sections",
                    *flags, "-x", "c++", "-c", "-o", f"{key}-{part}.o", "-", source=HEADER+src)
        for i, files in enumerate([["gcc-throw.o", "clang-worker.o", "gcc-main.o"],
                                   ["clang-main.o", "gcc-worker.o", "clang-throw.o"]]):
            out = Path(f"capture-{i}")
            options = ["-z", ["lazy", "now"][i], "-z", "relro", *ARGS, *files]
            compare(ref, bald, out, options, files, EXPECTED)
            inspect(ref, out, options, not i)
    print("C++ exception_ptr passed nine standard types, worker exit, cross-compiler rethrow and cleanup")


if __name__ == "__main__":
    main()
