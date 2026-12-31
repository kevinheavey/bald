"""Run the locked x86-64 control modules independently of the allocator."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from research import bazel, binary
from verified import TARGET, WORKSPACE, package, release_probe


REQUEST = "hashbrown@0.15.5"
CLIENT = Path(__file__).with_suffix(".rs")


def inputs(run):
    _, read = release_probe(run, REQUEST)
    entry = read("plan.json")["packages"]["hashbrown"]
    unit, = (u for u in read("cargo-units.json")["units"] if u["pkg_id"] == entry["package_id"]
             and u["target"]["kind"] == ["lib"] and u["platform"] == TARGET)
    if (not unit["pkg_id"].endswith("#" + REQUEST) or unit["profile"]["name"] != "release"
            or unit["features"] != entry["features"] or 'target_feature="sse2"' not in entry["target_features"]):
        raise ValueError("wrong Cargo selection")
    source = Path(unit["target"]["src_path"]).parent
    staged = package(entry["label"], "hashbrown")
    edit, = (t for t in entry["transformations"] if t.get("rule") == "nominal vector types")
    if edit != json.loads((staged / "vector-dependency.json").read_bytes()):
        raise ValueError("changed vector evidence")
    label = edit["library"]
    package(label, "rt_simd")
    if read("vector-probe.json") != {"label": label, "status": {"stage": "passed MIR"}}:
        raise ValueError("SIMD dependency failed the front end")
    before = modules(source)
    after = modules(staged / "src")
    expected = before.replace('target_feature = "sse2"', "all()").replace(
        "use core::arch::x86_64 as x86;", "use rt_simd   ::x86_64 as x86;")
    # The translator copies this exact trait default onto the slice impl.
    default = "# [inline] fn fill_empty (& mut self) { self . fill_tag (Tag :: EMPTY) }"
    end = "self.as_mut_ptr().write_bytes(tag.0, self.len()) }\n    }\n}"
    if (end not in expected or re.sub(r"\s", "", default) not in re.sub(r"\s", "", before)):
        raise ValueError("unexpected tag default")
    expected = expected.replace(end, end[:-1] + " " + default + " }", 1)
    if after != expected or before == after:
        raise ValueError("re-review the staged control modules")
    return before, after, label


def modules(src):
    # Only the chosen control modules are included. Keep the actual cfg_if,
    # tag, bitmask and group implementations and their module boundaries.
    def inline(text, name, body):
        key = f"mod {name};"
        if text.count(key) != 1:
            raise ValueError(f"unexpected {name} module declaration")
        return text.replace(key, f"mod {name} {{\n{body}\n}}")

    control = src / "control"
    group = control / "group"
    body = inline((group / "mod.rs").read_text(), "sse2", (group / "sse2.rs").read_text())
    parts = inline((control / "mod.rs").read_text(), "group", body)
    for name in ["tag", "bitmask"]:
        parts = inline(parts, name, (control / f"{name}.rs").read_text())
    root = "#![allow(dead_code, unused_imports, unused_macros, unsafe_op_in_unsafe_fn)]\n#[macro_use]\nmod macros;\nmod control;\n"
    root = inline(root, "macros", (src / "macros.rs").read_text())
    return inline(root, "control", parts + "\n" + CLIENT.read_text()) + "fn main() { control::check(); }\n"


def inspect(exe):
    dump = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", exe], text=True)
    checks = {}
    for name, required in [("lookup", ({"pcmpeqb"}, {"pmovmskb"})),
                           ("convert", ({"pcmpgtb"}, {"por", "orps", "orpd"}))]:
        matches = re.findall(rf"^[0-9a-f]+ <[^>\n]*control[^>\n]*{name}[^>\n]*>:\n((?:[ \t].*\n)+)", dump, re.M)
        if len(matches) != 1:
            raise ValueError(f"expected one {name} function, got {len(matches)}")
        lines = matches[0].split("ret", 1)[0].splitlines()
        ops = [line.split(":", 1)[1].strip().split()[0] for line in lines if line.split(":", 1)[1].strip()]
        # POR and ORPS/ORPD apply the same bitwise OR to a register.
        if ("ret" not in matches[0] or "%xmm" not in matches[0]
                or any(op.startswith(("j", "call", "loop")) for op in ops)
                or not all(any(op.removeprefix("v") in need for op in ops) for need in required)):
            raise ValueError(f"unexpected {name} code\n{matches[0]}")
        checks[name] = ops
    return checks


def main(run):
    src, translated, label = inputs(run)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="control_") as stage):
        code = Path(tmp) / "groups.rs"
        rust = Path(tmp) / "rust"
        code.write_text(src)
        subprocess.run(["rustc", "--edition=2021", "--target", TARGET, "-O", code, "-o", rust], check=True)
        bazel(label)
        rattle, verdict = binary(Path(stage), "groups", translated.encode(), [label])
        assembly = {}
        for name, exe in [("rust", rust), ("rattle", rattle)]:
            for _ in range(2):
                result = subprocess.run([exe], check=True, capture_output=True)
                if result.stdout != b"65536\n" or result.stderr:
                    raise ValueError(f"wrong result from {exe}")
            assembly[name] = inspect(exe)
        if inputs(run) != (src, translated, label):
            raise ValueError("inputs changed")
        print(json.dumps(dict(label=label, control=sha256(src.encode()).hexdigest(),
                              staged=sha256(translated.encode()).hexdigest(), pairs=65536,
                              repetitions=2, instructions=assembly, client_verdict=verdict)))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
