"""Replay the placed-section rule on a patched Bald ELF (Linux x86-64).

Run python3 verification/PresentDefinitionImages.py with the pinned Lean and Rust.
For the weak pair only two byte names are queried. Read the input and output independently of
Bald with readelf. The anchor at offset zero gives the unchanged section base.
For a grown function, decode its entry and body from the replacement ledger.
"""

import json
import os
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def symbols(path):
    table = subprocess.check_output(["readelf", "-Ws", path], text=True, env={**os.environ, "LC_ALL": "C"})
    result = {}
    for line in table.split("Symbol table '.symtab'", 1)[1].splitlines():
        fields = line.split()
        if len(fields) == 8 and fields[-1] in ("anchor", "candidate"):
            _, value, _, kind, binding, visibility, section, name = fields
            assert name not in result
            result[name] = (int(value, 16), kind, binding, visibility, section)
    return result


def commands(work):
    def run(*args):
        return subprocess.run(args, cwd=work, check=True, text=True, stderr=subprocess.PIPE,
                              env={**os.environ, "BALD_CACHE": str(work / "cache"),
                                   "BALD_INTERNAL_REPLACE_SPACING": "0"}).stderr

    return run


def replay(work, strong):
    run = commands(work)
    for padding in (0, 1):
        (work / "pair.s").write_text(f"""
.file "pair.s"
.text
.globl anchor
.type anchor,@function
anchor: mov $3,%eax; ret
.size anchor,.-anchor
.fill {padding},1,0x90
.weak candidate
.type candidate,@function
candidate: mov $5,%eax; ret
.size candidate,.-candidate
.section .note.GNU-stack,"",@progbits
""")
        run("gcc", "-c", "pair.s", "-o", f"pair{padding}.o")
    (work / "winner.c").write_text("int candidate(void) { return 40; }" if strong else "")
    run("gcc", "-c", "winner.c")
    for edit in (0, 1):
        (work / "main.c").write_text(
            "int anchor(void), candidate(void);\n"
            f"int main(void) {{ return anchor() + candidate() + {edit}; }}\n")
        run("gcc", "-c", "main.c")
        stats = run("gcc", f"-B{work}", "-fuse-ld=bfd", "-pie", "-Wl,--incremental,--stats,--no-fork",
                    "main.o", "pair0.o", "winner.o", "-o", "prog")
        if edit and "replace-link" not in stats:
            raise RuntimeError(stats)
        status = subprocess.run([work / "prog"], check=False).returncode
        assert status == 3 + (40 if strong else 5) + edit, status

    rust = subprocess.check_output([work.parent / "probe"], cwd=work, text=True).splitlines()
    assert len(rust) == 4
    rows = []
    output = symbols(work / "prog")
    base = output["anchor"][0]
    for name, (value, kind, binding, visibility, section) in output.items():
        fields = (name == "candidate", value, binding == "LOCAL", visibility == "DEFAULT",
                  section == "UND", kind == "TLS")
        rows.append("⟨" + ", ".join(str(x).lower() for x in fields) + "⟩")
    code = f"""
import PresentDefinitionImages
open PresentDefinitions PresentDefinitionImages
def rows : List (Row Bool) := [{", ".join(rows)}]
"""
    # pair1 is a counterfactual input at the same recorded base. The actual
    # incremental edit above changed the caller and kept pair0 in the image.
    for i in (0, 1):
        obj = symbols(work / f"pair{i}.o")
        offset, _, binding, _, section = obj["candidate"]
        assert binding == "WEAK" and obj["anchor"][0] == 0 and obj["anchor"][4] == section
        good = not strong and i == 0
        assert (base + offset == output["candidate"][0]) == good
        assert rust[2 * i] == f"{base} {section} 0 true"
        assert rust[2 * i + 1] == f"{output['candidate'][0]} {section} {offset} {str(good).lower()}"
        expected = f"some ⟨{section}, {offset}⟩" if good else "none"
        code += f"""
def t{i} : Tables Bool := {{
  rows, queried := fun _ => true
  present := some fun k => if k = {section} then some {base} else none }}
example : (image t{i}).globals true = some {output["candidate"][0]} := by decide
example : (image t{i}).globals false = some {base} := by decide
def s{i} := definitionsOf (image t{i}) (fun _ => false)
  [⟨false, ⟨{section}, 0⟩, .skip⟩, ⟨true, ⟨{section}, {offset}⟩, .skip⟩]
example : (s{i}).defined false = some ⟨{section}, 0⟩ ∧ (s{i}).claimed false = true := by decide
example : (s{i}).defined true = {expected} ∧ (s{i}).claimed true = {str(good).lower()} := by decide
"""
    check(work, code)
    print(f"patched ELF: base={base}, candidate={output['candidate'][0]}, strong={strong}")


def check(work, code):
    (work / "Replay.lean").write_text(code)
    subprocess.run(["lean", "-DwarningAsError=true", "Replay.lean"], cwd=work, check=True,
                   env={**os.environ, "LEAN_PATH": str(work.parent)})


def grow(work):
    run = commands(work)
    (work / "main.c").write_text("int candidate(void); int main(void) { return candidate(); }")
    run("gcc", "-c", "main.c")
    for size in (0, 256):
        (work / "body.s").write_text(f"""
.file "body.s"
.text
.globl candidate
.type candidate,@function
candidate:
.fill {size},1,0x90
mov ${5 + size // 256},%eax
ret
.size candidate,.-candidate
.section .note.GNU-stack,"",@progbits
""")
        run("gcc", "-c", "body.s")
        stats = run("gcc", f"-B{work}", "-fuse-ld=bfd", "-pie", "-Wl,--incremental,--stats,--no-fork",
                    "main.o", "body.o", "-o", "prog")
        if size and "replace-link" not in stats:
            raise RuntimeError(stats)
        status = subprocess.run([work / "prog"], check=False).returncode
        assert status == 5 + size // 256
        value, kind, binding, visibility, section = symbols(work / "prog")["candidate"]
        assert (kind, binding, visibility) == ("FUNC", "GLOBAL", "DEFAULT") and section != "UND"
        if not size:
            previous = value

    entry, dest, index = map(int, subprocess.check_output(
        [work.parent / "jumps"], cwd=work, text=True).split())
    assert previous == entry and value == dest and entry != dest
    offset, _, _, _, section = symbols(work / "body.o")["candidate"]
    assert offset == 0 and section == str(index)
    check(work, f"""
import PresentDefinitionJumps
open PresentDefinitions PresentDefinitionImages PresentDefinitionJumps
def old : Bases := fun k => if k = {index} then some {dest} else none
def tab : Tables String := {{
  rows := [⟨"candidate", {dest}, false, true, false, false⟩]
  queried := fun n => n == "candidate"
  present := some old
  pinned := pins [[⟨"candidate", {entry}, {dest}⟩]] }}
def supplied := definitionsOf (image tab) (fun _ => false) [⟨"candidate", ⟨{index}, 0⟩, .skip⟩]
def saved (addr : Option UInt64) :=
  keep tab old (fun _ => addr) supplied ["candidate", "candidate"] []
example : (image tab).globals "candidate" = some {entry} := by decide
example : supplied.defined "candidate" = some ⟨{index}, 0⟩ := by decide
example : saved (some {dest}) = [({entry}, {dest})] := by decide
example : saved (some {dest + 1}) = [] := by decide
example : saved none = [] := by decide
""")
    print(f"recorded jump: entry={entry}, body={dest}")


def main():
    if not __debug__:
        raise RuntimeError("Replay requires Python assertions")
    subprocess.run(["scripts/check-lean-version.sh"], cwd=ROOT, check=True)
    messages = subprocess.check_output(
        ["cargo", "build", "--locked", "--profile", "ci-test", "--lib",
         "-p", "bald-elf-replace-plan-definitions", "-p", "bald-test-support-par", "-p", "bald-elf-replace-state",
         "--message-format=json-render-diagnostics"], cwd=ROOT, text=True)
    events = [e for e in map(json.loads, messages.splitlines()) if e["reason"] == "compiler-artifact"]
    with tempfile.TemporaryDirectory() as tmp:
        libs = {"bald_elf_replace_copies", "bald_elf_replace_elf", "bald_elf_replace_image",
                "bald_elf_replace_object", "bald_elf_replace_plan_definitions",
                "bald_test_support_par", "rustc_hash"}
        build_probe(HERE / "present_definition_images_probe.rs", Path(tmp) / "probe",
                    libs, events=events)
        build_probe(HERE / "present_definition_jumps_probe.rs", Path(tmp) / "jumps",
                    libs | {"bald_elf_replace_state"}, events=events)
        subprocess.run(["cargo", "build", "--locked", "--profile", "ci-test", "-p", "bald", "--bin", "bald",
                        "--no-default-features"],
                       cwd=ROOT, check=True)
        target = Path(os.environ.get("CARGO_TARGET_DIR", "target"))
        for module in ("PresentDefinitions", "PresentDefinitionImages", "PresentDefinitionJumps"):
            subprocess.run(["lean", "-DwarningAsError=true", "-o", f"{tmp}/{module}.olean", f"{module}.lean"],
                           cwd=HERE, env={**os.environ, "LEAN_PATH": tmp}, check=True)
        for case in ("weak", "strong", "move"):
            work = Path(tmp) / case
            work.mkdir()
            (work / "ld.bfd").symlink_to(ROOT / target / "ci-test/bald")
            if case == "move":
                grow(work)
            else:
                replay(work, case == "strong")


if __name__ == "__main__":
    main()
