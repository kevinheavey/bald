"""python3 verification/driver_retry_copy.py with the pinned Rust and Lean.

Normal MIR of bald-layout-assign-finish::finish up to construction of Ok.
Keep all normal successors (overapproximate branches except the memtag
guard). Give the unique mutable borrow arbitrary effects on outsecs.
Check the single-definition chain through aggregate moves to Ok, pinning
the full function including erased operations and drop paths. Trust
well-formed Rust MIR, Option, Box, Arc, standard error propagation and
noninterference of shared reads and drops on these owned fields.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from proof_mir import ROOT, check, emit_mir


PINS = {
    "true": "cc79598a02aad170922fb9f6dcab92822d769da95ac45befb9b77b21636c93fa",
    "false": "fbca0e2493bc7427409735668a34fa0ccb1ab8f82876bd78a994e76167bc7ef1",
}


def index(crate, ty, name):
    src = (ROOT / "crates" / ("bald-" + crate) / "src/lib.rs").read_text()
    body, = re.findall(r"^pub struct " + ty + r"\b.*?\{(.*?)^}", src, re.M | re.S)
    return re.findall(r"^    pub (\w+):", body, re.M).index(name)


def successors(line):
    if line in ("return;", "unreachable;"):
        return []
    if line.startswith("switchInt("):
        return [int(n) for n in re.findall(r": bb(\d+)", line)]
    match = re.search(r"(?:goto -> |\[(?:return|success): )bb(\d+)", line)
    check(match, line)
    return [int(match[1])]


def project(body):
    blocks = {int(i): text.strip().splitlines() for i, text in
              re.findall(r"^    bb(\d+): \{\n(.*?)^    }", body, re.M | re.S)}
    lines = [(i, line.strip()) for i, rows in blocks.items() for line in rows]

    def site(fragment):
        hit, = [(i, line) for i, line in lines if fragment in line]
        return hit

    def definition(reg, expression):
        i, line = site(f"_{reg} = ")
        check(line.split(" -> ")[0].removesuffix(";") == f"_{reg} = {expression}", line)
        return i

    slot = index("layout-assign-finish", "FinishInputs", "prepared")
    definition(10, f"move (_2.{slot}: bald_layout_assign_state::PreparedLayout<'_>)")
    for reg, name, ty in [(21, "sections", "bald_layout_types::SectionLayout<'_>"),
                          (23, "synthetic", "bald_layout_types::SyntheticLayout"),
                          (27, "dyn_info", "std::option::Option<bald_layout_types::DynInfo>")]:
        field = index("layout-assign-state", "PreparedLayout", name)
        definition(reg, f"move (_10.{field}: {ty})")
    out = index("layout-types", "SectionLayout", "outsecs")
    vec = f"(_21.{out}: std::vec::Vec<bald_layout_merge_types::OutputSection>)"
    borrow, _ = site(" = &mut " + vec)
    mutations = [i for i, line in lines if re.search(r"= &(?:raw )?mut \(*_(?:2|10|21|23|27)\b", line)]
    check(mutations == [borrow], "unexpected mutable access")

    definition(64, "&_27")
    definition(63, "Option::<DynInfo>::as_ref(move _64)")
    _, bind = site("_62 = ")
    check(bind.startswith("_62 = Option::<&DynInfo>::and_then::<&Box<State>, ") and
          ">(move _63, const ZeroSized:" in bind, bind)
    guard = definition(65, "discriminant(_62)")
    switch = blocks[guard][-1].strip()
    arms = re.fullmatch(r"switchInt\(move _65\) -> \[1: bb(\d+), 0: bb(\d+), otherwise: bb(\d+)\];", switch)
    check(arms and blocks[int(arms[3])] == ["unreachable;"], switch)
    yes, no = map(int, arms.groups()[:2])

    _, sections = site(" = SectionLayout::")
    _, synthetic = site(" = SyntheticLayout {")
    check(f"outsecs: move {vec}" in sections, sections)
    for name in ("got", "eh"):
        field = index("layout-types", "SyntheticLayout", name)
        check(f"{name}: move (_23.{field}:" in synthetic, name)
    _, dynamic = site(" = DynamicState {")
    _, boxed = site(" = Option::<DynInfo>::map::")
    check("fn(DynInfo) -> Box<DynInfo> {Box::<DynInfo>::new}>" in boxed and
          "Option::<DynInfo>::map::<Box<DynInfo>" in boxed, boxed)
    raw, = re.findall(r">\(move (_\d+), Box::<DynInfo>::new\)", boxed)
    definition(raw[1:], "move _27")
    check("info: move " + boxed.split()[0] + "," in dynamic, dynamic)
    _, layout = site(" = bald_layout_types::Layout::")
    for name, line in [("sections", sections), ("dynamic", dynamic), ("synthetic", synthetic)]:
        check(f"{name}: move {line.split()[0]}," in layout, layout)
    ok, _ = site(f"_0 = Result::<bald_layout_types::Layout<'_>, anyhow::Error>::Ok(move {layout.split()[0]});")

    edges = [(i, j) for i, rows in blocks.items() if i != ok
             for j in successors(rows[-1].strip())]
    # Backward slice is only a suggested invariant. Lean checks every edge.
    region = {borrow}
    for _ in range(len(blocks)):
        more = {i for i, j in edges if j in region and i != guard}
        if more <= region:
            break
        region.update(more)
    # A witness for the abstract graph only. Other calls can still fail.
    paths = {0: []}
    for _ in blocks:
        if ok in paths:
            break
        for a, b in edges:
            if a in paths and b not in paths and (a != guard or b == no):
                paths[b] = paths[a] + [b]
    return f"""import ImagePlaces
namespace DriverRetryCopy
def witness : List Nat := {paths[ok]}
def edges : List (Nat × Nat) := {edges}
def protectedBlocks : List Nat := {sorted(region)}
def guardBlock : Nat := {guard}
def someBlock : Nat := {yes}
def noneBlock : Nat := {no}
def mutableBlock : Nat := {borrow}
def successBlock : Nat := {ok}
structure Fields (S G E D : Type) where
  outsecs : List S
  got : G
  eh : E
  info : Option D

def pack {{S G E D B : Type}} (box : D → B) (p : Fields S G E D) (ys : List S) :
    Fields S G E B := ⟨ys,p.got,p.eh,p.info.map box⟩
end DriverRetryCopy
"""


def verify(work, source, negative=False):
    generated = work / "DriverRetryCopyMir.lean"
    generated.write_text(source)
    env = dict(os.environ, LEAN_PATH=str(work))
    lean = ["lean", "-DwarningAsError=true"]
    subprocess.run([*lean, "-o", generated.with_suffix(".olean"), generated], cwd=work, env=env, check=True)
    proof = ROOT / "verification/aeneas/DriverRetryCopy.lean"
    run = subprocess.run([*lean, proof], cwd=work, env=env, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if negative:
        check(run.returncode == 1 and "error:" in run.stdout and "decide" in run.stdout,
              "expected failed edge invariant: " + run.stdout)
        return
    print(run.stdout, flush=True)
    run.check_returncode()
    for theorem in ("untouched", "preserved", "copies", "possible"):
        report = re.search(rf"'DriverRetryCopy\.{theorem}' depends on axioms: \[(.*?)\]", run.stdout)
        check(report and set(report[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
              "missing or unexpected audit: " + theorem)


def controls(work, body):
    # Exercise the operand checks and the Lean cut independently of the pin.
    for old, new in [("outsecs: move (_21.1:", "outsecs: move (_21.2:"),
                     ("eh: move (_23.8:", "eh: move (_23.9:"),
                     ("got: move (_23.0:", "got: move (_23.4:"),
                     (" = move _27;", " = move _23;")]:
        check(body.count(old) == 1, old)
        try:
            project(body.replace(old, new))
        except ValueError:
            continue
        raise ValueError("accepted changed operand " + new)
    switch = "switchInt(move _65) -> [1: bb9, 0: bb16,"
    check(body.count(switch) == 1, switch)
    verify(work, project(body.replace(switch, "switchInt(move _65) -> [1: bb16, 0: bb9,")), True)


def main(work):
    os.chdir(ROOT)
    os.environ.pop("BALD_MIR_DIR", None)
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    subprocess.run(["rustc", "--version"], check=True)
    subprocess.run(["python3", "../scripts/compile-lean.py", "--deps", "ImagePlaces"],
                   cwd=ROOT / "verification", env=dict(os.environ, LEAN_PATH=str(work)), check=True)
    for flag, pin in PINS.items():
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag)
        path = work / f"{flag}.mir"
        emit_mir("bald-layout-assign-finish", path)
        body, = re.findall(r"^fn finish\(.*?^}", path.read_text(), re.S | re.M)
        digest = hashlib.sha256(body.encode()).hexdigest()
        check(digest == pin, f"review finish MIR in mode {flag}: {digest}")
        verify(work, project(body))
        controls(work, body)
        print(f"overflow checks and debug assertions {flag}: proof and five controls passed", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
