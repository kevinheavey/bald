"""Generate DriverSerialCallerApply.lean in each of OUT/{checked,unchecked}.

Run python3 verification/driver_serial_caller.py FORK OUT. Compile alongside
the same profile's ELF OutputApplyX8664Section.lean. Keep the caller separate
so the catalog's Foreign and ForeignCalls interfaces do not change.
"""
import argparse
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
CAT = runpy.run_path(str(ROOT / "scripts/check-crates-aeneas.py"))
NAME = "output-apply-x86-64-section"
CALLER = {
    "roots": ["crate::apply"],
    "opaque": ["crate::parts::split", "crate::parts::apply", "crate::apply_part"],
    "include": [
        "bald_input_types::InputSectionId", "bald_input_types::SectionId", "bald_input_types::FileId",
        "bald_elf_types::SHF_ALLOC", "bald_input_types::ObjectFile", "bald_input_types::_::section",
        "bald_input_types::_::index", "bald_output_apply_types::Job",
        "bald_output_apply_types::RelocationLayout", "bald_elf_abi::Shdr",
    ],
}
CALLS = {
    "parts.apply": "parallel",
    "parts.split": "split",
    "apply_part": "part",
    "bald_output_debug_relocs.preserve_section": "preserve",
}


def project(text):
    # Reuse the section catalog's types and primitive operations. The
    # five local declarations, including both ? operators, stay verbatim.
    _, blocks, _ = CAT["split_blocks"](text)
    items = {}
    for block in blocks:
        kind, name, _ = CAT["declaration"](block)
        if name:
            items[kind, name] = block
    output = ["import OutputApplyX8664Section\n",
              "open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section\n",
              "namespace DriverSerialCaller.Rust\n",
              items["structure", "Part"], items["def", "WHOLE"],
              "class Hooks (σ : outParam Type) [Foreign σ] where\n  Par : Type\n"]
    aliases = ["variable {σ : Type} [Foreign σ] [Hooks σ]\nabbrev bald_par.Par := Hooks.Par\n"]
    for name, field in CALLS.items():
        signature = items["axiom", name].split(f"\naxiom {name}", 1)[1].strip().replace("\n", "\n  ")
        output.append(f"  {field} " + signature.replace("bald_par.Par", "Par") + "\n")
        aliases.append(f"def {name} := @Hooks.{field} σ _ _\n")
    output.extend(aliases)
    output.extend(items["def", name] for name in ("dispatch_ordered", "dispatch", "apply"))
    output.append("end DriverSerialCaller.Rust\n")
    source = "".join(output)
    if CAT["FORBIDDEN"].search(source):
        raise ValueError("unbound external in the serial section caller")
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fork", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    tools = CAT["tools"](args.fork)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    for checks in (True, False):
        mode = CAT["Mode"](checks, tools, out, out)
        work = mode.out / "serial-caller"
        mode.extract(NAME, CALLER, work)
        path = mode.generate(NAME, CALLER, work)
        (mode.out / "DriverSerialCallerApply.lean").write_text(project(path.read_text()))


if __name__ == "__main__":
    main()
