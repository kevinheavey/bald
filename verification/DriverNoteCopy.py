"""Focused extension of the ELF translations for the note caller and writer.

From the repo root, after check-crates-aeneas.py --format elf --clean-only
--keep KEPT FORK output-notes, run
    python3 verification/DriverNoteCopy.py FORK KEPT NEW
NEW holds fresh extractions, controls and strict Lean products in both modes.
"""

import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "verification"
sys.path.insert(0, str(ROOT / "scripts"))
runner = runpy.run_path(str(ROOT / "scripts/check-crates-aeneas.py"))

CONTROL = """
set -euo pipefail
root=$PWD
charon=$1/charon/bin/charon
aeneas=$1/bin/aeneas
out=$2
source scripts/aeneas-control.sh
control_environment
export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$3 CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$3
export CARGO_TARGET_DIR=$4
frontend --ullbc --dest "$out" -- --locked --no-default-features --lib \\
  -p bald-output-content -p bald-output-notes -p bald-output-synthetic
cd "$out"
cat >selected.txt <<'EOF'
output-content +project from_layout
output-content +note bald_output_content::note
output-content +caller bald_output_content::write
output-synthetic +synthetic bald_output_synthetic::write
EOF
control_program "$aeneas" selected.txt bald-output-content
control_program "$aeneas" selected.txt bald-output-synthetic
"""


def extract(mode, entries, out):
    notes = entries["output-notes"]
    image = entries["output-apply-eh"]["models"]
    # Isolated roots. No change to the catalog's producer or model of indexing.
    writer = dict(notes, roots=notes["roots"] + ["crate::write_notes"],
                  include=notes["include"] + ["bald_parallel_write::image::ImageMut",
                                              "bald_parallel_write::SharedMut"],
                  models={k: v for k, v in image.items() if k.endswith(".index_mut")})
    helper = dict(roots=["crate::note"], include=[
        "bald_output_notes::SectionValue", "bald_output_notes::_::new",
        "bald_layout_types::MetadataSection", "bald_layout_merge_types::OutputSectionId",
        "bald_id::_"])
    for name, spec in [("output-notes", writer), ("output-content", helper),
                       ("output-header-layout", entries["output-header-layout"])]:
        # Compile dependencies explicitly below instead of scheduling catalog jobs.
        spec = dict(spec, uses=[])
        mode.extract(name, spec, out)
        mode.translate(name, spec, out)
    # bind_image uses a single-line match. Apply exactly the same pointer
    # representation to the line-wrapped result type in write_notes_loop.body.
    path = out / "OutputNotes.lean"
    text = path.read_text()
    if "ptr : Slice T" not in text:
        raise ValueError("catalog image binding missing")
    text = re.sub(r"MutRawPtr\s+Std\.U8\b", "Slice Std.U8", text)
    if "MutRawPtr" in text:
        raise ValueError("unexpected image pointer")
    path.write_text(text)


def verify(tools, kept, base):
    ref = base / "ref"
    ref.mkdir()
    search = [ref, kept / "reference", kept / "modules", tools["libs"]]

    def lean(src, dst, module, paths):
        print("Checking", dst.name, module, flush=True)
        subprocess.run([tools["lean"], "-DwarningAsError=true", "-o", dst / f"{module}.olean",
                        f"{module}.lean"], cwd=src, check=True,
                       env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths))))

    def reference(module):
        if any((p / f"{module}.olean").exists() for p in search[:2]):
            return
        path = SRC / f"{module}.lean"
        if path.exists():
            for dep in re.findall(r"^(?:public )?import (\w+)", path.read_text(), re.M):
                reference(dep)
            lean(SRC, ref, module, search)

    for module in ["DriverGnuDomainExamples", "DriverDomainNames", "DriverStripParity"]:
        reference(module)
    for mode in ["checked", "unchecked"]:
        out = base / mode
        paths = [out, *sorted((kept / mode).glob("*/clean")), *search]
        for module in ["Control_bald_output_content", "Control_bald_output_synthetic",
                       "OutputNotes", "OutputContent", "OutputHeaderLayout", "NoteBytes",
                       "DriverHeaderNoteRun", "DriverHeaderNoteInputs", "DriverHeaderNoteCommand",
                       "DriverHeaderNoteNames", "DriverHeaderNoteLayout", "DriverNoteCopy",
                       "DriverNoteCopyControl", "DriverNoteCopyProjection", "DriverNoteCopyPc",
                       "DriverNoteCopyCases"]:
            src = SRC / "aeneas" / f"{module}.lean"
            if src.exists():
                shutil.copyfile(src, out / src.name)
            lean(out, out, module, paths)


def main():
    fork, kept, base = [Path(x).resolve() for x in sys.argv[1:]]
    kept = kept / "elf"
    base.mkdir()
    tools = runner["tools"](fork)
    entries = runner["catalog"]("elf")[0]
    for checks in [True, False]:
        mode = runner["Mode"](checks, tools, base, kept / "reference")
        out = mode.out
        extract(mode, entries, out)
        target = Path(tools["cargo_target"] or base) / ("control-" + out.name)
        subprocess.run(["bash", "-c", CONTROL, "bash", fork, out, str(checks).lower(), target],
                       cwd=ROOT, check=True)
    verify(tools, kept, base)


if __name__ == "__main__":
    main()
