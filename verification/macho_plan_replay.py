"""Replay the removed Mach-O layout cache at 35a51f4951 and its parent.

Run from a clone containing both revisions with python3 verification/macho_plan_replay.py.
Only the temporary proof crate contains historical code. No checkout or network is needed.
"""

from macho_replay import archived, verify

FIX = "35a51f4951b95492e8d2b94307ccfe89514115e4"
HARNESS = "reused_section_reports_its_fresh_size"


def extract(revision):
    # Keep the bodies unchanged. The serde derives are outside the slice:
    # transport is the identity on precisely the fields present in Section.
    core = archived(revision, "core")
    output = core[core.index("pub struct OutSec {"):core.index("impl OutSec {")]
    exact = core[core.index("pub fn exact_data("):]
    exact = exact[:exact.index("\n}") + 2]
    mask = next(line for line in archived(revision, "types").splitlines() if line.startswith("pub const SECTION_TYPE:"))
    saved = archived(revision, "layout", "reuse")
    saved = saved[saved.index("struct Section<"):saved.index("#[derive", saved.index("impl Section {"))]
    layout = archived(revision, "layout")
    begin = layout.index("if bald_macho_core::exact_data(")
    reserve = layout[begin:layout.index("os.size += reserve;", begin) + len("os.size += reserve;")]
    header = archived(revision, "commands").split("let sc = Section64 {", 1)[1]
    size = header.split("size: ", 1)[1].split(",", 1)[0]
    return f"""
mod bald_macho_types {{ {mask} }}
mod bald_macho_core {{ use super::bald_macho_types; {exact} }}
{output}
{saved}
fn reserve_room(os: &mut OutSec, reserve: u64) {{ {reserve} }}
fn reported(os: &OutSec) -> u64 {{ {size} }}
"""


if __name__ == "__main__":
    verify(__file__, FIX, extract, HARNESS, "visible == expected", 5)
