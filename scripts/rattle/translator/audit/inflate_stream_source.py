"""Join the payload dispatcher, live circular window and packed Adler calculation."""
from pathlib import Path
from textwrap import indent

import inflate_resume_source as resume
import inflate_window_source as window
from section_source import once
from shard_release import section

CASE = resume.CASE
ASSETS = Path(__file__).with_name("inflate_stream")


def validate(src):
    resume.validate(src)
    window.validate(src)


def additions():
    data = resume.additions()
    code = data["inflate.rs"]
    dispatch = section(code, "        let rc = match s.dispatch()", "        let filled = s.writer.len();")
    before = code[:code.index("    let mut state = Status::default();")]
    driver = (ASSETS / "Control.rs.in").read_text()
    data["inflate.rs"] = before + once(driver, "DISPATCH\n", indent(dispatch, "    "))
    data["inflate/window.rs"] += """
impl Window<'_> {
    pub(super) fn physical(&self) -> &[u8] {
        self.buf.as_slice()
    }
}
"""
    return data


def stage(root, src, label):
    from inflate_check import library

    resume.stage(root, src)
    window.checksum(root, src, label)
    library(root, window.CASE, window.library(src), ("adler",))
    bits = root / "inflate_bits"
    build = bits / "BUILD.bazel"
    build.write_text(once(build.read_text(), 'deps=["//library/std",',
                          f'deps=["//library/std", "//{root.name}/inflate_window",'))
    install(bits)


def install(bits):
    path = bits / "src/lib.rt"
    text = path.read_text()
    loop = section(text, "    let mut state = Status::default();", "\n}\n") + "\n}\n"
    text = once(text, loop, (ASSETS / "Loop.rs.in").read_text())
    path.write_text(text + "\n" + (ASSETS / "Roll.rt").read_text())
    terms = bits / "specs/Lib.antt"
    terms.write_text("pub from Rattle.inflate_window.specs use State as WindowReady, Move as Moved, "
                     "History as Retained, Spare, digest\n" + terms.read_text())
