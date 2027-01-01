"""Extract the active check, length and leave paths for initialized zlib streams."""
from hashlib import sha256
from pathlib import Path
from textwrap import dedent, indent

from adler_vector_source import merge
import inflate_bits_source as bits
import inflate_check
import inflate_match_source as match
import inflate_window_source as window
import inflate_writer_source as writer
from section_source import once
from shard_release import section

CASE = Path(__file__).with_name("inflate_trailer")
TRANSLATED = "21788e88ba190c5585dcf058cef725ba0465897cb196069e93f27a6204592ce8"


def validate(src):
    # release.inputs checks that the three target_feature attributes are
    # the only differences between the control and generated inflate.rs.
    if sha256((src / "inflate.rs").read_bytes()).hexdigest() != TRANSLATED:
        match.validate(src)


def additions():
    return {"inflate.rs": (CASE / "raw.rs").read_text(), "stable.rs": (CASE / "public.rs").read_text()}


def check(raw):
    # Keep the body of the macro, with the identity inflate_leave inlined.
    # The current mode on the early return is already Check.
    need = dedent(section(raw, "                match $self.bit_reader.need_bits($n) {", "\n            };"))
    need = once(need, "$self.bit_reader.need_bits($n)", "self.bit_reader.need_bits(32)")
    need = once(need, "        self.mode = mode;\n", "")
    need = once(need, "$self.inflate_leave(return_code)", "return_code")
    mode = section(raw, "                    Mode::Check => {", "                    Mode::Len_ => {")
    # Validation is active (wrap == 5) and gzip_flags == 0. Select the
    # zlib arms, retaining the original order of all mutations.
    code = dedent(mode[mode.index("                            need_bits!"):mode.index("\n                        }\n")])
    code = once(code, "need_bits!(self, 32);", need)
    skip = section(code, "if self.wrap & 4 != 0 {", "let given_checksum =")
    take = section(skip, "self.checksum = adler32(", "\n")
    code = once(code, skip, take + "\n")
    branch = section(code, "if self.gzip_flags != 0 {", ";")
    code = once(code, branch, section(branch, "zswap32(", "\n"))
    code = once(code, "self.wrap & 4 != 0 && ", "")
    code = once(code, "mode = Mode::Bad;", "self.mode = Mode::Bad;")
    code = once(code, "break 'label self.bad(", "return self.bad(")
    # Mode::Length only reads a length when gzip_flags != 0.
    length = section(raw, "                    Mode::Length => {", "\n                    }")
    done = dedent(length[length.index("                        mode = Mode::Done;"):])
    done = once(done, "mode = Mode::Done;", "self.mode = Mode::Done;")
    done = once(done, "break 'label ReturnCode::StreamEnd;", "ReturnCode::StreamEnd")
    return "{\n" + indent(code + "\n" + done, "    ") + "\n}"


def state(raw):
    bad = section(raw, "        self.error_message = Some(msg);", "\n    }")
    bad = once(bad, "self.inflate_leave(ReturnCode::DataError)", "ReturnCode::DataError")
    swap = section(raw, "    u32::from_be(q.to_le())", "\n}")
    code = (CASE / "State.rt.in").read_text()
    code = once(code, "    SWAP", swap)
    code = once(code, "    BAD", "    {\n" + bad + "\n    }")
    return once(code, "    CHECK", indent(check(raw), "    "))


def leave(raw):
    # next_* are indexes into the active slices. The message is observed
    # through State, without converting the NUL-terminated string to a C pointer.
    code = section(raw, "    let err = state.dispatch();", "\n}\n\nfn syncsearch")
    code = once(code, "state.dispatch()", "state.check()")
    code = once(code, "state.bit_reader.as_ptr() as usize - stream.next_in as usize", "state.bit_reader.ptr")
    code = once(code, "in_read as z_size", "in_read as u64")
    code = once(code, "state.bit_reader.as_ptr() as *mut u8", "state.bit_reader.ptr")
    code = once(code, "state.writer.next_out() as *mut u8", "state.writer.len()")
    code = once(code, "state.checksum as z_checksum", "state.checksum as u32")
    # The first disjunct is always true for the initialized window.
    code = once(code, section(code, "    let valid_mode =", "        state.window.extend("),
                "    if window.size() != 0 {\n")
    code = once(code, "state.window.extend(", "window.extend(")
    code = once(code, "            state.gzip_flags,\n            update_checksum,", "            true,")
    code = once(code, "            &mut state.crc_fold,\n", "")
    code = once(code, section(code, "    if let Some(msg)", "    stream.data_type"), "")
    # decoding_state has IS_LAST_BLOCK set and no Type, Len_ or CopyBlock bit.
    code = once(code, "state.decoding_state()", "(state.bit_reader.bits_in_buffer() as i32 | 64) as u32")
    # Pattern matches give the total enum tests directly.
    code = once(code, "flush == InflateFlush::Finish", "matches!(flush, InflateFlush::Finish)")
    code = once(code, "err == ReturnCode::Ok", "matches!(err, ReturnCode::Ok)")
    return (CASE / "Stream.rt.in").read_text() + "{\n" + code + "\n}\n"


def trailer(src):
    raw = match.validate(src)
    lib = (src / "lib.rs").read_text()
    start = lib.index("pub enum InflateFlush {")
    flush = lib[lib.rindex("#[derive", 0, start):lib.index("\n}", start) + 2]
    return state(raw) + "\n" + flush + "\n\n" + leave(raw) + "\n" + (CASE / "Call.rt").read_text()


def extra(folder, stem):
    text = merge((bits.CASE / folder / "Lib.antt").read_text(), CASE / (stem + ".antt.in"))
    if folder == "proofs":
        original = (window.CASE / "proofs/Lib.antt").read_text()
        text = once(text, "COMPOSITION", section(original, "append_sums :", "pub impl-Window-").strip())
    return text


def stage(root, src, label):
    # Reuse the previous reader, writer, circular history and packed
    # Adler proofs without new axioms at their boundaries.
    window.checksum(root, src, label)
    inflate_check.library(root, writer.CASE, match.indexed_writer(src))
    inflate_check.library(root, window.CASE, window.library(src), ("adler",))
    libraries = ("inflate_writer", "inflate_window")
    target = inflate_check.library(root, bits.CASE, bits.library(src) + "\n" + trailer(src), (*libraries, "adler"))
    for folder, stem in (("specs", "Spec"), ("proofs", "Proof")):
        (target.parent.parent / folder / "Lib.antt").write_text(extra(folder, stem))
    inflate_check.client(root, "check", CASE / "checked.rs", (*libraries, "inflate_bits"), CASE / "driver")
    return target
