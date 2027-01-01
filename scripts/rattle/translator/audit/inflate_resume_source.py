"""Resume the actual dispatcher after both input and output interruptions."""
from pathlib import Path

import inflate_connect_source as connect
import inflate_continue_source as entry
from section_source import once

CASE = entry.CASE
ASSETS = Path(__file__).with_name("inflate_resume")


def validate(src):
    entry.validate(src)


def sessions(code):
    # An unfinished Huffman leaf may retain up to fourteen bits. A
    # fresh call is always primed with fewer than one byte.
    code = once(code, "    assert!(initial < 8);", "    assert!(initial < 15);")
    prefix = """    let mut state = Status::default();
    let mut bits = 0u8;
    let mut hold = 0u64;
    while !src.is_empty() {
        let first = payload_word(&mut src);
        let job = next_job(&mut src);
        if first == 1 {
            assert!(job.initial < 8);
            state = Status::default();
        } else {
            assert_eq!(first, 0);
            assert_eq!(state.rc, 1);
            assert_eq!(job.initial, bits);
            assert_eq!(job.hold, hold);
        }"""
    return once(code, "    while !src.is_empty() {\n        let job = next_job(&mut src);", prefix)


def additions():
    additions = entry.additions()
    code = sessions(additions["inflate.rs"])
    code = once(code, "        s.mode = Mode::Len;", """        s.mode = match state.mode {
            0 => Mode::Len,
            3 => Mode::Lit,
            4 => Mode::LenExt,
            5 => Mode::Dist,
            6 => Mode::DistExt,
            7 => Mode::Match,
            _ => panic!("not a resume point"),
        };
        s.length = state.length;
        s.offset = state.offset;
        s.was = state.was;
        s.extra = state.extra;
        s.back = state.back;
        // Stop at the end of this block, with the real return code.
        s.flush = InflateFlush::Block;""")
    start = code.index("        let rc = match s.len_and_friends()")
    stop = code.index("        let mode =", start)
    call = """        let rc = match s.dispatch() {
            ReturnCode::Ok => 1,
            ReturnCode::DataError => 2,
            _ => panic!("unexpected dispatch result"),
        };
"""
    code = code[:start] + call + code[stop:]
    additions["inflate.rs"] = once(code, "        assert_eq!(area.as_slice(), job.window);", """        state = t;
        bits = s.bit_reader.bits_in_buffer();
        hold = s.bit_reader.hold();
        assert_eq!(area.as_slice(), job.window);""")
    return additions


def prepare(library):
    entry.prepare(library)
    path = library / "src/lib.rt"
    code = sessions(path.read_text())
    start = code.index("        assert!(job.initial < 8);", code.index("let mut r = BitReader::new(job.input);"))
    stop = code.index("        let size = job.size;", start)
    code = code[:start] + "        assert!(job.initial < 15);\n        r.prime(job.initial, job.hold);\n" + code[stop:]
    code = once(code, "let t = dispatch(&mut r, len, lw, dist, dw, &mut w, job.window, size, next, have, seed);",
                "check_resume(r, len, lw, dist, dw, &state);\n        let t = resume(&mut r, len, lw, dist, dw, &mut w, job.window, size, next, have, state);")
    code = once(code, "        record_writer(out, &job, w.filled, &w.buf);", """        record_writer(out, &job, w.filled, &w.buf);
        state = t;
        bits = r.bits_in_buffer();
        hold = r.hold();""")
    path.write_text(code + "\n" + (ASSETS / "Resume.rt").read_text())
    for name, p in (("Spec", "specs/Lib"), ("Proof", "proofs/Lib")):
        path = library / (p + ".antt")
        path.write_text(entry.payload.merge(path.read_text(), ASSETS / (name + ".antt.in")))


def stage(root, src):
    entry.payload.stage(root, src)
    prepare(root / "inflate_bits")
    connect.install(root / "inflate_bits")
