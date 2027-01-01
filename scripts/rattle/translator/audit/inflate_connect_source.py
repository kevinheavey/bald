"""Place the table and lookup contracts in one decoder library."""
from pathlib import Path

import inflate_builder_source as builder
from section_source import once

CASE = Path(__file__).with_name("inflate_connect")


def join(library, folder, name, extra):
    """Put both contracts and their proofs in the decoder's original namespace."""
    relative = Path(folder) / (name + ".antt")
    dest = library / relative
    before = dest.read_text()
    fragment = (builder.MODULE / relative).read_text().replace("Rattle.inflate_tables.", "Rattle.inflate_bits.")
    if folder == "specs":
        if before.count(builder.lookup_contract()) != 1:
            raise ValueError("review decoder lookup contract")
        fragment = once(fragment, "-- Decoder lookup contract", "")
        fragment = once(fragment, "use Rattle.inflate_bits.types as types\n", "")
        fragment = fragment.replace("types.", "payload_types.")
    else:
        # The existing proof module provides the same parameter and tactic.
        head = "".join(fragment.splitlines(keepends=True)[:3])
        if not before.startswith(head):
            raise ValueError(("review module header", relative))
        fragment = fragment[len(head):]
    imports, terms = fragment.split("\n\n", 1)
    header, definitions = before.split("\n\n", 1)
    body = "\n".join([definitions, terms, (CASE / (extra + ".antt.in")).read_text()])
    dest.write_text(header + "\n" + imports + "\n\n" + body)


def install(library):
    builder.annotate(library)
    join(library, "specs", "Lib", "Spec")
    join(library, "proofs", "Invariants", "Invariants")
    join(library, "proofs", "Lib", "Proof")
    path = library / "src/lib.rt"
    body = path.read_text()
    start = body.index("fn make_table(")
    end = body.index("// One visit to Len", start)
    code = body[start:end]
    old = "fn make_table(lens: &[u16], dist: bool) -> (Vec<Code>, u8) {"
    code = once(code, old, (CASE / "Build.rt").read_text())
    code = once(code, "return if dist { (DISTFIX.to_vec(), 5) } else { (LENFIX.to_vec(), 9) };",
                """let (codes, root) = if dist { (DISTFIX.to_vec(), 5) } else { (LENFIX.to_vec(), 9) };
        assert!(usable(&codes, root as usize, dist));
        return (codes, root);""")
    code = once(code, "    let mut work = [0; 288];", """    check_widths(lens, dist);
    let mut work = [0; 288];""")
    text = body[:start] + code + body[end:]
    for table, width, distance in (("len", "lw", "false"), ("dist", "dw", "true")):
        text = once(text, f"    assert!(usable({table}, {width} as usize, {distance}));\n", "")
    path.write_text(text)
