"""Require both generated builds to reject each individual change."""
from section_source import once

MUTATIONS = [
    # Mode byte and code selection.
    ("0 => ModeType::Predefined,", "0 => ModeType::Repeat,", "goal returns,"),
    ("Self::decode_mode(self.0 >> 6)", "Self::decode_mode(self.0 >> 7)", "goal returns,"),
    ("Self::decode_mode((self.0 >> 4) & 0x3)",
     "Self::decode_mode((self.0 >> 3) & 0x3)",
     "grind (bit_and-two-pow-sub-one 2 (k.args.self.field-0 / 16), default_tactic)"),
    ("Self::decode_mode((self.0 >> 2) & 0x3)",
     "Self::decode_mode((self.0 >> 1) & 0x3)",
     "grind (bit_and-two-pow-sub-one 2 (k.args.self.field-0 / 4), default_tactic)"),
    # Empty and short headers, zero counts and reuse.
    ("num_sequences: 0,", "num_sequences: 1,", "goal returns,"),
    ("need_at_least: 1,", "need_at_least: 2,", "goal returns-then-is_empty-clause-short,"),
    ("self.num_sequences = 0;",
     "self.num_sequences = 0; self.modes = None;",
     "| inl empty ↦ grind (default_tactic)"),
    ("self.modes = Some(CompressionModes(source[1]));",
     "self.modes = Some(CompressionModes(source[0]));",
     "| inl small ↦ grind (default_tactic)"),
    # Two- and three-byte counts and mode offsets.
    ("u32::from(source[0]) - 128",
     "u32::from(source[0]) - 127",
     ("grind (default_tactic, third)", "goal returns-then-len-lt3-clause-short,")),
    ("need_at_least: 3,", "need_at_least: 4,", "goal returns-then-len-lt3-clause-short,"),
    ("self.modes = Some(CompressionModes(source[2]));",
     "self.modes = Some(CompressionModes(source[1]));",
     "grind (default_tactic, third)"),
    ("(u32::from(source[2]) << 8) + 0x7F00",
     "(u32::from(source[2]) << 8) + 0x7E00",
     "|             grind (default_tactic)\n"),
    ("bytes_read += 4;", "bytes_read += 3;", "|             grind (default_tactic)\n"),
]

# Check boundaries around the gaps in extra-bit widths in each table.
ROWS = [
    ("24 => (48, 4),", "24 => (47, 4),", "goal returns,"),
    ("35 => (65536, 16),", "35 => (65536, 15),", "goal returns,"),
    ("0..=31 => (u32::from(code) + 3, 0),", "0..=31 => (u32::from(code) + 2, 0),", "goal returns,"),
    ("43 => (131, 7),", "43 => (131, 6),", "goal returns,"),
]


MIXED = "decode_sequences_with_rle"
PURE = "decode_sequences_without_rle"


def within(code, name, old, new):
    """Restrict a change to the selected body, after any contracts."""
    start = code.index("\n{\n", code.index(f"fn {name}(")) + 3
    end = code.index("\n}", start)
    body = code[start:end]
    once(body, old, new)
    if code.count(old) == 1:
        return old, new
    first = start + body.index(old)
    # The common updates also appear verbatim in the other loop. Use
    # the nearest surrounding lines that uniquely select this site.
    a, b = first, first + len(old)
    while code.count(code[a:b]) > 1:
        a = code.rfind("\n", 0, max(0, a - 1)) + 1
        after = code.find("\n", b + 1)
        b = len(code) if after < 0 else after
    return code[a:b], once(code[a:b], old, new)


LOOPS = [
    (PURE, "    of_dec.init_state(br)?;\n    ml_dec.init_state(br)?;",
     "    ml_dec.init_state(br)?;\n    of_dec.init_state(br)?;",
     ("grind (default_tactic, get_elem?-eq-get_or) in",
      "|     grind (default_tactic)\n",
      "goal returns-in_err-init_state-2-clause-failed,")),
    (MIXED, "let mut ll_dec = FSEDecoder::new(&scratch.literal_lengths);",
     "let mut ll_dec = FSEDecoder::new(&scratch.offsets);",
     ("grind (default_tactic, get_elem?-eq-get_or) in",
      "|     grind (default_tactic)\n",
      "goal init_state-ends,")),
    (MIXED, "if scratch.of_rle.is_none() {\n        of_dec.init_state(br)?;",
     "if scratch.ml_rle.is_none() {\n        of_dec.init_state(br)?;",
     ("grind (default_tactic, get_elem?-eq-get_or) in",
      "|     grind (default_tactic)\n",
      "goal init_state-then-is_none-ends,")),
    (PURE, "br.get_bits_triple(of_code, ml_num_bits, ll_num_bits)",
     "br.get_bits_triple(of_code, ll_num_bits, ml_num_bits)",
     ("grind (default_tactic, limit o 31 (grind (default_tactic))) in",) * 2),
    (MIXED, "            ll_rle\n",
     "            0\n",
     ("grind (default_tactic) in",) * 2),
    (PURE, "of: offset,",
     "of: 1,",
     ("grind (default_tactic, limit o 31 (grind (default_tactic))) in",) * 2),
    (MIXED, "ll: ll_value + ll_add as u32,",
     "ll: ll_value + 0,",
     ("grind (default_tactic, limit o 31 (grind (default_tactic))) in",) * 2),
    (PURE, "ml: ml_value + ml_add as u32,",
     "ml: ml_value + 0,",
     ("grind (default_tactic, limit o 31 (grind (default_tactic))) in",) * 2),
    (PURE, "            ml_dec.update_state(br);\n            of_dec.update_state(br);",
     "            of_dec.update_state(br);\n            ml_dec.update_state(br);",
     ("grind (default_tactic) in",) * 2),
    (MIXED, "if scratch.ml_rle.is_none() {\n                ml_dec.update_state(br);",
     "if scratch.ll_rle.is_none() {\n                ml_dec.update_state(br);",
     ("grind (default_tactic) in",
      "grind (default_tactic) steps 6800000",
      "grind (default_tactic) in",
      "grind (default_tactic) steps 6800000",
      "goal update_state-then-is_none-ends,")),
    (PURE, "return Err(DecodeSequenceError::NotEnoughBytesForNumSequences);",
     "return Err(DecodeSequenceError::ZeroOffset);",
     "grind (default_tactic) steps 6800000"),
    (MIXED, "bits_remaining: br.bits_remaining(),",
     "bits_remaining: 1,",
     "goal returns-clause-failed,"),
]


def loop_changes(path):
    code = path.read_text()
    return [(*within(code, name, old, new), reason) for name, old, new, reason in LOOPS]
