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


# Each table can commit or fail separately before the bit reader starts.
TABLES = [
    ("    4, 3, 2, 2, 2,",
     "    3, 4, 2, 2, 2,",
     ("|                     grind (default_tactic)\n",) +
      ("let tied : fixed.deref.result.now ≡ ll_dist",) * 6),
    ("    1, 1, 1, 1, 1, 1, 2, 2, 2, 1,",
     "    1, 1, 1, 1, 1, 2, 1, 2, 2, 1,",
     ("|                     grind (default_tactic)\n",) +
      ("let tied : fixed.deref-in-Predefined.result.now ≡ of_dist",) * 3),
    ("    1, 4, 3, 2, 2, 2, 2,",
     "    1, 3, 4, 2, 2, 2, 2,",
     "|                     grind (default_tactic)\n"),
    ("const LL_DEFAULT_ACC_LOG: u8 = 6;",
     "const LL_DEFAULT_ACC_LOG: u8 = 5;",
     ("grind only (norm, bad)",) +
      ("let built = fixed.build_from_probabilities.ensures.table (grind (default_tactic)) norm in",) * 7 +
      ("goal build_from_probabilities-ends,",)),
    ("if of_source[0] > MAX_OFFSET_CODE {\n                return Err(DecodeSequenceError::MissingByteForRleMlTable);",
     "if of_source[0] > MAX_OFFSET_CODE {\n                return Err(DecodeSequenceError::MissingByteForRleOfTable);",
     "|         grind (default_tactic) in\n"),
    ("scratch.ml_rle = Some(ml_source[0]);",
     "scratch.ml_rle = Some(0);",
     "|                 grind (default_tactic)\n"),
    ('vprintln!("Repeat of table");',
     'vprintln!("Repeat of table"); scratch.of_rle = None;',
     ("| inr repeat ↦ grind (default_tactic)",) * 4),
    ("let ml_source = &source[bytes_read..];",
     "let ml_source = &source[0..];",
     ("|             grind (default_tactic)\n",
      "grind only (ml_ok, k.ml_mode.ensures, k.end-scratch, k.checked_subslice-ml_source.ensures, success, default_tactic)) in",
      "let why : SeqTableError (drop b xs) t.match_lengths 9 cause = grind (default_tactic) in",
      "|         grind (default_tactic) in\n")),
    ("scratch.offsets.build_decoder(of_source, OF_MAX_LOG)?",
     "scratch.offsets.build_decoder(of_source, LL_MAX_LOG)?",
     ("|             grind (default_tactic)\n",) +
      ("let why : SeqTableError (drop a xs) t.offsets 8 cause = grind (default_tactic) in",) +
      ("| inl load ↦ grind (default_tactic)",) * 3),
    ("scratch.ll_rle = Some(source[0]);",
     "scratch.ll_rle = Some(0);",
     ("|                 grind (default_tactic)\n",) +
      ("| inl run ↦ grind (default_tactic, get_elem?-eq-get_or)",) * 6),
    ("Ok(bytes_read)",
     "Ok(bytes_read & 1)",
     "grind only (ml_ok, k.ml_mode.ensures, k.end-scratch, k.checked_subslice-ml_source.ensures, success, default_tactic)) in"),
]

# Verify both the marker itself and the decision to use mixed tables.
MARKER = [
    ("let bit_stream = &source[bytes_read..];",
     "let bit_stream = &source[0..];",
     ("let marker : SeqMarker (drop n k.args.source.now) b = grind (default_tactic) in",) * 2 +
      ("goal returns-then-skipped_bits-gt8-clause-failed,",)),
    ("let val = br.get_bits(1);",
     "let val = br.get_bits(2);",
     ("let marker : SeqMarker (drop n k.args.source.now) b = grind (default_tactic) in",) * 2 +
      ("goal loop-val-preserved,",)),
    ("if val == 1 || skipped_bits > 8 {",
     "if val == 0 || skipped_bits > 8 {",
     ("let marker : SeqMarker (drop n k.args.source.now) b = grind (default_tactic) in",) * 2 +
      ("goal loop-val-preserved,",)),
    ("if val == 1 || skipped_bits > 8 {",
     "if val == 1 || skipped_bits > 7 {",
     ("let marker : SeqMarker (drop n k.args.source.now) b = grind (default_tactic) in",) * 2 +
      ("goal decode_sequences_with_rle-ends,",)),
    ("if skipped_bits > 8 {", "if skipped_bits > 7 {", "goal returns-then-skipped_bits-gt7-clause-failed,"),
    ("ExtraPadding { skipped_bits }",
     "ExtraPadding { skipped_bits: 8 }",
     "goal returns-then-skipped_bits-gt8-clause-failed,"),
    ("if scratch.ll_rle.is_some() ||",
     "if scratch.of_rle.is_some() ||",
     ("let unchanged : all_tables t ≡ t = grind (default_tactic) in",) * 2 +
      ("goal decode_sequences_without_rle-ends,",)),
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
