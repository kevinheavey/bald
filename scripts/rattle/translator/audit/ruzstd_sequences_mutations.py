"""Require both generated builds to reject each individual change."""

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
