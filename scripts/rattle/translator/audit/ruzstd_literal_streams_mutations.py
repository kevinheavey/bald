"""Require both generated builds to reject each individual change."""

# Seven branches use the same table proof and exact suffix.
SUFFIX = "let view : xs ≡ drop offset (take n src) = grind (default_tactic) in"
BUILT = "let ready = built.build_decoder.ensures.decoded (grind (default_tactic))"
JUMPS = (("let end : k.jump3.result ≡ jump_end xs = grind (default_tactic) in",) * 3
         + ("let end : four.jump3.result ≡ jump_end xs = grind (default_tactic) in",) * 2)
SPLIT = ("grind (default_tactic, lengths) in",) * 4

MUTATIONS = [
    # Raw and RLE appends and consumption.
    ("target.extend(&source[0..section.regenerated_size as usize]);",
     "target.extend(&source[0..0]);",
     "|         grind (default_tactic)\n"),
    ("Ok(section.regenerated_size)", "Ok(0)", "|         grind (default_tactic)\n"),
    ("target.len() + section.regenerated_size as usize, source[0]",
     "target.len() + section.regenerated_size as usize, 0",
     "grind (default_tactic, take_of_length-le)"),
    ("target.resize(target.len() +", "target.resize(0 +", "grind (default_tactic, take_of_length-le)"),
    ("Ok(1)", "Ok(0)", "grind (default_tactic, take_of_length-le)"),
    # Missing fields and the exact prefix with and without a table.
    ("section.compressed_size.ok_or(err::MissingCompressedSize)",
     "section.compressed_size.ok_or(err::MissingNumStreams)",
     "|     grind (default_tactic)\n"),
    ("section.num_streams.ok_or(err::MissingNumStreams)",
     "section.num_streams.ok_or(err::MissingCompressedSize)",
     "|     grind (default_tactic)\n"),
    ("let source = &source[0..compressed_size];",
     "let source = &source[0..source.len()];",
     ("let bound : length x.now < 2 ^ 18 = grind (progress.2, lengths, default_tactic) in",
      "|     grind (default_tactic)\n",
      "|     grind (default_tactic)\n",
      "let issue : TreeError (take n src) old t error = grind (default_tactic) in",
      *((BUILT, SUFFIX) * 7),
      "goal build_decoder-ends,")),
    ("return Err(err::UninitializedHuffmanTable);",
     "return Err(err::MissingNumStreams);",
     "|     grind (default_tactic)\n"),
    ("let source = &source[bytes_read as usize..];",
     "let source = &source[0..];",
     (SUFFIX,) * 7 + ("goal returns-clause-complete,",)),
    # Jump lengths, bounds, diagnostic and stream splits.
    ("got: source.len() });",
     "got: 0 });",
     "let issue : StreamError t xs out p out e = grind (default_tactic, jump_problem) in"),
    ("((source[1] as usize) << 8);",
     "((source[1] as usize) << 7);",
     JUMPS),
    ("jump1 + source[2] as usize",
     "jump1 + source[0] as usize",
     JUMPS),
    ("jump2 + source[4] as usize",
     "jump2 + source[2] as usize",
     JUMPS),
    ("needed: jump3,",
     "needed: jump2,",
     "let issue : StreamError t xs out p out e = grind (default_tactic, jump_problem) in"),
    ("let stream3 = &source[jump2..jump3];",
     "let stream3 = &source[jump1..jump3];",
     SPLIT),
    ("let stream4 = &source[jump3..];",
     "let stream4 = &source[jump2..];",
     SPLIT),
    # Four streams, overread check and diagnostic.
    ("\n                return Err(DecompressLiteralsError::ExtraPadding { skipped_bits });",
     "\n                return Err(DecompressLiteralsError::ExtraPadding { skipped_bits: 8 });",
     ("let issue : StreamError t xs out p prior e = group_failed prior prior j e grind split grind "
      "(grind (default_tactic)) (grind (default_tactic)) in")),
    ("                target.push(decoder.decode_symbol());",
     "                target.push(0);",
     "grind (pre.1.3 a, default_tactic)"),
    ("if br.bits_remaining() != -(scratch.table.max_num_bits as isize)",
     "if br.bits_remaining() > -(scratch.table.max_num_bits as isize)",
     "(k.loop-br.decoder.state, grind (default_tactic)) in"),
    ("read_til: br.bits_remaining(),",
     "read_til: 0,",
     ("let issue : StreamError t xs out p final e = group_failed prior final j e grind split grind "
      "(grind (default_tactic)) (grind (default_tactic)) in")),
    # Single stream and the final count check.
    ("\n            return Err(DecompressLiteralsError::ExtraPadding { skipped_bits });",
     "\n            return Err(DecompressLiteralsError::ExtraPadding { skipped_bits: 8 });",
     "let issue : StreamError t xs out p out e = grind (default_tactic, problem) in"),
    ("\n            target.push(decoder.decode_symbol());",
     "\n            target.push(1);",
     "grind (pre.1.3 a, default_tactic)"),
    ("bytes_read += source.len() as u32;\n    }\n",
     "bytes_read += 0;\n    }\n",
     "goal returns-clause-complete,"),
    ("if target.len() != section.regenerated_size as usize",
     "if target.len() < section.regenerated_size as usize",
     "goal returns-clause-complete,"),
    ("decoded: target.len(),", "decoded: 0,", "|     grind (default_tactic)\n"),
]
