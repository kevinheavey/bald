import DynRust

/-! Normal-edge MIR dictionary for bald-input-cache-format::load on Unix.
Run with lean --run DriverCacheLoadExtract.lean FORMAT.mir OUT.lean on
each profile from verification/proof_mir.py. DynRust reads block labels.
The trusted lowering fuses Result::ok, Option Try, residuals and normal
drops into the corresponding match. Every normal block is matched,
including the drop flags and return edges. The post-header guards and
unprojected fields are a single opaque cut at bb21. Only the retained
slice, range and copied fields are projected across that cut.
No proof of MIR parsing, aliasing, unwinding or OS behavior. -/
open Relr.Dynamic.Rust
namespace LinkReference.Equivalence.DriverCacheLoad.Extract

private def signature := "fn load(_1: &LinkStorage, _2: &Path) -> Option<Loaded<'_>>"
private def impl := "fn <impl at crates/bald-input-cache-format/src/lib.rs:166:1: 166:17>::"

/-- Block number, exact instructions with successor operands, emitted step.
Empty steps are consumed by fusion or the opaque cut. -/
private def blocks : List (Nat × String × String) := [
  (0, "_101 = const false; _102 = const false; _6 = File::open::<&Path>(copy _2) -> [return: bb1, unwind continue]",
    "match io.openFile path with | .error _ => ok none | .ok file =>"),
  (1, "_5 = Result::<File, std::io::Error>::ok(move _6) -> [return: bb2, unwind continue]", ""),
  (2, "_4 = <Option<File> as Try>::branch(move _5) -> [return: bb3, unwind continue]", ""),
  (3, "_7 = discriminant(_4); switchInt(move _7) -> [0: bb5, 1: bb6, otherwise: bb4]", ""),
  (4, "unreachable", ""),
  (5, "_8 = move ((_4 as Continue).0: std::fs::File); _3 = move _8; _13 = &_3; _12 = Mmap::map::<&File>(move _13) -> [return: bb7, unwind: bb65]",
    "match io.mmap file with | .error _ => ok none | .ok mapping =>"),
  (6, "_0 = <Option<Loaded<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> [return: bb63, unwind continue]", ""),
  (7, "_11 = Result::<Mmap, std::io::Error>::ok(move _12) -> [return: bb8, unwind: bb65]", ""),
  (8, "_10 = <Option<Mmap> as Try>::branch(move _11) -> [return: bb9, unwind: bb65]", ""),
  (9, "_14 = discriminant(_10); switchInt(move _14) -> [0: bb10, 1: bb11, otherwise: bb4]", ""),
  (10, "_15 = move ((_10 as Continue).0: memmap2::Mmap); _101 = const true; _9 = move _15; _20 = &_3; _19 = " ++
    "File::metadata(move _20) -> [return: bb12, unwind: bb71]",
    "match io.metadata file with | .error _ => ok none | .ok metadata =>"),
  (11, "_0 = <Option<Loaded<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> [return: bb72, unwind: bb65]", ""),
  (12, "_18 = Result::<Metadata, std::io::Error>::ok(move _19) -> [return: bb13, unwind: bb71]", ""),
  (13, "_17 = <Option<Metadata> as Try>::branch(move _18) -> [return: bb14, unwind: bb71]", ""),
  (14, "_21 = discriminant(_17); switchInt(move _21) -> [0: bb15, 1: bb16, otherwise: bb4]", ""),
  (15, "_22 = move ((_17 as Continue).0: std::fs::Metadata); _16 = move _22; _24 = &_16; _23 = " ++
    "metadata_identity(copy _24) -> [return: bb17, unwind: bb71]",
    "let identity := io.identity metadata"),
  (16, "_0 = <Option<Loaded<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> [return: bb73, unwind: bb71]", ""),
  (17, "_26 = &_9; _25 = <Mmap as Deref>::deref(copy _26) -> [return: bb18, unwind: bb71]",
    "let data := io.view mapping"),
  (18, "_28 = CacheHeader::decode(copy _25) -> [return: bb19, unwind: bb71]",
    "decode (τ := τ) data >>= fun decoded =>\n  match decoded with | none => ok none | some header =>"),
  (19, "_27 = <Option<CacheHeader> as Try>::branch(move _28) -> [return: bb20, unwind: bb71]", ""),
  (20, "_29 = discriminant(_27); switchInt(move _29) -> [0: bb21, 1: bb22, otherwise: bb4]", ""),
  (21, "_30 = copy ((_27 as Continue).0: CacheHeader); _33 = CacheHeader::decode_name_hash_keys(copy _25) -> [return: bb23, unwind: bb71]",
    "match suffix storage mapping data header with | none => ok none | some fields =>"),
  (22, "_0 = <Option<Loaded<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> [return: bb74, unwind: bb71]", ""),
  (23, "_32 = <Option<[u64; 1026]> as Try>::branch(move _33) -> [return: bb24, unwind: bb71]", ""),
  (24, "_34 = discriminant(_32); switchInt(move _34) -> [0: bb25, 1: bb26, otherwise: bb4]", ""),
  (25, "_35 = copy ((_32 as Continue).0: [u64; 1026]); _31 = copy _35; _38 = <LinkStorage as " ++
    "Deref>::deref(copy _1) -> [return: bb27, unwind: bb71]", ""),
  (26, "_0 = <Option<Loaded<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> [return: bb75, unwind: bb71]", ""),
  (27, "_37 = bald_arena_core::StorageOwner::name_hash(copy _38) -> [return: bb28, unwind: bb71]", ""),
  (28, "_39 = &_31; _36 = NameHashContext::install(copy _37, copy _39) -> [return: bb29, unwind: bb71]", ""),
  (29, "switchInt(move _36) -> [0: bb31, otherwise: bb30]", ""),
  (30, "_40 = copy (_30.3: usize); _43 = <LinkStorage as Deref>::deref(copy _1) -> [return: bb32, unwind: bb71]", ""),
  (31, "_0 = Option::<Loaded<'_>>::None; goto -> bb61", ""),
  (32, "_101 = const false; _44 = move _9; _42 = bald_arena_core::StorageOwner::retain::<Mmap>(copy _43, move " ++
    "_44) -> [return: bb33, unwind: bb71]", ""),
  (33, "_41 = <Mmap as Deref>::deref(copy _42) -> [return: bb34, unwind: bb71]",
    "let retained := io.view mapping"),
  (34, "_46 = copy (_30.8: usize); _47 = copy (_30.9: usize); _45 = sealed_notes(copy _41, move _46, move _47) -> [return: bb35, unwind: bb71]", ""),
  (35, "_48 = valid_notes(copy _45) -> [return: bb36, unwind: bb71]", ""),
  (36, "switchInt(move _48) -> [0: bb38, otherwise: bb37]", ""),
  (37, "_49 = {closure@crates/bald-input-cache-format/src/lib.rs:850:15: 850:70} { data: copy _41 }; " ++
    "_52 = bald_input_cache_index::Index::<'_, " ++
    "EntryView<'_>>::decoded::<{closure@crates/bald-input-cache-format/src/lib.rs:850:15: 850:70}, " ++
    "{closure@crates/bald-input-cache-format/src/lib.rs:888:20: 888:49}>(copy _40, copy _49, const ZeroSized: " ++
    "{closure@crates/bald-input-cache-format/src/lib.rs:888:20: 888:49}) -> [return: bb39, unwind: bb71]", ""),
  (38, "_0 = Option::<Loaded<'_>>::None; goto -> bb61", ""),
  (39, "_51 = <Option<bald_input_cache_index::Index<'_, EntryView<'_>>> as Try>::branch(move _52) -> [return: bb40, unwind: bb71]", ""),
  (40, "_53 = discriminant(_51); switchInt(move _53) -> [0: bb41, 1: bb42, otherwise: bb4]", ""),
  (41, "_54 = move ((_51 as Continue).0: bald_input_cache_index::Index<'_, EntryView<'_>>); " ++
    "_102 = const true; " ++
    "_50 = move _54; " ++
    "_61 = copy (_30.3: usize); " ++
    "_60 = CacheHeader::data_offset(move _61) -> [return: bb43, unwind: bb69]",
    "CacheHeader.data_offset header.entry_count >>= fun offset =>\n  match offset with | none => ok none | some stop =>"),
  (42, "_0 = <Option<Loaded<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> [return: bb76, unwind: bb71]", ""),
  (43, "_59 = <Option<usize> as Try>::branch(move _60) -> [return: bb44, unwind: bb69]", ""),
  (44, "_62 = discriminant(_59); switchInt(move _62) -> [0: bb45, 1: bb46, otherwise: bb4]", ""),
  (45, "_63 = copy ((_59 as Continue).0: usize); " ++
    "_58 = std::ops::Range::<usize> { start: const ENTRIES_OFFSET, end: copy _63 }; " ++
    "_57 = bytemuck::core::slice::<impl [u8]>::get::<std::ops::Range<usize>>(copy _41, move _58) -> [return: bb47, unwind: bb69]",
    "ENTRIES_OFFSET >>= fun start =>\n  core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice " ++
    "Std.U8)\n    retained {start := start, «end» := stop} >>= fun range =>\n  match range with | none => ok none | some entries =>"),
  (46, "_0 = <Option<Loaded<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> [return: bb77, unwind: bb69]", ""),
  (47, "_56 = <Option<&[u8]> as Try>::branch(move _57) -> [return: bb48, unwind: bb69]", ""),
  (48, "_64 = discriminant(_56); switchInt(move _64) -> [0: bb49, 1: bb50, otherwise: bb4]", ""),
  (49, "_65 = copy ((_56 as Continue).0: &[u8]); " ++
    "_66 = copy ((_30.0: Generation).0: [u8; 16]); " ++
    "_67 = copy ((_30.1: CodeRoot).0: [u8; 16]); " ++
    "_68 = copy (_30.2: std::option::Option<std::num::NonZero<u128>>); " ++
    "_102 = const false; " ++
    "_69 = move _50; " ++
    "_71 = &_31; " ++
    "_70 = key_check::<1026>(copy _71) -> [return: bb51, unwind: bb64]", ""),
  (50, "_0 = <Option<Loaded<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> [return: bb78, unwind: bb69]", ""),
  (51, "_72 = copy (_30.4: u64); " ++
    "_73 = copy (_30.5: u64); " ++
    "_74 = copy (_30.6: recorded::StrictChurn); " ++
    "_77 = copy (_30.7: bald_cache_output_identity::CacheOutputIdentity); " ++
    "_76 = CacheOutputIdentity::identity(move _77) -> [return: bb52, unwind: bb64]", ""),
  (52, "_75 = copy (_76.0: u64); " ++
    "_80 = copy (_30.7: bald_cache_output_identity::CacheOutputIdentity); " ++
    "_79 = CacheOutputIdentity::identity(move _80) -> [return: bb53, unwind: bb64]", ""),
  (53, "_78 = copy (_79.1: u64); " ++
    "_83 = copy (_30.7: bald_cache_output_identity::CacheOutputIdentity); " ++
    "_82 = CacheOutputIdentity::identity(move _83) -> [return: bb54, unwind: bb64]", ""),
  (54, "_81 = copy (_82.2: u64); " ++
    "_86 = copy (_30.7: bald_cache_output_identity::CacheOutputIdentity); " ++
    "_85 = CacheOutputIdentity::identity(move _86) -> [return: bb55, unwind: bb64]", ""),
  (55, "_84 = copy (_85.3: u64); " ++
    "_88 = copy (_30.7: bald_cache_output_identity::CacheOutputIdentity); " ++
    "_87 = CacheOutputIdentity::ctime_ns(move _88) -> [return: bb56, unwind: bb64]", ""),
  (56, "_90 = copy (_30.7: bald_cache_output_identity::CacheOutputIdentity); _89 = " ++
    "CacheOutputIdentity::digest(move _90) -> [return: bb57, unwind: bb64]", ""),
  (57, "_92 = copy (_30.8: usize); " ++
    "_91 = NotesRegion::<'_> { notes: copy _45, notes_off: move _92 }; " ++
    "_94 = bytemuck::core::slice::<impl [u8]>::as_ptr(copy _41) -> [return: bb58, unwind: bb64]",
    "let base := io.address mapping"),
  (58, "_93 = move _94 as usize (PointerExposeProvenance); " ++
    "_95 = copy (_30.10: u64); " ++
    "_96 = copy (_30.11: u32); " ++
    "_97 = copy (_30.12: u8); " ++
    "_98 = copy (_30.13: bool); " ++
    "_99 = copy (_30.14: bool); " ++
    "_100 = copy (_30.15: bool); " ++
    "_55 = Loaded::<'_> { entries: copy _65, generation: move _66, code_root: move _67, elf_state: move _68, " ++
    "index: move _69, key_check: move _70, args_hash: move _72, rename_args_hash: move _73, strict_churn: move " ++
    "_74, out_size: move _75, out_mtime_ns: move _78, out_ino: move _81, out_dev: move _84, out_ctime_ns: move " ++
    "_87, out_digest: move _89, note_region: move _91, base: move _93, file: copy _23, bid_off: move _95, " ++
    "bid_len: move _96, bid_kind: move _97, incremental: move _98, recent_relink: move _99, size_relocations: move _100 }; " ++
    "_0 = Option::<Loaded<'_>>::Some(move _55); " ++
    "_102 = const false; " ++
    "_101 = const false; " ++
    "drop(_3) -> [return: bb63, unwind continue]",
    "ok (some { fields with\n    entries := entries, file := identity, base := base\n    generation := " ++
    "header.generation, code_root := header.code_root, elf_state := header.elf_state\n    args_hash := " ++
    "header.args_hash, rename_args_hash := header.rename_args_hash\n    bid_off := header.build_id_offset, " ++
    "bid_len := header.build_id_len, bid_kind := header.build_id_kind\n    incremental := header.incremental, " ++
    "recent_relink := header.recent_relink\n    size_relocations := header.size_relocations })"),
  (59, "drop(_50) -> [return: bb60, unwind: bb71]", ""),
  (60, "_102 = const false; goto -> bb61", ""),
  (61, "switchInt(copy _101) -> [0: bb62, otherwise: bb67]", ""),
  (62, "_101 = const false; drop(_3) -> [return: bb63, unwind continue]", ""),
  (63, "return", ""),
  (67, "drop(_9) -> [return: bb62, unwind: bb65]", ""),
  (72, "goto -> bb62", ""),
  (73, "goto -> bb61", ""),
  (74, "goto -> bb61", ""),
  (75, "goto -> bb61", ""),
  (76, "goto -> bb60", ""),
  (77, "goto -> bb59", ""),
  (78, "goto -> bb59", "")]

private def prelude :=
  "import DriverCacheLoadTypes\n" ++
  "open Aeneas Aeneas.Std Result\n" ++
  "namespace LinkReference.Equivalence.DriverCacheLoad\n" ++
  "open bald_input_cache_writer.bald_input_cache_format\n" ++
  "variable {τ : Type} [bald_input_cache_writer.Foreign τ] [bald_input_cache_writer.Calls τ]\n" ++
  "\n" ++
  "def decode (data : Slice Std.U8) : Result (Option Header) :=\n" ++
  "  CacheHeader.decode_prefix (σ := τ) data data.len\n" ++
  "\n" ++
  "variable {σ : Type} [bald_input_cache_store.Foreign σ]\n" ++
  "\n" ++
  "def load (io : OS) (storage : io.Storage) (path : String) (suffix : Suffix io σ) :\n" ++
  "    Result (Option (Record σ)) :=\n"

def lower (source : String) : Option String := do
  let wrapper ← extract source (impl ++ "decode(_1: &[u8]) -> Option<CacheHeader>")
  guard (wrapper == [["_2 = PtrMetadata(copy _1)",
    "_0 = CacheHeader::decode_prefix(copy _1, move _2) -> [return: bb1, unwind continue]"],["return"]])
  let prefixBody ← extract source (impl ++ "decode_prefix(_1: &[u8], _2: usize) -> Option<CacheHeader>")
  guard (prefixBody[0]? == some ["_4 = PtrMetadata(copy _1)",
    "_3 = Lt(move _4, const ENTRIES_OFFSET)", "switchInt(move _3) -> [0: bb1, otherwise: bb4]"])
  -- One additional arithmetic check in the checked translation.
  let exitPc := prefixBody.length - 1
  guard ((exitPc == 157 || exitPc == 158) && prefixBody[exitPc]? == some ["return"])
  guard (prefixBody[4]? == some ["_0 = Option::<CacheHeader>::None","goto -> bb" ++ toString exitPc])
  let rows ← extract source signature
  guard (rows.length == 79)
  let mut program := prelude
  let mut indent := "  "
  for (pc,expected,step) in blocks do
    let actual ← rows[pc]?
    guard (String.intercalate "; " actual == expected)
    unless step.isEmpty do
      program := program ++ indent ++ (step.replace " | " "\n  | ").replace "\n  " ("\n" ++ indent) ++ "\n"
      if step.endsWith "=>" then indent := indent ++ "  "
  return program ++ "\n#print axioms decode\n#print axioms load\nend LinkReference.Equivalence.DriverCacheLoad\n"

private def mutations : List (String × String) := [
  ("File::open::<&Path>(copy _2)", "File::open::<&Path>(copy _1)"),
  ("_13 = &_3;", "_13 = &_8;"),
  ("_20 = &_3;", "_20 = &_8;"),
  ("[0: bb10, 1: bb11, otherwise: bb4]", "[0: bb11, 1: bb10, otherwise: bb4]"),
  ("_26 = &_9;", "_26 = &_15;"),
  ("CacheHeader::decode(copy _25)", "CacheHeader::decode(copy _41)"),
  ("CacheHeader::decode_prefix(copy _1, move _2)", "CacheHeader::decode_prefix(copy _1, const 0_usize)"),
  ("Lt(move _4, const ENTRIES_OFFSET)", "Lt(move _4, const 8455_usize)"),
  ("Lt(move _4, const ENTRIES_OFFSET)", "Le(move _4, const ENTRIES_OFFSET)"),
  ("_44 = move _9;", "_44 = move _15;"),
  ("entries: copy _65", "entries: copy _25"),
  ("file: copy _23", "file: copy _16"),
  ("base: move _93", "base: move _95")]

def check (source : String) : IO String := do
  let some out := lower source | throw (IO.userError "unsupported load or header MIR")
  for (before,after) in mutations do
    let changed := source.replace before after
    unless changed != source && (lower changed).isNone do
      throw (IO.userError s!"mutation survived: {before}")
  let swapped := ((source.replace "Mmap::map::<&File>" "SWAP").replace
    "File::metadata" "Mmap::map::<&File>").replace "SWAP" "File::metadata"
  unless (lower swapped).isNone do throw (IO.userError "metadata before map")
  IO.println s!"rejected {mutations.length + 1} load mutations"
  return out

#print axioms lower
end LinkReference.Equivalence.DriverCacheLoad.Extract

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected FORMAT.mir OUT.lean")
  let out ← LinkReference.Equivalence.DriverCacheLoad.Extract.check (← IO.FS.readFile input)
  IO.FS.writeFile output out
