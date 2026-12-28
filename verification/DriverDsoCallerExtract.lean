import DriverDsoCallerMir

/-! Run with lean --run DriverDsoCallerCheck.lean MODE PATH.mir POLICY.mir, MODE true
or false. Use CARGO_PROFILE_DEV_OVERFLOW_CHECKS and CARGO_PROFILE_DEV_DEBUG_ASSERTIONS set
to MODE and python3 verification/proof_mir.py bald-resolve-extract-seed-inputs
PATH.mir. Likewise use bald-performance-policy for POLICY.mir.
The dictionary includes operand roles and preserves the closure
locations. DynRust reads normal successors independently. Check against
the programs used by the kernel proofs, including the exact CHUNK binding.
Trust the pinned rustc text printer, DynRust and the operation dictionary. -/
namespace DriverDsoCaller.Mir
open Relr.Dynamic.Rust

private def callerSig :=
  "fn collect_dso_definitions(_1: &Par, _2: &NameHashKeys, _3: &SharedObject<'_>, _4: usize, _5: &LazyTable, _6: bool, _7: &Names, _8: &mut FileSeed<'_, '_>) -> ()"

private def probeSig :=
  "fn collect_dso_definitions::{closure#1}(_1: &{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:554:21: 554:52}, _2: std::ops::Range<usize>) -> Vec<(EntryRef<'_>, &[u8], usize)>"

private def visitSig :=
  "fn collect_dso_definitions::{closure#1}::{closure#0}(_1: &mut {closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:556:42: 556:54}, _2: &[u8], _3: usize) -> ()"

private def workerSig :=
  "fn collect_dso_definitions::{closure#2}(_1: &{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:570:32: 570:39}, _2: usize) -> Vec<(EntryRef<'_>, &[u8], usize)>"

private def dict : Dictionary Op :=
  [([], .skip),
   (["_11 = &((*_3).15: std::vec::Vec<bald_dynamic::DsoRef<'_>>)",
     "_10 = Vec::<DsoRef<'_>>::is_empty(move _11) -> return"], .refs),
   (["_9 = const false"], .unordered),
   (["_9 = Not(move _10)"], .invert),
   (["_13 = &_9",
     "_14 = &mut ((*_8).0: std::vec::Vec<DefinitionSeed<'_>>)",
     "_15 = &mut ((*_8).1: std::vec::Vec<DefinitionSeed<'_>>)",
     "_16 = &mut ((*_8).8: std::vec::Vec<bald_resolve_lazy_table::EntryRef<'_>>)",
     "_17 = &mut ((*_8).9: std::vec::Vec<bald_resolve_lazy_table::EntryRef<'_>>)",
     "_18 = &mut ((*_8).10: std::vec::Vec<(bald_resolve_lazy_table::EntryRef<'_>, bool)>)",
     "_19 = &_6",
     "_20 = &_4",
     "_12 = {closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:514:22: 514:115} { ordered: move _13, seed__ordered_dso: move _14, seed__definitions: move _15, seed__shadows: move _16, seed__strong_shadows: move _17, seed__codegen_shadows: move _18, lazy: copy _5, dso: copy _3, lld: move _19, commons: copy _7, file_index: move _20 }",
     "_22 = &((*_3).9: bald_dso_definitions::Definitions<'_>)",
     "_21 = Definitions::<'_>::key_count(move _22) -> return"], .capture),
   (["_23 = Gt(copy _21, const 0_usize)"], .positive),
   (["_24 = LazyTable::batch_name_limit(copy _5, copy _21) -> return"], .limit),
   (["_26 = &_24",
     "_25 = {closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:554:21: 554:52} { dso: copy _3, limit: move _26, lazy: copy _5, name_hash_keys: copy _2 }",
     "_29 = current_num_threads() -> return"], .probeEnv),
   (["_28 = ExtractionPolicy::parallel_dso_seeds(const bald_performance_policy::extraction::PRODUCTION, copy _21, move _29) -> return"], .policy),
   (["_33 = core::num::<impl usize>::div_ceil(copy _21, const collect_dso_definitions::CHUNK) -> return"], .ceil),
   (["_32 = std::ops::Range::<usize> { start: const 0_usize, end: move _33 }",
     "_31 = Par::into_iter::<std::ops::Range<usize>>(copy _1, move _32) -> return"], .parRange),
   (["_35 = &_25",
     "_36 = &_21",
     "_34 = {closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:570:32: 570:39} { probe: move _35, symbols: move _36 }",
     "_30 = <rayon::range::Iter<usize> as rayon::iter::ParallelIterator>::flat_map_iter::<{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:570:32: 570:39}, Vec<(EntryRef<'_>, &[u8], usize)>>(move _31, move _34) -> return"], .bind),
   (["_27 = <FlatMapIter<rayon::range::Iter<usize>, {closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:570:32: 570:39}> as rayon::iter::ParallelIterator>::collect::<Vec<(EntryRef<'_>, &[u8], usize)>>(move _30) -> return"], .collect),
   (["_37 = &_25",
     "_39 = std::ops::Range::<usize> { start: const 0_usize, end: copy _21 }",
     "_38 = (move _39,)",
     "_27 = <{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:554:21: 554:52} as Fn<(std::ops::Range<usize>,)>>::call(move _37, move _38) -> return"], .serial),
   (["_41 = move _27",
     "_40 = <Vec<(EntryRef<'_>, &[u8], usize)> as IntoIterator>::into_iter(move _41) -> return"], .consume),
   (["_42 = move _40"], .init),
   (["_44 = &mut _42",
     "_43 = <std::vec::IntoIter<(EntryRef<'_>, &[u8], usize)> as Iterator>::next(copy _44) -> return"], .nextHit),
   (["_45 = discriminant(_43)"], .tag),
   (["_46 = copy (((_43 as Some).0: (bald_resolve_lazy_table::EntryRef<'_>, &[u8], usize)).0: bald_resolve_lazy_table::EntryRef<'_>)",
     "_47 = copy (((_43 as Some).0: (bald_resolve_lazy_table::EntryRef<'_>, &[u8], usize)).1: &[u8])",
     "_48 = copy (((_43 as Some).0: (bald_resolve_lazy_table::EntryRef<'_>, &[u8], usize)).2: usize)",
     "_50 = &mut _12",
     "_54 = &((*_3).9: bald_dso_definitions::Definitions<'_>)",
     "_53 = Definitions::<'_>::record(move _54, copy _48) -> return"], .unpack),
   (["drop(_42) -> return"], .finish),
   (["_52 = Option::<&&DsoSym<'_>>::copied(move _53) -> return"], .copied),
   (["_51 = (copy _46, copy _47, move _52)",
     "_49 = <{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:514:22: 514:115} as FnMut<(EntryRef<'_>, &[u8], Option<&DsoSym<'_>>)>>::call_mut(move _50, move _51) -> return"], .record),
   (["_57 = &((*_3).9: bald_dso_definitions::Definitions<'_>)",
     "_56 = Definitions::<'_>::len(move _57) -> return"], .bypass),
   (["_3 = Vec::<(EntryRef<'_>, &[u8], usize)>::new() -> return"], .empty),
   (["_8 = no_retag copy ((*_1).0: &bald_dynamic::SharedObject<'_>)",
     "_5 = &((*_8).9: bald_dso_definitions::Definitions<'_>)",
     "_9 = no_retag copy ((*_1).1: &usize)",
     "_10 = no_retag copy ((*_1).2: &bald_resolve_lazy_table::LazyTable)",
     "_11 = no_retag copy ((*_1).3: &bald_input_name::NameHashKeys)",
     "_7 = &mut _3",
     "_6 = {closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:556:42: 556:54} { limit: copy _9, lazy: copy _10, name_hash_keys: copy _11, hits: move _7 }",
     "_4 = Definitions::<'_>::for_each_key::<{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:556:42: 556:54}>(move _5, copy _2, move _6) -> return"], .visit),
   (["_0 = move _3"], .yieldHits),
   (["_5 = PtrMetadata(copy _2)",
     "_12 = no_retag copy ((*_1).0: &usize)",
     "_6 = copy (*_12)",
     "_4 = Le(move _5, move _6)"], .le),
   (["_13 = no_retag copy ((*_1).1: &bald_resolve_lazy_table::LazyTable)",
     "_14 = no_retag copy ((*_1).2: &bald_input_name::NameHashKeys)",
     "_7 = LazyTable::entry_by_name(copy _13, copy _14, copy _2) -> return"], .lookup),
   (["_8 = discriminant(_7)"], .tagEntry),
   (["_9 = copy ((_7 as Some).0: bald_resolve_lazy_table::EntryRef<'_>)",
     "_15 = no_retag copy ((*_1).3: &mut std::vec::Vec<(bald_resolve_lazy_table::EntryRef<'_>, &[u8], usize)>)",
     "_11 = (copy _9, copy _2, copy _3)",
     "_10 = Vec::<(EntryRef<'_>, &[u8], usize)>::push(copy _15, move _11) -> return"], .push),
   (["_13 = no_retag copy ((*_1).0: &{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:554:21: 554:52})",
     "_6 = MulWithOverflow(copy _2, const collect_dso_definitions::CHUNK)",
     "assert(!move (_6.1: bool), \"attempt to compute `{} * {}`, which would overflow\", copy _2, const collect_dso_definitions::CHUNK) -> success"], .start),
   (["_5 = move (_6.0: usize)",
     "_14 = no_retag copy ((*_1).1: &usize)",
     "_8 = copy (*_14)",
     "_11 = AddWithOverflow(copy _2, const 1_usize)",
     "assert(!move (_11.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _2, const 1_usize) -> success"], .addOne),
   (["_10 = move (_11.0: usize)",
     "_12 = MulWithOverflow(copy _10, const collect_dso_definitions::CHUNK)",
     "assert(!move (_12.1: bool), \"attempt to compute `{} * {}`, which would overflow\", move _10, const collect_dso_definitions::CHUNK) -> success"], .multiply),
   (["_9 = move (_12.0: usize)",
     "_7 = <usize as Ord>::min(move _8, move _9) -> return"], .clamp),
   (["_4 = std::ops::Range::<usize> { start: move _5, end: move _7 }",
     "_3 = (move _4,)",
     "_0 = <{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:554:21: 554:52} as Fn<(std::ops::Range<usize>,)>>::call(copy _13, move _3) -> return"], .invoke),
   (["_10 = no_retag copy ((*_1).0: &{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:554:21: 554:52})",
     "_5 = Mul(copy _2, const collect_dso_definitions::CHUNK)",
     "_11 = no_retag copy ((*_1).1: &usize)",
     "_7 = copy (*_11)",
     "_9 = Add(copy _2, const 1_usize)",
     "_8 = Mul(move _9, const collect_dso_definitions::CHUNK)",
     "_6 = <usize as Ord>::min(move _7, move _8) -> return"], .wrapping),
   (["_4 = std::ops::Range::<usize> { start: move _5, end: move _6 }",
     "_3 = (move _4,)",
     "_0 = <{closure@crates/bald-resolve-extract-seed-inputs/src/lib.rs:554:21: 554:52} as Fn<(std::ops::Range<usize>,)>>::call(copy _10, move _3) -> return"], .invoke),
   (["_5 = PtrMetadata(copy _2)",
     "_12 = no_retag copy ((*_1).0: &usize)",
     "_6 = copy (*_12)",
     "_4 = Lt(move _5, move _6)"], .lt)]

/-- bb24 is a cut *before* the ordinary map reader. Retain bb50 (return)
and bb55 (loop back edge) beyond it. Check cleanup numbering as well. -/
def normalRows (src : String) : Option (List (List String)) := do
  let rows ← extract src callerSig
  guard (rows.length == 57)
  return rows.zipIdx.map fun (r,i) =>
    if (25 ≤ i && i < 50) || i == 56 then ["unreachable"] else r

def outer (src : String) : Option (Code Op) := do
  (← normalRows src).mapM (decodeBlock dict)

def project (checks : Bool) (src : String) : Bool :=
  (src.splitOn "\n").filter (·.startsWith "const CHUNK:") == ["const CHUNK: usize = const 1024_usize;"] &&
  outer src == some caller &&
  decode src probeSig dict == some probe &&
  decode src visitSig dict == some visit &&
  decode src workerSig dict == some (split checks)

/-- Expose the visit program of a changed guard too. -/
def visitor (src : String) := decode src visitSig dict

/-- The strict mutant goes through the *same* dictionary. -/
def strict : Code Op := ⟨.lt, .branch 4 [(0,4)] 1⟩ :: visit.tail

/-- Fetch the caller blocks from the dump on every step, including bb55. -/
def raw {σ : Type} (m : Machine Op σ) (src : String) (n : Nat) (v : σ) : Result σ :=
  match normalRows src with
  | none => .fault
  | some rows => rawSteps m dict rows n (.pending 0 v)

theorem measured {checks : Bool} {src : String} (ok : project checks src = true)
    {σ : Type} (m : Machine Op σ) (n : Nat) (v : σ) :
    raw m src n v = steps m caller n (.pending 0 v) ∧
    execute m dict src probeSig n v = steps m probe n (.pending 0 v) ∧
    execute m dict src visitSig n v = steps m visit n (.pending 0 v) ∧
    execute m dict src workerSig n v = steps m (split checks) n (.pending 0 v) := by
  simp only [project, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩ := ok
  refine ⟨?_, verified m b n v, verified m c n v, verified m d n v⟩
  unfold outer at a
  unfold raw
  cases h : normalRows src with
  | none => simp [h] at a
  | some rows => exact simulation m (by simpa [h] using a) _ _

#print axioms measured

/-- Only for the nonempty controls. Check the returned field #6 of
PRODUCTION and both policy branches. The preservation proof itself is
uniform in this decision, including a different number of workers. -/
private def policySig :=
  "fn extraction::<impl at crates/bald-performance-policy/src/extraction.rs:34:1: 34:22>::parallel_dso_seeds(_1: ExtractionPolicy, _2: usize, _3: usize) -> bool"

def policyMatches (src : String) : Bool := Id.run do
  let some init := extract src "const extraction::PRODUCTION: ExtractionPolicy ="
    | return false
  return init.length == 7 &&
    init[6]? == some ["_16 = Shl(const 1_usize, const 14_i32)",
     "_0 = ExtractionPolicy { lazy_shard_min_definitions: move _1, direct_raw_min_members: const 8192_usize, parsed_spawn_min_extracted_bytes: move _4, parsed_spawn_min_member_bytes: move _7, eager_resolution_min_symbols: move _10, parallel_seed_min_entries: move _13, parallel_dso_seed_min_names: move _16 }",
     "StorageDead(_16)",
     "StorageDead(_13)",
     "StorageDead(_10)",
     "StorageDead(_7)",
     "StorageDead(_4)",
     "StorageDead(_1)",
     "return"] &&
    extract src policySig == some
      [["_4 = Gt(copy _3, const 1_usize)",
     "switchInt(move _4) -> [0: bb2, otherwise: bb1]"],
       ["_5 = copy (_1.6: usize)",
     "_0 = Ge(copy _2, move _5)",
     "goto -> bb3"],
       ["_0 = const false",
     "goto -> bb3"],
       ["return"]]

def policyChanges : List (String × String) :=
  [("_16 = Shl(const 1_usize, const 14_i32)", "_16 = Shl(const 1_usize, const 13_i32)"),
   ("_4 = Gt(copy _3, const 1_usize)", "_4 = Ge(copy _3, const 1_usize)"),
   ("_5 = copy (_1.6: usize)", "_5 = copy (_1.5: usize)"),
   ("_0 = Ge(copy _2, move _5)", "_0 = Gt(copy _2, move _5)")]

def changes : List (String × String) :=
  [("Gt(copy _21, const 0_usize)", "Ge(copy _21, const 0_usize)"),
   ("[0: bb24, otherwise: bb6]", "[0: bb6, otherwise: bb24]"),
   ("batch_name_limit(copy _5, copy _21)", "batch_name_limit(copy _5, copy _4)"),
   ("_26 = &_24", "_26 = &_21"),
   ("limit: copy _9", "limit: copy _14"),
   ("[0: bb14, otherwise: bb10]", "[0: bb10, otherwise: bb14]"),
   ("end: copy _21", "end: copy _24"),
   ("symbols: move _36", "symbols: move _35"),
   ("const CHUNK: usize = const 1024_usize", "const CHUNK: usize = const 1023_usize"),
   ("Ord>::min", "Ord>::max"),
   ("copy _2, const 1_usize", "copy _2, const 2_usize"),
   ("_5 = PtrMetadata(copy _2)", "_5 = PtrMetadata(copy _3)"),
   ("_4 = Le(move _5, move _6)", "_4 = Le(move _6, move _5)"),
   ("_4 = Le(move _5, move _6)", "_4 = Lt(move _5, move _6)"),
   ("[0: bb4, otherwise: bb1]", "[0: bb1, otherwise: bb4]"),
   ("entry_by_name(copy _13, copy _14, copy _2)", "entry_by_name(copy _13, copy _14, copy _3)"),
   ("[1: bb3, 0: bb4, otherwise: bb5]", "[1: bb4, 0: bb3, otherwise: bb5]"),
   ("_11 = (copy _9, copy _2, copy _3)", "_11 = (copy _9, copy _2, copy _6)"),
   ("record(move _54, copy _48)", "record(move _54, copy _21)"),
   ("_51 = (copy _46, copy _47, move _52)", "_51 = (copy _46, copy _47, move _53)"),
   ("_49 = <", "_51 = <"),
   ("bb55: {\n        goto -> bb17", "bb55: {\n        goto -> bb21")]

end DriverDsoCaller.Mir
