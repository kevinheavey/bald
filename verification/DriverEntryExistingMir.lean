import DriverEntryExistingSetup
import DynRust

/-! Normal rustc MIR for start_layout_prepopulate. From verification/ run
lean -DwarningAsError=true --run DriverEntryExistingSource.lean ON.mir OFF.mir
on proof_mir.py bald-elf-memory with dev overflow checks and debug assertions
both on and both off. The executable compares every reached instruction,
including the return payload, and decodes terminators with DynRust.

The kernel walk uses the checked normal edges. Assume symlink_metadata
returns Ok on the stable regular output, stock returns normally and the
compact and giant policies return None on the two .o files (see the source
checks). GC is off, so bool::then skips the pricing closure. The checked
shift succeeds since 20 < 64. The other edge stops before clamping. -/
namespace LinkReference.Equivalence.DriverEntryExisting.Mir
open Relr.Dynamic.Rust

structure Row where
  pc : Nat
  instructions : List String
  edge : Edge

def signature :=
  "fn start_layout_prepopulate(_1: &[Input<'_>], _2: Option<&PrimedSizes<'_>>, _3: &[PathBuf], _4: Option<u64>, _5: &OutputTransaction, _6: &Path, _7: bool, _8: bool, _9: usize, _10: bool, _11: bool, _12: bool) -> Result<Option<LayoutPrepopulate>, anyhow::Error>"

def checked : List Row := [
  ⟨0, ["switchInt(copy _7) -> [0: bb2, otherwise: bb1]"], .branch 7 [(0,2)] 1⟩,
  ⟨2, ["_15 = PtrMetadata(copy _1)",
    "_14 = start_arena_stock(move _15, copy _9) -> [return: bb3, unwind continue]"], .next 3⟩,
  ⟨3, ["_16 = symlink_metadata::<&Path>(copy _6) -> [return: bb4, unwind continue]"], .next 4⟩,
  ⟨4, ["_17 = discriminant(_16)",
    "switchInt(move _17) -> [0: bb5, 1: bb115, otherwise: bb28]"], .branch 17 [(0,5),(1,115)] 28⟩,
  ⟨5, ["_18 = move ((_16 as Ok).0: std::fs::Metadata)",
    "_20 = PtrMetadata(copy _1)",
    "_19 = Ge(move _20, const 64_usize)",
    "switchInt(move _19) -> [0: bb9, otherwise: bb6]"], .branch 19 [(0,9)] 6⟩,
  ⟨9, ["_28 = PtrMetadata(copy _1)",
    "_27 = Lt(move _28, const 256_usize)",
    "switchInt(move _27) -> [0: bb115, otherwise: bb10]"], .branch 27 [(0,115)] 10⟩,
  ⟨10, ["_31 = &_18",
    "_30 = Metadata::len(move _31) -> [return: bb11, unwind: bb112]"], .next 11⟩,
  ⟨11, ["_33 = const 20_i32 as u32 (IntToInt)",
    "_34 = Lt(move _33, const 64_u32)",
    "assert(move _34, \"attempt to shift left by `{}`, which would overflow\", const 20_i32) -> [success: bb12, unwind: bb112]"], .next 12⟩,
  ⟨12, ["_32 = Shl(const 32_u64, const 20_i32)",
    "_29 = Ge(move _30, move _32)",
    "switchInt(move _29) -> [0: bb115, otherwise: bb13]"], .branch 29 [(0,115)] 13⟩,
  ⟨115, ["_167 = discriminant(_16)",
    "switchInt(move _167) -> [0: bb33, 1: bb114, otherwise: bb28]"], .branch 167 [(0,33),(1,114)] 28⟩,
  ⟨33, ["_68 = PtrMetadata(copy _1)",
    "_67 = Ge(move _68, const 200_usize)",
    "switchInt(move _67) -> [0: bb37, otherwise: bb34]"], .branch 67 [(0,37)] 34⟩,
  ⟨37, ["_71 = const false",
    "_75 = compact_layout_prepopulate_mib(copy _1, copy _2, copy _3, copy _8) -> [return: bb38, unwind continue]"], .next 38⟩,
  ⟨38, ["_76 = discriminant(_75)",
    "switchInt(move _76) -> [1: bb39, 0: bb40, otherwise: bb28]"], .branch 76 [(1,39),(0,40)] 28⟩,
  ⟨40, ["_78 = const 0_u64",
    "_79 = const 0_u64",
    "_81 = PtrMetadata(copy _1)",
    "_83 = &_2",
    "_84 = &mut _78",
    "_85 = &mut _79",
    "_82 = {closure@crates/bald-elf-memory/src/lib.rs:122:101: 122:108} { primed: move _83, inputs: copy _1, head_input_bytes: move _84, tail_input_bytes: move _85 }",
    "_80 = MemoryPolicy::layout_prepopulate_input_bytes::<{closure@crates/bald-elf-memory/src/lib.rs:122:101: 122:108}>(const bald_output_policy::memory::PRODUCTION, move _81, move _82) -> [return: bb41, unwind continue]"], .next 41⟩,
  ⟨41, ["_86 = discriminant(_80)",
    "switchInt(move _86) -> [1: bb42, 0: bb45, otherwise: bb28]"], .branch 86 [(1,42),(0,45)] 28⟩,
  ⟨45, ["_99 = &_2",
    "_98 = {closure@crates/bald-elf-memory/src/lib.rs:136:46: 136:48} { inputs: copy _1, primed: move _99 }",
    "_97 = core::bool::<impl bool>::then::<Option<usize>, {closure@crates/bald-elf-memory/src/lib.rs:136:46: 136:48}>(copy _8, move _98) -> [return: bb46, unwind continue]"], .next 46⟩,
  ⟨46, ["_96 = Option::<Option<usize>>::flatten(move _97) -> [return: bb47, unwind continue]"], .next 47⟩,
  ⟨47, ["_100 = discriminant(_96)",
    "switchInt(move _100) -> [1: bb48, 0: bb49, otherwise: bb28]"], .branch 100 [(1,48),(0,49)] 28⟩,
  ⟨49, ["_94 = Option::<LayoutPrepopulate>::None",
    "_0 = Result::<Option<LayoutPrepopulate>, anyhow::Error>::Ok(move _94)",
    "goto -> bb108"], .next 108⟩,
  ⟨108, ["return"], .done⟩]

def unchecked : List Row := [
  ⟨0, ["switchInt(copy _7) -> [0: bb2, otherwise: bb1]"], .branch 7 [(0,2)] 1⟩,
  ⟨2, ["_15 = PtrMetadata(copy _1)",
    "_14 = start_arena_stock(move _15, copy _9) -> [return: bb3, unwind continue]"], .next 3⟩,
  ⟨3, ["_16 = symlink_metadata::<&Path>(copy _6) -> [return: bb4, unwind continue]"], .next 4⟩,
  ⟨4, ["_17 = discriminant(_16)",
    "switchInt(move _17) -> [0: bb5, 1: bb108, otherwise: bb24]"], .branch 17 [(0,5),(1,108)] 24⟩,
  ⟨5, ["_18 = move ((_16 as Ok).0: std::fs::Metadata)",
    "_20 = PtrMetadata(copy _1)",
    "_19 = Ge(move _20, const 64_usize)",
    "switchInt(move _19) -> [0: bb8, otherwise: bb6]"], .branch 19 [(0,8)] 6⟩,
  ⟨8, ["_26 = PtrMetadata(copy _1)",
    "_25 = Lt(move _26, const 256_usize)",
    "switchInt(move _25) -> [0: bb108, otherwise: bb9]"], .branch 25 [(0,108)] 9⟩,
  ⟨9, ["_29 = &_18",
    "_28 = Metadata::len(move _29) -> [return: bb10, unwind: bb105]"], .next 10⟩,
  ⟨10, ["_30 = Shl(const 32_u64, const 20_i32)",
    "_27 = Ge(move _28, move _30)",
    "switchInt(move _27) -> [0: bb108, otherwise: bb11]"], .branch 27 [(0,108)] 11⟩,
  ⟨108, ["_153 = discriminant(_16)",
    "switchInt(move _153) -> [0: bb29, 1: bb107, otherwise: bb24]"], .branch 153 [(0,29),(1,107)] 24⟩,
  ⟨29, ["_60 = PtrMetadata(copy _1)",
    "_59 = Ge(move _60, const 200_usize)",
    "switchInt(move _59) -> [0: bb33, otherwise: bb30]"], .branch 59 [(0,33)] 30⟩,
  ⟨33, ["_63 = const false",
    "_67 = compact_layout_prepopulate_mib(copy _1, copy _2, copy _3, copy _8) -> [return: bb34, unwind continue]"], .next 34⟩,
  ⟨34, ["_68 = discriminant(_67)",
    "switchInt(move _68) -> [1: bb35, 0: bb36, otherwise: bb24]"], .branch 68 [(1,35),(0,36)] 24⟩,
  ⟨36, ["_70 = const 0_u64",
    "_71 = const 0_u64",
    "_73 = PtrMetadata(copy _1)",
    "_75 = &_2",
    "_76 = &mut _70",
    "_77 = &mut _71",
    "_74 = {closure@crates/bald-elf-memory/src/lib.rs:122:101: 122:108} { primed: move _75, inputs: copy _1, head_input_bytes: move _76, tail_input_bytes: move _77 }",
    "_72 = MemoryPolicy::layout_prepopulate_input_bytes::<{closure@crates/bald-elf-memory/src/lib.rs:122:101: 122:108}>(const bald_output_policy::memory::PRODUCTION, move _73, move _74) -> [return: bb37, unwind continue]"], .next 37⟩,
  ⟨37, ["_78 = discriminant(_72)",
    "switchInt(move _78) -> [1: bb38, 0: bb41, otherwise: bb24]"], .branch 78 [(1,38),(0,41)] 24⟩,
  ⟨41, ["_91 = &_2",
    "_90 = {closure@crates/bald-elf-memory/src/lib.rs:136:46: 136:48} { inputs: copy _1, primed: move _91 }",
    "_89 = core::bool::<impl bool>::then::<Option<usize>, {closure@crates/bald-elf-memory/src/lib.rs:136:46: 136:48}>(copy _8, move _90) -> [return: bb42, unwind continue]"], .next 42⟩,
  ⟨42, ["_88 = Option::<Option<usize>>::flatten(move _89) -> [return: bb43, unwind continue]"], .next 43⟩,
  ⟨43, ["_92 = discriminant(_88)",
    "switchInt(move _92) -> [1: bb44, 0: bb45, otherwise: bb24]"], .branch 92 [(1,44),(0,45)] 24⟩,
  ⟨45, ["_86 = Option::<LayoutPrepopulate>::None",
    "_0 = Result::<Option<LayoutPrepopulate>, anyhow::Error>::Ok(move _86)",
    "goto -> bb101"], .next 101⟩,
  ⟨101, ["return"], .done⟩]

def rows (mode : Bool) := if mode then checked else unchecked

def matchesText (mode : Bool) (text : String) : Bool := Id.run do
  let some blocks := extract text signature | return false
  for r in rows mode do
    let some actual := blocks[r.pc]? | return false
    unless actual == r.instructions do return false
    let some last := actual.getLast? | return false
    let some (_,edge) := exit? last | return false
    unless decide (edge = r.edge) do return false
  return true

/-- Discriminants and comparisons in order of first use. Unknown switch
operands have no value, even if both successors happen to agree. -/
def read (mode large : Bool) (id : Nat) : Option Nat :=
  if id = 7 then some 0 -- relocatable
  else if id = 17 then some 0 -- Ok
  else if id = 19 then some (decide (2 ≥ 64)).toNat
  else if id = (if mode then 27 else 25) then some (decide (2 < 256)).toNat
  else if id = (if mode then 29 else 27) then some large.toNat
  else if id = (if mode then 167 else 153) then some 0 -- still Ok
  else if id = (if mode then 67 else 59) then some (decide (2 ≥ 200)).toNat
  else if (if mode then [76,86,100] else [68,78,92]).contains id then some 0 -- None
  else none

inductive Exit where
  | okNone
  | advice
  deriving DecidableEq

/-- Read the payload where the two constructors are written, then
require the immediate successor to return without another assignment. -/
def returnsNone (mode : Bool) (r : Row) (dst : Nat) : Bool :=
  let temp := if mode then "_94" else "_86"
  r.instructions == [temp ++ " = Option::<LayoutPrepopulate>::None",
    "_0 = Result::<Option<LayoutPrepopulate>, anyhow::Error>::Ok(move " ++ temp ++ ")",
    "goto -> bb" ++ toString dst] &&
    ((rows mode).find? (·.pc == dst)).any fun last =>
      last.instructions == ["return"] && decide (last.edge = .done)

def walk (mode large : Bool) : Nat → Nat → Option Exit
  | 0, _ => none
  | n+1, pc => do
    if pc = (if mode then 13 else 11) then return .advice
    let some r := (rows mode).find? (·.pc == pc) | none
    match r.edge with
    | .next dst =>
      if returnsNone mode r dst then return .okNone
      walk mode large n dst
    | .branch id arms fallback =>
      let value ← read mode large id
      walk mode large n ((arms.lookup value).getD fallback)
    | .trap | .done => none

theorem route (mode large : Bool) :
    walk mode large 21 0 = some (if large then .advice else .okNone) := by
  cases mode <;> cases large <;> decide +kernel

/-- Keep the unsupported walk distinct from a real Ok(None).
Only the scheduled edge continues via the source-level IO projection. -/
def replay {ε H : Type} (io : Request → Effects ε H) (mode : Bool) (size : Nat) :
    Option (Except ε (Option H)) := do
  match ← walk mode (decide (size ≥ threshold)) 21 0 with
  | .okNone => return .ok none
  | .advice => return start (io (← request size))

theorem replay_eq {ε H : Type} (io : Request → Effects ε H) (mode : Bool) (size : Nat) :
    replay io mode size = some (setup io (some size)) := by
  by_cases large : threshold ≤ size
  · simp [replay,route,large,setup,scheduled large]
  · have lt := Nat.lt_of_not_ge large
    simp [replay,route,large,small io lt]

#print axioms route
#print axioms replay_eq
end LinkReference.Equivalence.DriverEntryExisting.Mir
