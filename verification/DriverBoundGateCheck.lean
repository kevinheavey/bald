import DriverBoundGate

/-! From verification/, run lean -DwarningAsError=true --run
DriverBoundGateCheck.lean CHECKED.mir UNCHECKED.mir. For each mode use
CARGO_PROFILE_DEV_OVERFLOW_CHECKS and CARGO_PROFILE_DEV_DEBUG_ASSERTIONS
both true or both false with cargo rustc --locked --lib --no-default-features
-p bald-elf-finish-resolution -- --emit=mir=PATH.

Trust rustc's text printer and DynRust's normal-edge decoder. Compare
critical blocks literally, retain every outgoing normal edge elsewhere
and reject even reads of the error carriers outside their moves. -/
namespace LinkReference.Equivalence.DriverBoundGate
open Relr.Dynamic.Rust (extract exit?)

def signature :=
  "fn run(_1: &Par, _2: &InputContext<'_>, _3: &Diagnostics, _4: ResolutionRequest<'_, '_>) -> Result<ResolutionOutput<'_>, anyhow::Error>"

def critical : Nat → Option (List String)
  | 267 => some
    ["_478 = copy (_8.15: bool)",
     "_479 = copy ((_8.17: bald_args_elf::SymbolPolicy).4: bool)",
     "_480 = copy (_18.1: bald_layout_bin_names::DebugOutput)",
     "_466 = UndefinedDiagnosticInputs::<'_, '_> { gc_sections: move _467, pic: move _468, relocatable: move _469, script: copy _63, discarded: copy _470, files: copy _20, unresolved: move _472, undef_action: move _473, ignore_unresolved: copy _11, require_defined: copy _474, shared: move _475, no_undefined: move _478, ld_lld: move _479, debug: move _480 }",
     "_482 = &mut _209",
     "_481 = diagnose_live_undefined(copy _1, copy _3, copy _482, copy _466) -> [return: bb268, unwind: bb485]"]
  | 268 => some
    ["_483 = discriminant(_481)",
     "switchInt(move _483) -> [1: bb269, 0: bb309, otherwise: bb14]"]
  | 269 => some
    ["_484 = move ((_481 as Err).0: anyhow::Error)",
     "_491 = &(_209.14: std::vec::Vec<bald_input_types::GlobalId>)",
     "_490 = <Vec<GlobalId> as Deref>::deref(move _491) -> [return: bb270, unwind: bb427]"]
  | 308 => some
    ["_544 = move _484",
     "_0 = Result::<ResolutionOutput<'_>, anyhow::Error>::Err(move _544)",
     "goto -> bb451"]
  | 309 => some
    ["_545 = discriminant(_200)",
     "switchInt(move _545) -> [1: bb310, 0: bb354, otherwise: bb14]"]
  | 354 => some
    ["_608 = discriminant(_63)",
     "switchInt(move _608) -> [1: bb355, 0: bb382, otherwise: bb14]"]
  | 382 => some
    ["_681 = no_retag copy (_8.13: &[(std::string::String, u64)])",
     "_651 = &mut _209",
     "_652 = copy ((_8.17: bald_args_elf::SymbolPolicy).4: bool)",
     "_650 = numeric_assignments(copy _681, copy _651, move _652) -> [return: bb383, unwind: bb485]"]
  | 383 => some
    ["_654 = &_209",
     "_655 = (copy _21, copy _24)",
     "_656 = copy ((_8.17: bald_args_elf::SymbolPolicy).4: bool)",
     "_653 = warn_common(copy _1, copy _3, copy _20, copy _654, move _655, move _656, copy _13) -> [return: bb384, unwind: bb485]"]
  | 384 => some
    ["_715 = const false",
     "_658 = move _29",
     "_703 = const false",
     "_704 = const false",
     "_705 = const false",
     "_706 = const false",
     "_707 = const false",
     "_708 = const false",
     "_709 = const false",
     "_659 = move _209",
     "_711 = const false",
     "_660 = move _194",
     "_657 = ResolutionOutput::<'_> { discarded: move _658, resolution: move _659, pre_core: move _660 }",
     "_0 = Result::<ResolutionOutput<'_>, anyhow::Error>::Ok(move _657)",
     "switchInt(copy _683) -> [0: bb385, otherwise: bb449]"]
  | _ => none

private def untouched (s : String) : Bool :=
  let tokens := s.splitToList fun c => !(c == '_' || c.isAlphanum)
  !tokens.any (fun t => ["_0","_481","_484","_544","diagnose_live_undefined",
    "numeric_assignments","warn_common"].contains t)

/-- The single normal back edge after the cleanup blocks has a
different target label in the two profiles. Check both ends. -/
def actual (checked : Bool) (pc : Nat) :=
  if !checked && pc == 628 then 624 else pc

def matchesBlock (checked failed : Bool) (pc : Nat) (row : List String) : Bool := Id.run do
  let ops ← match critical pc with
    | some expected =>
      if row != expected then return false
      pure (match pc with
        | 267 => [Op.diagnose]
        | 269 => [.take]
        | 308 => [.wrap]
        | 382 => [.numeric]
        | 383 => [.warn]
        | 384 => [.pack]
        | _ => [])
    | none =>
      if !row.all untouched then return false
      if !failed && pc != 418 && !row.all (fun s =>
          s.startsWith "drop(" || s.endsWith " = const false" || s.startsWith "goto -> ") then
        return false
      pure []
  if ops != events pc then return false
  let some last := row.getLast? | return false
  let some (_,edge) := exit? last | return false
  let dest ← match edge with
    | .done => return pc == 418 && row == ["return"]
    | .trap => return false
    | .next n => pure [n]
    | .branch id arms other =>
      -- The literal blocks above check the discriminant sources.
      let tag := match pc,id with
        | 268,483 => some (if failed then 1 else 0)
        | 309,545 | 354,608 => some 0
        | _,_ => none
      pure (match tag with
        | some t => [(arms.lookup t).getD other]
        | none => (arms.map Prod.snd ++ [other]).filter (· != 14))
  return pc != 418 && dest == (successors failed pc).map (actual checked) &&
    (successors failed pc).all (sites failed).contains

def check (checked : Bool) (text : String) : Except String Unit := do
  let some rows := extract text signature | throw "missing resolution::run"
  unless rows[14]? == some ["unreachable"] do throw "bb14 is reachable"
  for failed in [false,true] do
    for pc in sites failed do
      let some row := rows[actual checked pc]? | throw s!"missing bb{pc}"
      unless matchesBlock checked failed pc row do throw s!"changed bb{pc}: {row}"

private def resume (n : Nat) : Except Nat ByteArray :=
  if n == 3 then .error 41 else .ok ⟨#[n.toUInt8]⟩

example : project (.error 17) resume = .error 17 := by rw [projection]; rfl
example : project (.ok 3) resume = .error 41 := by rw [projection]; rfl
example : project (.ok 5) resume = .ok ⟨#[5]⟩ := by rw [projection]; rfl

#guard (replay (.error 17) resume [.diagnose,.wrap]).isNone
#guard (replay (.error 17) resume [.diagnose,.numeric,.warn,.pack]).isNone
#guard (replay (.ok 5) resume [.diagnose,.warn,.numeric,.pack]).isNone
#guard (replay (.ok 5) resume [.diagnose,.numeric,.warn,.pack,.pack]).isNone

end LinkReference.Equivalence.DriverBoundGate
open LinkReference.Equivalence.DriverBoundGate

def main (args : List String) : IO Unit := do
  unless args.length == 2 do throw (IO.userError "expected checked and unchecked MIR")
  for file in args, checked in [true,false] do
    let text ← IO.FS.readFile file
    if let .error e := check checked text then throw (IO.userError e)
    for (old,changed) in [
        ("_544 = move _484", "_544 = move _483"),
        ("_659 = move _209", "_659 = move _194"),
        ("1: bb269, 0: bb309", "1: bb309, 0: bb269"),
        ("_543 = distrust_tables()", "_484 = distrust_tables()"),
        ("_651 = &mut _209", "_651 = &mut _194"),
        ("0: bb308, otherwise: bb307", "0: bb418, otherwise: bb307")] do
      let mutant := text.replace old changed
      unless mutant != text && (check checked mutant).isOk == false do
        throw (IO.userError s!"failed control {old}")
    IO.println s!"{file} passed both diagnostic arms and six mutation controls"
