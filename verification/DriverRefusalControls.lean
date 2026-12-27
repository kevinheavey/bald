import DriverRefusal

/-! Small controls at the boundary between archive selection, binding
and diagnosis. Check the selected paths as well as the errors. -/
namespace LinkReference.Equivalence.DriverRefusal.Controls
open SystemLink DriverTwicePair DriverProductionMissing
open DriverGnuDomain.MissingPair.Direct (diagnosticTable)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 300000
attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity
  Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity

private def obj (path : String) (binding : Nat) (loc : Location) : ObjectFile :=
  { (default : ObjectFile) with
    path, machine := .x86
    symbols := #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"f",binding,0,0,loc,0,0,0⟩] }

private def caller (b : Nat) := obj "call.o" b .undefined
private def provider (b : Nat) := obj "lib(f.o)" b .absolute
private def archive (whole : Bool) := Input.archive #[provider 1] whole

/-- The caller's relocation is at symbol 1. Use the selected file index even if
archive extraction changes the input order. -/
private def inspect (lld : Bool) (xs : List Input) : Option (List String × Bool × List Nat) := do
  let req : SystemLink.Request := {lld, multiple := true}
  let q ← (if lld then Lazy.pass req xs else req.choose xs).toOption
  let us := q.files.toList
  let names := us.map (·.path)
  let w := walk false (rows us)
  let sites := names.zipIdx.filterMap fun (n,f) =>
    if n == "call.o" then some (f, (⟨0,2,1,-4,none,none⟩ : Reloc)) else none
  return (names,clean (rows us) w,(classified (diagnosticTable us w)).errors sites)

private def diagnoseRows (us : List ObjectFile) : Bool × List Nat :=
  let w := walk false (rows us)
  (clean (rows us) w,(classified (diagnosticTable us w)).errors [(0,⟨0,2,1,-4,none,none⟩)])

theorem strong_and_weak :
    diagnoseRows [caller 1] = (true,[0]) ∧
    diagnoseRows [caller 2] = (true,[]) ∧
    diagnoseRows [caller 1,provider 2] = (true,[]) ∧
    diagnoseRows [caller 1,provider 1,provider 1] = (false,[]) ∧
    diagnoseRows [caller 1,provider 2,provider 1] = (true,[]) := by cbv

private def member : Candidate := .object (provider 1) false ((provider 1).summary {})
private def after (b : Nat) : Choosing :=
  {table := {
    index := ({} : Std.HashMap String Nat).insert "f" 0,
    globals := #[⟨"f",none,b != 2,b != 2⟩] }}
private def offered (b : Nat) : Lazy.State :=
  {chosen := after b, members := #[member], offers := ({} : Std.HashMap String Nat).insert "f" 0}

attribute [local cbv_eval] Std.HashMap.getElem?_insert

theorem demand :
    (after 1).wants member = true ∧ (after 2).wants member = false ∧
    ((offered 1).offer "f").isSome = true ∧ ((offered 2).offer "f").isSome = false := by cbv

-- Run the complete archive searches as executable controls too.
private def unselected (lld : Bool) : Bool :=
  inspect lld [.object (caller 1)] == some (["call.o"],true,[0]) &&
  inspect lld [.archive #[caller 1] false] == some ([],true,[]) &&
  inspect lld [.archive #[caller 1] true] == some (["call.o"],true,[0]) &&
  inspect lld [.object (caller 2),archive false] == some (["call.o"],true,[]) &&
  inspect lld [.object (provider 1),archive false] == some (["lib(f.o)"],true,[]) &&
  inspect lld [.object (provider 1),archive true] == some (["lib(f.o)","lib(f.o)"],false,[]) &&
  inspect lld [.object (provider 2),archive true] == some (["lib(f.o)","lib(f.o)"],true,[])

#guard unselected false
#guard unselected true

/-- A later strong definition makes GNU's forward search sufficient.
Bald can revisit an earlier archive for an otherwise unresolved name,
so the two-input backwards case alone would not distinguish its modes. -/
private def backwardsInputs : List Input :=
  [archive false,.object (caller 1),.object (obj "later.o" 1 .absolute)]

#guard inspect false backwardsInputs == some (["call.o","later.o"],true,[])
#guard inspect true backwardsInputs == some (["call.o","lib(f.o)","later.o"],false,[])
#guard inspect false [.object (caller 1),archive false] == some (["call.o","lib(f.o)"],true,[])

#print axioms strong_and_weak
#print axioms demand
end LinkReference.Equivalence.DriverRefusal.Controls
