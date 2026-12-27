import DriverClashNative
import DriverClashJoinControls

/-! Use the two actual provider names as keys for the walk's foreign
table. The sample files provide the two occurrence indices. This checks
the join and transport, not parsing or construction of the intern table. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases DriverClashesBridge
namespace LinkReference.Equivalence.DriverClashNative.Controls
open DriverGnuDomain DriverMergeErrorExtract DriverProductionDuplicate DriverClashJoin
open _root_.bald_resolve_shard_state.bald_args_diagnostics (ResolveError)
open private worker from DriverClashJoinControls
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- .strtab starts at 0x1f2 and st_name is one. Change only a.o. -/
def renamed := DriverUnifiedScope.pairFiles ⟨LinkShared.second.data.set! 0x1f3 103⟩

private def key (fs : CoreLink.Files) (path : String) : Option Nat := do
  let file ← fs.read path
  return Relr.Elf.bytes file 0x1f3

theorem edit :
    key Clash.files "a.o" = some 102 ∧ key renamed "a.o" = some 103 ∧
    key renamed "b.o" = some 102 ∧ renamed.read "b.o" = Clash.files.read "b.o" := by
  refine ⟨?_,?_,?_,rfl⟩ <;> decide +kernel

/-- Index zero stores the first key. A different second key sees
a fresh slot. Neither the reporter nor the sort tests for equality. -/
private def run (fs : CoreLink.Files) (warnings : Option Unit) (failBody : Bool) := do
  let a ← key fs "a.o"
  let b ← key fs "b.o"
  let t := { SymbolStepCases.table with
    number := fun state f _ =>
      ok (⟨if f = 0#usize then 1#usize else 2#usize,
           if f = 0#usize || a == b then 0#u32 else 1#u32,false⟩,state)
    global := fun state _ _ id =>
      ok (if id = 0#u32 then state.getD fresh else fresh,some) }
  let w : Worker Unit Unit Unit := { worker 0#u32 with
    T := Option (bald_resolve_types.Global (σ := Unit)), inst := t, t := none
    names := fun _ => Slice.from [102#u8] (by scalar_tac) }
  let i := Walk.inputs 1#u16 1#u16 0#u32 0#u32
  let items := Drain.work (.from [()] (by scalar_tac)) [()] [()]
  let raw ← got (bald_par.each (fun _ => (w.job i).call) items.val)
  let suffix := fun l k j : Nat => if (l,k,j) = (7,0,0) then " at a.o" else "wrong slot"
  let rows := Drain.shard_out warnings false 7 suffix raw
  let sent := resolve_finish (fun es => ⟨es,.refl _⟩) [] (rows.map DriverFinishBridge.errors) []
  let emitted := raw.flatMap DriverFinishBridge.errors
  let render := fun (es : List ResolveError) (lld : Bool) =>
    if lld then "lld" else String.join (es.map ResolveError.message)
  let v := report render (fun s => "resolution: " ++ s) (fun _ => .ok ()) sent
  let body := fun _ : Unit => if failBody then Except.error "body" else .ok ()
  let result := through v body (fun _ => .error "diagnosis" : Unit → Except String Unit)
  let tag ← match result.match with
    | .ok (.Err e) => some e
    | _ => none
  return (emitted.map isDuplicate,tag == "resolution: " ++
    String.join (emitted.map (fun (e : ResolveError) => e.message ++ " at a.o")),tag == "body",tag == "diagnosis")

#guard run Clash.files none true == some ([true],true,false,false)
#guard run Clash.files (some ()) true == some ([true],false,true,false)
#guard run renamed none true == some ([],false,true,false)

#guard run renamed none false == some ([],false,false,true)
#guard run Clash.files none false == some ([true],true,false,false)

#print axioms edit
#print axioms run
end LinkReference.Equivalence.DriverClashNative.Controls
