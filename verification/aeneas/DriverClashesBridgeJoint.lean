import DriverClashesBridgeWalkCases
import DriverClashesBridgeReportCases

/-! Extra composition check after checking both adapters independently on
the unmodified catalog outputs. In a scratch directory give the shared
ResolveWalk the module name ReportWalk and replace its outer namespace
and matching end with reporter_walk. In copies of DriverReportExtract*
and DriverClashesBridgeReport* adjust only the corresponding import and
open directives. Use the original ELF modules and a single common
DriverClashesBridge. No generated definition bodies change. -/
open Aeneas Aeneas.Std Result
namespace DriverClashesBridge.Joint
open LinkReference.Equivalence.DriverProductionDuplicate

/-- Compare the concrete policy, file order, first globals, flags, symbol
section indices and values. Neither foreign instance determines the other. -/
theorem joined {σ τ : Type} [bald_resolve_walk.Foreign σ] [reporter_walk.Foreign τ]
    [reporter_walk.Calls τ] (i : bald_resolve_walk.Inputs (σ := σ)) (j : reporter_walk.Inputs (σ := τ))
    (same : Production.view j = Walk.view i)
    (convertName : bald_resolve_walk.bald_global_name.ShortBytes (σ := σ) →
      reporter_walk.bald_global_name.ShortBytes (σ := τ)) :
    Clashes i (Walk.hear (Production.reporter j) convertName) (Production.reporter j).vector :=
  Walk.clashes _ _ same convertName

theorem sample :
    let i := Walk.inputs 1#u16 1#u16 0#u32 0#u32
    let p := Production.instanceFor 1#u16 1#u16 0#u32 0#u32
    let c := Production.start 1#u16 1#u16 0#u32 0#u32
    let h := Walk.hear p (σ := Unit) (fun _ => Sample.x)
    Clashes i h p.vector ∧ ∃ out, h.report c
      { SymbolStepCases.fresh with «def» := .Section ⟨0#u32,1#u32⟩, rank := 3#u8 }
      1#usize 2#usize ⟨false⟩ = ok out ∧ (∃ text, (p.vector out).val = [⟨text,.Duplicate⟩]) ∧
      out.places.val = [⟨.Ok (0#usize,1#usize),1#usize,2#usize⟩] := by
  intro i p c h
  exact ⟨(Walk.matched _ _ _ _ p).1,Production.reached⟩

#print axioms joined
#print axioms sample

open bald_resolve_walk SymbolStepCases
/-- Run the extracted walk through the extracted reporter. The test table
assigns both files to one name and supplies the two different symbol indices. -/
def run (a b : Std.U16) (l r : Std.U32) : Option (List Bool × List Nat) := do
  let i := Walk.inputs a b l r
  let p := Production.instanceFor a b l r
  let c := Production.start a b l r
  let h := Walk.hear p (σ := Unit) (fun _ => Sample.x)
  let t := { table with
    number := fun state f _ =>
    ok (⟨if f = 0#usize then 1#usize else 2#usize,0#u32,false⟩,state) }
  let (_,_,_,out) ← got (walk_shard t h i none (list [])
    ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ c)
  let pos ← match out.places.val with
    | [] => some []
    | [⟨.Ok (a,b),f,j⟩] => some [a.val,b.val,f.val,j.val]
    | _ => none
  return ((p.vector out).val.map isDuplicate,pos)

#guard run 1#u16 1#u16 0#u32 0#u32 == some ([true],[0,1,1,2])
#guard run 1#u16 1#u16 32#u32 0#u32 == some ([],[])
#guard run 1#u16 1#u16 0#u32 32#u32 == some ([],[])
#guard run 65521#u16 65521#u16 0#u32 0#u32 == some ([],[])
end DriverClashesBridge.Joint
