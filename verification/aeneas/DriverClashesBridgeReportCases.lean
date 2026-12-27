import DriverClashesBridgeReport
import DriverClashesBridgeSample
import DriverReportExtractWitness

open Aeneas Aeneas.Std Result bald_resolve_walk region DriverReportExtractSample
namespace DriverClashesBridge.Production
open Sample

def start (a b : Std.U16) (l r : Std.U32) : Clashes (σ := Unit) :=
  sink (object false a l) (object true b r)

def instanceFor (a b : Std.U16) (l r : Std.U32) :
    Reporter (files a b l r) (Slice Std.U8) (Clashes (σ := Unit)) :=
  reporter (start a b l r).inputs

/-- The very call used by Walk.matched succeeds, via strict_gnu in
DriverReportExtract.reached. The places refer to actual symbol indices. -/
theorem reached :
    let c := start 1#u16 1#u16 0#u32 0#u32
    let p := instanceFor 1#u16 1#u16 0#u32 0#u32
    ∃ out, p.report c arg 1#usize 2#usize false = ok out ∧
      (∃ text, (p.vector out).val = [⟨text,.Duplicate⟩]) ∧
      out.places.val = [⟨.Ok (0#usize,1#usize),1#usize,2#usize⟩] := by
  intro c p
  obtain ⟨out,run,⟨text,err⟩,pos⟩ := DriverReportExtract.reached
  refine ⟨out,run,⟨text,?_⟩,pos⟩
  change (vector out.errors).val = _
  simp [vector,err,error]

private def check (a b : Std.U16) (l r : Std.U32) : Option (List Bool × Nat) :=
  let p := instanceFor a b l r
  match (p.report (start a b l r) arg 1#usize 2#usize false).match with
  | .ok out => some ((p.vector out).val.map (fun e => match e.kind with
      | .Duplicate => true
      | _ => false),out.places.val.length)
  | _ => none

#guard check 1#u16 1#u16 0#u32 0#u32 == some ([true],1)
#guard check 1#u16 1#u16 32#u32 0#u32 == some ([],0)
#guard check 1#u16 1#u16 0#u32 32#u32 == some ([],0)
#guard check 65521#u16 65521#u16 0#u32 0#u32 == some ([],0)
#guard check 65521#u16 1#u16 0#u32 0#u32 == some ([true],1)

#print axioms instanceFor
#print axioms reached
end DriverClashesBridge.Production
