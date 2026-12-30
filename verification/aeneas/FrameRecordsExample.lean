import FrameCollectedWitness

/-! The Lean linker's request for a link of a small program, whose `_start` has nine bytes and one unwind record, and what the layout has to give it. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference LinkReference.Frames
open bald_output_apply_types
namespace FrameRecordsExample

/-- What GNU as makes of a `_start` that calls `exit(0)`, between `.cfi_startproc` and `.cfi_endproc`. -/
def program : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,1,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,1,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,64,0,10,0,9,0,184,60,0,0,0,49,255,15,5,0,0,
  0,0,0,0,0,20,0,0,0,0,0,0,0,1,122,82,0,1,120,16,1,27,12,7,8,144,1,0,0,20,0,0,0,28,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,3,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,18,0,1,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,95,115,116,97,114,116,0,32,0,0,0,0,0,0,0,2,0,0,0,1,0,0,0,0,0,0,0,0,
  0,0,0,0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0,46,115,104,115,116,114,116,97,98,0,46,116,101,120,116,0,46,100,97,116,97,0,46,98,115,115,0,46,110,111,116,
  101,46,71,78,85,45,115,116,97,99,107,0,46,114,101,108,97,46,101,104,95,102,114,97,109,101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0,0,0,1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,
  8,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,0,48,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,4,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,208,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,7,0,0,0,5,0,0,0,8,0,0,0,0,0,0,0,
  24,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,72,0,0,0,0,0,0,0,8,0,0,0,2,0,0,0,8,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,9,0,0,0,3,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,200,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,232,0,
  0,0,0,0,0,0,75,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def request : Request := {regular := [program]}
def record : Frames.Record := ⟨1,0,9,[0,0,0,0,0,0,0,0]⟩

private theorem known (r : ResultOf Audit.Input) (yes : (match r with
    | .ok x => x.records.map (fun r => (r.code,r.addend,r.len,r.instructions)) == [(1,0,9,[0,0,0,0,0,0,0,0])]
    | .error _ => false) = true) : ∃ x, r = .ok x ∧ x.records = [record] := by
  cases r with
  | error e => cases yes
  | ok x =>
    have fields := eq_of_beq yes
    refine ⟨x,rfl,?_⟩
    generalize x.records = rs at fields
    match rs with
    | [] => simp at fields
    | [⟨a,b,c,d⟩] =>
      simp only [List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at fields
      obtain ⟨rfl,rfl,rfl,rfl⟩ := fields
      rfl
    | _ :: _ :: _ => simp at fields

theorem ready : ∃ x, Audit.prepare request = .ok x ∧ x.records = [record] := known _ (by decide +kernel)

/-- The program has its code at 0x1000. -/
def places : LinkPlan.Layout := [⟨1,0x1000,0⟩]

/-- **The layout has what `FrameClaims.Records` asks for** if its sections have 52 bytes for the records and 20 for the table (`records`). -/
theorem records_example {o e : bald_layout_merge_types.OutputSection} (frames : o.flags = 2#u64 ∧ o.size = 52#u64) (index : e.flags = 2#u64 ∧ e.size = 20#u64) :
    ∃ x, Audit.prepare request = .ok x ∧ FrameClaims.Records x places o e (FrameRecords.pieces places [record]) := by
  obtain ⟨x,ran,are⟩ := ready
  have := FrameRecords.records (l := places) (o := o) (e := e) ran (by rw [are]; simp) (by rw [are]; decide) (by rw [frames.1,index.1]; decide) (by rw [are,frames.2]; decide) (by rw [are]; decide) (by rw [are,index.2]; rfl)
  rw [are] at this
  exact ⟨x,ran,this⟩

/-- What the collector returns for the object of [FrameObject](FrameObject.lean) lies where the writer looks for it (`shown_places`). -/
theorem places_example (par : bald_par.Par) : ∃ eh, ∃ fs : List bald_eh_frame_collect.bald_layout_script_types.Frag, bald_eh_frame.collect_with_policy (σ := FrameWitness.Modeled) par () FrameWitness.files FrameWitness.names FrameWitness.placements FrameWitness.gnu = ok (.Ok eh) ∧
    eh.frags.val = fs.map FrameWholeLink.frag ∧ fs.map (fun f => (f.out_off.val,f.len.val)) = [(0,24),(24,24)] := by
  obtain ⟨_,_,_,p,_,_,_,id,gave⟩ := FrameObject.taken
  obtain ⟨eh,fs,run,frags,_,shown,_⟩ := FrameCollectedWitness.collected par id gave
  exact ⟨eh,fs,run,frags,FrameRecords.shown_places shown⟩

#print axioms ready
#print axioms records_example
#print axioms places_example
end FrameRecordsExample
