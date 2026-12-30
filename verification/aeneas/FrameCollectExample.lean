import FrameSerial
import FrameRetain
import Evaluate

/-! Two files with a function each. Their headers say the same, so the output has one header and both descriptions. The second file also has a description of a dropped function. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
open bald_input_types
open FrameSerial FrameGather FrameParse
namespace FrameCollectExample
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- The key of a header is a number here. -/
def eq : core.cmp.Eq Nat := { partialEqInst := { eq := fun a b => ok (decide (a = b)) } }
def hash : core.hash.Hash Nat := ⟨fun _ _ h => ok h⟩
def header : CachedCie := ⟨0#u32,0x1b#u8,false⟩
def first : Input Nat := ⟨⟨0#u32,2#u32⟩,header,24#usize,7,[⟨24#usize,48#usize,true⟩]⟩
def second : Input Nat := ⟨⟨1#u32,2#u32⟩,header,24#usize,7,[⟨24#usize,56#usize,true⟩,⟨56#usize,80#usize,false⟩]⟩
def records (x : Input Nat) : List Rec := FrameParse.cie x.cie x.stop :: x.kept
def ids : Slice InputSectionId := .from [first.file,second.file] (by simp; scalar_tac)
def parsed := [(alloc.vec.Vec.from (records first) (by simp [records,first,Input.kept,FrameParse.kept]; scalar_tac),alloc.vec.Vec.from [7] (by simp; scalar_tac)),
  (alloc.vec.Vec.from (records second) (by simp [records,second,Input.kept,FrameParse.kept]; scalar_tac),alloc.vec.Vec.from [7] (by simp; scalar_tac))]

theorem gives : List.Forall₂ Gives [first,second] (ids.val.zip parsed) := by
  simp only [ids,parsed,Slice.from_val,List.zip_cons_cons,List.zip_nil_right]
  refine .cons ⟨rfl,rfl,?_⟩ (.cons ⟨rfl,rfl,?_⟩ .nil) <;> simp [Input.kept,FrameParse.kept,first,second,records]

theorem serial_example : ∃ eh, collect_serial eq hash ids (.from parsed (by simp [parsed]; scalar_tac)) = ok (.Ok eh) ∧ Made eh [first,second] :=
  serial eq hash (fun _ _ => rfl) ids (.from parsed (by simp [parsed]; scalar_tac)) (by simp [ids,parsed]) [first,second] (by rw [alloc.vec.Vec.from_val]; exact gives)
    (by rw [alloc.vec.Vec.from_val]; simp [FrameGather.count,parsed,records,first,second,Input.kept,FrameParse.kept])
    (by rw [alloc.vec.Vec.from_val]; simp [total,bytes,parsed,records,first,second,header,Input.kept,kept,cie,record])

theorem parallel_example (par : bald_par.Par) : ∃ eh, bald_eh_frame_collect.parallel.collect_parallel eq hash par ids (.from parsed (by simp [parsed]; scalar_tac)) = ok (.Ok eh) ∧ Made eh [first,second] :=
  parallel eq hash (fun _ _ => rfl) par ids (.from parsed (by simp [parsed]; scalar_tac)) (by simp [ids,parsed]) [first,second] (by rw [Slice.from_val]; exact gives)
    (by rw [Slice.from_val]; simp [FrameGather.count,parsed,records,first,second,Input.kept,FrameParse.kept])
    (by rw [Slice.from_val]; simp [total,bytes,parsed,records,first,second,header,Input.kept,kept,cie,record]) (by simp [parsed]; scalar_tac)

/-- The records of a section with two headers. The description belongs to the second, so the first goes. -/
def two : alloc.vec.Vec Rec := .from [⟨0#u32,24#u32,0#u32,0x1b#u8,.Cie⟩,⟨24#u32,24#u32,1#u32,0x1b#u8,.Cie⟩,⟨48#u32,24#u32,1#u32,0x1b#u8,.Fde⟩] (by simp; scalar_tac)
def keys : alloc.vec.Vec Std.U32 := .from [5#u32,7#u32] (by simp; scalar_tac)
def blank : Slice Std.U32 := .from [0xffffffff#u32,0xffffffff#u32] (by simp; scalar_tac)

run_def numbers : bald_eh_frame_runs.cies.renumber Owners.Insts.Bald_eh_frame_runsCiesOwned (alloc.vec.Vec.deref two) blank

theorem retain_example : ∃ records' keys', retain_live_cies two keys = ok (records',keys') ∧ records'.val.map (·.payload.val) = [0,0] ∧ keys'.val = [7#u32] := by
  obtain ⟨records',keys',run,a,b⟩ := FrameRetain.retain_exact two keys blank numbers (by decide +kernel) numbers_run (by decide +kernel) (by decide +kernel)
  exact ⟨records',keys',run,by rw [a]; decide +kernel,by rw [b]; decide +kernel⟩

/-- The header and the description of the first file, both with the place of the header in the output. -/
def out : List (Item Nat × Nat) := [(⟨first.file,cie header 24#usize,7⟩,0),(⟨first.file,record 24#usize 48#usize 0#u32 0x1b#u8 .Fde,7⟩,0)]

theorem linked : Linked out := by
  have own : owner out 7 = some 0 := by simp [owner,out,isFde,List.findIdx?_cons,cie,record,header]
  intro i x c h
  match i with
  | 0 => cases Option.some.inj h; exact ⟨own,rfl⟩
  | 1 => cases Option.some.inj h; exact ⟨own,(by decide : (0 : Nat) < 1)⟩
  | n+2 => simp [out] at h

/-- With one key, the output has one header, and all descriptions name it. -/
theorem shared_example : ∃ c, isFde c.record = false ∧ out = (c,0) :: (fdes out).map (·,0) :=
  (shared linked (k := 7) (by simp [out])).resolve_left (by simp [out])

#print axioms shared_example
#print axioms retain_example
#print axioms serial_example
#print axioms parallel_example
end FrameCollectExample
