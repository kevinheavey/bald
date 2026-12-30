import GapPins
import SlotReuse
import GapTake

/-! An output at 0x1000 with gaps and pinned definitions, for which the assumptions of the proofs about gaps hold. -/
open Aeneas Aeneas.Std Result bald_pe_incr_gaps bald_pe_incr_model
namespace GapExamples

instance : Foreign Unit := ⟨fun _ => ok (alloc.vec.Vec.new _)⟩

def gap (off capacity : Std.U64) : SectionState := ⟨alloc.vec.Vec.new _,0#u32,off,capacity,capacity⟩
def output : OutputState := ⟨alloc.vec.Vec.new _,0#u32,4096#u64,0#u64,4096#u64,0#u64,(0#u64,0#u64),0#u64⟩

def pins : Slice Pinned := .from [⟨1#u128,4400#u64,0#u64⟩,⟨2#u128,4127#u64,0#u64⟩] (by scalar_tac)
def sorted : Slice Std.U64 := .from [4127#u64,4400#u64] (by scalar_tac)
def outputs : Slice OutputState := .from [output] (by scalar_tac)

/-- The gap of 16 bytes at 0x1010 has a pin on its last byte, and the sorted copy shows it. The same gap 16 bytes later is free. -/
theorem pinned : FreeGap.eligible (gap 16#u64 16#u64) pins (some sorted) outputs = ok false ∧
    FreeGap.eligible (gap 32#u64 16#u64) pins (some sorted) outputs = ok true := by
  have copy : ∀ v ∈ some sorted, v.val.Pairwise (·.val ≤ ·.val) ∧ ∀ x, x ∈ v.val ↔ ∃ p ∈ pins.val, p.rva = x := by
    intro v is
    obtain rfl := Option.some.inj is
    refine ⟨by simp [sorted],fun x => ?_⟩
    simp only [sorted,pins,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
    constructor <;> (rintro (h | h) <;> simp [h])
  constructor <;> rw [GapPins.eligible_exact _ pins (some sorted) outputs (by simp [GapPins.start,gap,outputs,output]; scalar_tac) copy] <;>
    simp [GapPins.start,gap,outputs,output,pins]

/-- Six bytes in a slot of eight at 0x1010. One symbol stays at offset two, and one leaves an address outside the slot. -/
def request : reuse.Request := ⟨4096#u64,64#u64,6#u64,8#u64,false,.from [(2#u64,4114#u64),(4#u64,4200#u64)] (by scalar_tac)⟩

def always : core.ops.function.FnOnce Unit Std.U64 Bool := ⟨fun _ _ => ok true⟩

theorem reused : reuse.Request.can_reuse always request (gap 16#u64 8#u64) () = ok true := by
  obtain ⟨_,_,run⟩ := SlotReuse.reuse_exact always request (gap 16#u64 8#u64) () (fun _ => true) (fun _ => rfl)
    (by simp [request,gap]; scalar_tac) (by simp [request,gap]; scalar_tac)
  rw [run]
  simp [SlotReuse.Usable,SlotReuse.Clear,request,gap]

def allowed : core.ops.function.Fn Unit (Std.U64 × Std.U64) Bool :=
  { FnMutInst := { FnOnceInst := ⟨fun _ _ => ok true⟩, call_mut := fun _ _ => ok (true,()) }, call := fun _ _ => ok true }

def gaps : alloc.vec.Vec FreeGap := ⟨.from [gap 8#u64 16#u64,gap 40#u64 40#u64] (by scalar_tac)⟩

/-- The first gap is too small once its start is aligned. So the section goes to 0x1030, into the second, and the rest of that is a new gap. -/
theorem taken : ∃ r left split, Gaps.take_from GapTake.queue allowed gaps (alloc.vec.Vec.new _) (0#u32,4096#u64) 16#u64 16#u64 () = ok (some r,left,split) ∧
    r.1.val = 48 ∧ r.2.1.val = 16 ∧ split.val.length = 1 := by
  have all : gaps.val = [gap 8#u64 16#u64,gap 40#u64 40#u64] := rfl
  obtain ⟨r,left,split,run,_,is⟩ := GapTake.take_exact allowed () (fun _ _ => true) gaps (alloc.vec.Vec.new _) 0#u32 4096#u64 16#u64 16#u64
    (fun _ => alloc.vec.Vec.new _) (fun _ => rfl) (fun _ _ => rfl) (by rw [all]; simp [gap])
    (by rw [all]; simp [gap,GapTake.Sound,GapTake.first,GapTake.up]; scalar_tac) (by simp) (by simp) (by simp; scalar_tac) (by simp; scalar_tac)
  have small : ¬ GapTake.Fits 4096 16 16 (fun _ _ => true) (gap 8#u64 16#u64) := by decide
  have fits : GapTake.Fits 4096 16 16 (fun _ _ => true) (gap 40#u64 40#u64) := by decide
  rw [all] at is
  cases r with
  | none => exact absurd fits (is.2.2 _ (by simp))
  | some r =>
    obtain ⟨off,capacity,used⟩ := r
    obtain ⟨a,g,b,cut,_,ok_,_,offv,capv,rest⟩ := is
    match a, cut with
    | [], cut =>
      obtain ⟨rfl,_⟩ := List.cons.inj cut
      exact absurd ok_ small
    | [_], cut =>
      obtain ⟨_,cut⟩ := List.cons.inj cut
      obtain ⟨rfl,_⟩ := List.cons.inj cut
      have first : GapTake.first 4096 16 (gap 40#u64 40#u64) = 4144 := by decide
      have room : GapTake.room 4096 16 (gap 40#u64 40#u64) = 32 := by decide
      have offv : 4096 + off.val = GapTake.first 4096 16 (gap 40#u64 40#u64) := offv
      change capacity.val = GapTake.taken 16 (GapTake.room 4096 16 _) at capv
      change if capacity.val = GapTake.room 4096 16 (gap 40#u64 40#u64) then _ else _ at rest
      rw [first] at offv
      have offv : off.val = 48 := by omega
      rw [room] at capv rest
      have capv : capacity.val = 16 := capv
      rw [ite_eq_right (by rw [capv]; decide)] at rest
      obtain ⟨_,_,new,_⟩ := rest
      exact ⟨_,left,split,run,offv,capv,by rw [new]; rfl⟩
    | _ :: _ :: _, cut => simp at cut

#print axioms pinned
#print axioms reused
#print axioms taken
end GapExamples
