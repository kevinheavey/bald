import DriverWriterFrameJoinRows
import ClassWords

/-! Repack the actual six serial results as six singleton runs. This
supplies the parallel placement interface on exactly the PC rows,
without identifying how a parallel classifier groups runs. -/
open Aeneas Aeneas.Std Result
open DriverProductionFrames DriverProductionFramesPacked
open bald_layout_bin_serial
open bald_layout_bin_serial.bald_layout_bin_chunks (PackedClass SecClass FileMergeId)
open bald_layout_merge_types (OutputSectionId MergeMapId)
namespace LinkReference.Equivalence.DriverWriterFrameJoin
open DriverWriterAbsent DriverPositiveExample
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def noMerge : core.ops.function.Fn Unit FileMergeId MergeMapId :=
  ⟨⟨⟨fun _ _ => fail .panic⟩,fun _ _ => fail .panic⟩,fun _ _ => fail .panic⟩

def copy (p : _root_.bald_layout_bin_chunks.PackedClass) : PackedClass :=
  ⟨p.code,p.low,p.high⟩

def encode (c : SecClass) : Result PackedClass :=
  match c with
  | .Dropped => do let p ← _root_.bald_layout_bin_chunks.PackedClass.new .Dropped; ok (copy p)
  | .Normal k n => do let p ← _root_.bald_layout_bin_chunks.PackedClass.new (.Normal k n); ok (copy p)
  | _ => fail .panic

theorem normal (k : Std.U32) (le : k.val < 6) :
    ∃ old, encode (.Normal k 0#u64) = ok old ∧ old.get = ok (.Normal k 0#u64) := by
  obtain ⟨p,made,back⟩ := ClassWords.read_back (.Normal k 0#u64)
    (by change k.val < 2^32 - 6; omega)
  refine ⟨copy p,by simp only [encode,made,bind_ok],?_⟩
  unfold _root_.bald_layout_bin_chunks.PackedClass.get at back
  unfold bald_layout_bin_serial.bald_layout_bin_chunks.PackedClass.get
  simp only [copy]
  split at back
  · simp at back
  · simp [_root_.bald_layout_bin_chunks.FileMergeId.from_u32] at back
  · simp at back
  · simp at back
  · simp at back
  split <;> try contradiction
  simp only [_root_.bald_layout_bin_chunks.ChunkId.from_u32,
    _root_.bald_layout_bin_chunks.PackedClass.NORMAL,bind_ok,lift] at back
  simp only [bald_layout_bin_serial.bald_layout_bin_chunks.ChunkId.from_u32,
    bald_layout_bin_serial.bald_layout_bin_chunks.PackedClass.NORMAL,bind_ok,lift]
  cases hs : p.code - 5#u32 <;>
    cases ht : core.convert.num.FromU64U32.from p.high <<< 32#i32 <;>
    simp_all

variable {out : bald_layout_script_types.OutSecs} {ps : DriverWriterAbsent.Places}

theorem six (h : classified out ps) : ps.length = 6 := by
  have eq := (Sample.placed h).length_eq
  exact eq.symm.trans (by kernel_rfl)

def starts (h : classified out ps) : Slice (OutputSectionId × Std.U64) :=
  .from ps (by rw [six h]; scalar_tac)

theorem fits (h : classified out ps) : ∀ x ∈ (starts h).val, x.1.val < 2^32 - 3 := by
  obtain ⟨size,valid⟩ := Sample.indices h
  intro x m
  rw [starts,Slice.from_val] at m
  have lt := valid x m
  omega

/-- Each row agrees in both target and offset after writing and reading
the packed words through two different generated crates. -/
theorem packed (h : classified out ps) (f i : Nat) :
    ∃ old new c, Decision PC.program.link.source f i c ∧ encode c = ok old ∧
      old.get = ok c ∧ PlacedClasses.Fit noMerge () (starts h) c ∧
      runs.place_class noMerge old (starts h) () = ok new ∧
      Sample.place ps f i = stage new := by
  unfold Sample.place
  split
  · obtain ⟨p,made,back⟩ := ClassWords.read_back .Dropped trivial
    have code : (copy p).get = ok .Dropped := by
      unfold _root_.bald_layout_bin_chunks.PackedClass.get at back
      unfold bald_layout_bin_serial.bald_layout_bin_chunks.PackedClass.get
      simp only [copy]
      split at back
      · split <;> simp_all
      · simp [_root_.bald_layout_bin_chunks.FileMergeId.from_u32] at back
      · simp at back
      · simp at back
      · simp at back
      · simp only [_root_.bald_layout_bin_chunks.ChunkId.from_u32,
          _root_.bald_layout_bin_chunks.PackedClass.NORMAL,bind_ok,lift] at back
        cases hs : p.code - 5#u32 <;>
          cases ht : core.convert.num.FromU64U32.from p.high <<< 32#i32 <;>
          simp [*] at back
    obtain ⟨new,run,row⟩ := PlacedClasses.class_placed (merges := noMerge) (merge := ())
      (starts := starts h) code trivial
    refine ⟨_,new,.Dropped,.dropped,by simp only [encode,made,bind_ok],code,trivial,run,?_⟩
    change PlacedClasses.read new = _ at row
    unfold stage
    rw [row]; simp [bald_layout_placement.DROPPED,bald_layout_placement.PlacementTarget.DROPPED]
  · rename_i v hit
    obtain ⟨j,_,at_⟩ := Option.bind_eq_some_iff.mp hit
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    rw [six h] at lt
    let k : Std.U32 := UScalar.ofNatCore j (by scalar_tac)
    have n : k.val = j := by simp [k]
    obtain ⟨old,enc,code⟩ := normal k (by omega)
    have fit : PlacedClasses.Fit noMerge () (starts h) (.Normal k 0#u64) :=
      ⟨v.1,v.2,by rw [starts,Slice.from_val,n]; exact at_,by scalar_tac⟩
    obtain ⟨new,run,id,start,here,target,offset⟩ := PlacedClasses.class_placed code fit
    refine ⟨old,new,_,.normal _ _,enc,code,fit,run,?_⟩
    rw [starts,Slice.from_val,n] at here
    have same : (id,start) = v := Option.some.inj (here.symm.trans at_)
    subst v
    have small := (Sample.indices h).2 _ (List.mem_of_getElem? at_)
    rw [(Sample.indices h).1] at small
    have word : (~~~id).val + id.val = 2^32 - 1 := by
      change id.val < 3 at small
      have : id = 0#u32 ∨ id = 1#u32 ∨ id = 2#u32 := by scalar_tac
      rcases this with rfl | rfl | rfl <;> decide +kernel
    unfold stage
    congr 1
    · exact UScalar.eq_of_val_eq (by exact Nat.add_right_cancel (word.trans target.symm))
    · exact UScalar.eq_of_val_eq (by simpa using offset.symm)

theorem binned (h : classified out ps) :
    Binned PC.program.link.source (Sample.stage out ps) (table ps) := by
  refine DriverProductionFramesPacked.binned ?_ (fun _ _ _ _ => borrow out)
    (bounds ps).1 (bounds ps).2
  intro f i row here
  obtain ⟨old,new,c,d,_,code,fit,run,same⟩ := packed h f i
  refine ⟨Unit,noMerge,(),starts h,old,new,c,d,code,fit,fits h,run,?_⟩
  simp only [Sample.stage] at here
  split at here
  · exact (Option.some.inj here).symm.trans same
  · contradiction

#print axioms normal
#print axioms packed
#print axioms binned
end LinkReference.Equivalence.DriverWriterFrameJoin
