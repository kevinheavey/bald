import BucketWalk
import BucketDimensions

/-! Include empty and invalid bucket heads. Entry 1 starts the only
walk capable of reaching the entire nonempty symbol range. -/
open Aeneas Aeneas.Std Result buckets
open Aeneas.Std.core.result.Result.Insts
namespace Evidence.Bucket

def gnuShape (b : Std.U64) (h a c : Std.U32) : Prop :=
  h = 1#u32 ∧ a = 177670#u32 ∧ c = 177673#u32 ∧ has b probes

def table (b : Std.U64) (a c : Std.U32) : GnuTable :=
  ⟨1#usize,1#usize,6#u32,1#usize,bloomBytes b,chains a c⟩

noncomputable def gnuVisit (b : Std.U64) (h a c : Std.U32) :=
  GnuTable.visit lookup (table b a c) 0#usize (cell h) (seen false false) names

theorem headZero (b : Std.U64) (a c : Std.U32) :
    gnuVisit b 0#u32 a c = ok (.Ok (),seen false false) := by
  simp only [gnuVisit,GnuTable.visit,wordCell,lift,bind_ok,← show idx 0#u32 =
    UScalar.cast .Usize 0#u32 from rfl,cast0,ite_true]

theorem enter (b : Std.U64) (h a c : Std.U32) (i : Std.Usize)
    (step : 1 + i.val = h.val) :
    gnuVisit b h a c = scan b a c false false i := by
  have ne : idx h ≠ 0#usize := by
    have h' : (idx h).val = h.val := index32 h
    scalar_tac
  have sub := checkedSub (idx h) 1#usize i (by simp [idx,step])
  simp only [gnuVisit,GnuTable.visit,wordCell,lift,bind_ok,table,
    ← show idx h = UScalar.cast .Usize h from rfl,ite_eq_right ne,sub,
    core.option.Option.ok_or,CoreOpsTry.branch,scan]

theorem tooFar (h : Std.U32) (over : 3#usize ≤ idx h) :
    ∃ i : Std.Usize, 1 + i.val = h.val ∧ 2#usize ≤ i := by
  have eq : (idx h).val = h.val := index32 h
  have spec := Std.Usize.checked_sub_bv_spec (idx h) 1#usize
  cases e : Std.Usize.checked_sub (idx h) 1#usize with
  | none => rw [e] at spec; scalar_tac
  | some i =>
    rw [e] at spec
    have diff := spec.2.1
    exact ⟨i, by scalar_tac, by scalar_tac⟩

theorem visitAll (b : Std.U64) (h a c : Std.U32) :
    checks (gnuVisit b h a c >>= finish complete_gnu) (gnuShape b h a c) := by
  rcases rows h with rfl|rfl|rfl|over
  · simp [headZero,checks,finish,gnuComplete,gnuMiss,gnuShape]
  · rw [enter b _ a c 0#usize (by simp)]
    simpa [gnuShape,validate] using fullChain b a c
  · rw [enter b _ a c 1#usize (by simp)]
    simpa [gnuShape,validate] using finalLink b a c false
  · obtain ⟨i,eq,high⟩ := tooFar h over
    have ne := (large h over).2.1
    simp [enter b _ a c i eq,outside b a c false false _ high,
      checks,finish,invalidIndex,gnuShape,ne]

#print axioms visitAll
end Evidence.Bucket
