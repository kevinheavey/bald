import Visits
import DynArchiveMir

/-! Compare GNU scan order and LLD input order to their Rust definitions.
The bounds are required exactly on the new visit and sweep, including a
possible increment when the map or the group is revisited. -/
open Aeneas Aeneas.Std Result bald_resolve_scan_order
namespace Relr.Dynamic.Archive.Extracted
set_option maxHeartbeats 1600000

private theorem get (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (n : Std.U32)
    (h : v.val[i.val]? = some n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i = ok n := by
  change v.slice.index_usize i = ok n
  unfold Slice.index_usize
  change v.slice.val[i.val]? = some n at h
  simp [h]

theorem lld (s : ScanOrder) (i j : Std.Usize) (h : s.lld) :
    s.key i j = ok (0#u8,i) := by simp [ScanOrder.key,h]

theorem key (s : ScanOrder) (i j : Std.Usize) (r t a b : Std.U32)
    (hi : s.rank.val[i.val]? = some r) (hj : s.rank.val[j.val]? = some t)
    (ha : s.start.val[i.val]? = some a) (hb : s.start.val[j.val]? = some b) :
    (do let (k,u) ← s.key i j
        ok (k.val,u)) = ok (Mir.classOf s.lld r.val t.val i.val j.val a.val b.val,i) := by
  simp only [ScanOrder.key,get _ _ _ hi,get _ _ _ hj,get _ _ _ ha,get _ _ _ hb,bind_ok]
  simp [UScalar.eq_equiv, Mir.classOf]
  split_ifs <;> simp_all

def readVisit (v : Visit) : Mir.Visit := ⟨v.rank.val,v.pass.val,v.archive.val⟩

/-- Under the model bound the checked sum succeeds and the wrapping
sum has the same value. Both translations use the same Boolean addend. -/
private theorem inc (x : Std.U32) (b : Bool)
    (h : x.val + (if b then 1 else 0) < 2^32) :
    ∃ n : Std.U32, (x + core.convert.num.FromU32Bool.from b = ok n ∧
      Std.U32.wrapping_add x (core.convert.num.FromU32Bool.from b) = n) ∧
      n.val = x.val + (if b then 1 else 0) := by
  let y := core.convert.num.FromU32Bool.from b
  have v : y.val = (if b then 1 else 0) := by cases b <;> rfl
  rw [← v] at h ⊢
  have spec := UScalar.add_spec (x := x) (y := y) (by scalar_tac)
  cases e : (x + y : Result Std.U32) <;> rw [e] at spec <;> simp at spec
  refine ⟨_, ⟨rfl, UScalar.eq_of_val_eq ?_⟩, spec⟩
  rw [Std.U32.wrapping_add_val_eq, spec]
  exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using h)

theorem visit (s : ScanOrder) (i : Std.Usize) (v : Visit) (r a : Std.U32)
    (hi : s.rank.val[i.val]? = some r) (ha : s.start.val[i.val]? = some a)
    (h : (Mir.visit r.val a.val (readVisit v)).pass < 2^32) :
    ∃ w, s.next_visit i v = ok w ∧ readVisit w = Mir.visit r.val a.val (readVisit v) := by
  simp only [ScanOrder.next_visit, get _ _ _ hi, get _ _ _ ha, bind_ok, lift,
    core.cmp.impls.OrdU32.cmp]
  rcases lt_trichotomy r.val v.rank.val with lt | eq | gt
  · rw [Nat.compare_eq_lt.mpr lt]
    exact ⟨v,rfl,by simp [Mir.visit, readVisit, lt]⟩
  · rw [compare_eq_iff_eq.mpr eq]
    simp [Mir.visit, readVisit, eq] at h
    simp only [UScalar.lt_equiv]
    obtain ⟨n,hn,e⟩ := inc v.pass (decide (a.val < v.archive.val)) (by
      by_cases hl : a.val < v.archive.val <;> simpa [hl] using h)
    simp only [hn]
    by_cases hl : a.val < v.archive.val <;> simp [Mir.visit,readVisit,e,eq,hl]
  · rw [Nat.compare_eq_gt.mpr gt]
    simp [Mir.visit,readVisit, Nat.not_lt.mpr gt.le, Nat.ne_of_gt gt]

private theorem equal (w v : Visit) :
    Visit.Insts.CoreCmpPartialEqVisit.eq w v = ok (readVisit w == readVisit v) := by
  simp [Visit.Insts.CoreCmpPartialEqVisit.eq, readVisit, UScalar.eq_equiv]
  split_ifs <;> simp_all
  apply Bool.eq_iff_iff.mpr
  simp

theorem sweep (s : ScanOrder) (i j : Std.Usize) (v : Visit) (r a n : Std.U32)
    (hi : s.rank.val[i.val]? = some r) (ha : s.start.val[i.val]? = some a)
    (h : (Mir.visit r.val a.val (readVisit v)).pass < 2^32)
    (hs : (Mir.sweep r.val a.val i.val j.val (readVisit v) n.val).2 < 2^32) :
    (do let (w,k) ← s.next_sweep i (v,n) j
        ok (readVisit w,k.val)) = ok (Mir.sweep r.val a.val i.val j.val (readVisit v) n.val) := by
  obtain ⟨w,hw,ew⟩ := visit s i v r a hi ha h
  simp only [Mir.sweep, ← ew] at hs ⊢
  -- Expose the first bind and keep the continuation generated for this mode.
  rw [show s.next_sweep i (v,n) j = Std.bind (s.next_visit i v) _ from rfl]
  simp only [hw, bind_ok, equal, lift, UScalar.lt_equiv]
  split <;> rename_i same
  · simp only [same, ite_true] at hs
    obtain ⟨k,hk,ek⟩ := inc n (decide (i.val < j.val)) (by
      by_cases hl : i.val < j.val <;> simpa [hl] using hs)
    simp only [hk]
    by_cases hl : i.val < j.val <;> simp [ek,hl]
  · simp

#print axioms sweep
#print axioms lld
#print axioms key
#print axioms visit

end Relr.Dynamic.Archive.Extracted
