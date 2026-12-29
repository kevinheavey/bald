import DriverIpltEmit
import ApplyStore

/-! Refinement of a stub copy to Aeneas arithmetic, mutable range indexing and
copy_from_slice. Both arithmetic modes give the same file update. -/
open Aeneas Aeneas.Std Result bald_x86_retpoline PltWriter
namespace DriverIpltEmit

def writeStub (checked : Bool) (a : Areas) (out : Slice Std.U8) (j : Std.Usize) : Result (Slice Std.U8) := do
  let i := UScalar.cast .U64 j
  let delta ← if checked then i * 16#u64 else ok (Std.U64.wrapping_mul i 16#u64)
  let p ← if checked then a.code.addr + delta else ok (Std.U64.wrapping_add a.code.addr delta)
  let s ← a.slots.slot j
  let pos ← if checked then a.code.offset + delta else ok (Std.U64.wrapping_add a.code.offset delta)
  let start := UScalar.cast .Usize pos
  let stop ← if checked then start + 16#usize else ok (Std.Usize.wrapping_add start 16#usize)
  let (old,back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    out {start, «end» := stop}
  let b ← x86_64_iplt_jump a.ibt p s
  let data ← core.slice.Slice.copy_from_slice core.marker.CopyU8 old (Array.to_slice b)
  ok (back data)

def view (s : Slice Std.U8) : List Nat := s.val.map (·.val)

theorem writeStub_exact {a : Areas} {n : Nat} (h : Fits a n) (checked : Bool)
    (out : Slice Std.U8) (room : a.offset.val+n*16 ≤ out.val.length)
    (j : Std.Usize) (lt : j.val < n) :
    ∃ out', writeStub checked a out j = ok out' ∧ view out' = store (view out) (copyAt a j.val) := by
  obtain ⟨j',p,s,b,jv,pv,slot,_,run,eq,_,_⟩ := encoded h lt
  have same : j' = j := by scalar_tac
  subst j'
  have size := out.property
  have file := h.offset
  have code := h.code
  have top := h.codeTop
  have small : j.val < 2^64 := by omega
  have cast : (UScalar.cast .U64 j).val = j.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  obtain ⟨d,mul,wmul,dv⟩ := Straight.times64 (UScalar.cast .U64 j) 16#u64 (by rw [cast]; scalar_tac)
  rw [cast] at dv
  change d.val = j.val*16 at dv
  obtain ⟨p',add,wadd,av⟩ := Straight.plus64 a.code.addr d (by rw [dv]; scalar_tac)
  have same : p' = p := by scalar_tac
  rw [same] at add wadd
  have max : Std.Usize.max ≤ Std.U64.max := by
    rcases Std.Usize.bounds_eq with bits | bits
    · rw [bits]; scalar_tac
    · exact bits.le
  obtain ⟨pos,off,woff,ov⟩ := Straight.plus64 a.code.offset d (by omega)
  rw [← file,dv] at ov
  have start : (UScalar.cast .Usize pos).val = a.offset.val+j.val*16 := by
    rw [UScalar.cast_val_eq,ov]
    apply Nat.mod_eq_of_lt
    scalar_tac
  obtain ⟨stop,limit,wlimit,ev⟩ := Straight.plusSize (UScalar.cast .Usize pos) 16#usize (by rw [start]; scalar_tac)
  change stop.val = (UScalar.cast .Usize pos).val+16 at ev
  have len : b.val.length = 16 := by simp
  obtain ⟨old,back,cut,copy,put⟩ := Apply.copy out (Array.to_slice b) (UScalar.cast .Usize pos) stop
    (by omega) (by simp [Array.to_slice,ev]) (by omega)
  refine ⟨back (Array.to_slice b),?_,?_⟩
  · cases checked <;> simp only [writeStub,Bool.false_eq_true,↓reduceIte,bind_ok,mul,wmul,add,wadd,slot,off,woff,limit,wlimit,cut,run] <;> simp [copy]
  · have fits : 16 ≤ out.val.length-(a.offset.val+j.val*16) := by omega
    unfold view
    rw [put]
    simp [List.setSlice!,Array.to_slice,start,min_eq_left fits,store,copyAt,eq,List.map_take,List.map_drop]

/-- A side writer runs after each copy. Its byte stores can be supplied by the
separate proofs of slot initialization and relocation emission. -/
def rounds (checked : Bool) (a : Areas) (side : Nat → Slice Std.U8 → Result (Slice Std.U8))
    (out : Slice Std.U8) : Nat → Result (Slice Std.U8)
  | 0 => ok out
  | i+1 => do
    let before ← rounds checked a side out i
    if hi : i < 2^System.Platform.numBits then
      let after ← writeStub checked a before (Std.Usize.ofNatCore i hi)
      side i after
    else fail .panic

/-- Each prefix of the slice computation realizes the copy log used by entry. -/
theorem rounds_exact {a : Areas} {n : Nat} (h : Fits a n) (checked : Bool)
    (out : Slice Std.U8) (room : a.offset.val+n*16 ≤ out.val.length)
    {other : Nat → List Piece} (sep : Separate a n out.val.length other)
    (side : Nat → Slice Std.U8 → Result (Slice Std.U8))
    (writes : ∀ i < n, ∀ s : Slice Std.U8, s.val.length = out.val.length →
      ∃ t, side i s = ok t ∧ view t = (other i).foldl store (view s)) :
    ∃ t, rounds checked a side out n = ok t ∧ view t = emit a other (view out) n := by
  suffices ∀ m ≤ n, ∃ t, rounds checked a side out m = ok t ∧
      view t = emit a other (view out) m ∧ t.val.length = out.val.length by
    obtain ⟨t,run,eq,_⟩ := this n (Nat.le_refl _)
    exact ⟨t,run,eq⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨out,rfl,rfl,rfl⟩
  | succ m ih =>
    intro le
    have lt : m < n := le
    have hi := Nat.lt_of_lt_of_le lt h.count
    obtain ⟨before,run,eq,len⟩ := ih (by omega)
    obtain ⟨after,copy,put⟩ := writeStub_exact h checked before (by omega)
      (Std.Usize.ofNatCore m hi) (by simpa using lt)
    rw [Std.Usize.ofNatCore_val_eq] at put
    have fits : (copyAt a m).1+(copyAt a m).2.length ≤ (view before).length := by
      simp only [copyAt,width h lt,view,List.length_map,len]
      omega
    have size : after.val.length = out.val.length := by
      have e := (congrArg List.length put).trans (store_length fits)
      simpa [view,len] using e
    obtain ⟨t,extra,result⟩ := writes m lt after size
    refine ⟨t,?_,?_,?_⟩
    · rw [rounds,run,bind_ok,dite_eq_left hi,copy,bind_ok,extra]
    · rw [result,put,eq]
      simp [emit,List.range_succ]
    · have e := (congrArg List.length result).trans (size_of_stores _ _ (fun y mem => by
        rw [show (view after).length = out.val.length by simp [view,size]]
        exact (sep m lt y mem).1))
      simpa [view,size] using e

#print axioms writeStub_exact
#print axioms rounds_exact
end DriverIpltEmit
