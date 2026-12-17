import SimdCommon
open Aeneas Aeneas.Std Result ControlFlow Error
open Aeneas.Std.FearlessSimd callers Simd
set_option maxHeartbeats 1200000
namespace Archive

theorem times (a b : Std.Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c, a * b = ok c ∧ c.val = a.val * b.val := by
  change ∃ c, UScalar.tryMk .Usize _ = ok c ∧ _
  unfold UScalar.tryMk UScalar.tryMkOpt
  split
  · exact ⟨_, rfl, by simp⟩
  · rename_i hn
    simp at hn
    scalar_tac

theorem pairs (xs ys : List Std.U8) (h : xs.length = ys.length) :
    List.allM (fun (x,y) => do let b ← core.cmp.PartialEqU8.ne x y; ok (¬ b)) (List.zip xs ys)
        = ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pure]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      rw [List.zip_cons_cons, List.allM]
      specialize ih ys h
      simp at ih
      by_cases he : x = y
      · subst y; simpa using ih
      · simp [he, pure]

theorem compare (s t : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s t = ok (decide (s.val = t.val)) := by
  unfold core.slice.cmp.PartialEqSlice.eq
  split
  · exact pairs _ _ (by assumption)
  · rename_i h
    have hn : s.val ≠ t.val := fun e => h (congrArg List.length e)
    simp [hn]

theorem allBits (v : Mask16) (h : bits16 v = 65535#u64) : ∀ j, v j = true := by
  intro j
  rw [← MaskProofs.bits v j, h]
  exact (show ∀ k : Fin 16, (65535#u64).bv.getLsbD k.val = true by decide +kernel) j

def entry (s : Slice Std.U8) (w k : Nat) := s.val.slice (k*w) ((k+1)*w)

def Repeats (v : Bytes16) (p : Slice Std.U8) (w : Nat) :=
  ∀ j : Fin 16, some (v j) = p.val[j.val % w]?.map U8.bv

def Scanned (s p : Slice Std.U8) (w first : Nat) (i : Std.Usize) :=
  ∃ k, i.val = k*w ∧ first < k ∧ i.val ≤ s.val.length ∧
    ∀ r, first ≤ r → r < k → entry s w r = p.val

theorem advance (s p : Slice Std.U8) (w first : Nat) (i e : Std.Usize)
    (hw : w = 4 ∨ w = 8) (hp : p.val.length = w)
    (h : Scanned s p w first i) (he : e.val = i.val + 16) (hl : e.val ≤ s.val.length)
    (v wanted : Bytes16) (hv : ∀ j : Fin 16, v j = (s.val[i.val+j.val]'(by omega)).bv)
    (hr : Repeats wanted p w) (hm : bits16 (equalBytes v wanted) = 65535#u64) :
    Scanned s p w first e := by
  obtain ⟨k,hk,hf,hi,prev⟩ := h
  refine ⟨k+16/w, ?_, Nat.lt_of_lt_of_le hf (Nat.le_add_right _ _), hl, ?_⟩
  · rcases hw with rfl | rfl <;> omega
  intro r hr0 hr1
  by_cases old : r < k
  · exact prev r hr0 old
  have bound : (r+1)*w ≤ s.val.length := by rcases hw with rfl | rfl <;> omega
  unfold entry
  apply List.ext_getElem
  · rw [List.slice_length]
    rcases hw with rfl | rfl <;> omega
  intro j _ hj
  let b : Fin 16 := ⟨r*w+j-i.val, by rcases hw with rfl | rfl <;> omega⟩
  have hb : i.val + b.val = r*w+j := by
    dsimp [b]
    rcases hw with rfl | rfl <;> omega
  have hmod : b.val % w = j := by
    dsimp [b]
    rcases hw with rfl | rfl <;> omega
  have hvw : v b = wanted b := beq_iff_eq.mp (allBits _ hm b)
  have hv' := hr b
  rw [← hvw, hv b, hmod, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hv'
  rw [List.getElem_slice _ _ _ _ ⟨bound, by rcases hw with rfl | rfl <;> omega⟩]
  apply UScalar.eq_of_val_eq
  simp only [hb] at hv'
  exact congrArg BitVec.toNat hv'

theorem vector (s p : Slice Std.U8) (w first : Nat) (i : Std.Usize)
    (hw : w = 4 ∨ w = 8) (hp : p.val.length = w)
    (hs : s.val.length + 16 ≤ Usize.max) (h : Scanned s p w first i)
    (wanted : Bytes16) (hr : Repeats wanted p w) :
    ∃ e, end_loop0 () s i wanted = ok e ∧ Scanned s p w first e := by
  have hi : i.val ≤ s.val.length := by obtain ⟨_,_,_,hl,_⟩ := h; exact hl
  unfold end_loop0
  rw [loop.eq_def, end_loop0.body]
  obtain ⟨e,he,hev⟩ := Scan.plus i 16#usize (by scalar_tac)
  simp at hev
  by_cases hl : e.val ≤ s.val.length
  · obtain ⟨f,t,v,hf,ht,hv,hb⟩ := MaskProofs.load s i (by omega)
    rw [he] at hf
    simp at hf
    subst f
    unfold Scan.part at ht
    have hc : e ≤ s.len := by simpa using hl
    simp only [he, bind_ok, ite_eq_left hc, ht, hv, lift, bne_iff_ne]
    by_cases hm : bits16 (equalBytes v wanted) = 65535#u64
    · simp only [hm, ne_eq, not_true_eq_false, ite_false, bind_ok]
      have hd : s.val.length - e.val < s.val.length - i.val := by omega
      exact vector s p w first e hw hp hs (advance s p w first i e hw hp h hev hl v wanted hb hr hm) wanted hr
    · simp only [ite_eq_left hm, bind_ok]
      exact ⟨i, rfl, h⟩
  · simp [he, hl, h]
termination_by s.val.length - i.val
decreasing_by exact hd

def Boundary (s p : Slice Std.U8) (w first k : Nat) :=
  first < k ∧ k*w ≤ s.val.length ∧
  (∀ r, first ≤ r → r < k → entry s w r = p.val) ∧
  ((k+1)*w ≤ s.val.length → entry s w k ≠ p.val)

theorem scalar (s p : Slice Std.U8) (w : Std.Usize) (first : Nat) (i : Std.Usize)
    (hw : w.val = 4 ∨ w.val = 8)
    (hs : s.val.length + 16 ≤ Usize.max) (h : Scanned s p w.val first i) :
    ∃ e k, end_loop1 w s p i = ok e ∧ e.val = k*w.val ∧ Boundary s p w.val first k := by
  obtain ⟨k,hk,hf,hi,prev⟩ := h
  obtain ⟨e,he,hev⟩ := Scan.plus i w (by omega)
  have ek : e.val = (k+1)*w.val := by rw [Nat.add_mul, one_mul, ← hk, hev]
  unfold end_loop1
  rw [loop.eq_def, end_loop1.body]
  by_cases hl : e.val ≤ s.val.length
  · obtain ⟨t,ht,htv⟩ := Scan.sub s i e (by omega) hl
    have et : t.val = entry s w.val k := by rw [htv, hk, ek]; rfl
    unfold Scan.part at ht
    have hc : e ≤ s.len := by simpa using hl
    simp only [he, bind_ok, ite_eq_left hc, ht, compare, decide_eq_true_eq]
    by_cases same : t.val = p.val
    · simp only [ite_eq_left same, bind_ok]
      have hd : s.val.length - e.val < s.val.length - i.val := by omega
      apply scalar s p w first e hw hs
      refine ⟨k+1, ek, by omega, hl, ?_⟩
      intro r hr hr'
      by_cases h : r = k
      · exact h ▸ et.symm.trans same
      · exact prev r hr (by omega)
    · simp only [ite_eq_right same, bind_ok]
      exact ⟨i,k,rfl,hk,hf,hk ▸ hi,prev,fun _ => fun eq => same (et.trans eq)⟩
  · have hc : ¬ e ≤ s.len := by simpa using hl
    simp only [he, bind_ok, ite_eq_right hc]
    exact ⟨i,k,rfl,hk,hf,hk ▸ hi,prev,fun h => (hl (ek.symm ▸ h)).elim⟩
termination_by s.val.length - i.val
decreasing_by exact hd

def broadcast (w : Std.Usize) (p : Slice Std.U8) : Result Bytes16 :=
  if w = 4#usize then do
    let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 p
    let a ← core.result.Result.expect core.fmt.DebugTryFromSliceError r (toStr "GNU offset width")
    let x ← core.num.U32.from_ne_bytes a
    ok (wordBytes (splat32 () x))
  else do
    let r ← core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 p
    let a ← core.result.Result.expect core.fmt.DebugTryFromSliceError r (toStr "GNU offset width")
    let x ← core.num.U64.from_ne_bytes a
    ok (doubleWordBytes (splat64 () x))

theorem repeatPattern (w : Std.Usize) (p : Slice Std.U8)
    (hw : w = 4#usize ∨ w = 8#usize) (hp : p.val.length = w.val) :
    ∃ v, broadcast w p = ok v ∧ Repeats v p w.val := by
  rcases hw with rfl | rfl <;> simp at hp <;>
    simp [broadcast, core.array.TryFromArrayCopySlice.try_from, Slice.length, hp,
      core.result.Result.expect, core.num.U32.from_ne_bytes, core.num.U64.from_ne_bytes] <;>
    intro j
  · unfold wordBytes splat32 core.num.U32.from_le_bytes
    rw [leByte _ _ _ (by simp; omega)]
    simp [List.getElem?_eq_getElem (show j.val % 4 < p.val.length by omega)]
  · unfold doubleWordBytes splat64 core.num.U64.from_le_bytes
    rw [leByte _ _ _ (by simp; omega)]
    simp [List.getElem?_eq_getElem (show j.val % 8 < p.val.length by omega)]

/-- The returned entry index is the exclusive end of the maximal run equal to
the selected entry. A trailing incomplete word cannot extend the run. -/
theorem offsets (s : Slice Std.U8) (first w : Std.Usize)
    (hw : w = 4#usize ∨ w = 8#usize) (hs : s.val.length ≤ Isize.max.toNat)
    (hf : (first.val + 1) * w.val ≤ s.val.length) :
    ∃ z, callers.«end» w () s first = ok z ∧ first.val < z.val ∧
      z.val*w.val ≤ s.val.length ∧
      (∀ k, first.val ≤ k → k < z.val → entry s w.val k = entry s w.val first.val) ∧
      ((z.val+1)*w.val ≤ s.val.length → entry s w.val z.val ≠ entry s w.val first.val) := by
  have hw' : w.val = 4 ∨ w.val = 8 := by rcases hw with rfl | rfl <;> simp
  have hs' := room s hs
  have hf' : first.val*w.val+w.val ≤ s.val.length := by simpa [Nat.add_mul] using hf
  obtain ⟨a,ha,hav⟩ := times first w (by omega)
  obtain ⟨j,hj,hjv⟩ := Scan.plus first 1#usize (by
    simp; rcases hw' with hw' | hw' <;> rw [hw'] at hf <;> omega)
  simp at hjv
  obtain ⟨b,hb,hbv⟩ := times j w (by rw [hjv]; omega)
  rw [hjv] at hbv
  obtain ⟨p,hp,hpv⟩ := Scan.sub s a b (by rw [hbv,Nat.add_mul,one_mul,hav]; omega) (by omega)
  have plen : p.val.length = w.val := by
    rw [hpv, List.slice_length, hav, hbv, Nat.add_mul, one_mul]
    omega
  have pe : p.val = entry s w.val first.val := by rw [hpv,hav,hbv]; rfl
  obtain ⟨v,hv,hr⟩ := repeatPattern w p hw plen
  have init : Scanned s p w.val first.val b := by
    refine ⟨first.val+1, hbv, by omega, by omega, ?_⟩
    intro r hr hr'
    rw [show r = first.val by omega, pe]
  obtain ⟨e,he,he'⟩ := vector s p w.val first.val b hw' plen (by omega) init v hr
  obtain ⟨i,k,hi,hik,bound⟩ := scalar s p w first.val e hw' (by omega) he'
  obtain ⟨z,hz,hzv⟩ := divide i w (by omega)
  rw [hik, Nat.mul_div_cancel _ (by omega)] at hzv
  refine ⟨z, ?_, ?_⟩
  · have check : massert ((w = 4#usize) || (w = 8#usize)) = ok () := by
      rcases hw with rfl | rfl <;> simp [massert]
    unfold Scan.part at hp
    unfold broadcast at hv
    simp only [callers.«end», check, bind_ok, ha, hj, hb, hp, lift, hv, he, hi, hz]
  · unfold Boundary at bound
    rw [pe] at bound
    rw [hzv]
    exact bound

#print axioms offsets
end Archive
