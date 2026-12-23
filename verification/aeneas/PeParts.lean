import PeStore

/-! A table as parts that are stored one after another. Parts that do not
overlap are all there in the end, for a loader to find. -/
open Aeneas Aeneas.Std Result
open PeBytes (raw)
open PeStore (part store)
namespace PeParts
set_option linter.unusedSimpArgs false

/-- One part of a table. `iat` marks the address tables, and `filler` the
zeros that a fresh table has already. -/
structure Part where
  iat : Bool
  off : Nat
  bytes : List UInt8
  filler : Bool := false

/-- The parts that are written, which leave out the zeros of a fresh table. -/
def written (overlay : Bool) (ps : List Part) : List Part := ps.filter (fun p => overlay || !p.filler)

def run {σ : Type} (step : σ → Bool → Nat → List UInt8 → σ) (v : σ) (ps : List Part) : σ :=
  ps.foldl (fun v p => step v p.iat p.off p.bytes) v

theorem run_append {σ : Type} (step : σ → Bool → Nat → List UInt8 → σ) (v : σ) (x y : List Part) :
    run step v (x ++ y) = run step (run step v x) y := List.foldl_append

theorem written_append (o : Bool) (x y : List Part) : written o (x ++ y) = written o x ++ written o y :=
  List.filter_append ..

/-! Parts that are apart keep their bytes. -/

def Clear (p q : Part) : Prop := p.off+p.bytes.length ≤ q.off ∨ q.off+q.bytes.length ≤ p.off

/-- One buffer, wherever a part belongs. -/
def into (l : List UInt8) (_ : Bool) (k : Nat) (x : List UInt8) : List UInt8 := store l k x

theorem run_length {l : List UInt8} {ps : List Part} (fits : ∀ p ∈ ps, p.off+p.bytes.length ≤ l.length) :
    (run into l ps).length = l.length := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    have len : (store l p.off p.bytes).length = l.length := PeStore.store_length (fits p (by simp))
    change (run into (store l p.off p.bytes) ps).length = _
    rw [ih (fun q hq => by rw [len]; exact fits q (by simp [hq])),len]

theorem run_get {l : List UInt8} {ps : List Part} (fits : ∀ p ∈ ps, p.off+p.bytes.length ≤ l.length) (k : Nat)
    (away : ∀ p ∈ ps, k < p.off ∨ p.off+p.bytes.length ≤ k) : (run into l ps)[k]? = l[k]? := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    have len : (store l p.off p.bytes).length = l.length := PeStore.store_length (fits p (by simp))
    change (run into (store l p.off p.bytes) ps)[k]? = _
    rw [ih (fun q hq => by rw [len]; exact fits q (by simp [hq])) (fun q hq => away q (by simp [hq])),
      PeStore.store_get (fits p (by simp)),ite_eq_right (by have := away p (by simp); omega)]

theorem run_kept {l : List UInt8} {ps : List Part} (fits : ∀ p ∈ ps, p.off+p.bytes.length ≤ l.length) (k n : Nat)
    (away : ∀ p ∈ ps, p.off+p.bytes.length ≤ k ∨ k+n ≤ p.off) : part (run into l ps) k n = part l k n := by
  apply List.ext_getElem?
  intro i
  rw [PeStore.field_get,PeStore.field_get]
  split_ifs with h
  · exact run_get fits _ (fun p hp => by have := away p hp; omega)
  · rfl

theorem run_part {l : List UInt8} {ps : List Part} (fits : ∀ p ∈ ps, p.off+p.bytes.length ≤ l.length)
    (apart : ps.Pairwise Clear) : ∀ p ∈ ps, part (run into l ps) p.off p.bytes.length = p.bytes := by
  induction ps generalizing l with
  | nil => simp
  | cons q ps ih =>
    have len : (store l q.off q.bytes).length = l.length := PeStore.store_length (fits q (by simp))
    have rest : ∀ p ∈ ps, p.off+p.bytes.length ≤ (store l q.off q.bytes).length :=
      fun p hp => by rw [len]; exact fits p (by simp [hp])
    have ⟨first,others⟩ := List.pairwise_cons.mp apart
    intro p hp
    change part (run into (store l q.off q.bytes) ps) _ _ = _
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [run_kept rest _ _ (fun r hr => by have := first r hr; unfold Clear at this; omega)]
      exact PeStore.field_self (fits p (by simp))
    · exact ih rest others p hp

/-- The zeros that a fresh buffer keeps count as written. -/
theorem all_there {l : List UInt8} {ps : List Part} (fits : ∀ p ∈ ps, p.off+p.bytes.length ≤ l.length)
    (apart : ps.Pairwise Clear) (o : Bool) (zero : o = false → l = List.replicate l.length 0)
    (fill : ∀ p ∈ ps, p.filler = true → p.bytes = List.replicate p.bytes.length 0) :
    ∀ p ∈ ps, part (run into l (written o ps)) p.off p.bytes.length = p.bytes := by
  have sub : (written o ps).Sublist ps := List.filter_sublist
  have fits' : ∀ p ∈ written o ps, p.off+p.bytes.length ≤ l.length := fun p hp => fits p (sub.subset hp)
  intro p hp
  by_cases there : p ∈ written o ps
  · exact run_part fits' (apart.sublist sub) p there
  · have skipped : o = false ∧ p.filler = true := by
      simp only [written,List.mem_filter,hp,true_and,Bool.or_eq_true,Bool.not_eq_true',not_or] at there
      exact ⟨by simpa using there.1,by simpa using there.2⟩
    rw [run_kept fits']
    · rw [zero skipped.1,PeStore.field_zeros _ _ _ _ (fits p hp)]
      exact (fill p hp skipped.2).symm
    · intro q hq
      have ne : q ≠ p := fun e => there (e ▸ hq)
      have weak : ps.Pairwise (fun x y => x = y ∨ Clear x y) := apart.imp fun h => .inr h
      have : Std.Symm (fun x y => x = y ∨ Clear x y) := ⟨fun _ _ h => h.elim (fun e => .inl e.symm) (fun a => .inr (Or.symm a))⟩
      have := List.Pairwise.forall_of_forall (fun x _ => .inl rfl) weak (sub.subset hq) hp
      rcases this with h | h
      · exact absurd h ne
      · unfold Clear at h; omega

theorem holds_part {m : PeLink.Tables.Memory} {a : Nat} {l : List UInt8} (h : m.Holds a l) {k n : Nat}
    (room : k+n ≤ l.length) : m.Holds (a+k) (part l k n) := by
  have e : l = l.take k ++ (part l k n ++ (l.drop k).drop n) := by simp [part]
  rw [e,PeLink.Tables.Memory.holds_append,PeLink.Tables.Memory.holds_append] at h
  have := h.2.1
  rwa [List.length_take,Nat.min_eq_left (by omega)] at this

/-! Names. -/

/-- The name that bytes stand for, spelled as in `CoreLink.spell`. -/
def spelled (l : List Std.U8) : String := String.ofList (l.map fun b => Char.ofNat b.val)

/-- A name without a zero byte, which would end it. -/
def Clean (l : List Std.U8) : Prop := ∀ b ∈ l, b.val ≠ 0

private theorem code (b : Std.U8) : (Char.ofNat b.val).toNat = b.val := by
  have : b.val < 256 := b.hmax
  rw [Char.toNat_ofNat,ite_eq_left (by simp only [Nat.isValidChar]; omega)]

theorem ended_spelled (l : List Std.U8) : PeLink.Tables.ended (spelled l) = raw l ++ [0] := by
  simp only [PeLink.Tables.ended,spelled,String.toList_ofList,List.map_map,raw]
  congr 1
  apply List.map_congr_left
  intro b _
  simp only [Function.comp,code]
  apply UInt8.toNat_inj.mp
  have : b.val < 256 := b.hmax
  simp only [Nat.toUInt8_eq,UInt8.toNat_ofNat']
  change b.val%2^8 = b.val
  omega

theorem writable_spelled {l : List Std.U8} (h : Clean l) : PeLink.Tables.writable (spelled l) = true := by
  simp only [PeLink.Tables.writable,spelled,String.toList_ofList,List.all_map,List.all_eq_true,Function.comp,Bool.and_eq_true,
    decide_eq_true_eq,code]
  intro b hb
  have : b.val < 256 := b.hmax
  have := h b hb
  omega

/-! Numbers and new buffers. -/

theorem usize_of (x : Std.U64) (n : Std.Usize) :
    ∃ r, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok r ∧
      match r with
      | .Ok v => v.val = x.val
      | .Err _ => n.val < x.val := by
  unfold core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from core.num.tryFromUScalar
  have : n.val ≤ Std.Usize.max := by scalar_tac
  split <;> rename_i h
  · refine ⟨_,rfl,?_⟩
    have h' := UScalar.cast_inBounds_spec (src_ty := .U64) (tgt_ty := .Usize) x (by scalar_tac)
    simp only [lift, WP.spec_ok] at h'
    exact h'
  · exact ⟨_,rfl,by change n.val < x.val; scalar_tac⟩

/-- A count as 64 bits. -/
theorem widen (n : Std.Usize) : (UScalar.cast .U64 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  refine Nat.lt_of_lt_of_le n.hmax (Nat.pow_le_pow_right (by decide) ?_)
  change System.Platform.numBits ≤ 64
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem same_size (x : Std.U64) (small : x.val < 2^32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  refine Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) ?_)
  change 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem empty (n : Std.Usize) : ∃ v, alloc.vec.from_elem_global core.clone.CloneU8 0#u8 n = ok v ∧
    raw v.val = List.replicate n.val 0 := by
  obtain ⟨v,run,are,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 n rfl)
  exact ⟨v,run,by rw [are]; simp [raw]⟩

end PeParts
