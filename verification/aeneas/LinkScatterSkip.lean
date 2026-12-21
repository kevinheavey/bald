import LinkScatterMask

/-! The per-file 16-bit mask may skip an entire shard. This is exact:
reading a bucket is equivalent to a nonempty unkeyed comparison
list. Keyed rows alone leave the bit clear. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Scatter
set_option maxHeartbeats 2800000

def mask (qs : List Keys.Label) := qs.foldlM note 0#u16

def MaskOf (qs : List Keys.Label) (m : Std.U16) : Prop :=
  mask qs = ok m ∧ ∀ i < 16, probe m i = ok (!(Keys.extrasAt qs i).isEmpty)

variable {n : Std.Usize} {qs : List Keys.Label}

private theorem accumulated (valid : ∀ q ∈ qs, Keys.Legal n q)
    (bounds : ∀ q ∈ qs, q.shard < 16) (m : Std.U16) :
    ∃ v, qs.foldlM note m = ok v ∧ ∀ i, v.val.testBit i = true ↔
      m.val.testBit i = true ∨ ∃ s, (⟨i,.extra s⟩ : Keys.Label) ∈ qs := by
  induction qs generalizing m with
  | nil => exact ⟨m,rfl,by simp⟩
  | cons q qs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨lt,more⟩ := List.forall_mem_cons.mp bounds
    obtain ⟨next,call,test⟩ := noted head lt m
    obtain ⟨v,tail,hit⟩ := ih rest more next
    refine ⟨v,?_,?_⟩
    · rw [List.foldlM_cons,call,bind_tc_ok,tail]
    · intro i
      rw [hit,test,or_assoc]
      simp only [List.mem_cons,exists_or,eq_comm]

theorem masked (valid : ∀ q ∈ qs, Keys.Legal n q) (bounds : ∀ q ∈ qs, q.shard < 16) :
    ∃ m, MaskOf qs m := by
  obtain ⟨m,read,spec⟩ := accumulated valid bounds 0#u16
  refine ⟨m,read,?_⟩
  intro i lt
  rw [tested _ _ lt]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  rw [spec]
  simp only [← Keys.extra_at]
  cases h : Keys.extrasAt qs i with
  | nil => simp
  | cons a rest => simp

theorem MaskOf.skip {m : Std.U16} (h : MaskOf qs m) {i : Nat} (lt : i < 16) :
    probe m i = ok false ↔ Keys.extrasAt qs i = [] := by
  rw [h.2 i lt]
  simp

end LinkReference.Scatter
