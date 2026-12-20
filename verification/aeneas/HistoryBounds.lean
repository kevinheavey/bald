import History

/-! Checked file and virtual coordinates. The reference intervals use
natural numbers, so no endpoint or displacement wraps. -/
open Aeneas Aeneas.Std Result history
namespace Evidence

abbrev Span := core.ops.range.Range Std.Usize

theorem limit : Std.Usize.max ≤ Std.U64.max := by
  rcases Std.Usize.bounds_eq with h | h
  · rw [h]
    scalar_tac
  · exact h.le

theorem add (x y : Std.U64) :
    (Std.U64.checked_add x y = none ∧ Std.U64.max < x.val + y.val) ∨
    ∃ z, Std.U64.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have h := Std.U64.checked_add_bv_spec x y
  cases e : Std.U64.checked_add x y with
  | none => rw [e] at h; exact .inl ⟨rfl,h⟩
  | some z => rw [e] at h; exact .inr ⟨z,rfl,h.2.1⟩

theorem sub (x y : Std.U64) :
    (Std.U64.checked_sub x y = none ∧ x.val < y.val) ∨
    ∃ z, Std.U64.checked_sub x y = some z ∧ y.val + z.val = x.val := by
  have h := Std.U64.checked_sub_bv_spec x y
  cases e : Std.U64.checked_sub x y with
  | none => rw [e] at h; exact .inl ⟨rfl,h⟩
  | some z =>
    rw [e] at h
    obtain ⟨le,eq,_⟩ := h
    exact .inr ⟨z,rfl,by omega⟩

theorem narrow (x : Std.U64) (h : x.val ≤ Std.Usize.max) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  rw [UScalarTy.Usize_numBits_eq]
  rw [Std.Usize.max_def, Std.Usize.numBits_def, UScalarTy.Usize_numBits_eq] at h
  have pos : 0 < 2^System.Platform.numBits := by simp
  omega

theorem widen (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have bound := (show x.val ≤ Std.Usize.max by scalar_tac).trans limit
  scalar_tac

theorem convert (x : Std.U64) :
    (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok (.Err ()) ∧
      Std.Usize.max < x.val) ∨
    ∃ z, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok (.Ok z) ∧
      z.val = x.val ∧ x.val ≤ Std.Usize.max := by
  unfold core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from core.num.tryFromUScalar
  rw [UScalar.max_USize_eq]
  split
  · rename_i h
    exact .inr ⟨_,rfl,narrow x h,h⟩
  · exact .inl ⟨rfl,by omega⟩

def interval (a b : Nat) (r : Span) : Prop :=
  r.start.val = a ∧ r.end.val = b ∧
    ∀ i : Nat, (r.start.val ≤ i ∧ i < r.end.val) ↔ (a ≤ i ∧ i < b)

theorem intervalOf {a b : Nat} {r : Span} (lo : r.start.val = a) (hi : r.end.val = b) :
    interval a b r := ⟨lo,hi,by simp [lo,hi]⟩

def Exact (valid : Prop) (a b : Nat) : Option Span → Prop
  | none => ¬valid
  | some r => valid ∧ interval a b r

def Mapped (p : Segment) (address file size : Std.U64) : Prop :=
  p.vaddr.val + file.val = p.offset.val + address.val ∧
  p.offset.val ≤ file.val ∧ file.val < p.offset.val + p.filesz.val ∧
  file.val + size.val ≤ p.offset.val + p.filesz.val ∧
  p.offset.val + p.filesz.val ≤ Std.Usize.max

/-- X28. The load must map this address to exactly this file offset.
The spare suffix includes its start and excludes the end of the load. -/
theorem suffix (p : Segment) (address file size : Std.U64) :
    relr.tail p address file size ⦃ r => Exact (Mapped p address file size)
      (file.val + size.val) (p.offset.val + p.filesz.val) r ⦄ := by
  have max := limit
  have fileMax : file.val ≤ Std.U64.max := by scalar_tac
  unfold relr.tail Mapped
  rcases sub address p.vaddr with ⟨hs,_⟩|⟨d,hs,hd⟩
  · simp [lift,hs,core.option.Try.branch,core.option.FromResidual.from_residual,Exact]
    omega
  simp only [lift,hs,core.option.Try.branch,bind_ok]
  split
  · simp [Exact]; scalar_tac
  rcases add p.offset d with ⟨ha,_⟩|⟨pos,ha,hpos⟩
  · simp [ha,core.option.FromResidual.from_residual,Exact]; omega
  simp only [ha,bind_ok]
  split
  · rename_i neq
    simp [Exact]
    have hne : pos.val ≠ file.val := fun eq => (bne_iff_ne.mp neq) (UScalar.eq_of_val_eq eq)
    omega
  rename_i he
  have same : pos = file := UScalar.eq_of_val_eq (by simpa using he)
  subst pos
  rcases add file size with ⟨hb,_⟩|⟨start,hb,hstart⟩
  · simp [hb,core.option.FromResidual.from_residual,Exact]; omega
  rcases convert start with ⟨hc,_⟩|⟨a,hc,lo,_⟩
  · simp [hb,hc,core.option.FromResidual.from_residual,Exact]; omega
  rcases add p.offset p.filesz with ⟨hf,_⟩|⟨stop,hf,hstop⟩
  · simp [hb,hc,hf,core.option.FromResidual.from_residual,Exact]; omega
  rcases convert stop with ⟨hg,_⟩|⟨b,hg,hi,_⟩
  · simp [hb,hc,hf,hg,core.option.FromResidual.from_residual,Exact]; omega
  simp [hb,hc,hf,hg,core.bool.Bool.then_some]
  split
  · exact ⟨by scalar_tac,intervalOf (lo.trans hstart) (hi.trans hstop)⟩
  · simp [Exact]; omega

/-- X33. Even an empty interval has to fit within the current file. -/
theorem gap (base size stop : Std.U64) (len : Std.Usize) :
    unwind.gap base size stop len ⦃ r =>
      Exact (base.val + size.val ≤ stop.val ∧ stop.val ≤ len.val)
        (base.val + size.val) stop.val r ⦄ := by
  have bound : stop.val ≤ Std.U64.max := by scalar_tac
  have length : len.val ≤ Std.Usize.max := by scalar_tac
  unfold unwind.gap
  rcases add base size with ⟨h,_⟩|⟨a,h,ha⟩
  · simp [lift,h,core.option.Try.branch,core.option.FromResidual.from_residual,Exact]; omega
  simp [lift,h,core.option.Try.branch,core.bool.Bool.then_some]
  by_cases small : a.val ≤ stop.val <;> by_cases fits : stop.val ≤ len.val <;> simp [small,fits,Exact]
  all_goals first | omega | exact ⟨by omega,intervalOf ((narrow a (by omega)).trans ha) (narrow stop (by omega))⟩

#print axioms suffix
#print axioms gap
end Evidence
