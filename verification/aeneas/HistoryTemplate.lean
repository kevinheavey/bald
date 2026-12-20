import HistoryBounds

/-! The two protected regions in a load that contains a moved TLS
template. No assumption about the representability of the virtual
limit is needed to check the file coordinates. -/
open Aeneas Aeneas.Std Result history
namespace Evidence

def Template (p : Segment) (t : Section) : Prop :=
  p.offset.val + p.filesz.val ≤ Std.Usize.max ∧
  p.offset.val ≤ t.offset.val ∧
  t.offset.val < t.offset.val + t.size.val ∧
  t.offset.val + t.size.val ≤ p.offset.val + p.filesz.val ∧
  p.offset.val + t.addr.val = t.offset.val + p.vaddr.val

abbrev Spans := Std.Array Span 2#usize

def ExactPair (p : Segment) (t : Section) : Option Spans → Prop
  | none => ¬ Template p t
  | some pair => Template p t ∧
      ∃ left right, pair.val = [left,right] ∧
        interval p.offset.val t.offset.val left ∧
        interval (t.offset.val + t.size.val) (p.offset.val + p.filesz.val) right

/-- X31. Every load byte outside the template belongs to one of the
returned ranges, including when either range is empty. -/
theorem outside (p : Segment) (t : Section) :
    tls.outside p t ⦃ r => ExactPair p t r ⦄ := by
  have usize := limit
  have filesize : p.filesz.val ≤ Std.U64.max := by scalar_tac
  have location : t.offset.val ≤ Std.U64.max := by scalar_tac
  unfold tls.outside
  rcases sub t.addr p.vaddr with ⟨hs,_⟩|⟨d,hs,hd⟩
  · simp [lift,hs,core.option.Try.branch,core.option.FromResidual.from_residual,ExactPair,Template]
    omega
  simp only [lift,hs,core.option.Try.branch,bind_ok]
  rcases add p.offset d with ⟨ha,_⟩|⟨pos,ha,hpos⟩
  · simp [ha,core.option.FromResidual.from_residual,ExactPair,Template]; omega
  simp only [ha,bind_ok]
  split
  · rename_i neq
    have hne : pos.val ≠ t.offset.val :=
      fun eq => (bne_iff_ne.mp neq) (UScalar.eq_of_val_eq eq)
    simp [ExactPair,Template]
    omega
  rename_i he
  have same : pos.val = t.offset.val := by simpa using he
  split
  · rename_i zero
    simp [ExactPair,Template,zero]
  rename_i nonzero
  have nz : t.size.val ≠ 0 := fun eq => nonzero (UScalar.eq_of_val_eq eq)
  rcases add d t.size with ⟨hb,_⟩|⟨extent,hb,hextent⟩
  · simp [hb,core.option.FromResidual.from_residual,ExactPair,Template]; omega
  simp only [hb,bind_ok]
  split
  · simp [ExactPair,Template]; scalar_tac
  rename_i fits
  have cap : extent.val ≤ p.filesz.val := by scalar_tac
  rcases convert p.offset with ⟨hc,_⟩|⟨s,hc,start,_⟩
  · simp [hc,core.option.FromResidual.from_residual,ExactPair,Template]; omega
  rcases add p.offset p.filesz with ⟨hf,_⟩|⟨stop,hf,hstop⟩
  · simp [hc,hf,core.option.FromResidual.from_residual,ExactPair,Template]; omega
  rcases convert stop with ⟨hg,_⟩|⟨e,hg,last,_⟩
  · simp [hc,hf,hg,core.option.FromResidual.from_residual,ExactPair,Template]; omega
  rcases convert t.offset with ⟨hh,_⟩|⟨l,hh,left,_⟩
  · omega
  rcases add t.offset t.size with ⟨hi,_⟩|⟨upper,hi,hupper⟩
  · omega
  rcases convert upper with ⟨hj,_⟩|⟨r,hj,right,_⟩
  · omega
  simp [hc,hf,hg,hh,hi,hj]
  exact ⟨by unfold Template; omega,_,_,rfl,intervalOf start left,intervalOf (right.trans hupper) (last.trans hstop)⟩

#print axioms outside
end Evidence
