import TlsAlignment
import PeLinkThreaded

/-! The thread-local directory of a PE file by Bald asks for enough alignment, which is what `threaded_stage` takes as `enough`. -/
open Aeneas Aeneas.Std Result bald_pe_tls_alignment TlsAlignment
open PeLink
open PeLink.Meaning (Link)
namespace PeTlsStage

/-- What the inputs ask for, as the Lean linker reads it, is no more than what Bald reads. -/
theorem align_asked {l : Link} {s : PeLink.Section} {ch : Nat} (h : PeLink.alignment ch = Except.ok s.align) : l.align s ≤ asked ch := by
  unfold PeLink.alignment at h
  obtain ⟨_,small,h⟩ := CoreLink.bind_ok.mp h
  have small : ch/2^20%16 < 15 := by simpa using CoreLink.require_ok.mp small
  have h := (Except.ok.inj h).symm
  unfold Link.align asked
  rw [h]
  unfold hasFlag
  by_cases pad : ch &&& 8 = 0
  · by_cases zero : ch/2^20%16 = 0
    · simp only [pad,zero,bne_self_eq_false,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,ne_eq,not_true_eq_false,Option.getD_none]
      split <;> omega
    · simp only [pad,zero,bne_self_eq_false,Bool.false_eq_true,ite_false,beq_iff_eq,ne_eq,not_true_eq_false,Option.getD_some]
      have : 2^(ch/2^20%16-1) ≤ 2^13 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_min.mpr ⟨this,Nat.le_refl _⟩
  · simp [pad]

/-- **Enough alignment.** `alignments` are what `largest` gives for each object, and `counted` says that each thread-local section in the image is one of
those that it counted. `c` is what Bald writes. -/
theorem enough {l : Link} {m : Memory} {a : Nat} {t : Tls} {old c : Std.U32} {alignments : Slice Std.U64} (run : characteristics old alignments = ok c)
    (fits : ∀ a ∈ alignments.val, Fits a.val) (read : m.tlsAt a = Except.ok t) (word : m.number (a+4*m.width+4) 4 = Except.ok c.val) {s : PeLink.Section}
    (counted : ∃ a ∈ alignments.val, ∃ ch : Std.U32, asked ch.val ≤ a.val ∧ PeLink.alignment ch.val = Except.ok s.align) : l.align s ≤ t.align := by
  obtain ⟨al,mem,ch,le,is⟩ := counted
  have low := (align_asked (l := l) is).trans le
  have pos : 0 < asked ch.val := by
    unfold asked
    split
    · decide
    · split
      · decide
      · exact Nat.lt_min.mpr ⟨by decide,Nat.two_pow_pos _⟩
  obtain ⟨_,k,_,code,covers⟩ := characteristics_cover fits ⟨al,mem,by omega⟩ run
  have top := covers al mem
  unfold Memory.tlsAt at read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨index,_,read⟩ := CoreLink.bind_ok.mp read
  cases index with
  | none => cases read
  | some index =>
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨flags,hf,read⟩ := CoreLink.bind_ok.mp read
  rw [word] at hf
  cases hf
  obtain ⟨_,plain,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  have plain := CoreLink.require_ok.mp plain
  simp only [Bool.and_eq_true,beq_iff_eq] at plain
  have whole : c.val/2^20 = k+1 := by
    have : c.val ≤ 0xf00000 := plain.2 ▸ Nat.and_le_right
    omega
  cases read
  show _ ≤ 2^(c.val/2^20-1)
  rw [whole]
  exact low.trans top

/-- **Enough for each thread-local section in the image.** `placed` gave `al` for the object that has it as section `i`, and `s` is the section for the Lean linker. -/
theorem enough_placed {l : Link} {m : Memory} {a : Nat} {t : Tls} {old c : Std.U32} {alignments : Slice Std.U64} (run : characteristics old alignments = ok c)
    (fits : ∀ a ∈ alignments.val, Fits a.val) (read : m.tlsAt a = Except.ok t) (word : m.number (a+4*m.width+4) 4 = Except.ok c.val)
    {P N : Type} {place : core.ops.function.Fn P Std.Usize bald_pe_write_plan.Placement} {title : core.ops.function.Fn N Std.Usize (Slice Std.U8)}
    {sections : Slice bald_coff_types.SectionHeader} {count : Std.Usize} {p : P} {n : N} {al : Std.U64} (largest_ : placed place title sections count p n = ok al)
    (mem : al ∈ alignments.val) {i : Std.Usize} {at_ : bald_pe_write_plan.Placement} {name1 : Slice Std.U8} {header : bald_coff_types.SectionHeader}
    (inside : i.val < count.val) (there : sections.val[i.val]? = some header) (hp : place.call p i = ok at_) (kept : at_.disposition = .Retained) (own : at_.folded = false)
    (hn : title.call n i = ok name1) (tls : name1.val = [46#u8,116#u8,108#u8,115#u8] ∨ ∃ x, name1.val = [46#u8,116#u8,108#u8,115#u8,36#u8] ++ x)
    {s : PeLink.Section} (is : PeLink.alignment header.characteristics.val = Except.ok s.align) : l.align s ≤ t.align :=
  enough run fits read word ⟨al,mem,_,(placed_covers largest_ inside there hp kept own hn (named_tls tls)).2,is⟩

#print axioms enough
#print axioms enough_placed
end PeTlsStage
