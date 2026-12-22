import LinkDefiningWinner

/-! Inspect the returned Rust global before converting it to a
catalog lookup. Retain the selected input symbol for an ordinary
winner and both merged fields for an installed COMMON. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader LinkResolve LinkObjects
open LinkReference.Extracted LinkReference.Interleaved
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Defining
set_option maxHeartbeats 3600000

def Ordinary (d : Defn) := (d.sectionId = 0 ∧ d.size = 0) ∨ Winning.physical d

theorem ordinary {r : Request} {j : Job} (ready : prepare r = .ok j) (k : Nat) (d : Defn)
    (win : (Selector.summary (unmasked j.source.input) k).ordinary.winner = some d) :
    Ordinary d := by
  obtain ⟨_,_,src⟩ := input_declarations ready
  have mem := selected_member (ds := Selector.rows (ordinaryDefs (unmasked j.source.input)) k) win
  obtain ⟨raw,no⟩ := List.mem_filter.mp (List.mem_filter.mp mem).1
  rcases src.raw raw with ⟨a,_,rfl⟩ | origin | ⟨nm,yes,_⟩
  · exact .inl ⟨rfl,rfl⟩
  · obtain ⟨i,_,_,n,s,_,_,table,_,_,defn,_,span,rfl⟩ := origin
    have reg := regular_section table (sym := s) span
    have nz : s.sect ≠ 0 := by
      intro zero
      simp [defines,zero,inputAbs] at defn
    have bound : s.sect < LinkIndex.stride := by
      rcases span with abs | ⟨_,row,_⟩
      · rw [abs]; decide
      · have small := Nat.lt_trans (Array.getElem?_eq_some_iff.mp row).choose table.2.1
        unfold LinkIndex.stride
        omega
    right
    simp only [Winning.physical,fromSymbol,Bool.and_eq_true,bne_iff_ne]
    exact ⟨by omega, by rw [(LinkIndex.split bound).2]; exact fun eq => reg (LinkIndex.isCommon_iff.mpr (.inl eq))⟩
  · simp [yes] at no

inductive Selected (p : Inputs) (k : Nat) : Option Defn → Definition → Std.U8 → Prop
  | missing : Selected p k none p.initial.def 0#u8
  | regular (d : Defn) (source : Ordinary d) : Selected p k (some d) (.Section (p.symbol d)) (if d.weak then 1#u8 else 3#u8)
  | common (size align : Nat) : Selected p k (some (Common.defn ⟨k,[],size,align,false⟩))
      (.Common (scalar size) (scalar align)) 2#u8

structure Returned (p : Inputs) (k : Nat) (b : LinkResolve.Binding) (cur : Cursor) : Prop where
  collision : cur.2.1 = b.collision
  pointer : cur.2.2.name_start = p.initial.name_start
  length : cur.2.2.name_len = p.initial.name_len
  selected : Selected p k b.winner cur.2.2.def cur.2.2.rank

theorem returned (p : Inputs) (k : Nat) (s : Selector.Summary) (cleared : Bool) (kind : Std.U8)
    (valid : ∀ d, s.ordinary.winner = some d → Ordinary d) :
    Returned p k (s.effective k) (represent p s cleared kind) := by
  cases active : s.pending with
  | true =>
    simp only [Selector.Summary.effective,active,ite_true,represent]
    cases cleared <;> exact ⟨rfl,rfl,rfl,.common _ _⟩
  | false =>
    simp only [Selector.Summary.effective,active,Bool.false_eq_true,ite_false,represent,image]
    cases old : s.ordinary.winner with
    | none => cases cleared <;> refine ⟨rfl,rfl,rfl,?_⟩ <;> rw [old] <;> exact .missing
    | some d => cases cleared <;> refine ⟨rfl,rfl,rfl,?_⟩ <;> rw [old] <;> exact .regular d (valid d old)

variable {p : Inputs} {k : Nat} {b : LinkResolve.Binding} {cur : Cursor} {d : Defn}

theorem Returned.physical (h : Returned p k b cur) (win : b.winner = some d)
    (raw : Winning.physical d) :
    cur.2.2.def = .Section (p.symbol d) ∧ cur.2.2.rank = (if d.weak then 1#u8 else 3#u8) := by
  have defn := h.selected
  rw [win] at defn
  generalize cur.2.2.def = v, cur.2.2.rank = rank at *
  cases defn with
  | regular => exact ⟨rfl,rfl⟩
  | common =>
    simp only [Winning.physical,Common.defn,Bool.and_eq_true,bne_iff_ne] at raw
    exact (raw.2 (LinkIndex.split (by decide : inputCommon < LinkIndex.stride)).2).elim

theorem Returned.missing (h : Returned p k b cur) (win : b.winner = none) :
    cur.2.2.def = p.initial.def ∧ cur.2.2.rank = 0#u8 := by
  have defn := h.selected
  rw [win] at defn
  generalize cur.2.2.def = v, cur.2.2.rank = rank at *
  cases defn
  exact ⟨rfl,rfl⟩

end LinkReference.Defining
