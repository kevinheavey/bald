import PeLinkReadProof

/-! What the Lean linker reads of an import record. -/
namespace PeLink
open CoreLink
open Relr.Elf (number)

private theorem nonzero {l : List UInt8} (no : 0 ∉ l) : ∀ x ∈ l, (x == 0) = false :=
  fun _ m => beq_eq_false_iff_ne.mpr fun e => no (e ▸ m)

def named (l : List UInt8) : String := spell ⟨l.toArray⟩

theorem pieces_one {l : List UInt8} (no : 0 ∉ l) : pieces ⟨l.toArray⟩ = [named l] := by
  unfold pieces
  rw [List.splitOn_eq_splitOnP,List.splitOnP_eq_singleton (nonzero no)]; rfl

theorem pieces_cons {l r : List UInt8} (no : 0 ∉ l) : pieces ⟨(l ++ 0 :: r).toArray⟩ = named l :: pieces ⟨r.toArray⟩ := by
  unfold pieces
  rw [List.splitOn_eq_splitOnP,List.splitOnP_append_cons_of_forall_mem (nonzero no) 0 (by simp),List.splitOn_eq_splitOnP]; rfl

theorem named_nil {l : List UInt8} : named l = "" ↔ l = [] := by
  constructor
  · intro h
    have := congrArg String.toList h
    simpa [named,spell,ofLetters] using this
  · rintro rfl; rfl

/-- The first zero byte. -/
theorem cut_zero : ∀ {l : List UInt8}, 0 ∈ l → ∃ a r, l = a ++ 0 :: r ∧ 0 ∉ a
  | x :: l, h => by
    by_cases e : x = 0
    · subst e; exact ⟨[],l,rfl,by simp⟩
    · obtain ⟨a,r,rfl,no⟩ := cut_zero ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      exact ⟨x :: a,r,rfl,by simp [Ne.symm e,no]⟩

/-- What an accepted record has. Its text is the names of the symbol and the library, then perhaps that of the export, each with a zero byte. -/
theorem readImport_ok {path : String} {b : ByteArray} {f : ImportFile} (ok : readImport path b = .ok f) :
    let hint := number b 16 2
    let type := number b 18 2
    machineOf (number b 6 2) = .ok f.machine ∧ type < 32 ∧ importKind (type%4) = .ok f.kind ∧ 20+number b 12 4 ≤ b.size ∧
    ∃ symbol library rest, (b.extract 20 (20+number b 12 4)).data.toList = symbol ++ 0 :: library ++ 0 :: rest ∧ 0 ∉ symbol ∧ 0 ∉ library ∧ symbol ≠ [] ∧ library ≠ [] ∧
      f.symbol = named symbol ∧ f.library = named library ∧
      (type/4 = 0 ∧ f.source = .ordinal hint ∨ type/4 ≠ 0 ∧ ∃ name, name ≠ "" ∧ f.source = .named name hint ∧
        exportedName (type/4) (named symbol) (if 1 < (pieces ⟨rest.toArray⟩).length then (pieces ⟨rest.toArray⟩).head? else none) = .ok name) := by
  unfold readImport at ok
  simp only [bind_ok,require_ok] at ok
  obtain ⟨a,ha,m,hm,n,hn,names,hs,hint,hh,type,ht,_,small,kind,hk,ok⟩ := ok
  obtain ⟨-,rfl⟩ := field_ok ha
  obtain ⟨-,rfl⟩ := field_ok hn
  obtain ⟨-,rfl⟩ := field_ok hh
  obtain ⟨-,rfl⟩ := field_ok ht
  obtain ⟨fits,rfl⟩ := slice_ok hs
  generalize hl : b.extract 20 (20+number b 12 4) = names at ok ⊢
  obtain ⟨⟨l⟩⟩ := names
  -- The text is cut at its first two zero bytes.
  by_cases z : 0 ∈ l
  case neg => rw [pieces_one z] at ok; cases ok
  obtain ⟨symbol,r,rfl,no⟩ := cut_zero z
  rw [pieces_cons no] at ok
  by_cases z : 0 ∈ r
  case neg =>
    rw [pieces_one z] at ok
    simp only [bind_ok,require_ok] at ok
    obtain ⟨_,no,_⟩ := ok
    simp at no
  obtain ⟨library,rest,rfl,no'⟩ := cut_zero z
  rw [pieces_cons no'] at ok
  simp only [bind_ok,require_ok] at ok
  obtain ⟨_,_,_,filled,ok⟩ := ok
  have filled : symbol ≠ [] ∧ library ≠ [] := by
    constructor <;> rintro rfl <;> simp [named_nil.mpr rfl] at filled
  have small : number b 18 2 < 32 := by simpa using small
  split at ok
  all_goals
    rename_i zero
    simp only [bind_ok,pure_ok,require_ok] at ok
  · obtain ⟨_,rfl,rfl⟩ := ok
    exact ⟨hm,small,hk,fits,symbol,library,rest,by simp,no,no',filled.1,filled.2,rfl,rfl,.inl ⟨by simpa using zero,rfl⟩⟩
  · obtain ⟨name,hname,_,some_,_,rfl,rfl⟩ := ok
    exact ⟨hm,small,hk,fits,symbol,library,rest,by simp,no,no',filled.1,filled.2,rfl,rfl,.inr ⟨by simpa using zero,name,by simpa using some_,rfl,hname⟩⟩

#print axioms readImport_ok
end PeLink
