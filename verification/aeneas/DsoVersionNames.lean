import DsoSame

/-! The versions that a library defines, as the reference and as Bald read them. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_gnu_hash (Lookup)
open bald_dso_tables
open bald_elf_abi (Ehdr Shdr Sym)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (versionDefs versionDefsFrom nameText)

/-- The chain from `p` on has this many records, and an index has no bit above the others. -/
def Chained (b : ByteArray) : Nat → Nat → Prop
  | 0, _ => False
  | count+1, p => number b (p+4) 2 < 32768 ∧
    if count = 0 then number b (p+16) 4 = 0 else number b (p+16) 4 ≠ 0 ∧ Chained b count (p+number b (p+16) 4)

/-- A walk from its first record. -/
theorem walk_front {b strings stop p rows o} (w : Walk b strings stop p rows o) :
    (rows = [] ∧ o = some p) ∨ ∃ k text next rest, rows = (k,text) :: rest ∧ Defines b strings stop p k text next ∧
      ((next = none ∧ rest = [] ∧ o = none) ∨ ∃ q, next = some q ∧ Walk b strings stop q rest o) := by
  induction w with
  | start => exact .inl ⟨rfl,rfl⟩
  | @step rows q k text next walk one ih =>
    refine .inr ?_
    rcases ih with ⟨rfl,is⟩ | ⟨k',text',next',rest,rfl,first,tail⟩
    · cases is
      refine ⟨k,text,next,[],rfl,one,?_⟩
      cases next with
      | none => exact .inl ⟨rfl,rfl,rfl⟩
      | some q => exact .inr ⟨q,rfl,.start⟩
    · rcases tail with ⟨_,_,no⟩ | ⟨q',is,more⟩
      · cases no
      · exact ⟨k',text',next',rest ++ [(k,text)],rfl,first,.inr ⟨q',is,more.step one⟩⟩

/-- The reference reads the same names, the last record first. -/
theorem defs_ok {d strings : List Std.U8} {s : Section} (is : strings = field d s.start s.size) {stop} : ∀ (count p : Nat) {rows out defs},
    Walk (bytes d) strings stop p rows none → Chained (bytes d) count p → versionDefsFrom number (bytes d) s stop count p out = .ok defs →
      defs = (rows.map fun r => (r.1,letters r.2)).reverse ++ out
  | 0, p, _, _, _, _, chain, _ => chain.elim
  | count+1, p, rows, out, defs, walk, chain, run => by
    obtain ⟨small,chain⟩ := chain
    unfold versionDefsFrom at run
    obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨name_,text_,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨_,rfl⟩ := text_ok is text_
    rcases walk_front walk with ⟨_,no⟩ | ⟨k,text,next,rest,rfl,one,tail⟩
    · cases no
    have k_ : number (bytes d) (p+4) 2 % 0x8000 = k := by rw [one.numbered]; exact Nat.mod_eq_of_lt small
    rw [k_,← one.named] at run
    have leads := one.leads
    by_cases last : count = 0
    · rw [ite_eq_left last] at chain
      rw [chain,ite_eq_left (by rfl)] at run
      rw [ite_eq_left chain] at leads
      cases run
      rcases tail with ⟨_,rfl,_⟩ | ⟨q,no,_⟩
      · rfl
      · rw [leads] at no; cases no
    · rw [ite_eq_right last] at chain
      rw [ite_eq_right (by simpa using chain.1)] at run
      rw [ite_eq_right chain.1] at leads
      rcases tail with ⟨no,_,_⟩ | ⟨q,some_,more⟩
      · rw [leads] at no; cases no
      · obtain rfl := Option.some.inj (leads.symm.trans some_)
        rw [defs_ok is count _ more chain.2 run]
        simp

/-- Definitions that the reference can read need a string table and room for a record. -/
theorem defs_some {d : List Std.U8} {s x : Section} {defs} (run : versionDefs number (bytes d) s x = .ok defs) (chain : Chained (bytes d) x.info x.start) :
    0 < s.size ∧ 0 < x.size := by
  unfold versionDefs at run
  cases count : x.info with
  | zero => rw [count] at chain; exact chain.elim
  | succ n =>
    rw [count] at run
    unfold versionDefsFrom at run
    obtain ⟨_,room,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨name_,text_,run⟩ := CoreLink.bind_ok.mp run
    have room := of_decide_eq_true (CoreLink.require_ok.mp room)
    have := (text_ok rfl text_).1
    simp only [field,List.length_take] at this
    omega

theorem lookup_letters (rows : List (Nat × List Std.U8)) (n : Nat) :
    (rows.map fun r => (r.1,letters r.2)).lookup n = (rows.lookup n).map letters := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨k,t⟩ := r
    rw [List.map_cons,List.lookup_cons,List.lookup_cons,ih]
    cases n == k <;> rfl

/-- An index has the same name on both sides. -/
theorem defined_same {d strings : List Std.U8} {s x : Section} (is : strings = field d s.start s.size) {names : List (Option (Slice Std.U8))} {rows defs}
    (walk : Walk (bytes d) strings (x.start+x.size) x.start rows none) (tabled : Tabled names rows) (chain : Chained (bytes d) x.info x.start)
    (run : versionDefs number (bytes d) s x = .ok defs) (n : Nat) : defs.lookup n = ((held names n).map (·.val)).map letters := by
  rw [defs_ok is _ _ walk chain run,List.append_nil,← List.map_reverse,lookup_letters,tabled n]

#print axioms defined_same

end bald_dynamic
