import ArchiveHeader
import NameTests
import ShortArchiveTables

/-! Which members of an archive are its own tables. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_archive
open NameTests
namespace ArchiveTables

/-- Names of tables. The Lean linker passes over the first three, and over the last four at the start of an archive. -/
def words : List (List Nat) := [[47],[47,47],[47,83,89,77,54,52,47],[],[47,60,69,67,83,89,77,66,79,76,83,62,47],[95,95,46,83,89,77,68,69,70],
  [95,95,46,83,89,77,68,69,70,32,83,79,82,84,69,68],[95,95,46,83,89,77,68,69,70,95,54,52],[95,95,46,83,89,77,68,69,70,95,54,52,32,83,79,82,84,69,68]]

theorem linker_member_exact (n : Slice Std.U8) : Among words n (is_linker_member n) := by
  have at_ (k : Std.Usize) (h : k.val < n.val.length) : ∃ b, Slice.index_usize n k = ok b ∧ (bytes n)[k.val]? = some b.val := by
    obtain ⟨b,run,is⟩ := Straight.result (Slice.index_usize_spec n k h)
    exact ⟨b,run,by rw [is]; simp only [bytes,List.getElem?_map]; rw [List.getElem?_eq_getElem h]; rfl⟩
  unfold is_linker_member words
  refine Gives.either (fun h => ?_) fun h0 => ?_
  · have : (bytes n).length = 0 := by rw [size,h]; rfl
    exact ⟨_,rfl,by rw [List.length_eq_zero_iff.mp this]; decide⟩
  refine Gives.either (fun h => ?_) fun h1 => ?_
  · have one : (bytes n).length = 1 := by rw [size,h]; rfl
    obtain ⟨b,run,is⟩ := at_ 0#usize (by have : (bytes n).length = n.val.length := by simp [bytes]
                                         simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp one
    rw [hx] at is ⊢
    have is : x = b.val := by simpa using is
    subst is
    rw [run,bind_ok]
    split
    · exact ⟨_,rfl,by decide⟩
    · rename_i no
      have no : b.val ≠ 47 := fun e => no (UScalar.eq_of_val_eq e)
      exact ⟨_,rfl,by simp [no]⟩
  refine Gives.either (fun h => ?_) fun h2 => ?_
  · have two : (bytes n).length = 2 := by rw [size,h]; rfl
    have len : (bytes n).length = n.val.length := by simp [bytes]
    obtain ⟨b,run,is⟩ := at_ 0#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨c,run',is'⟩ := at_ 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨x,y,hx⟩ := List.length_eq_two.mp two
    rw [hx] at is is' ⊢
    obtain rfl : x = b.val := by simpa using is
    obtain rfl : y = c.val := by simpa using is'
    rw [run,bind_ok]
    split
    · rw [run',bind_ok]
      split
      · exact ⟨_,rfl,by decide⟩
      · rename_i no
        have no : c.val ≠ 47 := fun e => no (UScalar.eq_of_val_eq e)
        exact ⟨_,rfl,by simp [no]⟩
    · rename_i no
      have no : b.val ≠ 47 := fun e => no (UScalar.eq_of_val_eq e)
      exact ⟨_,rfl,by simp [no]⟩
  clear at_
  among

/-- Such a name is of a table for Bald exactly if it is for the Lean linker. -/
theorem known {f : List Nat} (gnu : Short.Gnu f = true) (some_ : Short.unpadded f ≠ []) :
    Short.unpadded f ∈ words ↔ Short.unpadded f ∈ [Short.ascii "/",Short.ascii "//",Short.ascii "/SYM64/"] := by
  have front : Short.unpadded f <+: f := by
    have := List.reverse_prefix.mpr (List.dropWhile_suffix (fun c : Nat => c == 32) (l := f.reverse))
    rwa [List.reverse_reverse] at this
  generalize Short.unpadded f = n at *
  unfold Short.Gnu at gnu
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,List.isPrefixOf_iff_prefix] at gnu
  obtain ⟨_,_,odd,index⟩ := gnu
  have no (l : List Nat) (h : n = l) (w : List Nat) (is : w <+: l) (never : ¬ w <+: f) : False := never (is.trans (h ▸ front))
  have a1 : Short.ascii "/" = [47] := rfl
  have a2 : Short.ascii "//" = [47,47] := rfl
  have a3 : Short.ascii "/SYM64/" = [47,83,89,77,54,52,47] := rfl
  rw [a1,a2,a3]
  constructor
  · intro h
    unfold words at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    rcases h with h | h | h | h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact absurd h some_
    · exact (no _ h _ (by decide) odd).elim
    all_goals exact (no _ h _ (by decide) index).elim
  · intro h
    unfold words
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto

/-- **Both find the same at a header of a library:** a table of the archive itself or a member with the same contents, and the next header at the same place.
The header is as tools write it, with spaces after the name and the size. -/
theorem member_exact {data : Slice Std.U8} {off : Std.Usize} {names : Option ByteArray} {s : CoreLink.Archive.Step}
    (step : CoreLink.Archive.step false (LinkBytes.bytes data.val) names off.val = .ok s) (first : off.val = 8 → names = none)
    (gnu : Short.Gnu (Short.slice (LinkBytes.bytes data.val) off.val 16) = true) (named : Short.unpadded (Short.slice (LinkBytes.bytes data.val) off.val 16) ≠ [])
    (clean : ∀ c ∈ Short.slice (LinkBytes.bytes data.val) (off.val+48) 10, 32 ≤ c) (even : off.val%2 = 0) (short : data.val.length < Std.Usize.max) :
    ∃ (t : Stored) (table : Bool), stored data off false = ok (.Ok t) ∧ is_linker_member t.«name» = ok table ∧ t.external = false ∧ t.next.val = s.next ∧ t.next.val%2 = 0 ∧
      (t.at_eof = true → data.val.length ≤ s.next) ∧ s.entry.bind (·.data) = if table then none else some (LinkBytes.bytes t.body.val) := by
  obtain ⟨t,size,run,out,name_,room,body,next,even',last,after,sized⟩ := ArchiveHeader.stored_exact step gnu clean even short
  obtain ⟨table,ran,is⟩ := linker_member_exact t.«name»
  refine ⟨t,table,run,ran,out,next,even',fun h => by have := last.mp h; omega,?_⟩
  have none_ := Short.table_exact step first gnu
  have same := (Short.step_same step first gnu).2.2
  have is : table = true ↔ Short.unpadded (Short.slice (LinkBytes.bytes data.val) off.val 16) ∈ [Short.ascii "/",Short.ascii "//",Short.ascii "/SYM64/"] := by
    rw [← known gnu named,is,show NameTests.bytes t.«name» = _ from name_,List.contains_iff_mem]
  cases table with
  | true => rw [ite_eq_left rfl]; exact none_.mpr (is.mp rfl)
  | false =>
    rw [ite_eq_right (by decide)]
    have some_ : s.entry.bind (·.data) ≠ none := fun e => by have := is.mpr (none_.mp e); cases this
    rw [same] at some_ ⊢
    split at some_
    · rename_i c
      rw [ite_eq_left c,← sized,LinkFields.bytes_extract,body]
    · exact absurd rfl some_

#print axioms known
#print axioms member_exact
#print axioms linker_member_exact
end ArchiveTables
