import ArchiveOrigin
import ArchiveWalkExample

/-! What `thin_ok` says about a thin archive with a file and a member of another archive. -/
open Aeneas Aeneas.Std Result bald_archive_walk
open LinkBytes (bytes)
open ArchiveFields ArchiveEntry ArchiveThin ArchiveOrigin
open Stub (field)
open ArchiveMembers (name16)
open CoreLink.Archive (ascii value Digits Short8)
open ArchiveWalkExample (spaced nexts aligns)
namespace ArchiveThinExample
set_option maxRecDepth 100000

def header (called size : List Nat) : List Nat := spaced called 48++spaced size 10++[96,10]
/-- The table has the lines `a.o/` and `l.a/`. The second member is the one at 68 in `l.a`. -/
def numbers : List Nat := [33,60,116,104,105,110,62,10]++header [47,47] [49,48]++[97,46,111,47,10,108,46,97,47,10]++header [47,48] [50]++header [47,53,58,54,56] [51]
def octets : List Std.U8 := numbers.map fun n => ⟨BitVec.ofNat _ n⟩
def data : Slice Std.U8 := .from octets (by rw [show octets.length = 198 by decide +kernel]; scalar_tac)
theorem data_ : data.val = octets := Slice.from_val _ _
def field2 : Slice Std.U8 := .from (field octets 138 16) (by rw [show (field octets 138 16).length = 16 by decide +kernel]; scalar_tac)

run_def found : walk data true false using nexts,aligns
run_def file_ : member data (78#usize,2#usize) found.long_names
run_def member_ : member data (138#usize,3#usize) found.long_names
run_def origin_ : bald_ar.nested_origin field2

/-- The same bytes for the Lean linker. -/
def file2 : ByteArray := ⟨(numbers.map UInt8.ofNat).toArray⟩
theorem lean_ : CoreLink.Archive.read (bytes data.val) = .ok [⟨"a.o",78,none,none⟩,⟨"l.a",138,none,some 68⟩] := by
  rw [data_,show bytes octets = file2 by decide +kernel]
  cbv

/-- The headers are at 8, 78 and 138. There is nothing from 198 on. -/
theorem headers : ∀ p, Header octets p → p = 8 ∨ p = 78 ∨ p = 138 ∨ 198 ≤ p := by
  intro p h
  induction h with
  | first => exact .inl rfl
  | @own p size _ own digits ih =>
    obtain ⟨_,_,_,_,_,_,is⟩ := digits
    rcases ih with rfl | rfl | rfl | far
    · rw [show value (nums (field octets (8+48) 10)) = 10 by decide +kernel] at is; subst is; exact .inr (.inl rfl)
    · exact absurd (show 48 ≤ 48 ∧ 48 < 58 by decide) (own.2 48 (by decide +kernel))
    · exact absurd (show 48 ≤ 53 ∧ 53 < 58 by decide) (own.2 53 (by decide +kernel))
    · omega
  | @member p _ no ih =>
    rcases ih with rfl | rfl | rfl | far
    · exact absurd ⟨by decide +kernel,fun c e => by rw [show (name16 octets 8)[1]? = some 47 by decide +kernel] at e; cases e; decide⟩ no
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (by omega)))
    · omega

theorem one_table : OneTable octets := by
  have alone : ∀ p, Header octets p → ascii "// " <+: name16 octets p → p = 8 := by
    intro p h pre
    rcases headers p h with rfl | rfl | rfl | far
    · rfl
    · exact absurd pre (by decide +kernel)
    · exact absurd pre (by decide +kernel)
    · have none_ : name16 octets p = [] := by
        unfold name16 field
        rw [List.drop_eq_nil_of_le (by rw [show octets.length = 198 by decide +kernel]; exact far)]; rfl
      rw [none_] at pre
      exact absurd pre (by decide)
  intro p q hp hq a b
  rw [alone p hp a,alone q hq b]

/-- **Both find the paths `a.o` and `l.a`,** and take the member at 68 of the second. -/
theorem paths_same : ∃ a b, CoreLink.Archive.read (bytes data.val) = .ok [a,b] ∧ a.name.toList.map Char.toNat = ascii "a.o" ∧ nums file_.name.val = ascii "a.o" ∧
    b.name.toList.map Char.toNat = ascii "l.a" ∧ nums member_.name.val = ascii "l.a" ∧ origin_.val = 68 ∧ b.inner = some 68 := by
  refine ⟨_,_,lean_,?_⟩
  have members : found.members.val = [(78#usize,2#usize),(138#usize,3#usize)] := by decide +kernel
  have all : ∀ m ∈ found.members.val, ∃ r, member data m found.long_names = ok (.Ok r) := by
    intro m h
    rw [members] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_,file__run⟩
    · exact ⟨_,member__run⟩
  have same := thin_ok found_run lean_ (by rw [data_]; decide +kernel) (by rw [data_]; exact (by decide +kernel : ¬ascii "__.SYMDEF" <+: name16 octets 8)) all
  rw [members] at same
  cases same with
  | cons one rest =>
  cases rest with
  | cons two _ =>
  obtain ⟨r,run,one⟩ := one
  obtain ⟨r',run',two⟩ := two
  obtain rfl : r = file_ := by simpa using run.symm.trans file__run
  obtain rfl : r' = member_ := by simpa using run'.symm.trans member__run
  have table : OneTable data.val := by rw [data_]; exact one_table
  have a := one.path table (by rw [data_]; decide +kernel) (ascii "a.o") (ascii "l.a/\n") (by decide +kernel) (by decide)
  have b := two.path table (by rw [data_]; decide +kernel) (ascii "l.a") [] (by decide +kernel) (by decide)
  have o := two.origin field2 _ (by decide +kernel) origin__run _ rfl
  have k := two.known table field2 _ (by decide +kernel) origin__run [53] ([54,56]++List.replicate 11 32) (by rw [data_]; decide +kernel) (by decide) (by decide)
    ⟨[54,56],_,rfl,by decide,by decide,fun c m => (List.mem_replicate.mp m).2⟩ (by rw [show value ([54,56]++List.replicate 11 32) = 68 by decide +kernel]; scalar_tac)
  exact ⟨a.1,a.2,b.1,b.2,by simpa using k,rfl⟩
#print axioms paths_same
end ArchiveThinExample
