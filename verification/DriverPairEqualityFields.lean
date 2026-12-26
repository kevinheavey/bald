import ShortWholeProofs
import SystemLinkLoadedProofs

/-! Read a stored contribution through the audit. Page bounds let us
remove the 64-bit reduction even for a negative PC32 displacement. -/
namespace LinkReference.Equivalence.DriverPairEquality
open SystemLink SystemLink.Meaning Relr Relr.Elf

variable {c : Case} {i a p : Nat}

theorem stored (sections : c.sections = true) (present : (i,a) ∈ c.present)
    (whole : Case.whole (c.data i) = true) (size : (c.data i).size ≠ 0)
    (init : (c.data i).zero = false) :
    ∃ p cs, c.near a (c.data i).size = some p ∧
      c.changes a c.program.atoms[i]!.file (c.data i) = some cs ∧
      c.copies (c.data i) p cs = true ∧
      c.view.allows (4 ||| (if (c.data i).writes then 2 else 0) |||
        if (c.data i).code then 1 else 0) a (c.data i).size = true := by
  have ok := List.all_eq_true.mp sections _ present
  change (!Case.whole (c.data i) || c.holds i a) = true at ok
  simp only [whole,Bool.not_true,Bool.false_or] at ok
  have access := Short.holds_access ok size (by simp [init])
  unfold Case.holds at ok
  simp only [init,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,size,false_or,ite_false,
    Bool.false_eq_true] at ok
  obtain ⟨_,_,_,rest⟩ := ok
  split at rest
  · rename_i cs p changes near
    exact ⟨p,cs,near,changes,(Bool.and_eq_true_iff.mp rest).1,access⟩
  · contradiction

theorem low {n : Nat} (pages : c.pages = true) (near : c.near a n = some p) :
    a+n ≤ 2^47 := by
  obtain ⟨s,found,well,fit,_⟩ := Mapping.mapRange_spec.mp near
  have hit := List.find?_some found
  simp only [Mapping.hit,Mapping.well,decide_eq_true_eq] at hit well
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pages).1).1
  have ok := List.all_eq_true.mp all s (List.mem_filter.mpr
    ⟨List.mem_of_find?_eq_some found,beq_iff_eq.mpr hit.1⟩)
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  omega

def disp (b : ByteArray) (p : Nat) : Int := Case.signed 4 (number b p 4)

theorem range (b : ByteArray) (p : Nat) :
    -2147483648 ≤ disp b p ∧ disp b p < 2147483648 := by
  have small : number b p 4 < 4294967296 := View.number_small b p 4
  unfold disp Case.signed
  split <;> omega

theorem exactTarget {s t : Nat} {d : Int} (src : s+8 ≤ 2^47) (dst : t+1 ≤ 2^47)
    (fits : -2147483648 ≤ d ∧ d < 2147483648)
    (hit : (((↑(s+3 : Nat) : Int)+d-(-4)) % 2^64).toNat = t) :
    (s : Int)+7+d = t := by
  omega

/-- The displacement is stable after startup and any history of lazy calls. -/
theorem loaded {f : SystemLink.Meaning.File} (machine : f.view.machine = .x86)
    (near : f.view.offset f.bytes a 4 = some p) (quiet : f.still a 4 = true)
    (l : View.Loader) (history : List Dynamic.Runtime.Call) :
    Case.signed 4 (Elf.peek 4 (f.view.memory f.bytes l history) (l.bias+a)) =
      disp f.bytes p := by
  have usual : f.view.Usual := by rw [View.Usual,machine]; rfl
  unfold disp Elf.peek number
  congr 2
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  apply View.memory_loads usual f.read.layout history a 4 p i near lt
  intro w hw
  have away := List.all_eq_true.mp quiet w hw
  simp only [Bool.or_eq_true,decide_eq_true_eq] at away
  omega

end LinkReference.Equivalence.DriverPairEquality
