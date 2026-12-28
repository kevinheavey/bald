import DriverStartupApplied
import DriverNoResolversTests

namespace SystemLink.Meaning.DriverStartupApplied.Tests
open Relr.Elf DriverNoResolvers.Tests

private def stop := first + 48

/-- Two Rela records between the program headers and the code. The
destinations are consecutive words in the writable load. -/
private def elf (a b : Nat) : ByteArray :=
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 stop ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 2 ++
    digits 2 64 ++ digits 4 0
  let segment := fun flags off addr size =>
    digits 4 1 ++ digits 4 flags ++ digits 8 off ++ digits 8 addr ++ digits 8 addr ++
    digits 8 size ++ digits 8 size ++ digits 8 4096
  let site := base+4096+232
  let rela := fun addr code => digits 8 addr ++ digits 8 code ++ digits 8 stop
  ⟨(header ++ segment 5 0 base 232 ++ segment 6 232 site 16 ++
    rela site a ++ rela (site+8) b ++ text.data.data.toList ++ digits 16 0).toArray⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def good := elf 37 37

private def validImage : Bool :=
  match File.open image (places target).startup with
  | .error _ => false
  | .ok f => f.view.kind == 2 && f.view.interp.isNone &&
    Relr.Mapping.mapRange f.view.segments image.size first (target-first) == some 176

theorem one : ∃ f, File.open image (places target).startup = .ok f ∧
    f.view.kind = 2 ∧ f.view.interp = none ∧ f.view.entries.length = 1 ∧
    Case.applied ⟨program 2,places target,f⟩ = true := by
  have ok : validImage = true := by decide +kernel
  unfold validImage at ok
  split at ok
  case h_1 => exact (Bool.false_ne_true ok).elim
  rename_i f opened
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨kind,bare⟩,mapped⟩ := ok
  have rows : Types image f.view first target 37 := by
    intro off h i hi
    cases h.symm.trans mapped
    change i < 1 at hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    decide +kernel
  have lo : (places target).edge["__rela_iplt_start"]? = some first := by
    simp only [places,Std.HashMap.getElem?_insert]
    simp
  have hi : (places target).edge["__rela_iplt_end"]? = some target := by simp [places]
  obtain ⟨t,done_⟩ := table (c := ⟨program 2,places target,f⟩) rfl opened lo hi rows
  have size : first + 24 = first + 24 * f.view.entries.length := t.size
  have len : f.view.entries.length = 1 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24) (Nat.add_left_cancel size).symm
  exact ⟨f,opened,kind,bare,len,done_⟩

theorem coincident : ∃ f, File.open image (some (first,first)) = .ok f ∧
    Case.applied ⟨program 2,{ startup := some (first,first) },f⟩ = true := by
  obtain ⟨f,opened,_⟩ := positive
  exact ⟨f,opened,empty (first := first) rfl opened⟩

private def result (bytes : ByteArray) (w : Places) : Option (Nat × Bool) :=
  (File.open bytes w.startup).toOption.map fun f =>
    (f.view.entries.length, Case.applied ⟨program 2,w,f⟩)

#guard result good (places stop) == some (2,true)

-- Retain the range but move either symbol independently.
#guard result good { places stop with edge := (places stop).edge.insert "__rela_iplt_start" (first+1) } == some (2,false)
#guard result good { places stop with edge := (places stop).edge.insert "__rela_iplt_end" (stop-1) } == some (2,false)
-- R_X86_64_RELATIVE, a skipped record, only skipped records, and a partial record.
#guard result (elf 37 8) (places stop) == some (2,false)
#guard result (elf 37 0) (places stop) == some (1,false)
#guard result (elf 0 0) (places stop) == some (0,true)
#guard result good (places (stop-1)) == none

end SystemLink.Meaning.DriverStartupApplied.Tests
