import DebugFill
import TrapCases

/-! `directory` for the two plans in [the cases](TrapCases.lean): one with a word of extended characteristics, and one with a record for a PDB. The bytes around stay. -/
open Aeneas Aeneas.Std Result bald_pe_write_image TrapCases
open LinkBytes (bytes)
namespace DebugExample

#guard changed (some 40#u64) 0#u32 == some (some 6,some 47)
#guard changed none 28#u32 == some (some 6,some 63)

private theorem stays {word record r out} (sane : DebugFill.Sane (debug word record)) (run : described word record = ok (r,out)) {i : Nat} (lt : i < 80)
    (free : ∀ e ∈ DebugFill.regions (debug word record) (part 64#u32 70#u64 4#u64), i < e.1 ∨ e.1+e.2 ≤ i) : (bytes out.val).data[i]? = some 1 := by
  have start : (bytes many.val).data[i]? = some 1 := by
    clear free run sane
    revert i
    decide +kernel
  have h := DebugFill.directory (p := planned word record) (by rintro d ⟨⟩; exact sane) run
  rcases h with rfl | ⟨s,hs,edited⟩
  · exact start
  · obtain rfl : part 64#u32 70#u64 4#u64 = s := Option.some.inj hs
    exact (edited.others i free).trans start

theorem with_word {r out} (run : described (some 40#u64) 0#u32 = ok (r,out)) : ∀ i, i < 80 → i < 6 ∨ 48 ≤ i → (bytes out.val).data[i]? = some 1 := by
  intro i lt free
  refine stays ⟨by decide +kernel,by decide +kernel⟩ run lt ?_
  intro e mem
  have mem : e ∈ [(6,42),(36,0)] := mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> dsimp only <;> omega

theorem with_record {r out} (run : described none 28#u32 = ok (r,out)) : ∀ i, i < 80 → i < 6 ∨ 64 ≤ i → (bytes out.val).data[i]? = some 1 := by
  intro i lt free
  refine stays ⟨by decide +kernel,by decide +kernel⟩ run lt ?_
  intro e mem
  have mem : e ∈ [(6,58),(36,28)] := mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> dsimp only <;> omega

#print axioms with_word
#print axioms with_record
end DebugExample
