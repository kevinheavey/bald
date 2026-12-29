import PeAddresses

/-! The assumptions about the addresses of PE sections can hold together: one with 5 bytes at the first page, and an empty one. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std bald_pe_image_section_layout
open bald_pe_write_plan (OutSec)
open PeAddresses
namespace AddressesWitness

def section_ (size align rva : Std.U64) : OutSec :=
  { number := none, «name» := alloc.vec.Vec.new _, chars := 0#u32, align, size, rva, file_off := 0#u64, has_raw := true, initialized_size := none }

theorem example_addresses : ∃ os os2 : List OutSec, List.Forall₂ Moved os os2 ∧ (laid (fun _ => false) os2)[0]? = some (4096,5) := by
  refine ⟨[section_ 5#u64 16#u64 0#u64,section_ 0#u64 8#u64 0#u64],[section_ 5#u64 16#u64 4096#u64,section_ 0#u64 8#u64 4096#u64],?_,rfl⟩
  refine (addresses_ok (page := 4096) (first := 4096) (last := 4101) (gone := fun _ => false) (order := [0])
    (os1 := [section_ 5#u64 16#u64 4096#u64,section_ 0#u64 8#u64 0#u64]) ⟨⟨12,rfl⟩,?_,?_,by simp,?_⟩ (by omega) ?_ ?_).1
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨4,rfl⟩
    · exact ⟨3,rfl⟩
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> rfl
  · intro i s hs size _
    match i with
    | 0 => simp
    | 1 =>
      cases hs
      exact (size rfl).elim
    | i+2 => simp at hs
  · exact .cons (s := section_ 5#u64 16#u64 0#u64) (t := section_ 5#u64 16#u64 4096#u64) rfl ⟨rfl,by decide,by decide,rfl⟩ .nil
  · exact .cons (by simp [Filled,section_]) (.cons (by simp [Filled,section_]) .nil)

#print axioms example_addresses
end AddressesWitness
