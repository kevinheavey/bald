import MachoDescriptors

/-! A thread-local variable at 0x4004, whose initial data is in the section from 0x4000 on. -/
open Aeneas Aeneas.Std Result bald_macho_reloc_field
open MachoDescriptors LinkBytes MachoLink.InPlace
namespace MachoDescriptorExample

def words : List Std.U8 := List.replicate 16 0#u8 ++ [4#u8,0x40#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def now : Slice Std.U8 := .from words (by simp [words]; scalar_tac)
theorem now_ : now.val = words := Slice.from_val _ _
/-- dyld puts its own function in the first word. The third has the variable's address. -/
def outs : List MachoLink.Reloc.Output := [.pointer ⟨0,.bound 0 0,none⟩,.pointer ⟨16,.here 0x4004,none⟩]

theorem filled_ : After (bytes words) outs (piece (bytes words) 0 24) := by
  have all : piece (bytes words) 0 24 = bytes words := by with_unfolding_all rfl
  rw [all]
  refine ⟨⟨bytes words,by with_unfolding_all rfl,rfl,fun _ _ => rfl⟩,fun p mem => ?_⟩
  simp only [outs,List.mem_cons,List.not_mem_nil,or_false,MachoLink.Reloc.Output.pointer.injEq] at mem
  rcases mem with rfl | rfl
  · exact ⟨by with_unfolding_all decide,nofun⟩
  · exact ⟨by with_unfolding_all decide,by rintro _ ⟨⟩; with_unfolding_all rfl⟩

/-- The claim wants 4 in the third word, and Bald leaves it there. -/
theorem lowered_ : ∃ b next, descriptor.offsets true now 0x4000#u64 0x4010#u64 = ok (b,next) ∧
    After (bytes words) [.pointer ⟨0,.bound 0 0,none⟩,.store [⟨16,8,4⟩]] (piece (bytes next.val) 0 24) := by
  obtain ⟨b,next,run,_⟩ := offsets_is now 0x4000#u64 0x4010#u64 (by rw [now_]; simp [words]; scalar_tac)
  refine ⟨b,next,run,?_⟩
  have inner {at_ a} (h : Inner (0x4000#u64 : Std.U64).val (0x4010#u64 : Std.U64).val outs at_ a) : at_ = 16 := by
    obtain ⟨auth,mem,_⟩ := h
    simp only [outs,List.mem_cons,List.not_mem_nil,or_false,MachoLink.Reloc.Output.pointer.injEq,MachoLink.Reloc.Pointer.mk.injEq] at mem
    rcases mem with ⟨_,h,_⟩ | ⟨h,_⟩
    · cases h
    · exact h
  have := descriptors_filled (data := bytes words) (outs := outs) (k := 0) (n := 24) run (by rw [now_]; simp [words]; scalar_tac) (by rw [now_]; decide)
    (by decide) (by rw [now_]; exact filled_) (by
      refine .cons (fun o mem j => ?_) (.cons nofun .nil)
      rw [List.mem_singleton.mp mem]
      simp only [Covers]; omega) (by simp [outs]) (fun _ _ h => by rw [inner h])
    (fun t room _ _ => by obtain rfl : t = 0 := by omega
                          exact ⟨0x4004,none,.tail _ (.head _),by decide⟩)
  exact this

#print axioms lowered_

end MachoDescriptorExample
