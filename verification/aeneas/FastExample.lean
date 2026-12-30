import FinalSections
import FinalEdited

/-! A call in x64 code and two fields with the number of a section, for which the assumptions of the fast writers hold. -/
open Aeneas Aeneas.Std Result bald_pe_fast_reloc
open PeBytes (raw)
open PeStore (part)
open PeLink.Tables (leBytes)
open PeLink.Reloc (Rule Place Target)
open FastStore (word)
namespace FastExample

/-- `call` with an empty field at 0x2001, and the function at 0x3000. -/
def code : Slice Std.U8 := .from [0xe8#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)
def place : Place := ⟨0x400000,0x2001⟩
def target : Target := {rva := 0x3000}

theorem called : ∃ f out, loaded_amd64 4#u16 0x3000#u64 0x400000#u64 = ok f ∧
    apply_fast f code 1#usize 0x2001#u64 (alloc.vec.Vec.new _) = ok out ∧ out.1 = true ∧ part (raw out.2.1.val) 1 4 = [0xfb,0x0f,0,0] := by
  obtain ⟨f,run,is,_⟩ := FastRelocs.loaded_means .microsoft 4#u16 0x3000#u64 0x400000#u64 place target rfl rfl rfl
  obtain ⟨r,rule,means⟩ := is (.inr ⟨.inr ⟨by decide,by decide⟩,by decide⟩)
  cases (show PeLink.Reloc.Entry.rule ⟨.relative 4,.bytes 4 .signed⟩ = .rule r from rule)
  obtain ⟨out,run',good⟩ := FastRelocs.apply_refines means code 1#usize 0x2001#u64 (alloc.vec.Vec.new _) rfl (by decide) (by show 1+4 ≤ 5; decide) (by simp; scalar_tac)
  refine ⟨f,out,run,run',?_⟩
  have value : Rule.value ⟨.relative 4,.bytes 4 .signed⟩ place target 0 (word code.val 1 4) = .ok 0xffb := by with_unfolding_all rfl
  have number : Rule.apply ⟨.relative 4,.bytes 4 .signed⟩ place target 0 (word code.val 1 4) = .ok 0xffb := by with_unfolding_all rfl
  rcases good with ⟨done,v,got,file,_⟩ | ⟨_,_,_,⟨e,no⟩ | ⟨v,got,low⟩⟩
  · cases number.symm.trans got
    exact ⟨done,by rw [file]; with_unfolding_all rfl⟩
  · cases number.symm.trans no
  · cases value.symm.trans got
    cases low

/-- The number that a section gets if one more comes before it. -/
theorem numbered : Rule.apply ⟨.sectionNumber,.bytes 2 .wrap⟩ place {rva := 0x3000,number := some 2} 0 0 = .ok 2 :=
  FastRelocs.one_more (t := {rva := 0x3000,number := some 1}) (v := 1) rfl (by with_unfolding_all rfl)

/-- The fields at 0 and 2 hold the number of the section behind the last one, which was 3 first. The second was written again after a section came in. -/
def fields : Slice Std.U8 := .from [3#u8,0#u8,4#u8,0#u8] (by scalar_tac)
def sites : alloc.vec.Vec Std.Usize := .from [0#usize,2#usize] (by simp; scalar_tac)
def again : Slice FinalSections.Span := .from [⟨2#usize,4#usize⟩] (by simp; scalar_tac)

theorem finished : ∃ kept spans out, discard_rewritten sites again = ok (kept,spans) ∧ finish_absolute_sections fields kept.slice true = ok out ∧
    part (raw out.val) 0 2 = [4,0] ∧ part (raw out.val) 2 2 = [4,0] := by
  have sole (k : Std.Usize) (h : k ∈ sites.val) : k = 0#usize ∨ k = 2#usize := by simpa [sites] using h
  have within (k : Std.Usize) : FinalSections.Within again.val k.val ↔ 2 ≤ k.val ∧ k.val < 4 := by simp [FinalSections.Within,again]
  obtain ⟨kept,spans,out,h1,h2,_,is,_⟩ := FinalSections.final_fields fields sites again 3
    ⟨by intro r h; obtain rfl := List.mem_singleton.mp (show r ∈ [_] from h); simp,List.pairwise_singleton _ _⟩
    (by intro k h; rcases sole k h with rfl | rfl <;> simp [fields]) (by simp [sites])
    (by intro k h no; rw [within] at no; rcases sole k h with rfl | rfl
        · with_unfolding_all rfl
        · simp at no)
    (by intro k h yes; rw [within] at yes; rcases sole k h with rfl | rfl
        · simp at yes
        · with_unfolding_all rfl)
  refine ⟨kept,spans,out,h1,h2,?_,?_⟩
  · exact is 0#usize (by simp [sites])
  · exact is 2#usize (by simp [sites])

#guard match (finish_absolute_sections fields (.from [0#usize] (by simp; scalar_tac)) true).match with
  | .ok _ => true
  | _ => false

/-- Bytes behind a field with a section's number stay. -/
theorem beside {out} (run : finish_absolute_sections fields (.from [0#usize] (by simp; scalar_tac)) true = ok out) : (LinkBytes.bytes out.val).data[2]? = (LinkBytes.bytes fields.val).data[2]? := by
  have lone (k : Std.Usize) (h : k ∈ (.from [0#usize] (by simp; scalar_tac) : Slice Std.Usize).val) : k = 0#usize := by simpa using h
  refine (FinalEdited.sections_alone run (fun k h => by rw [lone k h]; simp [fields]) (by simp)).others 2 fun e mem => ?_
  obtain ⟨k,h,rfl⟩ := List.mem_map.mp mem
  rw [lone k h]
  simp

#print axioms beside
#print axioms called
#print axioms numbered
#print axioms finished
end FastExample
