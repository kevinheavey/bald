import ThreadEnough
import PeTlsExample
import ExceptionCases

/-! `written`, `alone` and `enough_written` for the image in [the cases](ExceptionCases.lean), whose template needs 64 bytes. `#guard` runs Bald's function. -/
open Aeneas Aeneas.Std Result bald_pe_image_metadata ExceptionCases
open PeLink
namespace ThreadExample
set_option maxRecDepth 100000

#guard TlsWord == some [(0,64),(3,64),(4,1),(8,128),(11,64),(12,1),(16,128),(19,64),(20,1),(38,0x70)]

private theorem fit : (threads 0#u8).val.length = 144 := by decide +kernel

private theorem found : ∃ x, std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) (prepared 144#u64).out_index
    (Array.make 4#usize [46#u8,116#u8,108#u8,115#u8]).to_slice = ok (some x) := by
  refine ⟨0#u32,?_⟩
  unfold std.collections.hash.map.HashMap.get
  rw [show (prepared 144#u64).out_index.entries = [((.from [46#u8,116#u8,108#u8,115#u8] (by simp; scalar_tac) : Slice Std.U8),(0#u32 : bald_pe_write_types.OutputSectionId))] from rfl]
  unfold std.collections.hash.map.search
  have own (x : Slice Std.U8) : Shared0T.Insts.CoreBorrowBorrow.borrow (σ := Unit) x = ok x := rfl
  simp only [core.slice.cmp.PartialEqSlice.eq_u8,own]
  simp [Array.to_slice,Array.make]

theorem room : ThreadFill.Room (prepared 144#u64) used .Pe32Plus (threads 0#u8).val.length := by
  rw [fit]
  exact ⟨found,_,40#u64,144#u64,rfl,rfl,rfl,by decide,by decide,by decide,by decide⟩

theorem place : ThreadFill.Word (prepared 144#u64) used .Pe32Plus 36 := ⟨_,40#u64,rfl,rfl,by decide,by decide⟩

theorem has : ThreadEnough.Has ((),object) ⟨Array.make 8#usize (List.replicate 8 0#u8),0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u16,0#u16,0xc0700040#u32⟩ :=
  ⟨1#usize,2#usize,_,_,_,_,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,.inr ⟨[],rfl⟩⟩

/-- The template's copies are aligned well enough. -/
theorem copies (l : Meaning.Link) {r} (run : aligned 144#u64 = ok (r,threads 0x70#u8)) : l.align PeTlsExample.section_ ≤ 64 :=
  ThreadEnough.enough_written (t := ⟨64,128,128,[],0,64⟩) run room PeTlsExample.directory place (by decide +kernel) (.head _) has (by decide +kernel)

/-- Whatever Bald writes, the other fields of the directory stay. -/
theorem fields {r out} (run : aligned 144#u64 = ok (r,out)) : (LinkBytes.bytes out.val).data[8]? = some 128 ∧ (LinkBytes.bytes out.val).data[40]? = some 0 := by
  obtain ⟨edits,edited,all⟩ := ThreadFill.alone run
  have free : ∀ e ∈ edits, e.1 = 36 ∧ e.2 = 4 := fun e mem => by
    obtain ⟨⟨s,n,hs,hn,_,h⟩,four⟩ := all e mem
    cases Option.some.inj hs
    cases YieldLoop.same_value hn
    exact ⟨h,four⟩
  exact ⟨(edited.others 8 fun e mem => by have := free e mem; omega).trans (by decide +kernel),(edited.others 40 fun e mem => by have := free e mem; omega).trans (by decide +kernel)⟩

#print axioms copies
#print axioms fields
end ThreadExample
