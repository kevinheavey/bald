import ChunkTypes
import ChunkRuns

/-! A section that goes to the end of a run gives the run its type. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks
namespace RunTypes

/-- The run stays where it is, and gets the type that an output section gets from both. -/
theorem fill_type (look : lookup.ChunkLookup) (c : Chunk) (i : Std.Usize) (input : lookup.Input) (power : AlignUp.Power input.align) :
    ∃ r d, look.fill c i input = ok (r,d) ∧ ∀ x, r = .Ok x →
      x.1 = i ∧ d.sh_type = ChunkTypes.merged look.lld c.sh_type input.section.sh_type := by
  have step (w : Chunk) (same : w.sh_type = c.sh_type) : ∃ r d, (do
      let chunk1 ← look.merge_type w input.section
      let (r,chunk2) ← Chunk.reserve chunk1 input.align input.advance
      match r with
      | .Ok start => ok (core.result.Result.Ok (i,start),chunk2)
      | .Err reason => ok (core.result.Result.Err (lookup.Refused.Overflow reason),chunk2)) = ok (r,d) ∧ ∀ x, r = .Ok x →
        x.1 = i ∧ d.sh_type = ChunkTypes.merged look.lld c.sh_type input.section.sh_type := by
    rw [ChunkTypes.merge_exact,bind_ok]
    obtain ⟨res,t,ran,value⟩ := ChunkRuns.reserve_exact _ input.align input.advance power
    rw [ran]
    simp only [bind_ok,uncurry]
    split at value
    · obtain ⟨o,rfl,_,shape,_⟩ := value
      refine ⟨_,_,rfl,fun x e => ?_⟩
      cases e
      exact ⟨rfl,by rw [shape]; exact congrArg (ChunkTypes.merged look.lld · _) same⟩
    · obtain ⟨_,e⟩ := value
      cases res with
      | Ok _ => simp at e
      | Err _ => exact ⟨_,_,rfl,fun x e => by cases e⟩
  unfold lookup.ChunkLookup.fill
  split
  · have mask : bald_elf_types.SHF_TLS = ok 1024#u64 := by
      simp only [bald_elf_types.SHF_TLS]
      rfl
    simp only [lift,mask,bind_ok]
    split
    · exact ⟨_,_,rfl,fun x e => by cases e⟩
    · exact step _ rfl
  · exact step _ rfl

#print axioms fill_type
end RunTypes
