import PePack

/-! Two parts of `.CRT` that go behind ten bytes of `.rdata`. The second needs a place that is better aligned. -/
open Aeneas Aeneas.Std Result bald_pe_directory_merge PartialLoop
open PeLink.Meaning PePack
namespace PackExample

def part (old new align size : Std.U64) : Chunk := ⟨old,new,align,size,true,none⟩

theorem packs : Packs 10 [part 0#u64 0#u64 4#u64 5#u64,part 8#u64 0#u64 16#u64 3#u64] [part 0#u64 12#u64 4#u64 5#u64,part 8#u64 32#u64 16#u64 3#u64] 35 :=
  .cons rfl (by decide) (by decide) (.cons rfl (by decide) (by decide) .nil)

def need : Key → Need
  | .part 0 0 => ⟨10,1,false⟩
  | .part 0 1 => ⟨5,4,false⟩
  | .part 0 2 => ⟨3,16,false⟩
  | _ => ⟨0,1,false⟩

/-- `.rdata` has the number 1 and `.CRT` the number 2. -/
def before : Packed where
  outs := [(40,16),(10,4),(11,16)]
  spot
    | .part 0 0 => some (1,0)
    | .part 0 1 => some (2,0)
    | .part 0 2 => some (2,8)
    | _ => none

/-- They get the offsets 12 and 32. -/
theorem packed : ∃ after, Packed.Step need before after ∧ after.spot (.part 0 0) = some (1,0) ∧ after.spot (.part 0 1) = some (1,12) ∧ after.spot (.part 0 2) = some (1,32) := by
  have step := packs.step (y := before) (need := need) (s := 2) (d := 1) (g' := 16) (o := (0,16)) (fun | .part _ 1 => 0 | _ => 1) (by decide) rfl rfl (by decide)
    (by simp [part]) (by
      intro k p h
      unfold before at h
      dsimp only at h
      split at h <;> cases h
      · exact ⟨_,rfl,rfl,by decide,by decide,by decide⟩
      · exact ⟨_,rfl,rfl,by decide,by decide,by decide⟩)
  exact ⟨_,step,rfl,rfl,rfl⟩

#print axioms packed
end PackExample
