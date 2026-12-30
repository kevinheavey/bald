import CommonBlock
import SectionCourse

/-! A block of tentative definitions is a step of the output sections (`SectionCourse.Step`): it goes behind the inputs of its section, usually `.bss`. -/
open Aeneas Aeneas.Std Result bald_layout_common_storage
namespace CommonStep
open CommonBlock CommonPack
open SectionCourse (Sec Step Grown)
section
variable {σ : Type} [Foreign σ]

abbrev Section (σ : Type) [Foreign σ] := bald_layout_merge_types.OutputSection (σ := σ)

/-- The plain view of a section. -/
def sec (s : Section σ) : Sec := ⟨s.name.val.map (·.val),s.size.val,s.align.val,s.flags.val,s.sh_type.val⟩

/-- **The block stands behind the inputs**, which stay where they are. -/
theorem block_step {commons : Slice Row} {k : Nat} {before : List (Section σ)} {old new : Section σ} (at_ : before[k]? = some old)
    {offsets out : alloc.vec.Vec (bald_input_types.GlobalId × Std.U64)} (room : offsets.val.length + commons.val.length ≤ Std.Usize.max)
    (run : append_block commons old offsets = ok (.Ok (),new,out)) (pos : ∀ x ∈ commons.val, 0 < x.2.2.val) (power : ∃ i, old.align.val = 2^i) (power' : ∃ i, new.align.val = 2^i) :
    Step (before.map sec) ((before.set k new).map sec) (fun _ => 0) [] := by
  obtain ⟨added,-,-,packed,same,more,-⟩ := block_exact room run
  have size : old.size.val ≤ new.size.val := by
    rw [show new.size.val = (RunPacking.pack old.size.val (commons.val.map item)).2 from congrArg Prod.snd packed]
    exact RunPacking.pack_le _ _ fun x m => by
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      exact pos y my
  have grown : Grown (sec old) (sec new) 0 := by
    obtain ⟨i,ei⟩ := power
    obtain ⟨j,ej⟩ := power'
    refine ⟨?_,by simpa [sec] using size,Nat.dvd_zero _,⟨?_,fun _ => ?_⟩,?_,?_,?_⟩
    · show new.name.val.map _ = old.name.val.map _; rw [same]
    · show old.align.val ∣ new.align.val
      rw [ei,ej] at more ⊢
      exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp more)
    · show new.align.val ≠ 0; rw [ej]; exact (Nat.pow_pos (by decide)).ne'
    · intro i _; show new.flags.val.testBit i = old.flags.val.testBit i; rw [same]
    · show new.sh_type.val = 8 → old.sh_type.val = 8; rw [same]; exact id
    · show old.sh_type.val = 7 → new.sh_type.val = 7; rw [same]; exact id
  refine ⟨fun j x is => ?_,fun j x le is => absurd (List.getElem?_eq_some_iff.mp is).1 (by simpa using le)⟩
  obtain ⟨y,there,rfl⟩ := Option.map_eq_some_iff.mp (show (before[j]?).map sec = some x by simpa using is)
  by_cases e : k = j
  · subst e
    obtain rfl := Option.some.inj (at_.symm.trans there)
    exact ⟨sec new,by simp [(List.getElem?_eq_some_iff.mp at_).1],grown⟩
  · exact ⟨sec y,by simp [List.getElem?_set_ne e,there],.same _⟩

end

/-- Nothing else matters here. -/
inductive World : Type
local instance : Foreign World := ⟨Unit⟩

def bss (size : Std.U64) : Section World := ⟨Array.to_slice (Array.make 4#usize [46#u8,98#u8,115#u8,115#u8]),3#u64,8#u32,none,8#u64,size,0#u64,0#u64,0#u64,0#u64,0#u16,0#u16,0#u8,true,0#u8,0#u8⟩
def symbols : Slice Row := .from [(5#u32,8#u64,8#u64)] (by simp; scalar_tac)

/-- A symbol of 8 bytes goes behind the 12 bytes of `.bss`, which grows to 24. -/
theorem example_block : (∃ out, append_block symbols (bss 12#u64) (alloc.vec.Vec.new _) = ok (core.result.Result.Ok (),bss 24#u64,out)) ∧
    Step [sec (bss 12#u64)] [sec (bss 24#u64)] (fun _ => 0) [] := by
  have run : ∃ out, append_block symbols (bss 12#u64) (alloc.vec.Vec.new _) = ok (core.result.Result.Ok (),bss 24#u64,out) := by
    have room : (alloc.vec.Vec.new (bald_input_types.GlobalId × Std.U64)).val.length + symbols.val.length ≤ Std.Usize.max := by simp [symbols]; scalar_tac
    obtain ⟨r,out,new,packed,-,does⟩ := CommonPack.pack_exact symbols 12#u64 (alloc.vec.Vec.new _) room
    obtain ⟨stop,top,rfl,places,-,most⟩ := does.fits (by simp [symbols]; exact ⟨3,by decide,rfl⟩) (by simp [symbols,item,RunPacking.Fits,RunPacking.up])
    obtain rfl : stop = 24#u64 := UScalar.eq_of_val_eq (by have := congrArg Prod.snd places; simpa [symbols,item,RunPacking.pack,RunPacking.up] using this)
    obtain rfl : top = 8#u64 := UScalar.eq_of_val_eq (by simpa [symbols] using most)
    refine ⟨out,?_⟩
    unfold append_block pack
    rw [show (bss 12#u64).size = 12#u64 from rfl,packed]
    simp [core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,lift,bss,core.cmp.impls.OrdU64.max]
  obtain ⟨out,is⟩ := run
  exact ⟨⟨out,is⟩,block_step (before := [bss 12#u64]) (k := 0) rfl (by simp [symbols]; scalar_tac) is (by simp [symbols]) ⟨3,rfl⟩ ⟨3,rfl⟩⟩

#print axioms block_step
#print axioms example_block
end CommonStep
