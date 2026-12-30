import RoomsExample

/-! Two objects of the assembler, `call f` and `f: ret`. Each has an empty `.data` and an empty `.bss`, as nearly every object of an assembler does. The binners store both `.data` at
offset 0, and only `Item.source` tells them apart. So each input can be a part of its own, as `BinDelivers.Kept.once` asks. -/
open Aeneas Aeneas.Std Result
namespace EmptyTwins
open bald_layout_bin_serial
open ArrangeWitness (item binned text data zeros)
open StoreInput StoreLink StoreGnu LayoutContents

def all : List Place := [
  (item text 6#u64 1#u32 5#u64 (0,1),0,0),(item data 3#u64 1#u32 0#u64 (0,2),1,0),(item zeros 3#u64 8#u32 0#u64 (0,3),2,0),
  (item text 6#u64 1#u32 1#u64 (1,1),0,5),(item data 3#u64 1#u32 0#u64 (1,2),1,0),(item zeros 3#u64 8#u32 0#u64 (1,3),2,0)]

def last : bald_layout_bin_serial.bald_layout_script_types.OutSecs :=
  ⟨false,.from [binned text 6#u64 1#u32 6#u64,binned data 3#u64 1#u32 0#u64,binned zeros 3#u64 8#u32 0#u64] (by simp; scalar_tac),[],⟨[]⟩⟩

/-- What the binners store for this link. -/
theorem example_laid : Laid gnu last all := by
  refine laid_of_holds (by decide +kernel) (by decide +kernel) fun k s at_ => ?_
  match k with
  | 0 | 1 | 2 => cases at_; refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  | k + 3 => simp [last] at at_

/-- A part with the number that the reference gives this input. -/
noncomputable def meant (a : Place) : LinkObjects.Part :=
  {ArrangeWitness.part 1 with block := {(ArrangeWitness.part 1).block with id := LinkIndex.stride * a.1.source.1 + a.1.source.2}}

/-- **Both `.data` are at offset 0 of one section, and they are two parts.** -/
theorem example_once : (all.filter (·.2.1 == 1)).map (·.2.2) = [0,0] ∧
    (BinDelivers.pieces meant (all.filter (·.2.1 == 1)) []).Pairwise fun x y => x.1 = y.1 → x.1 = .pool := by
  refine ⟨by decide +kernel,?_⟩
  have two : all.filter (·.2.1 == 1) = [(item data 3#u64 1#u32 0#u64 (0,2),1,0),(item data 3#u64 1#u32 0#u64 (1,2),1,0)] := by rfl
  rw [two]
  refine List.pairwise_cons.mpr ⟨fun y my e => ?_,by simp⟩
  cases List.mem_singleton.mp (by simpa using my)
  simp [BaldStage.cargo,meant,item,LinkIndex.stride] at e

#print axioms example_laid
#print axioms example_once
end EmptyTwins
