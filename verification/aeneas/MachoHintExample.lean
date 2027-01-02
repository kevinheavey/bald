import MachoHintObject
import MachoPlacedAt
import LoopRounds

/-! `adrp x0, 0x1000; add x0, x0, #8` with a hint that makes one instruction of the two, in an image that meets all that `object_hints` assumes. -/
open Aeneas Aeneas.Std Result bald_macho_loh
open MachoHintFind MachoHintObject
namespace MachoHintExample
set_option linter.unusedSimpArgs false

private theorem room : 64 ≤ Std.Usize.max := by scalar_tac

def few {α : Type} (l : List α) (h : l.length ≤ 64) : Slice α := .from l (h.trans room)

def bytes : List Std.U8 := [0#u8,0#u8,0#u8,0x90#u8,0#u8,0x20#u8,0#u8,0x91#u8]
def code : bald_macho_input.MachoSection :=
  ⟨few [] (by decide),few [] (by decide),0#u64,8#u64,0#u32,0#u32,0#u64,0x80000000#u32,0#u32,⟨few [] (by decide)⟩,none⟩
def text : bald_macho_core.OutSec := ⟨"__TEXT","__text",0#u32,0#u32,⟨8#u64,0#u64⟩,0x1000#u64,0#u32,false,0#u32,0#u32,⟨few [] (by decide)⟩⟩
def place : bald_macho_core.Placement := ⟨0#u32,0#u64⟩

def setting : Setting where
  inputs := ⟨few [text] (by decide),⟨⟨few [0#usize,1#usize] (by decide),⟨few [some place] (by decide)⟩⟩⟩,⟨[]⟩,⟨0#u64,64#u64⟩⟩
  folds := fun _ => false
  object := 0#u32
  sections := [code]
  places := fun k => if k.val = 0 then some place else none
  start := bytes

theorem placed (k : bald_macho_ids.InputSectionId) :
    bald_macho_core.MachoPlacements.get setting.inputs.placements ⟨setting.object,k⟩ = ok (setting.places k) := by
  have row : MachoPlacedAt.Row setting.inputs.placements.entries setting.object.val 0 1 :=
    ⟨⟨0#usize,rfl,rfl⟩,⟨1#usize,rfl,rfl⟩,by decide,by decide⟩
  rw [MachoPlacedAt.placement_get row]
  change ok ([some place][k.val]?.join) = ok (if k.val = 0 then some place else none)
  by_cases h : k.val = 0
  · simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]

/-- The section is at 0 in the file and at 0x1000 in memory. -/
theorem has {i s f a} (h : setting.Has i s f a) : i = 0 ∧ s = code ∧ f = 0 ∧ a = 0x1000 := by
  obtain ⟨at_,_,⟨k,f',a',k_is,go,rfl,rfl,_⟩,_⟩ := h
  have : i = 0 := by have := (List.getElem?_eq_some_iff.mp at_).1; change i < 1 at this; omega
  subst this
  have : k = 0#u32 := UScalar.eq_of_val_eq k_is
  subst this
  have : goes setting.inputs.out_secs.val setting.places 0#u32 = some (0#u64,0x1000#u64) := by rfl
  rw [this] at go
  obtain ⟨rfl,rfl⟩ : 0#u64 = f' ∧ 0x1000#u64 = a' := by simpa using go
  exact ⟨rfl,(Option.some.inj at_).symm,rfl,rfl⟩

theorem sound : setting.Sound fun _ => none where
  placed := placed
  few := by change 1 ≤ _; scalar_tac
  addresses i j s u ne hi hj := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    have := (List.getElem?_eq_some_iff.mp hj).1
    change i < 1 at *; change j < 1 at *; omega
  whole s h := by obtain rfl := List.mem_singleton.mp h; decide
  files i j s u f a g b ne hi hj := by have := (has hi).1; have := (has hj).1; omega
  low i s f a h := by obtain ⟨_,rfl,_,rfl⟩ := has h; decide
  names s h := by
    obtain rfl := List.mem_singleton.mp h
    exact Nat.le_trans (by decide) room
  got slot h := by simp [setting] at h

def hint : bald_macho_read.hints.MachoLoh := ⟨7#u8,Std.Array.make 3#usize [0#u64,4#u64,0#u64]⟩

def object : bald_macho_input.MachoObject :=
  ⟨none,"",few [] (by decide),0#i32,0#i32,0#u32,0#u32,0#u8,0#u32,false,false,0#u32,none,false,⟨few [code] (by decide)⟩,⟨few [] (by decide)⟩,(),false,
    few [] (by decide),few [] (by decide),few [] (by decide),⟨few [] (by decide)⟩,⟨few [hint] (by decide)⟩,(0#u32,0#u32),⟨few [] (by decide)⟩,
    0#usize,0#usize⟩

def image : bald_parallel_write.image.ImageMut := ⟨⟨few bytes (by decide),8#usize,()⟩⟩

theorem returns : ∃ c, object_code image setting.inputs setting.object object setting.folds = ok c := by
  obtain ⟨v,ranges,_⟩ := MachoHintRanges.ranges_is object
  have row : MachoPlacedAt.Row setting.inputs.placements.entries (UScalar.cast .Usize setting.object : Std.Usize).val 0 1 := by
    rw [show (UScalar.cast .Usize setting.object : Std.Usize).val = 0 by simp [setting]]
    exact ⟨⟨0#usize,rfl,rfl⟩,⟨1#usize,rfl,rfl⟩,by decide,by decide⟩
  obtain ⟨s,run,is⟩ := MachoPlacedAt.row_get row
  have here : ∃ b, any_within setting.inputs setting.object object = ok b := by
    unfold any_within
    simp only [bald_macho_ids.ObjectId.index,lift,bind_ok,run,core.option.Option.unwrap_or_default]
    have is : s.val = [some place] := is
    have one : (alloc.vec.Vec.deref object.sections).val.drop 0 = [code] := rfl
    have reads : (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.iter.traits.iterator.IteratorSliceIter bald_macho_input.MachoSection)
        (core.iter.traits.iterator.IteratorSliceIter (Option bald_macho_core.Placement))).Yields
        ⟨⟨alloc.vec.Vec.deref object.sections,0⟩,⟨s,0⟩⟩ [(code,some place)] := by
      refine .cons (t := ⟨⟨alloc.vec.Vec.deref object.sections,1⟩,⟨s,1⟩⟩) ?_ (.nil (t := ⟨⟨alloc.vec.Vec.deref object.sections,1⟩,⟨s,1⟩⟩) ?_)
      · change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
        simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.iter.traits.iterator.IteratorSliceIter,
          (LoopRounds.item _ 0 _ _ one).1,(LoopRounds.item _ 0 _ _ is).1,bind_ok,bind_tc_ok,uncurry,Nat.zero_add]
      · change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
        simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.iter.traits.iterator.IteratorSliceIter,
          LoopRounds.noItem _ 1 (LoopRounds.item _ 0 _ _ one).2.1,bind_ok,bind_tc_ok,uncurry]
    obtain ⟨_,run,_⟩ := reads.any any_within.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4MachoSectionShared5OptionPlacementBool
      setting.inputs (fun _ => true) (by
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        change any_within.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4MachoSectionShared5OptionPlacementBool.call_mut _ (code,some place) = _
        have is_code : bald_macho_input.MachoSection.is_code code = ok true := by
          simp only [bald_macho_input.MachoSection.is_code,lift,bind_ok,code,bald_macho_types.S_ATTR_PURE_INSTRUCTIONS]; rfl
        have here : core.ops.range.Range.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 setting.inputs.within 0#u64 =
            ok true := by
          unfold core.ops.range.Range.contains
          change Std.bind (ok true) _ = _
          rw [bind_ok]; rfl
        have at_ : Slice.index_usize setting.inputs.out_secs (UScalar.cast .Usize place.out_sec) = ok text := by
          simp [Slice.index_usize,setting,few,place]
        obtain ⟨n,add,wrap,n_is⟩ := Straight.plus64 (core.convert.num.FromU64U32.from text.offset) place.offset (by decide)
        have n_is : n = 0#u64 := UScalar.eq_of_val_eq n_is
        unfold any_within.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4MachoSectionShared5OptionPlacementBool.call_mut
        change Std.bind (bald_macho_input.MachoSection.is_code code) _ = _
        rw [is_code,bind_ok]
        simp only [ite_true,bind_ok,core.option.Option.is_some_and,
          any_within.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePlacementBool.call_once,bald_macho_ids.OutputSectionId.index,at_,lift,
          add,wrap,n_is,here])
    exact ⟨_,by
      simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,bind_ok,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run,uncurry]
      rfl⟩
  obtain ⟨b,here⟩ := here
  have some_ : alloc.vec.Vec.is_empty object.optimization_hints = ok false := by rfl
  unfold object_code
  simp only [some_,here,ranges,bind_ok]
  cases b <;> exact ⟨_,rfl⟩

/-- All that `object_hints` assumes, at once. -/
theorem carried_out : ∃ c after, object_code image setting.inputs setting.object object setting.folds = ok c ∧
    Leaves object c setting.start after ∧ after.length = 8 := by
  obtain ⟨c,run⟩ := returns
  obtain ⟨after,leaves,size,_⟩ := object_hints sound (out := image) rfl (o := object) rfl
    (by change 2*1 ≤ _; scalar_tac) run
  exact ⟨c,after,run,leaves,size⟩

#print axioms sound
#print axioms carried_out
end MachoHintExample
