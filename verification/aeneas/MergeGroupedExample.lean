import MergeCallsExample

/-! The object of MergeStageExample on the route of a giant link. Everything that `merged_of_grouped_calls` assumes holds for it, given that the calls return, which
the checker runs. -/
namespace bald_layout_bin_merge_finish.Together
open Aeneas Aeneas.Std Result
open BaldStage LinkObjects LinkReference MergeStageExample
open LinkPlan hiding place
open _root_.bald_layout_bin_merge_dedup (Cut Mergeable Hashable)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage MergeInputId)
open _root_.bald_layout_bin_merge_names (Reads Room)
open FinishSample (vec slice look_finds)
open Constants (matching binding)
set_option maxRecDepth 4096

local instance : bald_output_apply_types.Foreign Unit := ⟨Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,ok⟩

private theorem list_vec {α : Type} (l : List α) (h) : (vec l h).val = l := by simp [vec]
private theorem list_slice {α : Type} (l : List α) (h) : (slice l h).val = l := by simp [slice]

theorem hashable : Hashable (σ := Unit) := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩

/-- `scan` keeps two hashes of each constant. -/
theorem cut_twice : Cut (σ := Unit) data.val false 1 true [stage,stage] data.val.length := by
  refine ⟨rfl,?_⟩
  exact two ⟨⟨by decide,by decide,rfl,rfl,rfl⟩,slice [42#u8],rfl,rfl,rfl⟩ ⟨⟨by decide,by decide,rfl,rfl,rfl⟩,slice [42#u8],rfl,rfl,rfl⟩

theorem small32 (x : Std.U32) (y : Std.Usize) (same : x.val = y.val) : (UScalar.cast .Usize x : Std.Usize) = y :=
  UScalar.eq_of_val_eq ((_root_.bald_layout_bin_merge_dedup.small_size x).trans same)

theorem small64 (x : Std.U64) (y : Std.Usize) (same : x.val = y.val) (few : x.val < 2^32) : (UScalar.cast .Usize x : Std.Usize) = y := by
  refine UScalar.eq_of_val_eq ?_
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le few (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega)))]
  exact same

theorem all_of (d : Slice Std.U8) (two : Std.Usize) (long : d.val.length = two.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d { start := 0#usize, «end» := two } = ok d := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  · refine congrArg ok (Slice.ext _ _ ?_)
    simp [List.slice,← long]
  · rename_i no
    exact absurd ⟨Nat.zero_le _,Nat.le_of_eq long.symm⟩ no

def shdr : _root_.bald_layout_bin_merge_dedup.bald_elf_abi.Shdr := ⟨0#u32,1#u32,18#u64,0#u64,0#u64,2#u64,0#u32,0#u32,1#u64,1#u64⟩

theorem bytes_read : object.section_bytes 3#usize = ok (.Ok data) := by
  obtain ⟨two_,run,_,is⟩ := Straight.plusSize 0#usize 2#usize (by scalar_tac)
  obtain rfl : two_ = 2#usize := UScalar.eq_of_val_eq is
  have ran : _root_.bald_layout_bin_merge_dedup.bald_input_types.stored data shdr = ok data := by
    unfold _root_.bald_layout_bin_merge_dedup.bald_input_types.stored
    split
    · rename_i no; cases no
    · rename_i no; cases no
    simp only [shdr,lift,bind_ok,Bool.false_eq_true,ite_false,small64 0#u64 0#usize rfl (by decide),small64 2#u64 2#usize rfl (by decide),run]
    exact all_of data 2#usize (by decide)
  have found : object.sections[3#usize]? = some shdr := rfl
  unfold _root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile.section_bytes
  rw [show object.decompressed = none from rfl]
  simp only [core.slice.Slice.get,core.slice.index.Usize.get,found,bind_ok]
  rw [show object.data = data from rfl,ran,bind_ok]

theorem mergeable : Mergeable (slice [object]) ⟨0#u32,3#u32⟩ data false 1#usize where
  found := ⟨object,_,rfl,rfl,by rw [small32 3#u32 3#usize rfl]; exact bytes_read,by decide,(small64 1#u64 1#usize rfl (by decide)).symm⟩
  some_ := by decide
  filled := by decide
  small := by decide
  whole := by decide
  ends no := by cases no
  wide := by have : data.val.length = 2 := rfl; scalar_tac

theorem sized : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.section_size (slice [object]) ⟨0#u32,3#u32⟩ = ok 2#u64 := by
  unfold _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.section_size
  simp only [_root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId.impl.file,_root_.bald_layout_bin_merge_dedup.bald_input_types.FileId.index,
    _root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId.impl.section,_root_.bald_layout_bin_merge_dedup.bald_input_types.SectionId.index,bind_ok,small32 0#u32 0#usize rfl,small32 3#u32 3#usize rfl]
  simp [Slice.index_usize,slice,object]

theorem grouped_ : Grouped_ (τ := Unit) [header] (slice [object]) taken (fun _ => [stage,stage]) shape where
  headers h mh := by
    rw [List.mem_singleton.mp mh]
    exact ⟨⟨⟨0,rfl⟩,by decide,by simp only [header,data,list_slice]; decide,rfl⟩,by decide⟩
  count := rfl
  each := first ⟨_,_,_,rfl,mergeable,rfl,cut_twice,2#u64,sized,by decide⟩
  bytes := by decide

/-- **From the bytes of the object to `Merged`, on the route of a giant link.** -/
theorem grouped_merged {merge out} (run : grouped_calls = ok (merge,out)) : ∃ t g, Selects demand t ∧ Scanned t ∧ Merged (sections merge out) matching binding t g ∧
    Seated (sections merge out) matching t g := by
  unfold grouped_calls at run
  obtain ⟨n0,run1,run⟩ := bind_ok_ run
  obtain ⟨n1,ok1,run⟩ := bind_ok_ run
  obtain ⟨g0,run2,run⟩ := bind_ok_ run
  obtain ⟨g1,ok2,run⟩ := bind_ok_ run
  obtain ⟨g2,ok3,run⟩ := bind_ok_ run
  obtain ⟨d0,run3,run⟩ := bind_ok_ run
  obtain ⟨d1,ok4,run⟩ := bind_ok_ run
  obtain ⟨⟨r,x,y,out'⟩,run4,run⟩ := bind_ok_ run
  obtain ⟨⟨merge',many,plan⟩,ok5,run⟩ := bind_ok_ run
  cases Result.ok_injective run
  have there_ok {α : Type} {o : Option α} {x : α} (h : there o = ok x) : o = some x := by
    cases o with
    | none => simp [there] at h
    | some y => exact congrArg _ (Result.ok_injective h)
  obtain rfl := right_ok ok1
  obtain rfl := right_ok ok2
  obtain rfl := there_ok ok3
  obtain rfl := there_ok ok4
  obtain rfl := right_ok ok5
  clear run ok1 ok2 ok3 ok4 ok5 there_ok
  obtain ⟨t,h⟩ := rest 32#usize rfl (dedup_out d1) merge' out'
  have room : Room many_in 0 many_in.merge_inputs.val.length := room 65536#usize (by decide)
  have mine : (vec [self]).val = [self] := list_vec [self] (by decide)
  refine Exists.elim (merged_of_grouped_calls (τ := Unit) (d := demand) (T := fun _ => True) (most := 1) (scans := fun _ => [stage,stage]) (shape := shape) h.sel h.scanned h.tidy
    (inp := many_in) run1 (by decide) room hashable run2 (names_same _) rfl (by rw [mine]; exact first place_self) run3 (fun hs long reads => by rw [headers hs long reads]; exact grouped_)
    (fun _ a b ha hb => (fortytwo ?_ a ha.2).trans (fortytwo ?_ b hb.2).symm) rfl (dedup_same _) context (placements := places) look_finds look_finds (fun _ _ => .ret rfl)
    trivial (by decide) h.fine h.small (by decide) (by rw [inputs_]; rfl) h.ready run4
    (by rw [inputs_,places_]; exact ⟨Constants.delivery.members,Constants.delivery.saved⟩) rfl h.accepted h.laid h.once
    (fun hs long reads => by rw [headers hs long reads,mine]; exact h.parts) binding h.mixes [] (fun _ => (1,0))) fun g ⟨_,_,merged,seated⟩ => ⟨t,g,h.sel,h.scanned,merged,seated⟩
  all_goals
    obtain ⟨hs,rows,named⟩ := _root_.bald_layout_bin_merge_names.names_read .alone many_in.storage many_in.files many_in.merge_inputs many_in.naming many_in.representatives many_in.fragments (by decide) room _ run1 _ rfl
    rw [named.merge_data,headers hs named.size named.reads]; rfl

#print axioms grouped_merged
end bald_layout_bin_merge_finish.Together
