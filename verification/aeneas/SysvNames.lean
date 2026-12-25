import OutputDynMeta
import SysvHash
import NameText
import PartialLoop

/-! Which hash the `.hash` table asks for. `elf_hash_of` hashes the name of the symbol, or takes the hash that layout has stored for it. -/
open Aeneas Aeneas.Std Result bald_output_dyn_meta
open NameText (Named)
open PartialLoop (Gives)
namespace SysvNames
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false

/-- An error is no result. -/
local macro "fails" : tactic => `(tactic| (
  intro r back m eq
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
  rw [← back] at eq
  cases eq))

private theorem same (s : Slice Std.U8) : bald_output_dyn_meta.bald_elf_hash.elf_hash s = _root_.bald_elf_hash.elf_hash s := rfl

private theorem item {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (at_ : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  simp only [Slice.index_usize] at at_
  split at at_
  · simp at at_
  · rename_i y eq
    obtain rfl : y = x := by simpa using at_
    simpa using eq

/-- The text of the symbol, up to the first zero. -/
theorem text_ (strings : Slice Std.U8) (offset : Std.U32) : Gives (dynamic_name strings offset) fun r => ∀ s, r = .Ok s →
    s.val = (strings.val.drop offset.val).takeWhile (· ≠ 0#u8) := by
  unfold dynamic_name
  refine Gives.step fun off sized => ?_
  cases off with
  | Err e =>
    simp only [core.result.Result.map_err]
    refine Gives.step fun r mapped => ?_
    obtain ⟨_,_,mapped⟩ := PartialLoop.bound mapped
    obtain rfl : core.result.Result.Err _ = r := by simpa using mapped
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    fails
  | Ok o =>
  have o_ : o.val = offset.val := by
    simp only [core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from] at sized
    simp only [Result.ok.injEq] at sized
    obtain rfl := core.result.Result.Ok.inj sized
    rfl
  simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine Gives.step fun found got => ?_
  cases found with
  | none =>
    simp only [core.option.Option.Insts.AnyhowContextTNever.context,bind_ok]
    fails
  | some rest =>
  have rest_ : rest.val = strings.val.drop o.val := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at got
    split at got
    · obtain rfl : strings.drop o = rest := by simpa using got
      simp
    · simp at got
  have run := core.slice.iter.IteratorSliceIter.position_eq dynamic_name.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () (fun x => decide (x = 0#u8))
    (fun x => rfl) rest
  simp only [core.option.Option.Insts.AnyhowContextTNever.context,core.slice.Slice.iter,bind_ok]
  rw [show core.slice.iter.IteratorSliceIter.position _ _ _ = _ from run]
  split
  case isFalse =>
    simp only [bind_ok,uncurry]
    fails
  rename_i lt
  simp only [bind_ok,uncurry]
  refine Gives.step fun s cut => Gives.ret fun s' eq => ?_
  cases eq
  have cut_ : s.val = rest.val.take (rest.val.findIdx fun x => decide (x = 0#u8)) := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
    split at cut
    · simp only [Result.ok.injEq] at cut
      rw [← cut]; simp [List.slice]
    · simp at cut
  rw [cut_,rest_,o_,List.takeWhile_eq_take_findIdx_not]
  simp only [ne_eq,decide_not,Bool.not_not]

/-- Without stored hashes, the result is the hash of the symbol's name. Otherwise it is the stored one. -/
theorem asked (layout : HashLayout) (symbols : Slice bald_elf_abi.Sym) (i : Std.Usize) (pos : 0 < i.val) :
    Gives (elf_hash_of layout symbols i) fun r => ∀ h, r = .Ok h →
    (layout.dynsym_hashes.val = [] → ∃ s, symbols.val[i.val]? = some s ∧
      ∀ text, Named layout.dynstr.val s.st_name.val text → h.val = Relr.Dynamic.HashIndex.sysvHash text) ∧
    (layout.dynsym_hashes.val ≠ [] → ∃ stored, layout.dynsym_hashes.val[i.val-1]? = some stored ∧ h = stored.elf) := by
  unfold elf_hash_of
  refine Gives.step fun b empty => ?_
  have empty : b = true ↔ layout.dynsym_hashes.val = [] := by
    have : b = decide (layout.dynsym_hashes.val.length = 0) := by simpa [core.slice.Slice.is_empty,Slice.length] using empty.symm
    rw [this]; simp
  by_cases none_ : b = true
  · have none_' := empty.mp none_
    simp only [none_,ite_true]
    refine Gives.step fun s at_ => Gives.step fun spelled ran => ?_
    cases spelled with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      fails
    | Ok spelled =>
    have name_ := text_ _ _ _ ran spelled rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    obtain ⟨h,hashed,value⟩ := SysvHash.whole spelled
    rw [same,hashed]
    simp only [bind_ok]
    refine Gives.ret fun h' eq => ?_
    cases eq
    refine ⟨fun _ => ⟨s,item at_,fun text is => ?_⟩,fun no => absurd none_' no⟩
    rw [value,name_,is.until]
  · have some_ := mt empty.mpr none_
    simp only [none_,Bool.false_eq_true,ite_false]
    obtain ⟨k,sub,sub',k_⟩ := Straight.minusSize i 1#usize (by simp; omega)
    simp only [lift,sub,sub',bind_ok]
    refine Gives.step fun stored at_ => Gives.ret fun h eq => ?_
    cases eq
    refine ⟨fun no => absurd no some_,fun _ => ⟨stored,?_,rfl⟩⟩
    have k_ : k.val = i.val-1 := k_
    rw [← k_]; exact item at_

#print axioms asked
end SysvNames
