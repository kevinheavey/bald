import OutputDynMeta
import DynHashRefines
import DynIndex
import PartialLoop

/-! Which hash the table asks for. `gnu_hash_of` hashes the name of the symbol, or takes the hash that layout has stored for it. -/
open Aeneas Aeneas.Std Result bald_output_dyn_meta
open PartialLoop (Gives)
namespace HashNames

/-- An error is no hash. -/
local macro "fails" : tactic => `(tactic| (
  intro r back m eq
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
  rw [← back] at eq
  cases eq))

private theorem same (s : Slice Std.U8) : bald_output_dyn_meta.bald_elf_hash.gnu_hash_cstr s = _root_.bald_elf_hash.gnu_hash_cstr s := rfl

private theorem hashed (s : Slice Std.U8) : Gives (bald_output_dyn_meta.bald_elf_hash.gnu_hash_cstr s) fun h =>
    h.val = Relr.Dynamic.Index.Mir.cstr (s.val.map UScalar.bv) := by
  intro h ran
  obtain ⟨h',run,is⟩ := Straight.result (Relr.Dynamic.Index.Extracted.string s)
  rw [same,run] at ran
  obtain rfl : h' = h := by simpa using ran
  exact is

private theorem taken {α : Type} (s : Slice α) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

/-- The bytes of a name start at its offset in the strings and end before the first zero. -/
def Named (strings : List Std.U8) (offset : Nat) (text : List Nat) : Prop :=
  ∃ rest, (strings.drop offset).map UScalar.val = text ++ 0 :: rest ∧ 0 ∉ text

/-- Without stored hashes, the result is the hash of the symbol's name. Otherwise it is the stored one. -/
theorem named (layout : HashLayout) (symbols : Slice bald_elf_abi.Sym) (i : Std.Usize) : Gives (gnu_hash_of layout symbols i) fun r => ∀ h, r = .Ok h →
    (layout.dynsym_hashes.val = [] → ∃ s, symbols.val[i.val]? = some s ∧
      ∀ text, Named layout.dynstr.val s.st_name.val text → h.val = Relr.Dynamic.HashIndex.gnuHash text) ∧
    (layout.dynsym_hashes.val ≠ [] → 0 < i.val ∧ ∃ stored, layout.dynsym_hashes.val[i.val-1]? = some stored ∧ h = stored.gnu) := by
  unfold gnu_hash_of
  refine Gives.step fun b empty => ?_
  have empty : b = true ↔ layout.dynsym_hashes.val = [] := by
    have : b = decide (layout.dynsym_hashes.val.length = 0) := by simpa [core.slice.Slice.is_empty,Slice.length] using empty.symm
    rw [this]; simp
  by_cases none_ : b = true
  · have none_' := empty.mp none_
    simp only [none_,ite_true]
    refine Gives.step fun s at_ => Gives.step fun off sized => ?_
    have at_ : symbols.val[i.val]? = some s := by
      simp only [Slice.index_usize] at at_
      split at at_
      · simp at at_
      · rename_i y eq
        obtain rfl : y = s := by simpa using at_
        simpa using eq
    cases off with
    | Err e =>
      simp only [core.result.Result.map_err]
      refine Gives.step fun r mapped => ?_
      obtain ⟨_,_,mapped⟩ := PartialLoop.bound mapped
      obtain rfl : core.result.Result.Err _ = r := by simpa using mapped
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      fails
    | Ok o =>
      have o_ : o.val = s.st_name.val := by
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
        have rest_ : rest.val = layout.dynstr.val.drop o.val := by
          simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at got
          split at got
          · obtain rfl : layout.dynstr.drop o = rest := by simpa using got
            simp
          · simp at got
        simp only [core.option.Option.Insts.AnyhowContextTNever.context,bind_ok]
        refine Gives.step fun h ran => Gives.ret fun h' eq => ?_
        cases eq
        refine ⟨fun _ => ⟨s,at_,fun text ⟨more,is,clean⟩ => ?_⟩,fun no => absurd none_' no⟩
        have value := hashed rest h ran
        have split_ : rest.val.map UScalar.bv = (text.map fun n => BitVec.ofNat 8 n) ++ 0#8 :: more.map fun n => BitVec.ofNat 8 n := by
          rw [rest_,o_]
          have := congrArg (List.map fun n => BitVec.ofNat 8 n) is
          simpa [List.map_map,Function.comp_def] using this
        have back : (text.map fun n => BitVec.ofNat 8 n).map BitVec.toNat = text := by
          rw [List.map_map]
          refine (List.map_congr_left fun n mem => ?_).trans (List.map_id _)
          have : n ∈ (layout.dynstr.val.drop s.st_name.val).map UScalar.val := by rw [is]; simp [mem]
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp this
          exact Nat.mod_eq_of_lt x.hBounds
        have clean' : (0#8) ∉ text.map fun n => BitVec.ofNat 8 n := by
          intro mem
          have : (0#8 : BitVec 8).toNat ∈ (text.map fun n => BitVec.ofNat 8 n).map BitVec.toNat := List.mem_map_of_mem mem
          rw [back] at this
          exact clean this
        dsimp only at value
        rw [value,split_]
        exact (Relr.Dynamic.Index.string_hash _ _ clean').trans (congrArg _ back)
  · have some_ := mt empty.mpr none_
    simp only [none_,Bool.false_eq_true,ite_false,lift,bind_ok]
    have sub := Std.Usize.checked_sub_bv_spec i 1#usize
    cases before : Std.Usize.checked_sub i 1#usize with
    | none =>
      simp only [core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      fails
    | some k =>
      rw [before] at sub
      simp only [core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine Gives.step fun found got => ?_
      have got : layout.dynsym_hashes.val[k.val]? = found := by simpa [core.slice.Slice.get] using got
      cases found with
      | none =>
        simp only [bind_ok]
        fails
      | some stored =>
        simp only [bind_ok]
        refine Gives.ret fun h eq => ?_
        cases eq
        have one : (1#usize : Std.Usize).val = 1 := rfl
        have k_ : k.val = i.val-1 := by omega
        exact ⟨fun no => absurd no some_,fun _ => ⟨by omega,stored,by rw [← k_]; exact got,rfl⟩⟩

#print axioms named
end HashNames
