import ResolveShards
import PartialLoop

/-! The names of the archive table that the inputs use. Each file marks a name's byte and keeps its key; without a key, the name
gets a number in a map of its shard. -/
open Aeneas Aeneas.Std Result
namespace SeenKeys
open PartialLoop (bound)
open bald_resolve_shards
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- The key that an extraction of archive members left for this symbol, or 0. Its low two bits say something else. -/
def saved (keys : Option (Slice Std.Usize)) (row key : Std.Usize) : Prop :=
  match keys with
  | none => key.val = 0
  | some rows => ∃ r, rows.val[row.val]? = some r ∧ key.val = r.val / 4

/-- What `mark_key` gives for the name with this key: the key itself if the table has a byte for it, which is then not zero. -/
def Marked (seen : Slice (Std.U8 × (Std.U8 → Std.U8))) (key : Std.Usize) (k : Std.U32) : Prop :=
  (key.val = 0 ∨ seen.val.length < key.val) ∧ k.val = 0 ∨
    ∃ cell, 0 < key.val ∧ seen.val[key.val - 1]? = some cell ∧ k.val = key.val ∧ (cell.1.val ≠ 0 ∨ cell.2 cell.1 = 1#u8)

private theorem top : bald_resolve_occ.KEYED = ok 2147483648#u32 := by
  unfold bald_resolve_occ.KEYED; rfl

/-- An empty name has no key. A key that is known is taken, and only without one is the table asked. -/
theorem mark_exact {F : Type} (inst : core.ops.function.FnOnce F Unit Std.Usize) {keys : Option (Slice Std.Usize)} {row len : Std.Usize}
    {seen : Slice (Std.U8 × (Std.U8 → Std.U8))} {probe : F} {k : Std.U32} (run : mark_key inst keys row len seen probe = ok k) :
    (len.val = 0 ∨ seen.val = []) ∧ k.val = 0 ∨
      ∃ key, (saved keys row key ∧ key.val ≠ 0 ∨ saved keys row 0#usize ∧ inst.call_once probe () = ok key) ∧ Marked seen key k := by
  unfold mark_key at run
  obtain ⟨o,found,run⟩ := bound run
  unfold occurrence_key at found
  split at found
  · next zero =>
    obtain rfl := same found
    exact .inl ⟨.inl (by rw [zero]; rfl),by rw [← same run]; rfl⟩
  obtain ⟨b,empty,found⟩ := bound found
  split at found
  · next none_ =>
    obtain rfl := same found
    refine .inl ⟨.inr ?_,by rw [← same run]; rfl⟩
    subst none_
    simpa [core.slice.Slice.is_empty] using empty
  obtain ⟨old,left_,found⟩ := bound found
  obtain ⟨key,chosen,found⟩ := bound found
  have old_ : saved keys row old := by
    cases keys with
    | none => rw [← same left_]; rfl
    | some rows =>
      obtain ⟨r,row_,shift⟩ := bound left_
      refine ⟨r,?_,?_⟩
      · by_cases inside : row.val < rows.val.length
        · obtain ⟨y,ran,is⟩ := Straight.result (Slice.index_usize_spec rows row inside)
          rw [same (row_.symm.trans ran),is]; exact List.getElem?_eq_getElem inside
        · simp [Slice.index_usize,inside] at row_
      · have bits : old.bv = r.bv >>> 2 := by
          first
          | rw [Straight.shr r 2#i32 ⟨by decide,by have := System.Platform.numBits_eq; simp [IScalar.toNat]; omega⟩] at shift; rw [← same shift]; rfl
          | rw [← same shift]; exact congrArg r.bv.ushiftRight (by
              rw [show (IScalar.hcast .U32 2#i32 : Std.U32).val = 2 by decide +kernel]
              have := System.Platform.numBits_eq
              exact Nat.mod_eq_of_lt (by simp; omega))
        change old.bv.toNat = r.bv.toNat / 4
        rw [bits,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  refine .inr ⟨key,?_,?_⟩
  · by_cases none_ : old = 0#usize
    · subst none_
      rw [ite_eq_left rfl] at chosen
      exact .inr ⟨old_,chosen⟩
    · rw [ite_eq_right none_] at chosen
      obtain rfl := same chosen
      exact .inl ⟨old_,fun z => none_ (UScalar.eq_of_val_eq z)⟩
  obtain ⟨m,mask,found⟩ := bound found
  obtain rfl := same (top.symm.trans mask)
  obtain ⟨m',cast,found⟩ := bound found
  obtain rfl := same cast
  obtain ⟨_,small,found⟩ := bound found
  have small : key.val < 2 ^ 31 := by
    by_contra big
    have : ¬ key < UScalar.cast .Usize 2147483648#u32 := by
      intro lt; have : key.val < (UScalar.cast .Usize 2147483648#u32).val := lt; simp at this; omega
    simp [massert,this] at small
  obtain ⟨at_,less,found⟩ := bound found
  obtain rfl := same less
  obtain ⟨cell,read,found⟩ := bound found
  have read : cell = seen.val[(core.num.Usize.wrapping_sub key 1#usize).val]? := by
    have := same read; rw [← this]
    simp only [core.slice.index.Usize.get,Slice.getElem?_Usize_eq]
  have value : (core.num.Usize.wrapping_sub key 1#usize).val = (2 ^ System.Platform.numBits - 1 + key.val) % 2 ^ System.Platform.numBits := by
    change (UScalar.bv (ty := .Usize) key - UScalar.bv (ty := .Usize) 1#usize).toNat = _
    rw [BitVec.toNat_sub]; congr 2
  have wide : 1 < 2 ^ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp_all
  have back : key.val ≠ 0 → (core.num.Usize.wrapping_sub key 1#usize).val = key.val - 1 := fun h => by
    have := key.hBounds
    have most : key.val < 2 ^ System.Platform.numBits := by simpa using this
    rw [value,show 2 ^ System.Platform.numBits - 1 + key.val = 2 ^ System.Platform.numBits + (key.val - 1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  have over : key.val = 0 → seen.val.length ≤ (core.num.Usize.wrapping_sub key 1#usize).val := fun h => by
    rw [value,h,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
    have := seen.property
    have most : Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Std.Usize.max,Std.Usize.numBits]
    omega
  cases cell with
  | none =>
    obtain rfl : none = o := by simpa [core.option.Try.branch,core.option.FromResidual.from_residual] using found
    refine .inl ⟨?_,by rw [← same run]; rfl⟩
    have out := List.getElem?_eq_none_iff.mp read.symm
    by_cases h : key.val = 0
    · exact .inl h
    · rw [back h] at out; right; omega
  | some c =>
    have hit : ok (some (c,UScalar.cast .U32 key)) = ok o := by simpa [core.option.Try.branch,lift] using found
    obtain rfl := same hit
    have inside := (List.getElem?_eq_some_iff.mp read.symm).1
    have some_ : key.val ≠ 0 := fun h => by have := over h; omega
    rw [back some_] at read
    simp only at run
    obtain ⟨now,load,run⟩ := bound run
    obtain rfl : c.1 = now := same load
    refine .inr ⟨c,by omega,read.symm,?_,?_⟩
    · have : UScalar.cast .U32 key = k := by
        split at run
        · obtain ⟨_,_,run⟩ := bound run; exact same run
        · exact same run
      rw [← this,UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans small (by simp))
    · by_cases z : c.1 = 0#u8
      · rw [ite_eq_left z] at run
        obtain ⟨_,store,_⟩ := bound run
        right
        by_contra no
        simp [core.sync.atomic.AtomicU8Align1U8.store,no] at store
      · exact .inl fun h => z (UScalar.eq_of_val_eq h)

/-- A shard has numbers for 2^28 names. -/
theorem fit_exact (keyed unkeyed : Std.U32) :
    bald_resolve_shard_state.numbers_fit keyed unkeyed = ok (decide (keyed.val + unkeyed.val ≤ 2 ^ 28)) := by
  have mask : bald_resolve_shard_state.LOCAL_MASK = ok 268435455#u32 := by
    obtain ⟨z,run,_,v⟩ := Straight.minus32 ⟨(1#u32).bv <<< (28#u32).val⟩ 1#u32 (by decide)
    unfold bald_resolve_shard_state.LOCAL_MASK bald_resolve_shard_state.SHARD_SHIFT
    rw [Straight.shlBy _ _ (by decide)]
    simp only [bind_ok]
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq v)
  obtain ⟨most,plain,wrapped,value⟩ := Straight.plus32 268435455#u32 1#u32 (by scalar_tac)
  have value : most.val = 2 ^ 28 := value
  unfold bald_resolve_shard_state.numbers_fit
  simp only [mask,plain,wrapped,lift,bind_ok,bind_tc_ok]
  by_cases low : keyed.val ≤ most.val
  · obtain ⟨rest,plain,wrapped,left_⟩ := Straight.minus32 most keyed low
    rw [ite_eq_left (show keyed ≤ most from low)]
    simp only [plain,wrapped,lift,bind_ok,bind_tc_ok]
    congr 2
    exact propext ⟨fun h => by have : unkeyed.val ≤ rest.val := h; omega,fun h => (show unkeyed.val ≤ rest.val by omega)⟩
  · rw [ite_eq_right (show ¬ keyed ≤ most from low)]
    exact congrArg ok (decide_eq_false (show ¬ keyed.val + unkeyed.val ≤ 2 ^ 28 by omega)).symm

#print axioms mark_exact
#print axioms fit_exact
end SeenKeys
