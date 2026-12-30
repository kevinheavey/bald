import WasmDataOrder
import PartialLoop
import OverflowMode
import WasmCut

/-! The group of each data segment, which is the output segment that it goes to. -/
open Aeneas Aeneas.Std Result bald_wasm_data_order PartialLoop
namespace WasmDataOrder
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Ref := Std.Usize × Std.Usize
/-- The name of an output segment, and whether it is thread-local. -/
abbrev Key := Str × Bool
abbrev KeyOf (T : Type) := core.ops.function.Fn T Ref Key
abbrev Map := List (Key × Std.U32)

abbrev eq_key := Pair.Insts.CoreCmpEq (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) Bool.Insts.CoreCmpEq

theorem eq_key_ok {a b : Key} (h : eq_key.partialEqInst.eq a b = ok true) : a = b := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  simp only [eq_key, Pair.Insts.CoreCmpEq, Pair.Insts.CoreCmpPartialEqPair, core.tuple.PartialEqPair.eq, Shared0A.Insts.CoreCmpEq,
    Str.Insts.CoreCmpEq, Bool.Insts.CoreCmpEq, core.cmp.impls.PartialEqShared.eq, core.str.traits.PartialEqStr.eq,
    core.cmp.impls.PartialEqBool.eq, bind_tc_ok] at h
  split at h <;> simp_all

theorem ne_key_ok {a b : Key} (h : eq_key.partialEqInst.eq a b = ok false) : a ≠ b := by
  obtain ⟨s, x⟩ := a
  rintro rfl
  simp [eq_key, Pair.Insts.CoreCmpEq, Pair.Insts.CoreCmpPartialEqPair, core.tuple.PartialEqPair.eq, Shared0A.Insts.CoreCmpEq,
    Str.Insts.CoreCmpEq, Bool.Insts.CoreCmpEq, core.cmp.impls.PartialEqShared.eq, core.str.traits.PartialEqStr.eq,
    core.cmp.impls.PartialEqBool.eq] at h

/-- A key that is not found is not there. -/
theorem split_none {k : Key} : ∀ {m l : Map}, hashbrown_1.map.HashMap.entry.split eq_key k l m = ok none → ∀ e ∈ m, e.1 ≠ k := by
  intro m
  induction m with
  | nil => intro l _ e mem; simp at mem
  | cons x rest ih =>
    intro l h e mem
    unfold hashbrown_1.map.HashMap.entry.split at h
    obtain ⟨same, one, h⟩ := bound h
    cases same with
    | true => simp at h
    | false =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (ne_key_ok one).symm
      · exact ih (by simpa using h) e mem

theorem split_ok {k : Key} : ∀ {m l : Map} {found}, hashbrown_1.map.HashMap.entry.split eq_key k l m = ok found →
    ∀ e, found = some e → e.1 ++ e.2.1 :: e.2.2 = l ++ m ∧ e.2.1.1 = k := by
  intro m
  induction m with
  | nil =>
    intro l found h e is
    subst is
    simp [hashbrown_1.map.HashMap.entry.split] at h
  | cons x rest ih =>
    intro l found h e is
    unfold hashbrown_1.map.HashMap.entry.split at h
    obtain ⟨same, one, h⟩ := bound h
    cases same with
    | true =>
      have := (by simpa using h : some (l, x, rest) = found)
      subst this
      cases is
      exact ⟨rfl, (eq_key_ok one).symm⟩
    | false =>
      have := ih (by simpa using h) e is
      simpa using this

theorem rank_ok (n : Str) : Gives (data_order.rank n) fun r => r.val < 5 := by
  unfold data_order.rank
  repeat' first
    | refine Gives.step fun _ _ => ?_
    | split
    | exact Gives.ret (by decide)

/-- Adding one, whether or not the build checks for overflow. -/
theorem one_more {x z : Std.Usize} (room : x.val < Std.Usize.max) (h : x + 1#usize = ok z ∨ lift (Std.Usize.wrapping_add x 1#usize) = ok z) :
    z.val = x.val+1 := by
  obtain ⟨v, add, eq⟩ := Wasm.Cut.returned (Std.Usize.add_spec (x := x) (y := 1#usize) (by simp; omega))
  have both := OverflowMode.liftAddSize add
  have : v = z := by
    rcases h with h | h
    · rw [both.1] at h; simpa using h
    · rw [both.2] at h; simpa using h
  rw [← this, eq]; rfl

def nums (v : alloc.vec.Vec Std.U32) : List Nat := v.val.map (·.val)

/-- What is known after the first `n` data segments. `keys` has the key of each group. -/
structure Members {T : Type} (inst : KeyOf T) (f : T) (data : List Ref) (n : Nat) (segments : List (Std.U8 × Std.Usize)) (ids : List Nat)
    (keys : List Key) : Prop where
  size : ids.length = n
  groups : keys.length = segments.length
  few : segments.length ≤ n
  ranks : ∀ s ∈ segments, s.1.val < 5
  counts : ∀ (j : Nat) s, segments[j]? = some s → s.2.val = ids.count j
  inside : ∀ g ∈ ids, g < segments.length
  named : ∀ (i g : Nat), ids[i]? = some g → ∃ r k, data[i]? = some r ∧ inst.call f r = ok k ∧ keys[g]? = some k
  once : keys.Nodup

theorem members_ok {T : Type} (inst : KeyOf T) (f : T) (data : Slice Ref) (small : data.val.length ≤ Std.U32.max) :
    Gives (data_order.by_output_segment_loop0 inst ⟨data, 0⟩ f [] (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)) fun r =>
      ∃ keys, Members inst f data.val data.val.length r.1.val (nums r.2) keys := by
  unfold data_order.by_output_segment_loop0
  refine Gives.loops (inv := fun x => x.1.slice = data ∧ x.1.i ≤ data.val.length ∧ ∃ keys, Members inst f data.val x.1.i x.2.2.1.val (nums x.2.2.2) keys ∧
    (∀ e ∈ (x.2.1 : Map), keys[e.2.val]? = some e.1) ∧ ∀ k ∈ keys, ∃ e ∈ (x.2.1 : Map), e.1 = k) ?_
    ⟨rfl, Nat.zero_le _, [], ⟨rfl, rfl, Nat.le_refl _, by simp, by simp, by simp [nums], by simp [nums], .nil⟩, by simp, by simp⟩
  rintro ⟨it, map, segments, members⟩ ⟨slice, le, keys, m, known, every⟩
  simp only at slice le m known every
  unfold data_order.by_output_segment_loop0.body
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  obtain ⟨slice', ends, more⟩ := next_element _ next
  cases o with
  | none =>
    refine Gives.ret ⟨keys, ?_⟩
    have := (ends rfl).1
    rw [slice] at this
    have e : it.i = data.val.length := by omega
    rw [← e]
    exact m
  | some r =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice] at here
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp here
    refine Gives.step fun ⟨s, b⟩ key => Gives.step fun ⟨e, back⟩ entry => ?_
    -- Both arms give a group in range whose key is that of the segment.
    refine Gives.step fun ⟨map1, segments1, id⟩ arm => ?_
    have after : ∃ keys1 : List Key, (∀ (i : Nat) k, keys[i]? = some k → keys1[i]? = some k) ∧ keys1.length = segments1.val.length ∧
        segments1.val.length ≤ it.i+1 ∧ keys1[id.val]? = some (s, b) ∧ (∀ e ∈ (map1 : Map), keys1[e.2.val]? = some e.1) ∧
        (∀ s ∈ segments1.val, s.1.val < 5) ∧ segments.val.length ≤ segments1.val.length ∧
        (∀ (j : Nat) s, segments1.val[j]? = some s → s.2.val = (nums members).count j) ∧ keys1.Nodup ∧ ∀ k ∈ keys1, ∃ e ∈ (map1 : Map), e.1 = k := by
      unfold hashbrown_1.map.HashMap.entry at entry
      obtain ⟨found, look, entry⟩ := bound entry
      cases found with
      | some x =>
        obtain ⟨l, x, r'⟩ := x
        have entry := (by simpa using entry : _ = e ∧ _ = back)
        obtain ⟨rfl, rfl⟩ := entry
        obtain ⟨whole, is⟩ := split_ok look _ rfl
        have arm := (by simpa [hashbrown_1.map.OccupiedEntry.get, hashbrown_1.map.HashMap.entry.back] using arm : _ ∧ _ ∧ _)
        obtain ⟨rfl, rfl, rfl⟩ := arm
        simp only [List.nil_append] at whole
        simp only at is
        refine ⟨keys, fun _ _ h => h, m.groups, Nat.le_succ_of_le m.few, ?_, ?_, m.ranks, Nat.le_refl _, m.counts, m.once, ?_⟩
        · rw [← is]
          exact known x (whole ▸ by simp)
        · rw [whole]
          exact known
        · rw [whole]
          exact every
      | none =>
        have entry := (by simpa using entry : _ = e ∧ _ = back)
        obtain ⟨rfl, rfl⟩ := entry
        obtain ⟨id1, cast, arm⟩ := bound arm
        obtain ⟨rank, ranked, arm⟩ := bound arm
        obtain ⟨segments2, push, arm⟩ := bound arm
        have arm := (by simpa [hashbrown_1.map.VacantEntry.insert, hashbrown_1.map.HashMap.entry.back] using arm : _ ∧ _ ∧ _)
        obtain ⟨rfl, rfl, rfl⟩ := arm
        have push := pushed _ push
        have few := m.few
        have value : id1.val = segments.val.length := by
          have := (by simpa [lift] using cast : _ = id1)
          rw [← this, UScalar.cast_val_eq]
          have : (alloc.vec.Vec.len segments).val = segments.val.length := by simp
          rw [this]
          refine Nat.mod_eq_of_lt ?_
          have : Std.U32.max = 2^32-1 := by simp [Std.U32.max, U32.numBits]
          have : UScalarTy.U32.numBits = 32 := rfl
          simp only [this]
          omega
        have old : ∀ (i : Nat) k, keys[i]? = some k → (keys ++ [(s, b)])[i]? = some k := by
          intro i k h
          obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
          rw [List.getElem?_append_left lt, h]
        have fresh : (keys ++ [(s, b)])[id1.val]? = some (s, b) := by
          rw [value, ← m.groups]; simp
        refine ⟨keys ++ [(s, b)], old, by simp [push, m.groups], by simp [push]; omega, fresh, ?_, ?_, by simp [push], ?_, ?_, ?_⟩
        · intro e h
          rcases List.mem_cons.mp h with rfl | h
          · exact fresh
          · exact old _ _ (known e h)
        · intro s h
          rw [push] at h
          rcases List.mem_append.mp h with h | h
          · exact m.ranks s h
          · rw [List.mem_singleton.mp h]
            exact rank_ok _ _ ranked
        · intro j x h
          rw [push] at h
          rcases Nat.lt_or_ge j segments.val.length with lt | ge
          · rw [List.getElem?_append_left lt] at h
            exact m.counts j x h
          · rw [List.getElem?_append_right ge] at h
            obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp h
            simp only [List.getElem_singleton] at eq
            rw [← eq, List.count_eq_zero.mpr]
            · rfl
            · intro mem
              have := m.inside j mem
              omega
        · have out := split_none look
          refine List.nodup_append.mpr ⟨m.once, List.nodup_singleton _, fun x hx y hy => ?_⟩
          obtain ⟨e, he, rfl⟩ := every x hx
          rw [List.mem_singleton.mp hy]
          exact out e he
        · intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨e, he, is⟩ := every k hk
            exact ⟨e, List.mem_cons_of_mem _ he, is⟩
          · exact ⟨_, List.mem_cons_self, (List.mem_singleton.mp hk).symm⟩
    obtain ⟨keys1, old, groups, few, is, known, ranks, grown, counts, once, every⟩ := after
    clear arm entry
    refine Gives.step fun i2 cast => ?_
    have cast := (by simpa [lift] using cast : _ = i2)
    have value : i2.val = id.val := by rw [← cast]; simp
    refine Gives.step fun ⟨⟨rank, n⟩, set⟩ took => ?_
    obtain ⟨at_, put⟩ := got_mut _ took
    simp only at at_ put
    rw [value] at at_ put
    refine Gives.step fun n' plus => Gives.step fun members1 push => Gives.ret ?_
    have push := pushed _ push
    have few' : (nums members).count id.val ≤ it.i := m.size ▸ List.count_le_length
    have was := counts _ _ at_
    simp only at was
    have now : n'.val = (nums members).count id.val+1 := by
      have room := data.property
      rw [one_more (x := n) (by rw [was]; omega) (by first | exact .inl plus | exact .inr plus), was]
    have ids : nums members1 = nums members ++ [id.val] := by simp [nums, push]
    refine ⟨slice'.trans slice, by rw [moved]; exact lt, keys1, ⟨by rw [ids, moved]; simp [m.size], by simp [put, groups], by rw [put, List.length_set, moved]; exact few,
      ?_, ?_, ?_, ?_, once⟩, known, every⟩
    · intro x h
      rw [put] at h
      rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact ranks x h
      · exact ranks (rank, n) (List.mem_of_getElem? at_)
    · intro j x h
      rw [put, List.getElem?_set] at h
      rw [ids, List.count_append]
      split at h
      · next e =>
        split at h
        · have h := Option.some.inj h
          rw [← h, ← e]
          simp [now]
        · simp at h
      · next ne =>
        rw [counts j x h]
        simp [ne]
    · intro g h
      rw [ids] at h
      rw [put, List.length_set]
      rcases List.mem_append.mp h with h | h
      · exact Nat.lt_of_lt_of_le (m.inside g h) grown
      · rw [List.mem_singleton.mp h, ← groups]
        exact (List.getElem?_eq_some_iff.mp is).1
    · intro i g h
      rw [ids] at h
      rcases Nat.lt_or_ge i (nums members).length with lt' | ge
      · rw [List.getElem?_append_left lt'] at h
        obtain ⟨r, k, a, b, c⟩ := m.named i g h
        exact ⟨r, k, a, b, old _ _ c⟩
      · rw [List.getElem?_append_right ge] at h
        obtain ⟨small, eq⟩ := List.getElem?_eq_some_iff.mp h
        simp only [List.getElem_singleton] at eq
        simp only [List.length_singleton] at small
        have : i = it.i := by have := m.size; omega
        exact ⟨r, (s, b), this ▸ here, key, eq ▸ is⟩

#print axioms members_ok
end WasmDataOrder
