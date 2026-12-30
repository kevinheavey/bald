import WasmDataMembers
import WasmScatter
import StableOrder

/-! The order of output segments, and the counting sort that moves each data segment to its own. -/
open Aeneas Aeneas.Std Result bald_wasm_data_order PartialLoop
namespace WasmDataOrder
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open WasmScatter (edge place start)

theorem ok_inj' {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem keyed_back {T K F : Type} {key : T → Result (K × F)} : ∀ {xs : List T} {out : List (K × T)},
    (xs.mapM fun x => do let (k,_) ← key x; ok (k,x)) = ok out → out.map Prod.snd = xs := by
  intro xs
  induction xs with
  | nil => intro out h; cases (by simpa [pure] using h : [] = out); rfl
  | cons x xs ih =>
    intro out h
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := PartialLoop.bound h
    obtain ⟨ys, hys, h⟩ := PartialLoop.bound h
    obtain ⟨⟨k, f⟩, _, hy⟩ := PartialLoop.bound hy
    have hy := (by simpa using hy : (k, x) = y)
    have h := (by simpa [pure] using h : y :: ys = out)
    subst hy h
    simp [ih hys]

theorem u8_lawful {T : Type} (xs : List (Std.U8 × T)) :
    ∃ below, bald_par.sort.Order (fun a b => core.cmp.OrdU8.cmp a.1 b.1) xs below := by
  refine ⟨fun a b => decide (a.1.val < b.1.val), ?_, ?_, ?_⟩
  · intro a _ b _
    exact ⟨compare a.1.val b.1.val, by simp [core.cmp.impls.OrdU8.cmp], by
      rw [Bool.eq_iff_iff]; simp [Nat.compare_eq_lt]⟩
  · intro a _ b _ lt
    simp at lt ⊢; omega
  · intro a _ b _ c _ ab bc
    simp at ab bc ⊢; omega

/-- Sorting by a small key moves elements, and does nothing else. -/
theorem sorted_perm {T F : Type} {key : core.ops.function.FnMut F T Std.U8} {s : Slice T} {f : F} :
    Gives (alloc.slice.Slice.sort_by_key key core.cmp.OrdU8 s f) fun r => r.val.Perm s.val := by
  intro r h
  unfold alloc.slice.Slice.sort_by_key at h
  split at h
  · have := (by simpa using h : s = r); subst this; exact .rfl
  · obtain ⟨keyed, all, h⟩ := PartialLoop.bound h
    split at h
    · obtain ⟨out, sorted, h⟩ := PartialLoop.bound h
      have h := (by simpa using h : _ = r)
      subst h
      have moved : out.val.Perm keyed := by
        unfold bald_par.sort.stable at sorted
        rw [dite_eq_left (u8_lawful _)] at sorted
        have sorted := (by simpa using sorted : _ = out)
        subst sorted
        simpa using List.mergeSort_perm keyed _
      have := moved.map Prod.snd
      rw [keyed_back all] at this
      simpa using this
    · simp at h

/-- `next` has the place of the next element of each group, after the first `n` elements. -/
structure Next (order ids : List Nat) (size n : Nat) (next : List Std.Usize) : Prop where
  length : next.length = size
  at_ : ∀ g < size, ∃ x : Std.Usize, next[g]? = some x ∧ x.val = start order ids g+(ids.take n).count g

/-- The groups in the order of the output, and the number of each element. -/
structure Order (order ids : List Nat) (size : Nat) : Prop where
  all : order.Perm (List.range size)
  inside : ∀ g ∈ ids, g < size
  fits : ids.length ≤ Std.Usize.max

namespace Order
variable {order ids : List Nat} {size : Nat} (o : Order order ids size)
include o
theorem once : order.Nodup := o.all.nodup_iff.mpr List.nodup_range
theorem mem {g : Nat} : g ∈ order ↔ g < size := by rw [o.all.mem_iff, List.mem_range]
theorem total : edge order ids order.length = ids.length := WasmScatter.total o.once fun g h => o.mem.mpr (o.inside g h)
theorem mono (k : Nat) : edge order ids k ≤ ids.length := by
  have whole : (order.map ids.count).sum = ids.length := by
    have := o.total
    rwa [edge, List.take_length] at this
  rw [← whole, ← List.sum_take_add_sum_drop (order.map ids.count) k, edge, List.map_take]
  exact Nat.le_add_right _ _
/-- No place is beyond the elements. -/
theorem room {g : Nat} (h : g < size) : start order ids g+ids.count g ≤ ids.length := by
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (o.mem.mpr h)
  rw [WasmScatter.edge_start ids o.once at_, ← WasmScatter.edge_succ at_]
  exact o.mono _
end Order

theorem Next.step {order ids : List Nat} {size n g : Nat} {next : List Std.Usize} {x : Std.Usize}
    (h : Next order ids size n next) (here : ids[n]? = some g)
    (bump : x.val = start order ids g+(ids.take n).count g+1) : Next order ids size (n+1) (next.set g x) := by
  refine ⟨by rw [List.length_set]; exact h.length, fun j lt => ?_⟩
  have more : (ids.take (n+1)).count j = (ids.take n).count j+if g = j then 1 else 0 := by
    rw [List.take_add_one, here, List.count_append]
    by_cases e : g = j <;> simp [e]
  rw [List.getElem?_set, more]
  by_cases e : g = j
  · subst e
    rw [ite_eq_left rfl, ite_eq_left (by rw [h.length]; exact lt), ite_eq_left rfl]
    exact ⟨x, rfl, by omega⟩
  · rw [ite_eq_right e, ite_eq_right e]
    exact h.at_ j lt

/-- The bounds of the groups, which `next` has too. -/
theorem starts_ok {segments : alloc.vec.Vec (Std.U8 × Std.Usize)} {ordered : alloc.vec.Vec Std.U32} {ids : List Nat}
    (o : Order (nums ordered) ids segments.val.length) (counts : ∀ (j : Nat) s, segments.val[j]? = some s → s.2.val = ids.count j)
    {starts next : alloc.vec.Vec Std.Usize} (empty : starts.val = []) (size : next.val.length = segments.val.length) :
    Gives (data_order.by_output_segment_loop1 ⟨ordered.deref, 0⟩ segments starts next 0#usize) fun r =>
      r.1.val.map (·.val) = (List.range (nums ordered).length).map (edge (nums ordered) ids) ∧ Next (nums ordered) ids segments.val.length 0 r.2.1.val ∧
      r.2.2.val = edge (nums ordered) ids (nums ordered).length := by
  unfold data_order.by_output_segment_loop1
  have whole : (nums ordered).length = ordered.val.length := by simp [nums]
  refine Gives.loops (inv := fun x => x.1.slice = ordered.deref ∧ x.1.i ≤ (nums ordered).length ∧
    x.2.1.val.map (·.val) = (List.range x.1.i).map (edge (nums ordered) ids) ∧ x.2.2.1.val.length = segments.val.length ∧
    (∀ k g : Nat, k < x.1.i → (nums ordered)[k]? = some g → ∃ y : Std.Usize, x.2.2.1.val[g]? = some y ∧ y.val = edge (nums ordered) ids k) ∧
    x.2.2.2.val = edge (nums ordered) ids x.1.i) ?_
    ⟨rfl, Nat.zero_le _, by simp [empty], size, by simp, by simp [edge]⟩
  rintro ⟨it, starts, next, end_⟩ ⟨slice, le, begun, size, places, reached⟩
  simp only at slice le begun size places reached
  unfold data_order.by_output_segment_loop1.body
  refine Gives.step fun ⟨a, it'⟩ took => ?_
  obtain ⟨slice', ends, more⟩ := next_element _ took
  have deref : (ordered.deref : Slice Std.U32).val = ordered.val := by simp [alloc.vec.Vec.deref]
  cases a with
  | none =>
    have := (ends rfl).1
    rw [slice, deref] at this
    have e : it.i = (nums ordered).length := by omega
    refine Gives.ret ⟨by rw [begun, e], ⟨size, fun g lt => ?_⟩, by rw [reached, e]⟩
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (o.mem.mpr lt)
    obtain ⟨y, there, is⟩ := places k g (by rw [e]; exact (List.getElem?_eq_some_iff.mp at_).1) at_
    exact ⟨y, there, by rw [is, WasmScatter.edge_start ids o.once at_]; simp⟩
  | some id =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice, deref] at here
    simp only at slice' moved
    have here' : (nums ordered)[it.i]? = some id.val := by simp [nums, here]
    refine Gives.step fun starts1 push => Gives.step fun i1 c1 => Gives.step fun ⟨y, set⟩ took1 => ?_
    refine Gives.step fun i2 c2 => Gives.step fun ⟨rank, n⟩ took2 => Gives.step fun end1 plus => Gives.ret ?_
    have v1 : i1.val = id.val := by rw [← (by simpa [lift] using c1 : _ = i1)]; simp
    have v2 : i2.val = id.val := by rw [← (by simpa [lift] using c2 : _ = i2)]; simp
    have push := pushed _ push
    obtain ⟨old, put⟩ := got_mut _ took1
    have seg := got _ took2
    rw [v1] at old
    simp only [v1] at put
    rw [v2] at seg
    have n_is := counts _ _ seg
    simp only at n_is
    have grown := WasmScatter.edge_succ (ids := ids) here'
    have sum : end1.val = edge (nums ordered) ids (it.i+1) := by
      have := o.mono (it.i+1)
      have fits := o.fits
      obtain ⟨v, add, eq⟩ := Wasm.Cut.returned (Std.Usize.add_spec (x := end_) (y := n) (by simp only [reached, n_is]; omega))
      have both := OverflowMode.liftAddSize add
      have : v = end1 := by
        first
          | (rw [both.1] at plus; simpa using plus)
          | (rw [both.2] at plus; simpa using plus)
      rw [← this, eq, reached, n_is, grown]
    refine ⟨slice'.trans slice, ?_, ?_, by rw [put, List.length_set]; exact size, ?_, by rw [moved]; exact sum⟩
    · rw [moved]; exact (List.getElem?_eq_some_iff.mp here').1
    · rw [push, moved, List.range_succ]; simp [begun, reached]
    · intro k g lt at_
      rw [moved] at lt
      rw [put, List.getElem?_set]
      by_cases e : id.val = g
      · subst e
        have : k = it.i := by
          obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.mp at_
          obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp here'
          exact (o.once.getElem_inj_iff).mp (ek.trans ei.symm)
        rw [ite_eq_left rfl, ite_eq_left (List.getElem?_eq_some_iff.mp old).1, this]
        exact ⟨_, rfl, reached⟩
      · rw [ite_eq_right e]
        refine places k g ?_ at_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | h
        · exact h
        · rw [h, here'] at at_
          exact absurd (Option.some.inj at_) e

/-- If every element is in its place, then nothing has to move. -/
theorem stay_ok {order : List Nat} {members : alloc.vec.Vec Std.U32} {size : Nat} (o : Order order (nums members) size)
    {next : alloc.vec.Vec Std.Usize} (h : Next order (nums members) size 0 next.val) :
    Gives (data_order.by_output_segment_loop2 ⟨⟨members.deref, 0⟩, 0#usize⟩ next) fun r => r.1.val.length = size ∧
      (r.2 = true → ∀ i g : Nat, (nums members)[i]? = some g → place order (nums members) i g = i) := by
  unfold data_order.by_output_segment_loop2
  refine Gives.loops (inv := fun x => x.1.iter.slice = members.deref ∧ x.1.count.val = x.1.iter.i ∧ Next order (nums members) size x.1.iter.i x.2.val ∧
    ∀ i g : Nat, i < x.1.iter.i → (nums members)[i]? = some g → place order (nums members) i g = i) ?_
    ⟨rfl, rfl, h, by simp⟩
  rintro ⟨⟨it, count⟩, next⟩ ⟨slice, counted, h, before⟩
  simp only at slice counted h before
  unfold data_order.by_output_segment_loop2.body
  refine Gives.step fun ⟨a, e'⟩ took => ?_
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at took
  obtain ⟨⟨a', it'⟩, one, took⟩ := PartialLoop.bound took
  obtain ⟨slice', ends, more⟩ := next_element _ one
  have deref : (members.deref : Slice Std.U32).val = members.val := by simp [alloc.vec.Vec.deref]
  have whole : (nums members).length = members.val.length := by simp [nums]
  cases a' with
  | none =>
    have took := (by simpa using took : none = a ∧ _)
    obtain ⟨rfl, _⟩ := took
    have := (ends rfl).1
    rw [slice, deref] at this
    change _ ≤ it.i at this
    refine Gives.ret ⟨h.length, fun _ i g at_ => before i g ?_ at_⟩
    have := (List.getElem?_eq_some_iff.mp at_).1
    show i < it.i
    omega
  | some id =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice, deref] at here
    simp only at slice' moved took
    obtain ⟨count', plus, took⟩ := PartialLoop.bound took
    have took := (by simpa using took : some (count, id) = a ∧ _)
    obtain ⟨rfl, rfl⟩ := took
    have here' : (nums members)[it.i]? = some id.val := by simp [nums, here]
    have lt := (List.getElem?_eq_some_iff.mp here').1
    have fits := o.fits
    refine Gives.step fun i1 c1 => Gives.step fun x read => Gives.step fun i2 c2 => Gives.step fun ⟨y, set⟩ took => Gives.step fun z plus' => ?_
    have v1 : i1.val = id.val := by rw [← (by simpa [lift] using c1 : _ = i1)]; simp
    have v2 : i2.val = id.val := by rw [← (by simpa [lift] using c2 : _ = i2)]; simp
    have read := got _ read
    obtain ⟨old, put⟩ := got_mut _ took
    rw [v1] at read
    rw [v2] at old
    simp only [v2] at put
    have inside := o.inside _ (List.mem_of_getElem? here')
    obtain ⟨w, at_, is⟩ := h.at_ _ inside
    have xw : x = w := Option.some.inj (read.symm.trans at_)
    have yw : y = w := Option.some.inj (old.symm.trans at_)
    have small := o.room inside
    have less := WasmScatter.before here'
    have z_is := one_more (x := y) (by rw [yw, is]; omega) (by first | exact .inl plus' | exact .inr plus')
    have h' := h.step here' (x := z) (by rw [z_is, yw, is])
    split
    · next same =>
      refine Gives.ret ⟨slice'.trans slice, ?_, by rw [moved, put]; exact h', ?_⟩
      · have : count'.val = count.val+1 := one_more (by rw [counted]; omega) (.inl plus)
        rw [this, moved, counted]
      · intro i g lt' at'
        rw [moved] at lt'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt') with l | l
        · exact before i g l at'
        · subst l
          have : g = id.val := Option.some.inj (at'.symm.trans here')
          rw [this, place, ← is, ← xw, same, counted]
    · exact Gives.ret ⟨by rw [put]; exact h'.length, by simp⟩

/-- Afterwards `next` has the start of each group again. -/
theorem reset_ok {ordered : alloc.vec.Vec Std.U32} {ids : List Nat} {size : Nat} (o : Order (nums ordered) ids size)
    {starts next : alloc.vec.Vec Std.Usize} (bounds : ∀ k < (nums ordered).length, ∃ x : Std.Usize, starts.val[k]? = some x ∧ x.val = edge (nums ordered) ids k)
    (length : next.val.length = size) :
    Gives (data_order.by_output_segment_loop3 ⟨⟨ordered.deref, 0⟩, ⟨starts.deref, 0⟩⟩ next) fun r => Next (nums ordered) ids size 0 r.val := by
  unfold data_order.by_output_segment_loop3
  refine Gives.loops (inv := fun x => x.1.fst.slice = ordered.deref ∧ x.1.snd.slice = starts.deref ∧ x.1.fst.i = x.1.snd.i ∧ x.2.val.length = size ∧
    ∀ k g : Nat, k < x.1.fst.i → (nums ordered)[k]? = some g → ∃ y : Std.Usize, x.2.val[g]? = some y ∧ y.val = edge (nums ordered) ids k) ?_
    ⟨rfl, rfl, rfl, length, by simp⟩
  rintro ⟨⟨it, st⟩, next⟩ ⟨slice, slice2, level, length, places⟩
  simp only at slice slice2 level length places
  unfold data_order.by_output_segment_loop3.body
  refine Gives.step fun ⟨a, z'⟩ took => ?_
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at took
  obtain ⟨⟨a', it'⟩, one, took⟩ := PartialLoop.bound took
  obtain ⟨slice', ends, more⟩ := next_element _ one
  have deref : (ordered.deref : Slice Std.U32).val = ordered.val := by simp [alloc.vec.Vec.deref]
  have deref2 : (starts.deref : Slice Std.Usize).val = starts.val := by simp [alloc.vec.Vec.deref]
  have whole : (nums ordered).length = ordered.val.length := by simp [nums]
  cases a' with
  | none =>
    have took := (by simpa using took : none = a ∧ _)
    obtain ⟨rfl, _⟩ := took
    have := (ends rfl).1
    rw [slice, deref] at this
    change _ ≤ it.i at this
    refine Gives.ret ⟨length, fun g lt => ?_⟩
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (o.mem.mpr lt)
    have lk := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨y, there, is⟩ := places k g (by show k < it.i; omega) at_
    exact ⟨y, there, by rw [is, WasmScatter.edge_start ids o.once at_]; simp⟩
  | some id =>
    obtain ⟨here, moved⟩ := more _ rfl
    rw [slice, deref] at here
    simp only at slice' moved
    have here' : (nums ordered)[it.i]? = some id.val := by simp [nums, here]
    obtain ⟨⟨b, st'⟩, two, took⟩ := PartialLoop.bound took
    obtain ⟨slice2', ends2, more2⟩ := next_element _ two
    obtain ⟨x, bound_, is⟩ := bounds it.i (List.getElem?_eq_some_iff.mp here').1
    cases b with
    | none =>
      have := (ends2 rfl).1
      have := (List.getElem?_eq_some_iff.mp bound_).1
      simp only [slice2, deref2] at *
      omega
    | some y =>
      obtain ⟨there, moved2⟩ := more2 _ rfl
      rw [slice2, deref2, ← level, bound_] at there
      cases there
      have took := (by simpa using took : some (id, x) = a ∧ _)
      obtain ⟨rfl, rfl⟩ := took
      simp only at slice2' moved2
      refine Gives.step fun i1 c1 => Gives.step fun ⟨w, set⟩ took => Gives.ret ?_
      have v1 : i1.val = id.val := by rw [← (by simpa [lift] using c1 : _ = i1)]; simp
      obtain ⟨old, put⟩ := got_mut _ took
      rw [v1] at old
      simp only [v1] at put
      refine ⟨slice'.trans slice, slice2'.trans slice2, by simp only [moved, moved2, level], by rw [put, List.length_set]; exact length, ?_⟩
      intro k g lt at_
      simp only [moved] at lt
      rw [put, List.getElem?_set]
      by_cases e : id.val = g
      · subst e
        have : k = it.i := by
          obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.mp at_
          obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp here'
          exact (o.once.getElem_inj_iff).mp (ek.trans ei.symm)
        rw [ite_eq_left rfl, ite_eq_left (List.getElem?_eq_some_iff.mp old).1, this]
        exact ⟨_, rfl, is⟩
      · rw [ite_eq_right e]
        refine places k g ?_ at_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | h
        · exact h
        · rw [h, here'] at at_
          exact absurd (Option.some.inj at_) e

/-- Each element goes to its place. -/
theorem scatter_ok {order : List Nat} {members : alloc.vec.Vec Std.U32} {size : Nat} (o : Order order (nums members) size)
    {source : alloc.vec.Vec Ref} (same : (nums members).length = source.val.length) {data : Slice Ref} (long : data.val.length = source.val.length)
    {next : alloc.vec.Vec Std.Usize} (h : Next order (nums members) size 0 next.val) :
    Gives (data_order.by_output_segment_loop4 ⟨source, members⟩ data next) fun out => out.val.length = source.val.length ∧
      ∀ i g : Nat, (nums members)[i]? = some g → out.val[place order (nums members) i g]? = source.val[i]? := by
  unfold data_order.by_output_segment_loop4
  refine Gives.loops (inv := fun x => ∃ n, x.1.fst.val = source.val.drop n ∧ x.1.snd.val = members.val.drop n ∧ x.2.1.val.length = source.val.length ∧
    Next order (nums members) size n x.2.2.val ∧
    ∀ i g : Nat, i < n → (nums members)[i]? = some g → x.2.1.val[place order (nums members) i g]? = source.val[i]?) ?_
    ⟨0, rfl, rfl, long, h, by simp⟩
  rintro ⟨⟨src, ids⟩, data, next⟩ ⟨n, rest, rest2, long, h, before⟩
  simp only at rest rest2 long h before
  have whole : (nums members).length = members.val.length := by simp [nums]
  unfold data_order.by_output_segment_loop4.body
  refine Gives.step fun ⟨a, z'⟩ took => ?_
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at took
  obtain ⟨⟨a', src'⟩, one, took⟩ := PartialLoop.bound took
  change alloc.vec.into_iter.IteratorIntoIter.next src = _ at one
  unfold alloc.vec.into_iter.IteratorIntoIter.next at one
  split at one
  next empty =>
    have empty : src.val = [] := empty
    have one := (by simpa using one : none = a' ∧ _)
    obtain ⟨rfl, _⟩ := one
    have took := (by simpa using took : none = a ∧ _)
    obtain ⟨rfl, _⟩ := took
    rw [rest] at empty
    have := List.drop_eq_nil_iff.mp empty
    refine Gives.ret ⟨long, fun i g at_ => before i g ?_ at_⟩
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  next r tail full =>
    have full : src.val = r :: tail := full
    simp only [ok.injEq] at one
    cases one
    rw [rest] at full
    have here : source.val[n]? = some r := by rw [← List.head?_drop, full]; rfl
    have ln := (List.getElem?_eq_some_iff.mp here).1
    have more : tail = source.val.drop (n+1) := by rw [← List.tail_drop, full]; rfl
    obtain ⟨⟨b, ids'⟩, two, took⟩ := PartialLoop.bound took
    change alloc.vec.into_iter.IteratorIntoIter.next ids = _ at two
    unfold alloc.vec.into_iter.IteratorIntoIter.next at two
    split at two
    next empty =>
      have empty : ids.val = [] := empty
      rw [rest2] at empty
      have := List.drop_eq_nil_iff.mp empty
      omega
    next id tail2 full2 =>
      have full2 : ids.val = id :: tail2 := full2
      simp only [ok.injEq] at two
      cases two
      rw [rest2] at full2
      have here2 : members.val[n]? = some id := by rw [← List.head?_drop, full2]; rfl
      have here' : (nums members)[n]? = some id.val := by simp [nums, here2]
      have more2 : tail2 = members.val.drop (n+1) := by rw [← List.tail_drop, full2]; rfl
      have few1 : tail.length ≤ Std.Usize.max := by have := src.property; rw [rest, full] at this; simp at this; omega
      have few2 : tail2.length ≤ Std.Usize.max := by have := ids.property; rw [rest2, full2] at this; simp at this; omega
      have took : (ok (some (r, id), ⟨alloc.vec.Vec.from tail few1, alloc.vec.Vec.from tail2 few2⟩) :
        Result (Option (Ref × Std.U32) × core.iter.adapters.zip.Zip (alloc.vec.into_iter.IntoIter Ref) (alloc.vec.into_iter.IntoIter Std.U32))) = ok (a, z') := took
      cases ok_inj' took
      refine Gives.step fun i1 c1 => Gives.step fun x read => Gives.step fun data' put1 => Gives.step fun i2 c2 =>
        Gives.step fun ⟨y, set⟩ took => Gives.step fun z plus => Gives.ret ?_
      have v1 : i1.val = id.val := by rw [← (by simpa [lift] using c1 : _ = i1)]; simp
      have v2 : i2.val = id.val := by rw [← (by simpa [lift] using c2 : _ = i2)]; simp
      have read := got _ read
      obtain ⟨old, put⟩ := got_mut _ took
      rw [v1] at read
      rw [v2] at old
      simp only [v2] at put
      have inside := o.inside _ (List.mem_of_getElem? here')
      obtain ⟨w, at_, is⟩ := h.at_ _ inside
      have xw : x = w := Option.some.inj (read.symm.trans at_)
      have yw : y = w := Option.some.inj (old.symm.trans at_)
      have small := o.room inside
      have less := WasmScatter.before here'
      have fits := o.fits
      have z_is := one_more (x := y) (by rw [yw, is]; omega) (by first | exact .inl plus | exact .inr plus)
      have written : data'.val = data.val.set x.val r := by
        unfold Slice.update at put1
        split at put1
        · simp at put1
        · rw [← (by simpa using put1 : _ = data')]; simp
      have x_is : x.val = place order (nums members) n id.val := by rw [xw, is, place]
      refine ⟨n+1, by simpa using more, by simpa using more2, by rw [written, List.length_set]; exact long,
        by rw [put]; exact h.step here' (by rw [z_is, yw, is]), fun i g lt at_ => ?_⟩
      rw [written, List.getElem?_set, x_is]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | l
      · rw [ite_eq_right fun e => Nat.ne_of_gt l (WasmScatter.place_inj (fun g h => o.mem.mpr (o.inside g h)) here' at_ e)]
        exact before i g l at_
      · subst l
        have : g = id.val := Option.some.inj (at_.symm.trans here')
        subst this
        rw [ite_eq_left rfl, ite_eq_left (by rw [long, ← same, place]; omega), here]

open Classical in
/-- **Data in groups.** `out` has the elements of `src`, `starts` runs from 0 to their number, and between one start and the next are
all elements with one key, in the order of `src`. No other place between two starts has them. -/
structure Grouped {T : Type} (inst : KeyOf T) (f : T) (src out : List Ref) (starts : List Nat) : Prop where
  perm : out.Perm src
  first : starts.head? = some 0
  last : starts.getLast? = some src.length
  sorted : starts.Pairwise (· ≤ ·)
  alike : ∀ k a b : Nat, starts[k]? = some a → starts[k+1]? = some b → ∃ key, ∀ p r, a ≤ p → p < b → out[p]? = some r → inst.call f r = ok key
  keyed : ∀ r ∈ src, ∃ key, inst.call f r = ok key ∧ ∃ k a b : Nat, starts[k]? = some a ∧ starts[k+1]? = some b ∧
    (out.drop a).take (b-a) = src.filter fun r => inst.call f r = ok key

theorem order_ok {T : Type} (inst : KeyOf T) (segments : alloc.vec.Vec (Std.U8 × Std.Usize)) (small : segments.val.length ≤ Std.U32.max)
    (ranks : ∀ s ∈ segments.val, s.1.val < 5) :
    Gives (if alloc.vec.Vec.len segments <= 32#usize then do
        let i ← lift (UScalar.cast .U32 (alloc.vec.Vec.len segments))
        let order ← core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)
          (core.iter.traits.collect.FromIteratorVec Std.U32) { start := 0#u32, «end» := i }
        let (s, back) ← lift (alloc.vec.Vec.deref_mut order)
        let s1 ← alloc.slice.Slice.sort_by_key
          (data_order.by_output_segment.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2U32U8 inst) core.cmp.OrdU8 s segments
        ok (back s1)
      else data_order.rank_order (alloc.vec.Vec.deref segments)) fun order => (nums order).Perm (List.range segments.val.length) := by
  have len : (alloc.vec.Vec.len segments).val = segments.val.length := by simp
  split
  · refine Gives.step fun i cast => Gives.step fun order made => Gives.step fun ⟨s, back⟩ split_ => Gives.step fun s1 sorted => Gives.ret ?_
    have cast := (by simpa [lift] using cast : _ = i)
    obtain ⟨out, collect, values⟩ := Wasm.Stable.initial (alloc.vec.Vec.len segments) (by rw [len]; exact small)
    rw [← cast] at made
    have same := ok_inj' (collect.symm.trans made)
    subst same
    have split_ := (by simpa [lift, alloc.vec.Vec.deref_mut] using split_ : _ = s ∧ _ = back)
    obtain ⟨rfl, rfl⟩ := split_
    have moved := (sorted_perm _ sorted).map UScalar.val
    rw [← len, ← values]
    exact moved
  · unfold data_order.rank_order
    have deref : (alloc.vec.Vec.deref segments).val = segments.val := by simp [alloc.vec.Vec.deref]
    have run : Gives (data_order.counting_order (alloc.vec.Vec.deref segments)) fun order => (nums order).Perm (List.range segments.val.length) := by
      intro order ran
      obtain ⟨out, run, perm, _⟩ := Wasm.Stable.stable (alloc.vec.Vec.deref segments) (by rw [deref]; exact small) (by rw [deref]; exact ranks)
      have same := ok_inj' (run.symm.trans ran)
      subst same
      rw [deref] at perm
      exact perm
    first
      | exact run
      | exact Gives.step fun _ _ => run

theorem grouped {T : Type} (inst : KeyOf T) (f : T) (data : Slice Ref) (small : data.val.length ≤ Std.U32.max) :
    Gives (data_order.by_output_segment inst data f) fun r => Grouped inst f data.val r.2.val (r.1.val.map (·.val)) := by
  unfold data_order.by_output_segment
  refine Gives.step fun map none_ => Gives.step fun it iter => Gives.step fun ⟨segments, members⟩ walked => ?_
  have none_ := ok_inj' none_
  subst none_
  have iter := ok_inj' iter
  subst iter
  obtain ⟨keys, m⟩ := members_ok inst f data small _ walked
  simp only at m
  have few := m.few
  refine Gives.step fun ordered sorted => ?_
  have all := order_ok inst segments (by omega) m.ranks _ sorted
  have o : Order (nums ordered) (nums members) segments.val.length := ⟨all, m.inside, by rw [m.size]; exact data.property⟩
  refine Gives.step fun i3 plus => Gives.step fun next zeros => Gives.step fun it iter => Gives.step fun ⟨starts, next1, end_⟩ summed => ?_
  have iter := ok_inj' iter
  subst iter
  have zeros : next.val.length = segments.val.length := by
    obtain ⟨v, made, eq, _⟩ := Wasm.Cut.returned (alloc.vec.from_elem_global_spec core.clone.CloneUsize 0#usize (alloc.vec.Vec.len segments) rfl)
    have same := ok_inj' (made.symm.trans zeros)
    subst same
    rw [eq]; simp
  obtain ⟨begun, h, reached⟩ := starts_ok o m.counts (by simp [alloc.vec.Vec.with_capacity]) zeros _ summed
  simp only at begun h reached
  refine Gives.step fun starts2 push => Gives.step fun it iter => Gives.step fun e enum => Gives.step fun ⟨next2, stays⟩ checked => ?_
  have iter := ok_inj' iter
  subst iter
  have enum := ok_inj' enum
  subst enum
  obtain ⟨long, there⟩ := stay_ok o h _ checked
  simp only at long there
  have push := pushed _ push
  have starts_are : starts2.val.map (·.val) = (List.range ((nums ordered).length+1)).map (edge (nums ordered) (nums members)) := by
    rw [push, List.range_succ]; simp [begun, reached]
  -- The rest holds of any list with each element in its place.
  have finish : ∀ out : List Ref, out.length = data.val.length →
      (∀ i g : Nat, (nums members)[i]? = some g → out[place (nums ordered) (nums members) i g]? = data.val[i]?) →
      Grouped inst f data.val out (starts2.val.map (·.val)) := by
    intro out size put
    refine ⟨WasmScatter.perm m.size size (fun g h => o.mem.mpr (m.inside g h)) put, by rw [starts_are, List.range_succ_eq_map]; simp [edge], ?_, ?_, ?_, ?_⟩
    · rw [starts_are, List.range_succ]; simp [o.total, m.size]
    · rw [starts_are, List.pairwise_map]
      refine List.pairwise_lt_range.imp fun {a b} lt => ?_
      have cut : (nums ordered).take b = (nums ordered).take a ++ ((nums ordered).drop a).take (b-a) := by
        rw [← List.take_add]; congr 1; omega
      unfold edge
      rw [cut, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    · intro k a b ha hb
      rw [starts_are, List.getElem?_map] at ha hb
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨k1, hk1, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hk1
      simp only [List.length_range] at lt
      simp only [List.getElem_range]
      have at_ : (nums ordered)[k]? = some (nums ordered)[k] := List.getElem?_eq_getElem (by omega)
      have inside := o.mem.mp (List.mem_of_getElem? at_)
      obtain ⟨key, known⟩ : ∃ key, keys[(nums ordered)[k]]? = some key := ⟨_, List.getElem?_eq_getElem (by rw [m.groups]; exact inside)⟩
      refine ⟨key, fun p r low high is => ?_⟩
      obtain ⟨i, member, same⟩ := WasmScatter.inside o.once put at_ low high
      obtain ⟨r', key', here, called, named⟩ := m.named i _ member
      have : r = r' := Option.some.inj (is.symm.trans (same.trans here))
      subst this
      have : key' = key := Option.some.inj (named.symm.trans known)
      rw [called, this]
    · intro r mem
      classical
      obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp mem
      have lt := (List.getElem?_eq_some_iff.mp here).1
      obtain ⟨g, member⟩ : ∃ g, (nums members)[i]? = some g := ⟨_, List.getElem?_eq_getElem (by rw [m.size]; exact lt)⟩
      obtain ⟨r', key, here', called, known⟩ := m.named i _ member
      cases here.symm.trans here'
      obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (o.mem.mpr (m.inside _ (List.mem_of_getElem? member)))
      have lk := (List.getElem?_eq_some_iff.mp at_).1
      refine ⟨key, called, k, edge (nums ordered) (nums members) k, edge (nums ordered) (nums members) (k+1), ?_, ?_, ?_⟩
      · rw [starts_are, List.getElem?_map, List.getElem?_range (by omega)]; rfl
      · rw [starts_are, List.getElem?_map, List.getElem?_range (by omega)]; rfl
      rw [WasmScatter.edge_succ at_, Nat.add_sub_cancel_left, WasmScatter.whole o.once m.size put at_]
      refine WasmScatter.members_filter m.size fun j h x a b => ?_
      obtain ⟨x', key', b', called', known'⟩ := m.named j h a
      cases b.symm.trans b'
      constructor
      · rintro rfl
        rw [called', Option.some.inj (known'.symm.trans known)]
      · intro same
        have : key' = key := by rw [called'] at same; exact ok_inj' same
        rw [this] at known'
        exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp known').1 m.once).mp (known'.trans known.symm)
  cases stays with
  | true =>
    refine Gives.ret (finish data.val rfl fun i g at_ => ?_)
    rw [there rfl i g at_]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Gives.step fun it iter => Gives.step fun z zipped => Gives.step fun next3 reset => Gives.step fun source copied =>
      Gives.step fun ii into => Gives.step fun z2 zipped2 => Gives.step fun out moved => Gives.ret ?_
    have iter := ok_inj' iter
    subst iter
    unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default at zipped
    obtain ⟨b, hb, zipped⟩ := PartialLoop.bound zipped
    have hb := ok_inj' (hb : ok (⟨starts2.deref, 0⟩ : core.slice.iter.Iter Std.Usize) = ok b)
    subst hb
    have zipped := ok_inj' zipped
    subst zipped
    have into := ok_inj' (x := source) into
    subst into
    obtain ⟨b, hb, zipped2⟩ := PartialLoop.bound (m := (core.iter.traits.collect.IntoIteratorVec Std.U32).into_iter members) zipped2
    have hb := ok_inj' (hb : ok members = ok b)
    subst hb
    have zipped2 := ok_inj' zipped2
    subst zipped2
    have h := reset_ok o (fun k lt => by
      have : (starts2.val.map (·.val))[k]? = some (edge (nums ordered) (nums members) k) := by
        rw [starts_are, List.getElem?_map, List.getElem?_range (by omega)]; rfl
      rw [List.getElem?_map] at this
      obtain ⟨x, a, b⟩ := Option.map_eq_some_iff.mp this
      exact ⟨x, a, b⟩) long _ reset
    have copy : source.val = data.val := by
      obtain ⟨v, made, eq⟩ := Wasm.Cut.returned (alloc.slice.Slice.to_vec_spec
        (core.clone.CloneTuple2 core.clone.CloneUsize core.clone.CloneUsize) data (fun _ _ => by simp [core.clone.CloneTuple2.clone, core.clone.impls.CloneUsize.clone]))
      have same := ok_inj' (made.symm.trans copied)
      subst same
      rw [eq]; rfl
    obtain ⟨size, put⟩ := scatter_ok o (source := source) (by rw [copy]; exact m.size) (by rw [copy]) h _ moved
    rw [copy] at size put
    exact finish _ size put

#print axioms starts_ok
#print axioms stay_ok
#print axioms reset_ok
#print axioms scatter_ok
#print axioms order_ok
#print axioms grouped
end WasmDataOrder
