/-! Local contracts for the ordering and sparse search operations.
Only total, read-only callbacks are supported. The Rust proof checks both
callbacks and the Bool comparison. partition_point requires a partitioned
input, established by the stable sort in that proof. -/
open scoped Classical
noncomputable section

def relrKey {F T : Type} (fn : core.ops.function.FnMut F T Bool) (c : F) (x : T) : Bool :=
  decide (fn.call_mut c x = ok (true, c))

def relrPure {F T : Type} (fn : core.ops.function.FnMut F T Bool) (c : F) : Prop :=
  ∀ x, fn.call_mut c x = ok (relrKey fn c x, c)

def alloc.slice.Slice.sort_by_key {T F : Type} (fn : core.ops.function.FnMut F T Bool)
    (ord : core.cmp.Ord Bool) (s : Slice T) (c : F) : Result (Slice T) :=
  let key := relrKey fn c
  let xs := s.val.filter (fun x => !key x) ++ s.val.filter key
  if h : relrPure fn c ∧ (∀ a b, ord.cmp a b = ok (compare a b)) ∧ xs.length ≤ Std.Usize.max then
    ok (Slice.from xs h.2.2)
  else fail .panic

def core.slice.Slice.partition_point {T F : Type} (fn : core.ops.function.FnMut F T Bool)
    (s : Slice T) (c : F) : Result Std.Usize :=
  let p := relrKey fn c
  if relrPure fn c ∧ s.val.takeWhile p = s.val.filter p then
    ok (Usize.ofNatCore (s.val.filter p).length (by have := List.length_filter_le p s.val; scalar_tac))
  else fail .panic

end

-- Only the built-in usize order on strictly increasing hole indices is
-- used here. With no duplicates the rank is the unique matching index
-- or the insertion point. Reject other inputs to this local contract.
noncomputable def core.slice.Slice.binary_search (ord : core.cmp.Ord Std.Usize)
    (s : Slice Std.Usize) (x : Std.Usize) :
    Result (core.result.Result Std.Usize Std.Usize) :=
  if ord = core.cmp.OrdUsize ∧ s.val.Pairwise (fun a b => a.val < b.val) then
    let less := fun a : Std.Usize => decide (a.val < x.val)
    let rank := Usize.ofNatCore (s.val.filter less).length
      (by have := List.length_filter_le less s.val; scalar_tac)
    ok (if x.val ∈ s.val.map UScalar.val then .Ok rank else .Err rank)
  else fail .panic
