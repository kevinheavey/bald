/-! Local contracts for the two standard library calls in Ordered::new.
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
