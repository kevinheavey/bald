-- Extend<&T> copies values. Shared references are erased in the translation.
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
    {T I J : Type _} (_ : Type _) (_ : core.marker.Copy T)
    (it : core.iter.traits.collect.IntoIterator I T J)
    (v : Vec T) (extra : I) : Result (Vec T) := do
  let xs ← FromIteratorVec.from_iter it extra
  if room : (v.val ++ xs.val).length ≤ Std.Usize.max then
    ok (Vec.from (v.val ++ xs.val) room)
  else fail .panic

-- The only partition here is from a fresh slice iterator into two vectors.
-- Require a total, read-only predicate and preserve order within each part.
open scoped Classical in
noncomputable def core.iter.traits.iterator.Iterator.partition.default {T F : Type _}
    (_ : core.iter.traits.iterator.Iterator (core.slice.iter.Iter T) T)
    (_ : core.default.Default (Vec T)) (_ : core.iter.traits.collect.Extend (Vec T) T)
    (fn : core.ops.function.FnMut F T Bool) (i : core.slice.iter.Iter T) (c : F) :
    Result (Vec T × Vec T) :=
  if i.i = 0 ∧ relrPure fn c then
    let xs := i.slice.val
    let key := relrKey fn c
    ok (Vec.from (xs.filter key) ((List.length_filter_le _ _).trans i.slice.property),
      Vec.from (xs.filter fun x => !key x) ((List.length_filter_le _ _).trans i.slice.property))
  else fail .panic
