/-! Checked narrowing for the two halves of ELF64 r_info. The reader
proof shows that both calls succeed. Formatting an error is unreachable. -/
def U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  ok (if x.val < 2^32 then .Ok (UScalar.cast .U32 x) else .Err ())

def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fail .panic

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

def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type} {N : Std.Usize}
    (a : Std.Array T N) : Result (core.array.iter.IntoIter T N) :=
  ok ⟨a.val⟩

def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type} {N : Std.Usize}
    (i : core.array.iter.IntoIter T N) : Result (Option T × core.array.iter.IntoIter T N) :=
  ok (i.rest.head?, ⟨i.rest.tail⟩)

open core.iter.adapters.flatten core.iter.traits.iterator core.iter.traits.collect

def core.iter.traits.iterator.Iterator.flat_map.default {I U F B J : Type} {A : Type _}
    (_ : Iterator I A) (_ : IntoIterator U B J) (_ : core.ops.function.FnMut F A U)
    (i : I) (f : F) : Result (FlatMap I U F B J) := ok ⟨i, f, none⟩

def core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator.next
    {I U F B J : Type} {A : Type _} (it : Iterator I A) (into : IntoIterator U B J)
    (fn : core.ops.function.FnMut F A U) (s : FlatMap I U F B J) :
    Result (Option B × FlatMap I U F B J) :=
  loop (fun (st : FlatMap I U F B J) => do
    match st.inner with
    | some j =>
      let (x, next) ← into.iteratorInst.next j
      match x with
      | some b => ok (.done (some b, {st with inner := some next}))
      | none => ok (.cont {st with inner := none})
    | none =>
      let (x, next) ← it.next st.outer
      match x with
      | none => ok (.done (none, {st with outer := next}))
      | some a =>
        let (mapped, f) ← fn.call_mut st.callback a
        let j ← into.into_iter mapped
        ok (.cont ⟨next, f, some j⟩)) s
