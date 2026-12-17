/-! Library contracts used by the TLS and symbol-index builders. Restrict
extend to owned vectors, position to a fresh slice iterator, and both
predicates to total callbacks that leave their captures unchanged. -/
open alloc.vec

def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend {T : Type _} (_ : Type _)
    (_ : core.iter.traits.collect.IntoIterator (Vec T) T (alloc.vec.into_iter.IntoIter T))
    (v extra : Vec T) : Result (Vec T) :=
  if room : (v.val ++ extra.val).length ≤ Std.Usize.max then
    ok (Vec.from (v.val ++ extra.val) room)
  else fail .panic

def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) := ok s.val.head?

noncomputable def alloc.vec.Vec.retain {T F : Type _} (_ : Type _)
    (fn : core.ops.function.FnMut F T Bool) (v : Vec T) (c : F) : Result (Vec T) :=
  if relrPure fn c then
    ok (Vec.from (v.val.filter (relrKey fn c)) ((List.length_filter_le _ _).trans v.property))
  else fail .panic

noncomputable def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
    {T F : Type _} (fn : core.ops.function.FnMut F T Bool)
    (i : core.slice.iter.Iter T) (c : F) : Result (Option Std.Usize × core.slice.iter.Iter T) :=
  if i.i = 0 ∧ relrPure fn c then
    let n := i.slice.val.findIdx (relrKey fn c)
    if h : n < i.slice.val.length then
      ok (some (Usize.ofNatCore n (by have := i.slice.property; scalar_tac)), ⟨i.slice, n + 1⟩)
    else ok (none, ⟨i.slice, i.slice.val.length⟩)
  else fail .panic

-- Lean's usize has 32 or 64 bits, so every u32 offset fits.
def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : Std.U32) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  ok (.Ok (Usize.ofNatCore x.val (by scalar_tac)))

def core.option.Option.replace {T : Type _} (old : Option T) (v : T) :
    Result (Option T × Option T) := ok (old, some v)
