/-! Library contracts used by the TLS and symbol-index builders. Restrict
extend to owned vectors. The fork models stateful retention and search. -/
open alloc.vec

def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend {T : Type _} (_ : Type _)
    (_ : core.iter.traits.collect.IntoIterator (Vec T) T (alloc.vec.into_iter.IntoIter T))
    (v extra : Vec T) : Result (Vec T) :=
  if room : (v.val ++ extra.val).length ≤ Std.Usize.max then
    ok (Vec.from (v.val ++ extra.val) room)
  else fail .panic

-- Lean's usize has 32 or 64 bits, so every u32 offset fits.
def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : Std.U32) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  ok (.Ok (Usize.ofNatCore x.val (by scalar_tac)))

def core.option.Option.replace {T : Type _} (old : Option T) (v : T) :
    Result (Option T × Option T) := ok (old, some v)
