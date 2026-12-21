import KindBounds

/-! One step of the extracted error limiter. It requests a single
extra message at the limit, then stops polling its input. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
open core.iter.traits.iterator core.iter.adapters
namespace Wasm.Kind.Budget

def stop := toStr "too many errors emitted, stopping now (use -error-limit=0 to see all errors)"

def level (b : Std.Usize) := if b = 0#usize then core.num.Usize.MAX else b

def capacity (b : Std.Usize) := core.num.Usize.saturating_add b 1#usize

theorem capacityVal (b : Std.Usize) :
    (capacity b).val = min Std.Usize.max (b.val + 1) := by
  unfold capacity core.num.Usize.saturating_add UScalar.saturating_add
  rw [UScalar.max_def]
  change (BitVec.ofNat UScalarTy.Usize.numBits (min (2^UScalarTy.Usize.numBits - 1) (b.val + (1#usize).val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    omega)]
  simp [Std.Usize.max,Std.Usize.numBits]

variable {I : Type} (it : Iterator I Str)

abbrev adapter :=
  IteratorMap (IteratorTake (IteratorEnumerate it))
    (limit_errors.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeTT (core.convert.FromSame Str) it)

abbrev frame (s : I) (i n b : Std.Usize) :
    map.Map (take.Take (enumerate.Enumerate I)) (limit_errors.closure Str I) :=
  ⟨⟨⟨s,i⟩,n⟩,b⟩

theorem beginAt (s : I) (b : Std.Usize)
    (e : it.enumerate s = ok ⟨s,0#usize⟩) :
    limit_errors (core.convert.FromSame Str) it s b =
      ok (frame s 0#usize (capacity (level b)) (level b)) := by
  simp only [limit_errors,e,lift,Iterator.take.trait_default,
    Iterator.take.default,Iterator.map.default,capacity,level]
  split <;> simp

theorem stopped (s : I) (i n b : Std.Usize) (zero : n.val = 0) :
    (adapter it).next (frame s i n b) = ok (none,frame s i n b) := by
  simp [map.Map.next,frame,take.IteratorTake.next,zero]

theorem exhausted (s t : I) (i n b k : Std.Usize) (positive : 0 < n.val)
    (dec : n - 1#usize = ok k) (done : it.next s = ok (none,t)) :
    (adapter it).next (frame s i n b) = ok (none,frame t i k b) := by
  simp [map.Map.next,frame,take.IteratorTake.next,Nat.ne_of_gt positive,dec,
    enumerate.IteratorEnumerate.next,done]

theorem line (s t : I) (i n b j k : Std.Usize) (x : Str)
    (positive : 0 < n.val) (dec : n - 1#usize = ok k) (inc : i + 1#usize = ok j)
    (read : it.next s = ok (some x,t)) :
    (adapter it).next (frame s i n b) =
      ok (some (if i = b then stop else x),frame t j k b) := by
  simp only [map.Map.next,frame,take.IteratorTake.next,Nat.ne_of_gt positive,
    ite_false,dec,enumerate.IteratorEnumerate.next,read,inc,bind_ok,uncurry,
    limit_errors.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeTT.call_mut]
  split <;> simp [core.convert.IntoFrom.into,core.convert.FromSame.from,ERROR_LIMIT_REACHED,stop,toStrChunks_eq]

#print axioms capacityVal
#print axioms beginAt
#print axioms stopped
#print axioms exhausted
#print axioms line
end Wasm.Kind.Budget
