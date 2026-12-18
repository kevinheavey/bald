import ScriptParsePolicy
import IteratorStream
import DynScriptTable

/-! Read the generated parser on any slice. The callback can inspect the
entire input. We only assume its result when called on that input. -/
open Aeneas Aeneas.Std Result ControlFlow IteratorStream
open bald_script_parse_policy
open Relr.Dynamic.Script

namespace Relr.Dynamic.Script.Extracted
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Op := bald_script_operators.BinOp
abbrev Hit := Op × Std.U8 × Std.Usize
abbrev Row := Slice Std.U8 × Op × Std.U8
abbrev Iter := core.slice.iter.Iter Row

def encode (x : Hit) : ParsedOp := (x.1.ctorIdx, x.2.1.val, x.2.2.val)
def bytes (s : Slice Std.U8) := s.val.map UScalar.val

variable {T : Type} (f : core.ops.function.FnOnce T (Slice Std.U8) Bool)
  (s : Slice Std.U8) (arg : T) (discard : Bool) (hd : f.call_once arg s = ok discard)

def observe (out : Result (Option Hit)) : Result (Option ParsedOp) := do
  let found ← out
  ok (found.map encode)

private def resume (k : Iter → Result (Option Hit)) (step : Result (ControlFlow Iter (Option Hit))) :
    Result (Option Hit) := do
  let flow ← step
  match flow with
  | .cont it => k it
  | .done v => ok v

private theorem byteVal (k : BitVec 8) : (UScalar.mk k : Std.U8).val = k.toNat := rfl

include hd in
private theorem fallback (i j : Iter) (k : Iter → Result (Option Hit))
    (stop : core.slice.iter.IteratorSliceIter.next i = ok (none,j)) :
    observe (resume k (binary_operator_loop.body f s arg i)) = ok (shortOp discard (bytes s)) := by
  cases h : s.val with
  | nil =>
    simp [binary_operator_loop.body, stop, observe, resume, bytes, h, shortOp, core.slice.Slice.first,
      core.option.Try.branch, core.option.FromResidual.from_residual]
  | cons a xs =>
    cases xs with
    | nil =>
      simp [binary_operator_loop.body, stop, observe, resume, bytes, h, shortOp, core.slice.Slice.first,
        core.option.Try.branch, core.option.FromResidual.from_residual, hd]
      split
      all_goals simp_all [byteVal, single]
      all_goals first | rfl | (cases discard <;> simp; rfl)
    | cons b xs =>
      simp [binary_operator_loop.body, stop, observe, resume, bytes, h, shortOp, core.slice.Slice.first,
        core.option.Try.branch, core.option.FromResidual.from_residual, Slice.index_usize, hd]
      split
      all_goals simp_all [byteVal, assignable]
      all_goals first
        | (by_cases hb : b.val = 61 <;> cases discard <;> simp [UScalar.eq_equiv,hb,single] <;> rfl)
        | (split <;> simp_all [byteVal, single] <;> rfl)

private def entry (row : Row) : List Nat × Rank :=
  (bytes row.1, row.2.1.ctorIdx, row.2.2.val)

private def choose (xs : List Nat) (discard : Bool) (table : List Row) :=
  match firstPair xs (table.map entry) with
  | some r => some (sized 2 r)
  | none => shortOp discard xs

include hd in
private theorem scan (it : Iter) (rows : List Row)
    (read : Reads core.slice.iter.IteratorSliceIter.next it rows) :
    observe (binary_operator_loop f it s arg) = ok (choose (bytes s) discard rows) := by
  induction read with
  | @nil i j stop =>
    unfold binary_operator_loop
    rw [loop.eq_def]
    have h := fallback f s arg discard hd i j (loop (fun iter => binary_operator_loop.body f s arg iter)) stop
    simp only [resume, choose, List.map_nil, firstPair] at h ⊢
    rw [← h]
    apply congrArg observe
    apply congrArg (Bind.bind (binary_operator_loop.body f s arg i))
    funext flow
    cases flow <;> rfl
  | @cons i j x xs next _ ih =>
    unfold binary_operator_loop at *
    rw [loop.eq_def]
    obtain ⟨w,tag,p⟩ := x
    rw [binary_operator_loop.body, next]
    by_cases pre : w.val.map UScalar.val <+: s.val.map UScalar.val
    · simp [core.slice.Slice.starts_with_u8, pre, choose, firstPair, entry, bytes,
        observe, encode, sized]
    · simp [core.slice.Slice.starts_with_u8, pre, choose, firstPair, entry, bytes]
      exact ih

include hd in
theorem binaryOperator :
    observe (binary_operator f s arg) = ok (readOp (bytes s) discard) := by
  simp only [binary_operator, lift, bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact scan f s arg discard hd _ _ (IteratorStream.slice _)

private theorem tokenBytes (w : String) (r : Rank) (hit : operator w = some r) :
    readOp (w.toList.map Char.toNat) false = some (sized w.toList.length r) := by
  unfold operator at hit
  generalize hx : w.toList.map Char.toNat = xs at hit ⊢
  have len : w.toList.length = xs.length := by simpa using congrArg List.length hx
  rw [len]
  match xs with
  | [x] =>
    change single x = some r at hit
    have no : firstPair [x] pairs = none := by
      simp [pairs, firstPair, -List.isPrefixOf_iff_prefix, List.isPrefixOf]
    simp [readOp, no, shortOp, hit]
  | [x,y] =>
    change firstPair [x,y] pairs = some r at hit
    simp [readOp, hit]
  | [] | _::_::_::_ => cases hit

theorem token (w : String) (r : Rank) (hit : operator w = some r)
    (spelling : bytes s = w.toList.map Char.toNat) (keep : f.call_once arg s = ok false) :
    observe (binary_operator f s arg) = ok (some (sized w.toList.length r)) := by
  rw [binaryOperator f s arg false keep, spelling, tokenBytes w r hit]

/-- Even a change to just one precedence is observable on its token. -/
theorem wrongRank (w : String) (tag p q : Nat) (hit : operator w = some (tag,p))
    (spelling : bytes s = w.toList.map Char.toNat) (keep : f.call_once arg s = ok false)
    (diff : p ≠ q) :
    observe (binary_operator f s arg) ≠ ok (some (tag,q,w.toList.length)) := by
  rw [token f s arg w (tag,p) hit spelling keep]
  simp [sized, diff]

#print axioms wrongRank
#print axioms binaryOperator
#print axioms token
end Relr.Dynamic.Script.Extracted
