import IdentGrammar

open Aeneas Aeneas.Std Result ControlFlow ident alloc.vec core.slice.iter
namespace Wasm.Identifier

abbrev Pairs := Chunks Std.U8
abbrev Output := Vec Std.U8
abbrev Parsed := core.result.Result Output StyleError

def Decoded (pre xs : Octets) : Parsed → Prop
  | .Ok v => ∃ bs, Literal xs bs ∧ v.val = pre ++ bs
  | .Err (.InvalidHex s) => FirstBad xs s.val
  | .Err (.Unknown _) => False

private theorem eval {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem nextPair (it : Pairs) (x : Std.U8) (xs : Octets)
    (width : it.width = 2#usize) (tail : it.rest.val = x::xs) :
    ∃ s rest, IteratorChunks.next it = ok (some s,rest) ∧ s.val = (x::xs).take 2 ∧
      rest.width = 2#usize ∧ rest.rest.val = (x::xs).drop 2 := by
  obtain ⟨⟨o,rest⟩,step,s,eq,hd,tl,size,_⟩ :=
    eval (IteratorChunks.next.spec it (by simp [tail]))
  change o = some s at eq
  subst o
  simp only [tail,width] at hd tl size
  exact ⟨s,rest,step,hd,size,tl⟩

theorem finish (it : Pairs) (v : Output) (empty : it.rest.val = []) :
    parse_hex_loop it v = ok (.Ok v) := by
  obtain ⟨_,stop,rfl⟩ := eval (IteratorChunks.next.exhausted it empty)
  unfold parse_hex_loop
  rw [loop.eq_1]
  simp [parse_hex_loop.body,stop]

theorem reject (it rest : Pairs) (s : Slice Std.U8) (v : Output)
    (read : IteratorChunks.next it = ok (some s,rest)) (bad : hex_pair s = ok none) :
    parse_hex_loop it v = ok (.Err (.InvalidHex s)) := by
  unfold parse_hex_loop
  rw [loop.eq_1]
  simp [parse_hex_loop.body,read,bad]

theorem put (it rest : Pairs) (s : Slice Std.U8) (v : Output) (b : Std.U8)
    (read : IteratorChunks.next it = ok (some s,rest))
    (decoded : hex_pair s = ok (some b)) (space : v.val.length < Std.Usize.max) :
    ∃ w, parse_hex_loop it v = parse_hex_loop rest w ∧ w.val = v.val ++ [b] := by
  obtain ⟨w,push,contents⟩ := eval (Vec.push_spec v b space)
  refine ⟨w,?_,contents⟩
  unfold parse_hex_loop
  rw [loop.eq_1]
  simp [parse_hex_loop.body,read,decoded,push]

theorem endDigit (x : Std.U8) (it : Pairs) (v : Output)
    (width : it.width = 2#usize) (tail : it.rest.val = [x]) (space : v.val.length < Std.Usize.max) :
    ∃ r, parse_hex_loop it v = ok r ∧ Decoded v.val [x] r := by
  obtain ⟨s,rest,read,data,_,empty⟩ := nextPair it x [] width tail
  have result := single s x data
  cases h : nibble x with
  | none =>
    rw [h] at result
    exact ⟨_,reject _ _ _ v read result,by
      simp only [Decoded,data]
      exact badHead x [] h⟩
  | some a =>
    rw [h] at result
    obtain ⟨w,step,contents⟩ := put _ _ _ v (byteOf a) read result space
    exact ⟨_,step.trans (finish _ w empty),⟨_,Literal.last h,contents⟩⟩

#print axioms endDigit
#print axioms put

end Wasm.Identifier
