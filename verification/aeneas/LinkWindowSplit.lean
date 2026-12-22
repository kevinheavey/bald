import PatchSplit

/-! The exact mutable borrows in the Rust splitter. Both subtractions and
both splits succeed. Write-back preserves the skipped prefix for arbitrary
same-length updates to the worker and to every later piece. -/
namespace LinkPatch.Workers
open Aeneas Aeneas.Std Result

abbrev Block := Slice Std.U8
abbrev Join := Block × Block → Block

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem split (b : Block) (pos lo hi : Std.Usize)
    (order : pos.val ≤ lo.val) (range : lo.val ≤ hi.val) (room : hi.val ≤ pos.val + b.length) :
    ∃ part tail put, PatchSplit.split_piece b pos lo hi = ok ((part,tail),put) ∧
      part.length = hi.val - lo.val ∧ tail.length = b.length - (hi.val - pos.val) ∧
      part.val = (b.val.drop (lo.val - pos.val)).take (hi.val - lo.val) ∧
      tail.val = b.val.drop (hi.val - pos.val) ∧
      ∀ x y : Block, x.length = part.length → y.length = tail.length →
        (put (x,y)).val = b.val.take (lo.val - pos.val) ++ x.val ++ y.val ∧
        (put (x,y)).length = b.length := by
  obtain ⟨skip,sub,skipVal,_⟩ := returned (Usize.sub_spec (x := lo) (y := pos) order)
  obtain ⟨len,diff,lenVal,_⟩ := returned (Usize.sub_spec (x := hi) (y := lo) range)
  obtain ⟨⟨⟨left,right⟩,back⟩,first,llen,rlen,preserved,suffix,restore⟩ :=
    returned (core.slice.Slice.split_at_mut.spec b skip (by omega))
  dsimp only at llen rlen preserved suffix
  obtain ⟨⟨⟨piece,tail⟩,join⟩,second,plen,tlen,taken,rest,write⟩ :=
    returned (core.slice.Slice.split_at_mut.spec right len (by omega))
  dsimp only at plen tlen taken rest
  refine ⟨piece,tail,(fun pair => back (left,join pair)),?_,by omega,by omega,?_,?_,?_⟩
  · simp only [PatchSplit.split_piece,sub,diff,first,bind_ok]
    change Std.bind (core.slice.Slice.split_at_mut right len)
      (fun r => ok (r.1,fun pair => back (left,r.2 pair))) = _
    rw [second,bind_ok]
  · rw [taken,suffix,skipVal,lenVal]
  · rw [rest,suffix,List.drop_drop,show skip.val + len.val = hi.val - pos.val by omega]
  intro x y hx hy
  obtain ⟨values,size⟩ := write x y (by omega) (by omega)
  obtain ⟨all,unchanged⟩ := restore left (join (x,y)) llen (size.trans rlen)
  exact ⟨by rw [all,preserved,values,skipVal,List.append_assoc],unchanged⟩

end LinkPatch.Workers
#print axioms LinkPatch.Workers.split
