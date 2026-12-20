import CliTrieEdge
import IteratorStream

/-! Exact recognition consumes the whole name. A joined prefix, or even
a proper prefix with its own exact entry, cannot determine its arity. -/
open Aeneas Aeneas.Std Result bald_driver_options_trie
open core.iter.traits.iterator IteratorStream
namespace CliTrie

def accept (n : Node) : Option (Std.Usize × Std.U8) :=
  if n.2.2.1.val = 0 then none
  else some (UScalar.cast .Usize n.2.2.2.2.2, n.2.2.1)

def fullName (ns : List Node) (coff : Bool) (i : Nat) (n : Node) :
    List Std.U8 → Option (Std.Usize × Std.U8)
  | [] => accept n
  | b :: bs => (edge ns coff i n b).bind fun (j, c) => fullName ns coff j c bs

theorem walk {I : Type} (it : Iterator I Std.U8) (ns : Slice Node) (coff : Bool) {iter : I} {bs}
    (read : Reads it.next iter bs) (i : Std.Usize) (n : Node) (inside : i.val < ns.val.length) :
    exact_loop it iter ns coff i n = ok (fullName ns.val coff i.val n bs) := by
  induction read generalizing i n with
  | nil stop =>
    rcases n with ⟨p, base, mask, j, e, a⟩
    unfold exact_loop
    rw [loop.eq_def]
    simp [exact_loop.body, stop, fullName, accept, Aeneas.Std.lift]
  | @cons _ _ b _ head _ ih =>
    obtain ⟨out, result, eq⟩ := step ns coff i n b inside
    unfold exact_loop
    rw [loop.eq_def]
    cases out with
    | none => simp [exact_loop.body, head, result, fullName, ← eq]
    | some pair =>
      obtain ⟨j,c⟩ := pair
      have hit := valid (show edge _ _ _ _ _ = some (j.val,c) from eq.symm)
      simp [exact_loop.body, head, result, fullName, ← eq, project]
      simpa [exact_loop, exact_loop.body] using ih j c hit.1

theorem root (ns : Slice Node) {n : Node} {tail} (h : ns.val = n :: tail) :
    Slice.index_usize ns 0#usize = ok n := by
  obtain ⟨x, result, eq⟩ := returned (Slice.index_usize_spec ns 0#usize (by simp [h]))
  simpa [eq, h] using result

theorem complete {I : Type} (it : Iterator I Std.U8) (ns : Slice Node) (coff : Bool)
    {n : Node} {tail} (h : ns.val = n :: tail) {iter : I} {bs} (read : Reads it.next iter bs) :
    bald_driver_options_trie.exact it ns iter coff = ok (fullName ns.val coff 0 n bs) := by
  unfold bald_driver_options_trie.exact
  rw [root ns h, bind_ok]
  exact walk it ns coff read 0#usize n (by simp [h])

end CliTrie
