import CliIndexPath
import CliTrieExact

/-! The declared spelling records contain the name and the four
fields from the driver vocabularies, independently of the Rust array.
A name is terminal when its exact mask is nonzero. -/
open Aeneas Aeneas.Std Result CliTrie IteratorStream core.iter.traits.iterator
namespace CliIndex
set_option maxHeartbeats 1000000

def declares (slot : Names) (len : Nat) (coff : Bool) (w : List Std.U8) (f : Flags) :=
  ∃ i < len, key slot i = encode (w.map (symbol coff)) ∧ flags slot i = f

theorem Valid.named {slot : Names} {ns : List Node} (v : Valid slot ns)
    (coff : Bool) (root : Node) (start : ns[0]? = some root)
    (w : List Std.U8) (P : Flags → Prop) :
    (∃ i n, path ns coff 0 root w = some (i,n) ∧ P n.2.2) ↔
      ∃ f, declares slot ns.length coff w f ∧ P f := by
  constructor
  · rintro ⟨i,n,loc,p⟩
    obtain ⟨found,k⟩ := (v.locate coff root start w i n).mp loc
    exact ⟨n.2.2, ⟨i,(List.getElem?_eq_some_iff.mp found).choose,k,(v.rows i n found).data.symm⟩,p⟩
  · rintro ⟨f,⟨i,lt,k,rfl⟩,p⟩
    have found : ns[i]? = some ns[i] := List.getElem?_eq_getElem lt
    exact ⟨i,_,(v.locate coff root start w i _).mpr ⟨found,k⟩,by rwa [(v.rows i _ found).data]⟩

private theorem ending (ns : List Node) (coff : Bool) (i : Nat) (n : Node) (w : List Std.U8) :
    fullName ns coff i n w = (path ns coff i n w).bind (fun kv => accept kv.2) := by
  induction w generalizing i n with
  | nil => rfl
  | cons b bs ih =>
    cases step : edge ns coff i n b with
    | none => simp [fullName,path,step]
    | some pair => cases pair; simp [fullName,path,step,ih]

def terminal (f : Flags) (count : Std.Usize) (mask : Std.U8) :=
  f.1.val ≠ 0 ∧ UScalar.cast .Usize f.2.2.2 = count ∧ f.1 = mask

theorem Valid.full {slot : Names} {ns : List Node} (v : Valid slot ns)
    (coff : Bool) {root : Node} (start : ns[0]? = some root)
    (w : List Std.U8) (count : Std.Usize) (mask : Std.U8) :
    fullName ns coff 0 root w = some (count,mask) ↔
      ∃ f, declares slot ns.length coff w f ∧ terminal f count mask := by
  rw [← v.named coff root start w (fun f => terminal f count mask), ending, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨i,n⟩,found,a⟩
    refine ⟨i,n,found,?_⟩
    change accept n = _ at a
    unfold accept at a
    split at a
    · contradiction
    · exact ⟨by assumption, Prod.mk.inj (Option.some.inj a)⟩
  · rintro ⟨i,n,found,h,val,same⟩
    subst mask
    exact ⟨(i,n),found,by simp [accept,h,val]⟩

/-- Exact spelling lookup in the translated implementation returns
precisely the recorded arity and vocabulary mask, for any iterator
reading the supplied finite word. -/
theorem Valid.exactName {slot : Names} (ns : Slice Node) (v : Valid slot ns.val)
    {I : Type} (it : Iterator I Std.U8) (coff : Bool) {root : Node} {tail}
    (start : ns.val = root :: tail) {iter : I} {w} (read : Reads it.next iter w)
    (count : Std.Usize) (mask : Std.U8) :
    bald_driver_options_trie.exact it ns iter coff = ok (some (count,mask)) ↔
      ∃ f, declares slot ns.val.length coff w f ∧ terminal f count mask := by
  rw [complete it ns coff start read, Result.ok.injEq]
  exact v.full coff (by simp [start]) w count mask

end CliIndex
