import LinkKeyInverse
import LinkBatchPartition

/-! Invert a published ID and read the selected destination through
the owner chosen by this file's normalized symbol table. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects
open LinkObjects LinkLayout LinkPlan
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Batch
set_option maxHeartbeats 3500000

def Reads (ss : List Keys.Shard) (qs : List Keys.Label) (idx : Nat) (f : FileInfo)
    (select : SelectorFn) (j : Job) (l : Layout) (g : Global) (s : Symbols) :=
  ∀ (i : Nat) id, s.row.val[i]? = some id → ∃ q m,
    qs[i]? = some q ∧ (Keys.sequence 0 ss)[id.val]? = some q ∧ s.owners.val[id.val]? = some m ∧
    s.rows[m.val]? = some (decision select j l g (symbolAt idx f (firstNonlocal f + i)))

variable {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {rel : Query → Query → Prop} {qs : List Keys.Label} {xs : List Keys.Occurrence} {idx : Nat} {f : FileInfo}
    {select : SelectorFn} {j : Job} {l : Layout} {g : Global} {b : ByteArray} {s : Symbols}

private theorem owned (spec : FileNumbers t xs idx f total.val rel)
    (same : SameRows s (collect select j l g idx b f))
    {i : Nat} {id : Std.U32} (inside : i < xs.length) (hit : s.row.val[i]? = some id) :
    ∃ m, s.owners.val[id.val]? = some m ∧
      s.rows[m.val]? = some (decision select j l g (symbolAt idx f (firstNonlocal f + i))) := by
  have len := spec.length
  have limit : firstNonlocal f ≤ Std.Usize.max := by unfold count at len; omega
  have first : s.firstGlobal.val = firstNonlocal f := by
    rw [same.boundary]
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by scalar_tac))
  have pos : firstNonlocal f + i < count f := by omega
  let n : Std.U32 := scalar (firstNonlocal f + i)
  have small : n.val = firstNonlocal f + i := Numbering.scalar_val (by
    have := spec.symbols
    unfold count at pos
    omega)
  have gl : s.firstGlobal.val ≤ n.val := by rw [first,small]; omega
  have read : s.rows[n.val]? = some (decision select j l g (symbolAt idx f (firstNonlocal f + i))) := by
    rw [same.rows,small]
    exact global_decision select j l g idx b f (by omega) pos
  have atId := Symbols.globalId read gl
  rw [small,first,Nat.add_sub_cancel_left,hit,Option.some.injEq] at atId
  rw [atId]
  exact s.preserves read gl

theorem owner_reads (alloc : Keys.Allocated ss total bs t) (route : Routes ss bs qs xs)
    (spec : FileNumbers t xs idx f total.val rel)
    (same : SameRows s (collect select j l g idx b f))
    (writes : xs.mapM (Keys.publish t) = ok s.row.val) :
    Reads ss qs idx f select j l g s := by
  obtain ⟨ids,call,_,len,atId⟩ := Keys.published (t := t) (xs := xs) (by
    intro x mem
    obtain ⟨id,num,_⟩ := spec.numbers x mem
    exact ⟨id,num⟩)
  have eq : ids = s.row.val := by simpa using call.symm.trans writes
  rw [eq] at len atId
  intro i id hit
  have inside : i < xs.length := len ▸ (List.getElem?_eq_some_iff.mp hit).1
  have read := List.getElem?_eq_getElem inside
  obtain ⟨q,slot,routed⟩ := route.atSlot _ _ read
  obtain ⟨_,n,_,_,num,_,_⟩ := alloc.number routed
  have value := Option.some.inj (hit.symm.trans (atId _ _ n read num))
  subst n
  obtain ⟨m,lookup,row⟩ := owned spec same inside hit
  exact ⟨q,m,slot,alloc.read_label routed num,lookup,row⟩

end LinkReference.Batch
