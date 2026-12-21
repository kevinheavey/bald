import LinkBatchNumbering
import LinkBatchWeak
import LinkKeyRows

/-! Construct one numbering for both writers from the occurrence
stream. Equal native IDs must resolve to the same destination. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects
open LinkObjects LinkLayout LinkPlan LinkReference.Keys
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Batch
set_option maxHeartbeats 3500000

structure FileNumbers (t : LinkReference.Keys.Table) (xs : List Occurrence) (idx : Nat) (f : FileInfo) (total : Nat)
    (same : Query → Query → Prop) : Prop where
  length : firstNonlocal f + xs.length = count f
  symbols : f.symbols.size ≤ 2^32
  space : total ≤ Std.Usize.max
  numbers : ∀ x ∈ xs, ∃ id, Numbered t x id ∧ id.val < total
  aliases : ∀ (i j : Nat) x y id, xs[i]? = some x → xs[j]? = some y →
    Numbered t x id → Numbered t y id →
    same (symbolAt idx f (firstNonlocal f + i)) (symbolAt idx f (firstNonlocal f + j))

variable {t : LinkReference.Keys.Table} {xs : List Occurrence} {total idx : Nat} {f : FileInfo}

private theorem reverse_read {same : Query → Query → Prop}
    (spec : FileNumbers t xs idx f total same)
    {ids : List Std.U32} (len : ids.length = xs.length)
    (writes : ∀ (off : Nat) x id, xs[off]? = some x → Numbered t x id → ids[off]? = some id)
    {i : Nat} {id : Std.U32} (hit : ids[i]? = some id) :
    ∃ x, xs[i]? = some x ∧ Numbered t x id ∧ id.val < total := by
  have inside : i < xs.length := len ▸ (List.getElem?_eq_some_iff.mp hit).1
  have read := List.getElem?_eq_getElem inside
  obtain ⟨j,num,lt⟩ := spec.numbers _ (List.getElem_mem inside)
  have eq : j = id := Option.some.inj ((writes i _ j read num).symm.trans hit)
  subst j
  exact ⟨_,read,num,lt⟩

theorem native_numbering {select : SelectorFn} {j : Job} {l : Layout}
    (spec : FileNumbers t xs idx f total (Equivalent select j l)) (g : Global) (b : ByteArray) :
    ∃ ids, xs.mapM (publish t) = ok ids ∧ xs.mapM (lookup t) = ok (ids.map some) ∧
      Numbering (collect select j l g idx b f) ids total := by
  obtain ⟨ids,write,read,len,occ⟩ := published (t := t) (xs := xs) (by
    intro x m
    obtain ⟨id,num,_⟩ := spec.numbers x m
    exact ⟨id,num⟩)
  have length := spec.length
  have limit : firstNonlocal f ≤ Std.Usize.max := by unfold count at length; omega
  have first : (collect select j l g idx b f).firstGlobal.val = firstNonlocal f :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by scalar_tac))
  have size : (collect select j l g idx b f).rows.length = count f := by simp [collect]
  refine ⟨ids,write,read,?_,?_,spec.space,?_,?_⟩
  · rw [first,size,len,length]
  · rw [size,count]
    have := spec.symbols
    omega
  · intro id m
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨_,_,_,lt⟩ := reverse_read spec len occ hit
    exact lt
  · intro i k id hi hk
    obtain ⟨x,a,ax,_⟩ := reverse_read spec len occ hi
    obtain ⟨y,b',by',_⟩ := reverse_read spec len occ hk
    have li := (List.getElem?_eq_some_iff.mp a).1
    have lk := (List.getElem?_eq_some_iff.mp b').1
    rw [first]
    rw [global_decision select j l g idx b f (n := firstNonlocal f + i) (by omega) (by omega),
      global_decision select j l g idx b f (n := firstNonlocal f + k) (by omega) (by omega),
      spec.aliases i k x y id a b' ax by' g]

theorem native_rows {select : SelectorFn} {j : Job} {l : Layout}
    (spec : FileNumbers t xs idx f total (Equivalent select j l)) (g : Global) (b : ByteArray) :
    ∃ s, SameRows s (collect select j l g idx b f) ∧ s.owners.val.length = total ∧
      xs.mapM (publish t) = ok s.row.val ∧ xs.mapM (lookup t) = ok (s.row.val.map some) := by
  obtain ⟨ids,write,read,h⟩ := native_numbering spec g b
  exact ⟨h.relabel,h.same,h.capacity,by rw [h.row,write],by rw [h.row,read]⟩

end LinkReference.Batch
