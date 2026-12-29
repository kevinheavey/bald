import DriverIpltRela
import IfuncCanonical

/-! The successful collect in bald-layout-assign-finish traverses the physical
IPLT keys. The name table can have aliases and can leave old slots unused. -/
namespace DriverRelaResolvers
open DriverIpltRela Relr.Dynamic

variable {K R : Type} {resolve : K → Option R} {keys : List K} {rs : List R}

/-- Failed lookups abort the whole collection. No filtering or reordering. -/
theorem collected (run : keys.mapM resolve = some rs) :
    rs.length = keys.length ∧ ∀ i : Nat, rs[i]? = keys[i]?.bind resolve := by
  induction keys generalizing rs with
  | nil =>
    simp at run
    simp [run]
  | cons k ks ih =>
    cases first : resolve k <;> cases rest : ks.mapM resolve <;>
      simp [first,rest] at run
    subst rs
    obtain ⟨len,at_⟩ := ih rest
    exact ⟨by simp [len],by rintro (_ | i) <;> simp [first,at_]⟩

theorem requestAt (g : Nat) (value : R → Nat) (run : keys.mapM resolve = some rs)
    (i : Nat) :
    (DriverIpltRela.requests g (rs.map value))[i]? =
      (keys[i]?.bind resolve).map (fun r => Emit.Request.iplt g i (value r)) := by
  simp [DriverIpltRela.requests,List.indexed,List.getElem?_indexedFrom,(collected run).2,
    Function.comp_def]

/-- Follow the post-alias slot, even if the original owner was replaced.
A defined location matters here because two missing locations need not
name the same script resolver. -/
theorem aliasRequest {loc : Nat → Option IfuncCanonical.Place}
    {table : IfuncCanonical.Table} {owners : List Nat}
    {raw : Nat → Option R} {home : IfuncCanonical.Place → Option R}
    (valid : IfuncCanonical.Valid loc (owners.map loc) table)
    (placed : ∀ j p, loc j = some p → raw j = home p)
    (run : owners.mapM raw = some rs) {k i p}
    (slot : (table k).slot = some i) (defined : loc k = some p)
    (g : Nat) (value : R → Nat) :
    ∃ r, home p = some r ∧ raw k = some r ∧ rs[i]? = some r ∧
      (DriverIpltRela.requests g (rs.map value))[i]? = some (.iplt g i (value r)) := by
  have at_ := valid.right k i slot
  rw [List.getElem?_map,defined] at at_
  obtain ⟨j,hit,place⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨len,order⟩ := collected run
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  have bound : i < rs.length := by omega
  have found := order i
  rw [List.getElem?_eq_getElem bound,hit,Option.bind_some,placed j p place] at found
  exact ⟨_,found.symm,(placed k p defined).trans found.symm,List.getElem?_eq_getElem bound,
    by rw [requestAt g value run,hit,Option.bind_some,placed j p place,← found]; rfl⟩

/-- Totality follows from resolving the physical keys, with no premise
about a writer vector or its correspondence to slots. -/
theorem complete (all : ∀ k ∈ keys, ∃ r, resolve k = some r) :
    ∃ values, keys.mapM resolve = some values := by
  induction keys with
  | nil => exact ⟨[],rfl⟩
  | cons k ks ih =>
    obtain ⟨r,first⟩ := all k (by simp)
    obtain ⟨tail,rest⟩ := ih (fun j mem => all j (List.mem_cons_of_mem k mem))
    exact ⟨r :: tail,by simp [first,rest]⟩

/-- Substitute successful key resolution into the existing ELF readback.
In particular, equality of two raw addresses never merges their rows. -/
theorem emittedKeys (l : Layout) (b : ByteArray) (raw : K → Option Nat)
    (all : ∀ k ∈ keys, ∃ r, raw k = some r ∧ r < 2^64)
    (room : l.start + 24*keys.length ≤ b.size)
    (slots : l.igot + 8*keys.length ≤ 2^64) :
    ∃ values out, keys.mapM raw = some values ∧
      Relr.ByteStore.batch b (writes l values) = some out ∧ out.size = b.size ∧
      ∀ i : Nat, ∀ k, keys[i]? = some k → ∃ r, raw k = some r ∧
        Tls.row out (l.start+24*i) (l.igot+i*8) 0 37 r := by
  obtain ⟨values,run⟩ := complete (keys := keys) (resolve := raw) (by
    intro k mem
    obtain ⟨r,hit,_⟩ := all k mem
    exact ⟨r,hit⟩)
  obtain ⟨len,order⟩ := collected run
  have bounds : ∀ r ∈ values, r < 2^64 := by
    intro r mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    rw [order] at hit
    obtain ⟨k,at_,eq⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,same,small⟩ := all k (List.mem_of_getElem? at_)
    cases Option.some.inj (same.symm.trans eq)
    exact small
  obtain ⟨out,wrote,size,_,rows⟩ := emitted l values b (by omega) (by omega) bounds
  refine ⟨values,out,run,wrote,size,?_⟩
  intro i k hit
  obtain ⟨r,found,_⟩ := all k (List.mem_of_getElem? hit)
  exact ⟨r,found,rows i r (by rw [order,hit]; exact found)⟩

#print axioms complete
#print axioms emittedKeys
#print axioms collected
#print axioms requestAt
#print axioms aliasRequest
end DriverRelaResolvers
