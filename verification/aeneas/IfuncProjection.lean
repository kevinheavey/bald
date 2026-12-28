import LldStubs
import IfuncCanonical

/-! Project the physical key vector and name lookups into the input of
IfuncCanonical.coverage and Ifunc.Table.afterAliases. -/
open Aeneas Aeneas.Std Result bald_layout_ifunc_aliases AllPaths
namespace IfuncSlots
open MapLooks
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable)
open IfuncCanonical (Valid)

def rows (decode : Nat → GotTarget) (flags : Nat → UInt8) (t : IpltTable) :
    IfuncCanonical.Table := fun n =>
  ⟨(look t.slots (decode n)).map (·.val), decide (decode n ∈ t.canonical.keys), flags n⟩

/-- Numbering of the names and resolution of each key are inputs. Each
representative's location and every occupied index follow from the table. -/
theorem valid_rows (decode : Nat → GotTarget) (encode : GotTarget → Nat)
    (flags : Nat → UInt8) (loc : GotTarget → Option IfuncCanonical.Place)
    (round : ∀ k, decode (encode k) = k)
    {t : IpltTable} {same : GotTarget → GotTarget → Prop}
    (right : ∀ k s, look t.slots k = some s → ∃ j, t.keys.val[s.val]? = some j ∧ same k j)
    (sound : ∀ k j, same k j → loc k = loc j)
    (marked_ : ∀ k ∈ t.canonical.keys, look t.slots k ≠ none) :
    Valid (loc ∘ decode) ((t.keys.val.map encode).map (loc ∘ decode)) (rows decode flags t) := by
  constructor
  · intro k i h
    obtain ⟨s,at_,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨j,found_,same_⟩ := right _ s at_
    simp [List.getElem?_map,found_,Function.comp_def,round,sound _ _ same_]
  · intro k h
    have mem : decode k ∈ t.canonical.keys := of_decide_eq_true h
    obtain ⟨s,at_⟩ := Option.ne_none_iff_exists'.mp (marked_ _ mem)
    simp [rows,at_]

/-- Exact input-symbol compaction gives the premise of the alias walk.
Two different input symbols can still have the same location. -/
theorem ranked_valid {σ : Type} [Foreign σ]
    (r : bald_resolve_types.Resolution (σ := σ)) (o : origins.Origins (σ := σ))
    (decode : Nat → GotTarget) (encode : GotTarget → Nat)
    (flags : Nat → UInt8) (body : bald_input_types.InputSymbolId → Option IfuncCanonical.Place)
    (round : ∀ k, decode (encode k) = k)
    (t : IpltTable) (h : Stubs Eq t) (size : 2 ≤ t.keys.val.length)
    (aliases : r.defsym_aliases.val ≠ [] ∨ r.script_symbols.val ≠ [])
    (marked_ : ∀ k ∈ t.canonical.keys, look t.slots k ≠ none) :
    Every (lld.unify r o t) fun u =>
      let loc := fun k => (source o k).bind body
      Valid (loc ∘ decode) ((u.keys.val.map encode).map (loc ∘ decode)) (rows decode flags u) := by
  intro u run
  obtain ⟨names,right,_⟩ := ranked r o t h size aliases u run
  have kept : u.canonical = t.canonical := by
    rcases unified r o t h u run with ⟨rfl,_⟩ | joined
    · rfl
    · exact joined.canonical
  refine valid_rows decode encode flags _ round right ?_ ?_
  · rintro k j (rfl | ⟨p,x,y⟩)
    · rfl
    · simp only [x,y]
  · rw [kept]
    exact fun k mem e => marked_ k mem ((names k).mp e)

#print axioms valid_rows
#print axioms ranked_valid
end IfuncSlots
