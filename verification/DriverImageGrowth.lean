import DriverNoGrowPair

/-! Growth is measured in input section keys. A new output room, a shared
address and a linker-defined name do not add an input section. Inspect
the entire returned placement vector, including rows beyond the inputs. -/
namespace LinkReference.Equivalence.DriverImageGrowth
open SystemLink SystemLink.Meaning DriverPositiveExample
open DriverNoGrowPair (selection survives plain allocated)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- PlacementTarget bits and byte offset, in input header order. -/
abbrev Table := List (Nat × Nat)

def occupied (ts : List Table) : List (Section × Nat × Nat) :=
  ts.zipIdx.flatMap fun (rows,f) =>
    (rows.zipIdx.filter fun (p,_) => p.1 != 0).map fun (p,n) => ((f,n),p)

noncomputable def added (ts : List Table) : List Section :=
  ((occupied ts).map Prod.fst).filter fun s => !PC.program.sections.contains s

theorem row {ts : List Table} {f n : Nat} {p : Nat × Nat} :
    ((f,n),p) ∈ occupied ts ↔
      ∃ rows, ts[f]? = some rows ∧ rows[n]? = some p ∧ p.1 ≠ 0 := by
  constructor
  · intro h
    obtain ⟨⟨rs,i⟩,file,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨v,j⟩,m,eq⟩ := List.mem_map.mp mem
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Prod.mk.inj eq |>.imp_left Prod.mk.inj
    obtain ⟨slot,live⟩ := List.mem_filter.mp m
    exact ⟨rs,List.mem_zipIdx_iff_getElem?.mp file,List.mem_zipIdx_iff_getElem?.mp slot,
      bne_iff_ne.mp live⟩
  · rintro ⟨rs,file,slot,live⟩
    exact List.mem_flatMap.mpr ⟨(rs,f),List.mem_zipIdx_iff_getElem?.mpr file,
      List.mem_map.mpr ⟨(p,n),List.mem_filter.mpr
        ⟨List.mem_zipIdx_iff_getElem?.mpr slot,bne_iff_ne.mpr live⟩,rfl⟩⟩

/-- Both directions matter. An extra nonzero tag is observable even if
it cannot be decoded as an ordinary output section. -/
theorem permitted (ts : List Table) :
    PC.program.allows (added ts) = true ↔
      ∀ f rs, ts[f]? = some rs → ∀ n p, rs[n]? = some p → p.1 ≠ 0 →
        (f,n) ∈ allocated #[PC.a,SystemExample.b] := by
  have nil : PC.program.allows (added ts) = true ↔ added ts = [] :=
    ⟨fun h => Selection.allows_nil h selection.off,fun h => by rw [h]; rfl⟩
  rw [nil,List.eq_nil_iff_forall_not_mem]
  constructor
  · intro no f rs file n p slot live
    apply (survives f n).mp
    apply Classical.byContradiction
    intro absent
    exact no (f,n) (List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨((f,n),p),row.mpr ⟨rs,file,slot,live⟩,rfl⟩,by simp [absent]⟩)
  · rintro valid ⟨f,n⟩ mem
    obtain ⟨m,absent⟩ := List.mem_filter.mp mem
    obtain ⟨⟨s,p⟩,placed,eq⟩ := List.mem_map.mp m
    change s = (f,n) at eq
    subst s
    obtain ⟨rs,file,slot,live⟩ := row.mp placed
    have known := (survives f n).mpr (valid f rs file n p slot live)
    simp [known] at absent

abbrev Writes := List (Nat × Nat × Nat)

def store (rs : Table) (w : Nat × Nat × Nat) := rs.set w.1 w.2

def filled (size : Nat) (ws : Writes) : Table :=
  ws.foldl store (List.replicate size (0,0))

private theorem origin (ws : Writes) (rs : Table) (n : Nat) (p : Nat × Nat)
    (hit : (ws.foldl store rs)[n]? = some p) :
    rs[n]? = some p ∨ (n,p) ∈ ws := by
  induction ws generalizing rs with
  | nil => exact .inl hit
  | cons w ws ih =>
    rcases ih (store rs w) hit with h | m
    · simp only [store,List.getElem?_set] at h
      split at h
      · rename_i e
        split at h
        · exact .inr (List.mem_cons.mpr (.inl (Prod.ext e.symm (Option.some.inj h).symm)))
        · cases h
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ m)

private theorem written {size n : Nat} {ws : Writes} {p : Nat × Nat}
    (hit : (filled size ws)[n]? = some p) (live : p.1 ≠ 0) : (n,p) ∈ ws := by
  rcases origin ws _ n p hit with old | m
  · have eq := List.mem_replicate.mp (List.mem_of_getElem? old)
    exact False.elim (live (congrArg Prod.fst eq.2))
  · exact m

/-- Relate the keys of the serial stores to the two opened objects.
No ordering, address, or nonzero size assumption on the writes. -/
structure FromStores (ts : List Table) : Prop where
  trace : ∃ a b : Writes, ts = [filled 8 a,filled 6 b] ∧
    ((a.map fun (w : Nat × Nat × Nat) => (0,w.1)) ++ (b.map fun (w : Nat × Nat × Nat) => (1,w.1))).Perm
      (allocated #[PC.a,SystemExample.b])

theorem FromStores.growth {ts} (h : FromStores ts) :
    PC.program.allows (added ts) = true ∧ PC.program.grown (added ts) = PC.program := by
  obtain ⟨a,b,rfl,keys⟩ := h.trace
  have ok : PC.program.allows (added [filled 8 a,filled 6 b]) = true := by
    apply (permitted _).mpr
    intro f rs file n p slot live
    apply keys.mem_iff.mp
    match f with
    | 0 =>
      cases file
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(n,p),written slot live,rfl⟩)
    | 1 =>
      cases file
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(n,p),written slot live,rfl⟩)
    | _+2 => simp at file
  refine ⟨ok,?_⟩
  rw [(selection.unique {} _).mp ok,selection.unchanged _ plain]

#print axioms permitted
#print axioms FromStores.growth
end LinkReference.Equivalence.DriverImageGrowth
