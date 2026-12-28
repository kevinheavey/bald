import IfuncCanonical

namespace IfuncCanonical

/-- A script child inherits a specific slot, even if other candidates
exist at the same resolver. The first parent to reach it wins. -/
theorem inherited {edges : Edges} {todo : List Nat} {fuel : Nat} {t u : Table}
    (ready : ∀ k ∈ todo, (t k).canonical)
    (run : walk edges fuel todo t = some u) :
    ∀ k, u k = t k ∨ ((t k).canonical = false ∧
      ∃ b, k ∈ edges b ∧ (u b).canonical ∧ u k = publish (t k) (u b).slot) := by
  induction fuel generalizing todo t
  all_goals
    cases todo with
    | nil =>
      simp [walk] at run
      exact fun k => .inl (congrFun run.symm k)
    | cons b rest =>
      try contradiction
      all_goals
        rename_i fuel ih
        have hb := ready b List.mem_cons_self
        have next : ∀ j ∈ (fresh edges t b).reverse ++ rest, (spread edges t b j).canonical := by
          intro j mem
          rw [marked]
          simp [fresh] at mem
          exact mem.elim (fun m => .inr m.1) fun m => .inl (ready j (List.mem_cons_of_mem _ m))
        have post := ih next run
        have fixed : u b = t b := by
          have eq : spread edges t b b = t b := by simp [spread,fresh,hb]
          rw [← eq]
          exact (post b).resolve_right fun h => by simp [eq,hb] at h
        intro k
        by_cases m : k ∈ fresh edges t b
        · have new : spread edges t b k = publish (t k) (t b).slot := by simp [spread,m]
          have eq := (post k).resolve_right fun h => by simp [new,publish] at h
          simp [fresh] at m
          exact .inr ⟨m.2,b,m.1,by rwa [fixed],by rw [fixed,eq,new]⟩
        · have eq : spread edges t b k = t k := by simp [spread,m]
          simpa only [eq] using post k

/-- For a unique script parent, coverage fixes the exact inherited index.
This conclusion requires neither a chosen traversal order nor equal slots
for names with equal resolver places. -/
theorem unique_parent {edges : Edges} {todo fuel} {t u : Table} {b k : Nat}
    (all : ∀ j, j ∈ todo ↔ (t j).canonical)
    (run : walk edges fuel todo t = some u)
    (parent : ∀ j, k ∈ edges j → j = b)
    (fresh_ : (t k).canonical = false) (reached : (u k).canonical) :
    u k = publish (t k) (u b).slot := by
  rcases inherited (fun j => (all j).mp) run k with eq | ⟨_,j,m,_,eq⟩
  · simp [eq,fresh_] at reached
  · rwa [parent j m] at eq

#print axioms inherited
#print axioms unique_parent
end IfuncCanonical

namespace IfuncCanonical.Cases

/-- 0 owns the definition, 1 is a second spelling. 2 is a native alias
with a different input symbol at the same resolver location. -/
def inputs (lld : Bool) (seeds : List Nat) : Inputs :=
  ⟨fun k => if k < 2 then some (0,4) else if k = 2 then some (0,5) else none,
   fun o => if o = (0,4) then some 0 else some 2,
   fun _ => true, fun _ => true, lld, seeds⟩

def ranked (seeds : List Nat) : Table := fun k =>
  ⟨if k < 3 then some k else none, seeds.contains k, 255⟩

def rows (t : Table) := [0,1,2].map t

theorem seedOrder :
    rows (direct (inputs false [0,1]) (ranked [0,1])) =
      [⟨some 1,true,239⟩,⟨some 1,true,239⟩,⟨some 2,false,255⟩] ∧
    rows (direct (inputs false [1,0]) (ranked [1,0])) =
      [⟨some 0,true,239⟩,⟨some 0,true,239⟩,⟨some 2,false,255⟩] ∧
    rows (direct (inputs true [0,1]) (ranked [0,1])) =
      [⟨some 0,true,239⟩,⟨some 0,true,239⟩,⟨some 2,false,255⟩] ∧
    rows (direct (inputs true [1]) (ranked [1])) =
      [⟨some 0,false,255⟩,⟨some 1,true,239⟩,⟨some 2,false,255⟩] ∧
    rows (direct (inputs false []) (ranked [])) = rows (ranked []) := by decide

def graph := children [
  ⟨3,true,some 1,some 2⟩, ⟨4,true,none,some 3⟩,
  ⟨5,false,some 4,none⟩, ⟨1,true,some 4,none⟩,
  ⟨2,true,some 4,none⟩, ⟨3,true,some 1,none⟩]

/-- A duplicate edge, a cycle, a relative edge, a non-IFUNC, and an
already canonical child whose old slot must win. -/
def result (fuel : Nat) := (walk graph fuel [1,2,0]
  (direct (inputs true [0,2]) (ranked [0,2]))).map fun t => [1,2,3,4,5].map t

set_option maxRecDepth 4096 in
theorem chain : result 4 = none ∧ result 5 = some
    [⟨some 0,true,239⟩,⟨some 2,true,239⟩,⟨some 0,true,239⟩,
     ⟨some 0,true,239⟩,⟨none,false,255⟩] := by decide

#print axioms seedOrder
#print axioms chain
end IfuncCanonical.Cases
