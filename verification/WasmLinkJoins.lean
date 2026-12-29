import WasmLinkCustoms

/-! Where each input's part of a joined custom section is: `Link.joins` puts the parts of each name one after the other (`joins_arranged`).
A section made of such parts has each of them at its start (`glued_part`). -/
namespace WasmLink.Meaning
open CoreLink

/-- The parts of one name: file, position there and size. -/
def rowsOf (name : String) (rows : List (Nat × Nat × String × Nat)) : List (Nat × Nat × Nat) :=
  rows.filterMap fun (f, i, n, size) => if n = name then some (f, i, size) else none

/-- One after the other. -/
def arrange (name : String) (j : Joining) (rows : List (Nat × Nat × Nat)) : Joining :=
  rows.foldl (fun j (f, i, size) => j.add name f i size) j

theorem gather_parts (name : String) : ∀ {rows : List (Nat × Nat × String × Nat)} {s : Array String × Std.HashMap String Joining},
    (rows.foldl gatherJoin s).2.getD name (#[], 0) = arrange name (s.2.getD name (#[], 0)) (rowsOf name rows)
  | [], s => rfl
  | (f, i, n, size)::rows, (names, found) => by
    rw [List.foldl_cons, gather_parts name]
    by_cases same : n = name
    · subst same
      simp [rowsOf, arrange, gatherJoin]
    · have : (n == name) = false := by simpa using same
      simp [rowsOf, same, gatherJoin, Std.HashMap.getD_insert]

/-- **Each joined section has the parts of its name, one after the other.** -/
theorem joins_arranged {l : Link} {strip : Strip} {j : Join} (h : j ∈ l.joins strip) :
    j.parts = (arrange j.name (#[], 0) (rowsOf j.name (l.contributions strip))).1 := by
  unfold Link.joins at h
  obtain ⟨n, _, rfl⟩ := Array.mem_map.mp h
  have := gather_parts n (rows := l.contributions strip) (s := (#[], {}))
  rw [Std.HashMap.getD_empty] at this
  exact congrArg Prod.fst this

/-- And there is one. -/
theorem joins_some {l : Link} {strip : Strip} {j : Join} (h : j ∈ l.joins strip) : rowsOf j.name (l.contributions strip) ≠ [] := by
  have go : ∀ {rows : List (Nat × Nat × String × Nat)} {s : Array String × Std.HashMap String Joining} {n},
      n ∈ (rows.foldl gatherJoin s).1 → n ∈ s.1 ∨ rowsOf n rows ≠ [] := by
    intro rows
    induction rows with
    | nil => exact fun m => .inl m
    | cons r rows ih =>
      obtain ⟨f, i, name, size⟩ := r
      intro s n m
      by_cases same : name = n
      · right; simp [rowsOf, same]
      · rcases ih (s := gatherJoin s (f, i, name, size)) m with m | m
        · left
          unfold gatherJoin at m
          dsimp only at m
          split at m
          · exact m
          · rcases Array.mem_push.mp m with m | m
            · exact m
            · exact absurd m.symm same
        · right; simpa [rowsOf, same] using m
  unfold Link.joins at h
  obtain ⟨n, m, rfl⟩ := Array.mem_map.mp h
  rcases go (s := (#[], {})) m with m | m
  · simp at m
  · exact m

/-! ## The bytes -/

/-- Each part at its place, with zeros before it where that is needed. -/
def glue (name : String) (b : Bytes) (parts : List Bytes) : Bytes :=
  parts.foldl (fun b p => b++List.replicate (partStart name b.length-b.length) 0++p) b

theorem partStart_le (name : String) (size : Nat) : size ≤ partStart name size := by
  unfold partStart; split <;> omega

theorem glue_length {name : String} : ∀ {parts : List (Nat × Nat × Bytes)} {j : Joining} {b : Bytes}, b.length = j.2 →
    (glue name b (parts.map (·.2.2))).length = (arrange name j (parts.map fun p => (p.1, p.2.1, p.2.2.length))).2
  | [], _, _, h => h
  | (f, i, p)::parts, j, b, h => by
    have := partStart_le name b.length
    simp only [glue, arrange, List.map_cons, List.foldl_cons]
    exact glue_length (parts := parts) (j := j.add name f i p.length) (by simp only [List.length_append, List.length_replicate, Joining.add, ← h]; omega)

theorem glue_starts {name : String} : ∀ {parts : List Bytes} {b : Bytes}, ∃ rest, glue name b parts = b++rest
  | [], b => ⟨[], by simp [glue]⟩
  | p::parts, b => by
    obtain ⟨rest, h⟩ := glue_starts (name := name) (parts := parts) (b := b++List.replicate (partStart name b.length-b.length) 0++p)
    exact ⟨List.replicate (partStart name b.length-b.length) 0++p++rest, by
      simp only [glue, List.foldl_cons] at h ⊢
      rw [h]; simp⟩

/-- **Each part is where `arrange` says.** -/
theorem glue_parts {name : String} : ∀ {parts : List (Nat × Nat × Bytes)} {j : Joining} {b : Bytes}, b.length = j.2 →
    ∀ x ∈ (arrange name j (parts.map fun p => (p.1, p.2.1, p.2.2.length))).1, x ∈ j.1 ∨
      ∃ p ∈ parts, x.file = p.1 ∧ x.custom = p.2.1 ∧ ((glue name b (parts.map (·.2.2))).drop x.start).take p.2.2.length = p.2.2
  | [], _, _, _, x, m => .inl m
  | (f, i, p)::parts, j, b, h, x, m => by
    have le := partStart_le name b.length
    let b' := b++List.replicate (partStart name b.length-b.length) 0++p
    have len : (b++List.replicate (partStart name b.length-b.length) 0).length = partStart name j.2 := by
      simp only [List.length_append, List.length_replicate, ← h]; omega
    rcases glue_parts (parts := parts) (j := j.add name f i p.length) (b := b') (by
        simp only [b', List.length_append (bs := p), len, Joining.add]) x m with m | ⟨q, m, h1, h2, h3⟩
    · rcases Array.mem_push.mp m with m | rfl
      · exact .inl m
      · refine .inr ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩
        obtain ⟨rest, e⟩ := glue_starts (name := name) (parts := parts.map (·.2.2)) (b := b')
        have : glue name b (((f, i, p)::parts).map (·.2.2)) = (b++List.replicate (partStart name b.length-b.length) 0)++(p++rest) := by
          rw [← List.append_assoc]; exact e
        simp only [this, ← len, List.drop_left, List.take_left]
    · exact .inr ⟨q, List.mem_cons_of_mem _ m, h1, h2, h3⟩

end WasmLink.Meaning
