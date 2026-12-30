import WasmLinkParseRelocs

/-! Where the items of a section stand, and which imports are in an index space. The proofs about Bald's parser use these. -/
namespace WasmLink.Parse
open CoreLink

/-! ## Items with their places -/

/-- What `g` gives and where the bytes in it start. `ending` gives only that place. -/
def located (g : Get α) (bytes : α → ByteArray) : Get (Nat × α) := fun b p =>
  match g b p with
  | .ok (v, stop) => .ok ((stop-(bytes v).size, v), stop)
  | .error e => .error e

theorem located_ok {g : Get α} {bytes : α → ByteArray} {b : ByteArray} {p q s : Nat} {v : α}
    (h : located g bytes b p = .ok ((s, v), q)) : g b p = .ok (v, q) ∧ s = q-(bytes v).size := by
  unfold located at h
  split at h
  · rename_i e; cases h; exact ⟨e, rfl⟩
  · cases h

private theorem located_many {g : Get α} {bytes : α → ByteArray} {b : ByteArray} (n : Nat) {p q q' : Nat} {xs ys : Array α} {ss ts : Array Nat}
    {zs : Array (Nat × α)} (same : zs.toList = ss.toList.zip xs.toList) (len : ss.size = xs.size) (h : g.many n xs b p = .ok (ys, q))
    (k : (ending g bytes).many n ss b p = .ok (ts, q')) :
    ∃ ws, (located g bytes).many n zs b p = .ok (ws, q) ∧ ws.toList = ts.toList.zip ys.toList ∧ ts.size = ys.size := by
  induction n generalizing p xs ss zs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    obtain ⟨rfl, rfl⟩ := get_pure.1 k
    exact ⟨zs, rfl, same, len⟩
  | succ n ih =>
    obtain ⟨x, r, a, h⟩ := get_bind.1 h
    obtain ⟨s, r', c, k⟩ := get_bind.1 k
    unfold ending at c
    rw [a] at c
    cases c
    obtain ⟨ws, run, rest⟩ := ih (zs := zs.push (r-(bytes x).size, x))
      (by simp only [Array.toList_push, same]; rw [List.zip_append (by simpa using len)]; rfl) (by simp [len]) h k
    exact ⟨ws, get_bind.2 ⟨_, r, by unfold located; rw [a], run⟩, rest⟩

/-- The items and their places come from two readings of the same bytes. -/
theorem located_vec {g : Get α} {bytes : α → ByteArray} {b : ByteArray} {p q q' : Nat} {ys : Array α} {ts : Array Nat}
    (h : vec g b p = .ok (ys, q)) (k : vec (ending g bytes) b p = .ok (ts, q')) :
    ∃ ws, vec (located g bytes) b p = .ok (ws, q) ∧ ws.toList = ts.toList.zip ys.toList ∧ ts.size = ys.size := by
  obtain ⟨n, r, a, h⟩ := get_bind.1 h
  obtain ⟨_, _, a', k⟩ := get_bind.1 k
  cases a.symm.trans a'
  obtain ⟨ws, run, rest⟩ := located_many n (zs := #[]) (by simp) (by simp) h k
  exact ⟨ws, get_bind.2 ⟨n, r, a, run⟩, rest⟩

/-- Each item starts after the one before has ended, if `g` ends with the bytes that it gives. -/
theorem located_apart {g : Get α} {bytes : α → ByteArray} (ends : ∀ b p v q, g b p = .ok (v, q) → p+(bytes v).size ≤ q) {b : ByteArray} {p q : Nat}
    {ws : Array (Nat × α)} (h : vec (located g bytes) b p = .ok (ws, q)) :
    (ws.toList.Pairwise fun x y => x.1+(bytes x.2).size ≤ y.1) ∧ ∀ x ∈ ws.toList, x.1+(bytes x.2).size ≤ q := by
  obtain ⟨n, r, _, h⟩ := get_bind.1 h
  have go : ∀ (n : Nat) (p : Nat) (found : Array (Nat × α)), (found.toList.Pairwise fun x y => x.1+(bytes x.2).size ≤ y.1) →
      (∀ x ∈ found.toList, x.1+(bytes x.2).size ≤ p) → (located g bytes).many n found b p = .ok (ws, q) →
      (ws.toList.Pairwise fun x y => x.1+(bytes x.2).size ≤ y.1) ∧ ∀ x ∈ ws.toList, x.1+(bytes x.2).size ≤ q := by
    intro n
    induction n with
    | zero =>
      intro p found up inside h
      obtain ⟨rfl, rfl⟩ := get_pure.1 h
      exact ⟨up, inside⟩
    | succ n ih =>
      intro p found up inside h
      obtain ⟨⟨s, v⟩, r, a, h⟩ := get_bind.1 h
      obtain ⟨a1, rfl⟩ := located_ok a
      have step := ends _ _ _ _ a1
      refine ih r _ ?_ ?_ h
      · rw [Array.toList_push, List.pairwise_append]
        refine ⟨up, by simp, fun x mem y hy => ?_⟩
        cases List.mem_singleton.1 hy
        have := inside x mem
        dsimp only; omega
      · intro x mem
        rw [Array.toList_push] at mem
        rcases List.mem_append.1 mem with mem | mem
        · have := inside x mem; omega
        · cases List.mem_singleton.1 mem
          dsimp only; omega
  exact go n r #[] (by simp) (by simp) h

theorem blob_ends {b w : ByteArray} {p q : Nat} (h : Codec.blob.get b p = .ok (w, q)) : p+w.size ≤ q := by
  obtain ⟨n, r, a, h⟩ := get_bind.1 h
  have := unsigned_moves 32 a
  unfold Get.bytes at h
  split at h <;> cases h
  simp; omega

/-! ## Index spaces -/

/-- The imports of an index space, in order. -/
theorem importsIn_list (m : Module) (space : Space) (d : β) (f : Import → β) :
    ((importsIn m space).toList.map fun i => (m.imports[i]?).elim d f) = (m.imports.toList.filter (·.item.space == space)).map f := by
  unfold importsIn
  rw [Array.toList_filter, Array.toList_range]
  have : ∀ (xs : List Import) (test : Import → Bool), (((List.range xs.length).filter fun i => (xs[i]?).any test).map fun i => (xs[i]?).elim d f) =
      (xs.filter test).map f := by
    intro xs test
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have rest : (((List.range xs.length).filter ((fun i => ((x :: xs)[i]?).any test) ∘ Nat.succ)).map Nat.succ).map (fun i => ((x :: xs)[i]?).elim d f) =
          (xs.filter test).map f := by
        rw [List.map_map, ← ih]; rfl
      cases t : test x <;> simp [t, rest]
  have := this m.imports.toList (·.item.space == space)
  simpa using this

end WasmLink.Parse
