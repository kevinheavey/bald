import RelrEdit
import RelrCheckpoint

/-! File bytes supply the previous table. Every successfully decoded site
is even, including sites produced by a run of bitmap words. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Reader Edit RustDecode

private theorem evenBits (n c bits : Nat) (h : c % 2 = 0) : EvenSites (expand 8 n c bits) := by
  induction n generalizing c bits with
  | zero => simp [expand, EvenSites]
  | succ n ih =>
    have rest := ih (c+8) (bits/2) (by omega)
    rw [expand]
    split
    · exact (evenCons _ _).mpr ⟨h, rest⟩
    · exact rest

private theorem evenWords (ws : List Nat) (c : Nat) (h : c % 2 = 0) : EvenSites (load 8 c ws) := by
  induction ws generalizing c with
  | nil => simp [EvenSites, load]
  | cons x xs ih =>
    rw [load]
    split
    · rename_i direct
      exact (evenCons _ _).mpr ⟨direct, ih _ (by omega)⟩
    · intro p hp
      rcases List.mem_append.mp hp with left | right
      · exact evenBits _ _ _ h p left
      · exact ih _ (by omega) p right

private theorem evenTable (size : Nat) (input : ReaderSpec.File) (slots : Nat × Nat) (xs : List Nat)
    (found : ReaderSpec.table size input = .found slots xs) : EvenSites xs := by
  unfold ReaderSpec.table at found
  dsimp only at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  rw [incrementalSpec] at found
  split at found <;> try contradiction
  rename_i _ _ bytesEq
  cases found
  split at bytesEq <;> try contradiction
  rw [← Option.some.inj bytesEq]
  exact evenWords _ 0 rfl

/-- A single Lean proof from a previously accepted file through the
queued edits. An absent or malformed table remains visible to the caller. -/
theorem restartEdit {F G : Type} (fn : MapFn F) (gn : GoneFn G) (f : F) (g : G)
    (locate : Locate) (gone : Std.U64 → Bool)
    (mapEq : ∀ x, fn.call f x = ok (locate x)) (goneEq : ∀ x, gn.call g x = ok (gone x))
    (input : Slice Std.U8) (safe : ReaderSpec.Safe input.val.length (file input))
    (budget : peak (input.val.length / 8) ≤ Std.Usize.max)
    (a : Area) (s : Slice Rela) (k : Std.U32) (w : Writes)
    (room : ∀ slots xs, ReaderSpec.table input.val.length (file input) = .found slots xs →
      EditRoom slots xs.length s.val.length w.bytes.val.length) :
    reopen input ⦃ r => ∃ image, r = some image ∧
      decode.table image ⦃ res =>
        observation (describe res) = ReaderSpec.table input.val.length (file input) ∧
        ∀ t, res = .Ok (some t) →
          t.rewrite fn gn a f g s k w ⦃ out => Edit.observe out =
            predict t.tags a locate k (queue w) s.val (t.places.val.filter fun x => !gone x) [] (queue w) ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (checkpointTable input safe budget)
  rintro _ ⟨image, rfl, run⟩
  refine ⟨image, rfl, WP.spec_mono run ?_⟩
  intro res eq
  refine ⟨eq, ?_⟩
  rintro t rfl
  have found : ReaderSpec.table input.val.length (file input) =
      .found (t.tags.address.val, t.tags.size.val) (values t.places) := eq.symm
  apply rewriteTable fn gn f g locate gone mapEq goneEq
  · intro x hx
    exact evenTable _ _ _ _ found x.val (List.mem_map_of_mem hx)
  · simpa [values] using room _ _ found

#print axioms restartEdit
end Relr.Extracted
