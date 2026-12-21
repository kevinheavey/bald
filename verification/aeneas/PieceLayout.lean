import PieceAddress

/-! Relate the original symbolic-width fixtures to the general theorem,
and expose the exact latest entry at the one-past-the-end boundary. -/
open Aeneas Aeneas.Std Result pieces
namespace Wasm.Piece

theorem narrow (pool : Pool) (p : Pieces)
    (base : ∀ b, pool.base = some b → b.val < 2^32)
    (targets : ∀ e ∈ p.offsets.val, e.2.val < 2^32)
    (size : p.size.val < 2^32) :
    fits pool p := by
  intro b placed e mem
  have := base b placed
  have := targets e mem
  rw [relocate,Std.U64.max_eq]
  omega

theorem last (p : Pieces) (ends : ∀ e ∈ p.offsets.val, e.1.val ≤ p.size.val) :
    pick p p.size = p.offsets.val.getLast? := by
  have all : ∀ e ∈ p.offsets.val, before p.size e = true := fun e h => decide_eq_true (ends e h)
  rw [pick,Cut.latest,List.filter_eq_self.mpr all]

theorem boundary (s : Strings) (p : Pieces) (pool : Pool) (b : Std.U64) (e : Entry)
    (get : s.pieces.val[s.index.id.val]? = some p)
    (placement : s.pools.val[p.pool.val]? = some pool)
    (order : sorted p) (room : fits pool p)
    (ends : ∀ x ∈ p.offsets.val, x.1.val ≤ p.size.val)
    (final : p.offsets.val.getLast? = some e) (base : pool.base = some b) :
    ∃ v, s.address s.index.key p.size = ok (some v) ∧ v.val = relocate b e p.size := by
  obtain ⟨out,run,eq⟩ := selected s p pool p.size get placement order room
  simp only [address,le_refl,↓reduceIte,last p ends,final,Option.bind_some,base,Option.map_some] at eq
  cases out with
  | none => contradiction
  | some v => exact ⟨v,run,Option.some.inj eq⟩

#print axioms narrow
#print axioms last
#print axioms boundary
end Wasm.Piece
