import DriverWritersHeaders
import UnwindStage

/-! Use the system stages on the static path without a dynamic job.
The writer traces are pieces as in Apply.Stores.puts. Their results, not
their individual offsets, are identified with the two system stages. -/
namespace DriverWriters.Plan
open SystemLink.Stages LinkRoutes CoreLink

theorem ofStages {γ : Type} {zone before rest apply measure area ready later rewrite listing}
    {p : Plan} {jobs : Group → Pieces} {program kept places spots sizes} {own : γ}
    (layout : p.Checked)
    (contents : ContentsClaim zone before rest apply) (start : before program kept places spots)
    (frames : UnwindClaim measure area ready later rewrite listing)
    (measured : measure program kept own = some sizes) (startFrame : ready program kept own sizes places spots)
    (sections : ∀ i, zone program places i → p.input i)
    (records : ∀ i, area program own places i → p.Room .frames i)
    (ran : ∀ g, ∃ b, Patch.puts (zeros p.size) (jobs g) = .ok b)
    (input : ∀ v, ∃ b, Patch.puts (fill p.size v) (jobs .inputs) = .ok b ∧ apply program kept places spots (fill p.size v) = some b)
    (static_ : jobs .dynamic = [])
    (unwind : ∀ v, ∃ b, Patch.puts (fill p.size v) (jobs .frames) = .ok b ∧ rewrite program kept own places spots (fill p.size v) = some b)
    (leaves : Preserves p.size (stores (jobs .notes) ++ stores (jobs .tables) ++ stores (jobs .headers)) p.metadata)
    (notes : Inside p.front p.image.finish (jobs .notes))
    (symbols : Inside p.base p.size (jobs .tables))
    (elf : Inside 0 p.front (jobs .headers)) :
    p.Facts (fun g => stores (jobs g)) := by
  refine ofPieces layout ran ?_ ?_ ?_ leaves notes symbols elf
  · intro v i outside
    obtain ⟨b,written,run⟩ := input v
    rw [(puts written).1]
    exact ((contents.touches _ _ _ _ _ _ start run).2 i (fun h => outside (sections i h))).symm
  · rw [static_]
    exact fun _ _ _ => rfl
  · intro v i outside
    obtain ⟨b,written,run⟩ := unwind v
    rw [(puts written).1]
    exact ((frames.touches _ _ _ _ _ _ _ _ measured startFrame run).2 i (fun h => outside (records i h))).symm

#print axioms ofStages
end DriverWriters.Plan
