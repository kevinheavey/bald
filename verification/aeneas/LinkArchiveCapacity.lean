import LinkArchiveQuery
import LinkScatterRows

/-! Each definition is routed once. The sixteen rounded ranges
together waste at most sixteen times 63 positions, even with arbitrary
skew and empty shards. -/
open Aeneas Aeneas.Std
namespace LinkReference.Archive.Catalog
set_option maxHeartbeats 3000000

def Room (count : Nat) := (count + 16 * 63) * 4 ≤ Std.Usize.max ∧ count + 16 * 63 < 2^31

variable {t : Catalog}

theorem records_le (t : Catalog) (i : Nat) : (t.records i).length ≤ t.routes.length := by
  rw [records,List.length_map]
  exact List.length_filter_le ..

theorem rounded (bound : t.routes.length ≤ Std.Usize.max) {n : Nat} (le : n ≤ 16) :
    let count := Scatter.offset Route.shard t.routes n
    count ≤ t.start n ∧ t.start n ≤ count + n * 63 := by
  induction n with
  | zero => simp [Scatter.offset_zero,start,Keys.boundary,Keys.extent]
  | succ n ih =>
    have lt : n < 16 := le
    have previous := ih lt.le
    have width : (t.width n).val = ((t.records n).length+63)/64 := by
      apply Keys.host_index
      have := (t.records_le n).trans bound
      omega
    have next : t.start (n+1) = t.start n + (t.width n).val * 64 := by
      unfold start
      rw [Keys.boundary_step (width_at t lt),Nat.add_mul]
    have rows : (Scatter.bucket Route.shard t.routes n).length = (t.records n).length := by
      rw [records,List.length_map]; rfl
    dsimp only at previous ⊢
    rw [Scatter.step,rows,next,width]
    omega

theorem capacity_bounds (bound : t.routes.length ≤ Std.Usize.max) :
    t.routes.length ≤ t.capacity ∧ t.capacity ≤ t.routes.length + 16 * 63 := by
  have exact_count : Scatter.offset Route.shard t.routes 16 = t.routes.length :=
    Scatter.offset_end (fun r _ => r.small)
  have stop : t.start 16 = t.capacity := by
    unfold start capacity
    rw [Keys.boundary,List.take_of_length_le (by simp [widths])]
  simpa only [exact_count,stop] using rounded bound (le_refl 16)

theorem sufficient (room : Room t.routes.length) : t.Fits := by
  unfold Room at room
  have bound : t.routes.length ≤ Std.Usize.max := by omega
  have total := capacity_bounds bound
  exact ⟨fun i _ => (t.records_le i).trans bound,by omega,by omega⟩

end LinkReference.Archive.Catalog
