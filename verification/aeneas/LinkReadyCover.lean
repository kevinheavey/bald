import LinkReadyVisits

/-! The owner of each slot is the slice borrowed on the first visit.
All later records at that index spell exactly the same byte string.
Every index in the allocated region receives such a first visit. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3400000

def firstName : List GlobalVisit → Nat → Binding.Bytes
  | [], _ => .from [] (by simp)
  | v::vs, k => if v.number.val = k then v.key else firstName vs k

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {i : Nat} {s : Keys.Shard} {base : Std.U32} {fs : List PackedFile} {vs : List GlobalVisit}

namespace ShardVisits

theorem covers (h : ShardVisits d n r j flags fs ss i s base t vs)
    (dir : Directory ss d n r j total bs t) (hit : ss[i]? = some s)
    (atB : bs.val[i]? = some base) : Ready.Covers s.size GlobalVisit.number vs := by
  intro k lt
  obtain ⟨x,mem,id⟩ := dir.local_row hit atB lt
  rw [← h.rows] at mem
  obtain ⟨v,live,rfl⟩ := List.mem_map.mp mem
  exact ⟨v,live,Nat.add_left_cancel ((h.valid v live).id.symm.trans id)⟩

theorem same (h : ShardVisits d n r j flags fs ss i s base t vs)
    (dir : Directory ss d n r j total bs t) {v w : GlobalVisit} (a : v ∈ vs) (b : w ∈ vs) :
    v.number.val = w.number.val ↔ v.key = w.key := by
  have x := h.valid _ a
  have y := h.valid _ b
  have iffId := dir.id_iff x.active y.active
  rw [x.id,y.id,← x.spelling,← y.spelling] at iffId
  constructor
  · intro eq
    apply Slice.ext
    apply List.map_injective_iff.mpr (show Function.Injective (@UScalar.val .U8) from
      fun _ _ same => UScalar.eq_of_val_eq same)
    exact iffId.mp (congrArg (base.val + ·) eq)
  · intro eq
    exact Nat.add_left_cancel (iffId.mpr (by rw [eq]))

theorem first (h : ShardVisits d n r j flags fs ss i s base t vs)
    (dir : Directory ss d n r j total bs t) {v : GlobalVisit} (mem : v ∈ vs) :
    firstName vs v.number.val = v.key := by
  suffices ∀ xs : List GlobalVisit, xs ⊆ vs → v ∈ xs → firstName xs v.number.val = v.key from
    this vs (fun _ => id) mem
  intro xs
  induction xs with
  | nil => simp
  | cons w xs ih =>
    intro sub live
    rw [firstName]
    split
    · exact (h.same dir (sub List.mem_cons_self) mem).mp (by assumption)
    · rename_i ne
      rcases List.mem_cons.mp live with rfl | rest
      · exact False.elim (ne rfl)
      · exact ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)) rest

end ShardVisits
end LinkReference.Batch
