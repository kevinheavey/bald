import LinkReadyVisit

/-! Pair each visit with the corresponding row of the file walk.
Both projections preserve order and multiplicity. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure ShardVisits (d : NameData) (n : Std.Usize) (r : Request) (j : Job)
    (flags : InputRow → Std.U32) (fs : List PackedFile) (ss : List Keys.Shard)
    (i : Nat) (s : Keys.Shard) (base : Std.U32) (t : Keys.Table) (vs : List GlobalVisit) : Prop where
  rows : vs.map GlobalVisit.row = Scatter.bucket (bucketOf d) (activeRows r j) i
  entries : readBucket fs i = ok (vs.map GlobalVisit.entry)
  valid : ∀ v ∈ vs, ValidVisit d n r j flags ss s base t v

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {i : Nat} {s : Keys.Shard} {base : Std.U32} {fs : List PackedFile} {rs : List Keys.ShardCounts}

private theorem pair_visits {xs : List InputRow} {ys : List OccEntry} {valid : GlobalVisit → Prop}
    (rows : List.Forall₂ (Recorded d n r flags) xs ys)
    (make : ∀ x ∈ xs, ∀ a, Recorded d n r flags x a →
      ∃ v : GlobalVisit, v.row = x ∧ v.entry = a ∧ valid v) :
    ∃ vs : List GlobalVisit, vs.map GlobalVisit.row = xs ∧ vs.map GlobalVisit.entry = ys ∧ ∀ v ∈ vs, valid v := by
  induction rows with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons row _ ih =>
    obtain ⟨v,rfl,rfl,good⟩ := make _ List.mem_cons_self _ row
    obtain ⟨vs,rfl,rfl,rest⟩ := ih (fun x h => make x (List.mem_cons_of_mem _ h))
    exact ⟨v::vs,rfl,rfl,List.forall_mem_cons.mpr ⟨good,rest⟩⟩

theorem Publications.visits (pub : Publications d n r j flags fs ss rs total bs t)
    (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (checked : LengthsChecked d flags r j) (lt : i < 16)
    (hit : ss[i]? = some s) (atB : bs.val[i]? = some base) :
    ∃ vs, ShardVisits d n r j flags fs ss i s base t vs := by
  obtain ⟨ys,call,rows⟩ := pub.files.bucket lt
  obtain ⟨vs,names,rfl,valid⟩ := pair_visits rows (valid := ValidVisit d n r j flags ss s base t)
    (fun _ mem _ row => pub.directory.visit ready host checked pub.read hit atB mem row)
  exact ⟨vs,names,call,valid⟩

end LinkReference.Batch
