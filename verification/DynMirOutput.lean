import DynMirProvider
import DynPublish

namespace Relr.Dynamic.MirExec
open Select Demand

def namesAt (ds : List Library) (indices : List Nat) :=
  indices.mapM fun i => ds[i]?.map Library.soname

theorem mapped {ds : List Library} (h : Indexed ds) (xs : List Library)
    (sub : xs.Sublist ds) :
    namesAt ds (xs.map Library.id) = some (xs.map Library.soname) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    have incl : xs.Sublist ds := (List.Sublist.cons d (List.Sublist.refl xs)).trans sub
    have present := sub.subset (List.mem_cons_self (a := d) (l := xs))
    unfold namesAt at *
    rw [List.map_cons,List.mapM_cons,indexed h present,ih incl]
    rfl

private theorem subsequence (ds pre : List Library) :
    (ds.foldl keep pre).Sublist (pre ++ ds) := by
  induction ds generalizing pre with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons]
    apply (ih (keep pre d)).trans
    unfold keep
    split
    · simp
    · exact List.Sublist.append (List.Sublist.refl pre)
        (List.Sublist.cons d (List.Sublist.refl ds))

theorem published {c : Options} {x : Link.Input} {ds : List Library} {b : ByteArray}
    {r : Publish.Result} (ok : Publish.verify c x ds b = .ok r)
    (indexedInputs : Indexed ds) (fits : ds.length ≤ 2^32)
    {text : String} (check : validate text) :
    let libs := marked c r.plan.os ds
    ∃ out, execute text ds.length (usage libs) (keys libs) = some out ∧
      namesAt libs out = some r.mixed.dir.needed := by
  intro libs
  have size : libs.length = ds.length := List.length_map _ _
  have index : Indexed libs := by
    rw [Indexed,size]
    dsimp only [libs,marked]
    rw [List.map_map]
    exact indexedInputs
  have inc : (retained libs).Sublist libs := by
    simpa [retained] using subsequence libs []
  have hit := retained_direct index (size ▸ fits) check
  rw [size] at hit
  exact ⟨_,hit,by rw [(Publish.verified ok).2.1]; exact mapped index _ inc⟩

end Relr.Dynamic.MirExec
