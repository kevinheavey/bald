import LinkReadyCover

/-! Run the initialized-region loop for a shard, with the translated
name constructor on the first visit only. At each file publication
the final name at the rebased ID agrees with that input slot. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3400000

abbrev NameRegion := Ready.Region Binding.Bytes

def BuiltNames (r : Request) (s : Keys.Shard) (vs : List GlobalVisit) (a b : NameRegion) :=
  (Keys.hostIndex s.size).val = s.size ∧
    Ready.Built (Keys.hostIndex s.size) GlobalVisit.number (readVisit r) (firstName vs) vs a b

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {i : Nat} {s : Keys.Shard} {base : Std.U32} {fs : List PackedFile} {vs : List GlobalVisit}

theorem ShardVisits.build (h : ShardVisits d n r j flags fs ss i s base t vs)
    (dir : Directory ss d n r j total bs t) (hit : ss[i]? = some s)
    (atB : bs.val[i]? = some base) : ∃ a b, BuiltNames r s vs a b := by
  obtain ⟨_,_,_,installed⟩ := dir.alloc.loaded _ _ hit
  have room := installed.fit
  have size : (Keys.hostIndex s.size).val = s.size := by
    apply Keys.host_index
    rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with w | w <;> rw [w] <;> omega
  have valid (v : GlobalVisit) (mem : v ∈ vs) :
      v.number.val < (Keys.hostIndex s.size).val ∧ readVisit r v = ok (firstName vs v.number.val) := by
    rw [size,h.first dir mem]
    exact ⟨(h.valid _ mem).bound,(h.valid _ mem).read⟩
  obtain ⟨a,b,built⟩ := Ready.build valid (by rw [size]; exact h.covers dir hit atB)
  exact ⟨a,b,size,built⟩

theorem ShardVisits.name_at (h : ShardVisits d n r j flags fs ss i s base t vs)
    (dir : Directory ss d n r j total bs t) {a b : NameRegion} (built : BuiltNames r s vs a b)
    {v : GlobalVisit} (mem : v ∈ vs) :
    let id := Keys.idFor ss (d.route n v.row.spelling.bytes)
    (fileIds ss (d.route n) r v.row.file)[v.row.index]? = some id ∧
      id.val = base.val + v.number.val ∧ b.slots[v.number.val]? = some (some v.key) ∧
      v.key.val.map UScalar.val = v.row.spelling.bytes := by
  have good := h.valid _ mem
  refine ⟨(dir.row good.active).1,good.id,?_,good.spelling⟩
  rw [built.2.full,built.1,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; exact good.bound),List.getElem_range]
  simp [h.first dir mem]

end LinkReference.Batch
