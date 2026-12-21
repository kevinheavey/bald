import LinkReadyImage

/-! Group the sixteen independently checked runs in shard order.
The concatenated name array reads the exposed slots of each run. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3400000

structure NamePart where
  shard : Keys.Shard
  base : Std.U32
  visits : List GlobalVisit
  start : NameRegion
  final : NameRegion

def NamePart.names (p : NamePart) := (List.range p.shard.size).map (firstName p.visits)

def NamePart.expose (p : NamePart) := Ready.expose p.final

def readNames (ps : List NamePart) : Result (List Binding.Bytes) := do
  let names ← ps.mapM NamePart.expose
  ok names.flatten

structure NameParts (d : NameData) (n : Std.Usize) (r : Request) (j : Job)
    (flags : InputRow → Std.U32) (fs : List PackedFile) (ss : List Keys.Shard)
    (bs : Keys.Bases) (t : Keys.Table) (ps : List NamePart) : Prop where
  length : ps.length = 16
  shards : ps.map NamePart.shard = ss
  bases : ps.map NamePart.base = bs.val
  slot : ∀ i p, ps[i]? = some p → ShardVisits d n r j flags fs ss i p.shard p.base t p.visits ∧
    BuiltNames r p.shard p.visits p.start p.final

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {fs : List PackedFile} {ps : List NamePart}

private theorem project {α β : Type} {xs : List α} {ys : List β} {f : α → β}
    (length : xs.length = ys.length) (atX : ∀ (i : Nat) x, xs[i]? = some x → ys[i]? = some (f x)) :
    xs.map f = ys := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases h : xs[i]? with
  | none => rw [List.getElem?_eq_none (by rw [← length]; exact List.getElem?_eq_none_iff.mp h)]; rfl
  | some x => exact (atX _ _ h).symm

theorem Initialized.parts (init : Initialized d n r j flags fs ss bs t)
    (dir : Directory ss d n r j total bs t) :
    ∃ ps, NameParts d n r j flags fs ss bs t ps := by
  have one (i : Fin 16) : ∃ p : NamePart,
      ss[i.val]? = some p.shard ∧ bs.val[i.val]? = some p.base ∧
      ShardVisits d n r j flags fs ss i.val p.shard p.base t p.visits ∧
      BuiltNames r p.shard p.visits p.start p.final := by
    obtain ⟨s,base,vs,a,b,h⟩ := init.2 i i.isLt
    exact ⟨⟨s,base,vs,a,b⟩,h⟩
  let ps := List.ofFn fun i => Classical.choose (one i)
  have length : ps.length = 16 := by simp [ps]
  have slot (i : Nat) (p : NamePart) (hit : ps[i]? = some p) :
      ss[i]? = some p.shard ∧ bs.val[i]? = some p.base ∧
      ShardVisits d n r j flags fs ss i p.shard p.base t p.visits ∧
      BuiltNames r p.shard p.visits p.start p.final := by
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    simp only [ps,List.getElem_ofFn]
    exact Classical.choose_spec (one ⟨i,by omega⟩)
  refine ⟨ps,length,project (length.trans init.1.symm) (fun i p h => (slot i p h).1),?_,
    fun i p h => (slot i p h).2.2⟩
  exact project (by rw [length,dir.alloc.length,init.1]) (fun i p h => (slot i p h).2.1)

end LinkReference.Batch
