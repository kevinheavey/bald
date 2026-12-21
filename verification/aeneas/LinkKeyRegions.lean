import LinkKeyJoin

/-! Run local numbering, the checked prefix loop, then the rebase pass.
Neither the global count nor the bases are supplied by the caller. -/
open Aeneas Aeneas.Std Result KeyPrefix
namespace LinkReference.Keys
set_option maxHeartbeats 4500000

def capacity (ss : List Shard) := (ss.map Shard.size).sum
def startOf (ss : List Shard) (i : Nat) := capacity (ss.take i)

private theorem all_prepared {ws : List Work} (good : ∀ w ∈ ws, w.Valid) :
    ∃ rs, ws.mapM prepare = ok rs ∧ rs.map owning = ws.map Work.shard ∧
      ∀ r ∈ rs, Prepared r := by
  induction ws with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons w ws ih =>
    obtain ⟨r,call,source,h⟩ := prepare_ok (good w List.mem_cons_self)
    obtain ⟨rs,run,eq,ready⟩ := ih (fun v hv => good v (List.mem_cons_of_mem w hv))
    refine ⟨r :: rs,?_,?_,?_⟩
    · simp only [List.mapM_cons,call,bind_tc_ok,run]
      rfl
    · rw [List.map_cons,eq,owning,source,List.map_cons]
    · exact List.forall_mem_cons.mpr ⟨h,ready⟩

private theorem sum_eq {rs : List ShardCounts} (good : ∀ r ∈ rs, Prepared r) :
    sum rs = capacity (rs.map owning) := by
  rw [sum,capacity,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun r h => (good r h).width_eq)

private theorem before_eq {rs : List ShardCounts} (good : ∀ r ∈ rs, Prepared r) (i : Nat) :
    before rs i = startOf (rs.map owning) i := by
  rw [before,startOf,← List.map_take]
  exact sum_eq fun r mem => good r (List.mem_of_mem_take mem)

structure Allocated (ss : List Shard) (total : Std.U32) (bs : Bases) (t : Table) : Prop where
  count : total.val = capacity ss
  length : bs.val.length = ss.length
  loaded : ∀ i s, ss[i]? = some s → ∃ base, bs.val[i]? = some base ∧
    base.val = startOf ss i ∧ s.Installed base t

def Produced (ws : List Work) (old : Bases) (total : Std.U32) (bs : Bases) (t : Table) :=
  ∃ ns : Slice ShardCounts, ws.mapM prepare = ok ns.val ∧
    global_bases ns old = ok (some total,bs) ∧ join ns.val bs.val = ok (t.bases.val,t.words.val)

theorem allocate {ws : List Work} (old : Bases) (len : old.val.length = ws.length)
    (good : ∀ w ∈ ws, w.Valid)
    (layout : Consecutive 0 (ws.map Work.shard))
    (space : wordCount (ws.map Work.shard) ≤ Std.Usize.max)
    (fit : capacity (ws.map Work.shard) < 2^32) :
    ∃ total bs t, Produced ws old total bs t ∧ Allocated (ws.map Work.shard) total bs t := by
  obtain ⟨rs,run,src,valid⟩ := all_prepared good
  have rl : old.val.length = rs.length := by
    have := congrArg List.length src
    simp only [List.length_map] at this
    omega
  let ns := Slice.from rs (rl ▸ old.property)
  have same : ns.val = rs := by simp [ns]
  rw [← src] at fit space layout ⊢
  obtain ⟨total,bs,call,count,bound,bases⟩ := bases_ok (ns := ns) (bs := old)
    (by rw [same,rl]) (by rw [same,sum_eq valid]; exact fit)
  rw [same] at count bound bases
  have ready : Usable rs bs.val := by
    intro i r b hi hb
    have inside := (List.getElem?_eq_some_iff.mp hi).1
    have atBase := bases i inside
    rw [hb,Option.map_some,Option.some.injEq] at atBase
    refine ⟨valid r (List.mem_of_getElem? hi),?_⟩
    have endBound := before_end rs (show i+1 ≤ rs.length from inside)
    rw [before_step inside,(List.getElem?_eq_some_iff.mp hi).2,sum_eq valid] at endBound
    rw [atBase]
    exact Nat.lt_of_le_of_lt endBound fit
  obtain ⟨a,done,bl,wl,view⟩ := joined layout bound ready
  let t : Table := ⟨.from a.1 (bl ▸ space),.from a.2 (wl ▸ space)⟩
  have includeAll : Segment t 0 a := by constructor <;> simp [t]
  refine ⟨total,bs,t,⟨ns,by rw [same,run],call,by simpa [same,t] using done⟩,
    count.trans (sum_eq valid),by rw [List.length_map,bound],?_⟩
  intro i s hi
  rw [List.getElem?_map,Option.map_eq_some_iff] at hi
  obtain ⟨r,hr,rfl⟩ := hi
  have loc := bases i (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨b,hb,v⟩ := Option.map_eq_some_iff.mp loc
  exact ⟨b,hb,v.trans (before_eq valid i),view t includeAll i r b hr hb⟩

end LinkReference.Keys
