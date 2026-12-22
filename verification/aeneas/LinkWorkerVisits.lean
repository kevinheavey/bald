import LinkWorkerSlots

/-! Flatten the actual visits of each checked worker. Projecting the
physical rows forgets shard order but preserves every occurrence. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 2800000

private theorem partial_buckets (d : NameData) (xs : List InputRow) (k : Nat) :
    ((List.range k).flatMap (Scatter.bucket (bucketOf d) xs)).Perm
      (xs.filter fun x => decide (bucketOf d x < k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    refine (ih.append_right _).trans ?_
    have parts := List.filter_append_perm (fun x => decide (bucketOf d x < k))
      (xs.filter fun x => decide (bucketOf d x < k+1))
    rw [List.filter_filter,List.filter_filter] at parts
    have lower : (fun x => decide (bucketOf d x < k) && decide (bucketOf d x < k+1)) =
        (fun x => decide (bucketOf d x < k)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    have last : (fun x => !decide (bucketOf d x < k) && decide (bucketOf d x < k+1)) =
        (fun x => bucketOf d x == k) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [lower,last] at parts
    exact parts

structure SlotWrite where
  base : Std.U32
  visit : GlobalVisit

def SlotWrite.slot (a : SlotWrite) := address a.visit.row

def slotWrites (ps : List NamePart) : List SlotWrite :=
  ps.flatMap fun p => p.visits.map (SlotWrite.mk p.base)

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {bs : Keys.Bases} {t : Keys.Table}
    {fs : List PackedFile} {ps : List NamePart} {a : SlotWrite}

theorem NameParts.visit (parts : NameParts d n r j flags fs ss bs t ps) (mem : a ∈ slotWrites ps) :
    ∃ s, ValidVisit d n r j flags ss s a.base t a.visit := by
  obtain ⟨p,hit,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,atPart⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨v,member,rfl⟩ := List.mem_map.mp h
  exact ⟨p.shard,(parts.slot i p atPart).1.valid v member⟩

theorem NameParts.work (parts : NameParts d n r j flags fs ss bs t ps) :
    ((slotWrites ps).map SlotWrite.slot).Perm ((activeRows r j).map address) := by
  let xs := activeRows r j
  have eq : (slotWrites ps).map (fun a => a.visit.row) =
      (List.range 16).flatMap (Scatter.bucket (bucketOf d) xs) := by
    rw [slotWrites,List.map_flatMap,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map,List.getElem?_map]
    by_cases h : i < 16
    · have atPart := List.getElem?_eq_getElem (show i < ps.length by rw [parts.length];exact h)
      rw [atPart,List.getElem?_range h,Option.map_some,Option.map_some,List.map_map]
      exact congrArg some (parts.slot i _ atPart).1.rows
    · rw [List.getElem?_eq_none (by rw [parts.length];omega),
          List.getElem?_eq_none (by rw [List.length_range];omega)]
      rfl
  have bound : ∀ x ∈ xs, decide (bucketOf d x < 16) = true :=
    fun x _ => decide_eq_true (Nat.mod_lt _ (by decide : 0 < 16))
  have all := partial_buckets d xs 16
  rw [List.filter_eq_self.mpr bound,← eq] at all
  have slots := all.map address
  rw [List.map_map] at slots
  exact slots

end LinkReference.Batch
