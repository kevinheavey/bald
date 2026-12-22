import LinkWorkerVisits

/-! Run publishAt against the changing file arrays. The returned
relative index selects the destination, including on the unkeyed
path where the previous word is uninitialized. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve OccData
namespace LinkReference.Batch
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

abbrev FileArrays := Nat → List (Option Std.U32)

def slotWord (m : FileArrays) (p : FileSlot) := (m p.1)[p.2]?

def finalWord (ss : List Keys.Shard) (route : Router) (r : Request) (p : FileSlot) :=
  ((fileIds ss route r p.1)[p.2]?).map some

def storeId (m : FileArrays) (file i : Nat) (id : Std.U32) : FileArrays :=
  fun k => if k = file then (m file).set i (some id) else m k

def writeSlot (r : Request) (t : Keys.Table) (m : FileArrays) (a : SlotWrite) :
    Result FileArrays := do
  let file := a.visit.row.file
  let (i,_,id) ← publishAt r file a.base t (m file) a.visit.after
  if i.val < (m file).length then ok (storeId m file i.val id)
  else fail .arrayOutOfBounds

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {bs : Keys.Bases} {t : Keys.Table} {total : Std.U32}
    {fs : List PackedFile} {ps : List NamePart} {m : FileArrays}

theorem store_slot {file i : Nat} (inside : i < (m file).length) (id : Std.U32) :
    Worker.Effect slotWord m (storeId m file i id) (file,i) (some (some id)) := by
  constructor
  · simp [slotWord,storeId,List.getElem?_set_self inside]
  · rintro ⟨k,z⟩ ne
    by_cases h : k = file
    · subst k
      have diff : i ≠ z := fun eq => ne (by rw [eq])
      simp [slotWord,storeId,List.getElem?_set_ne diff]
    · simp [slotWord,storeId,h]

private theorem publish_frame {file index : Nat} {o : Occ} {base : Std.U32}
    {xs ys : List (Option Std.U32)} {i : Std.Usize}
    (physical : slotIndex r file o.sym = ok i) (idx : i.val = index)
    (word : xs[index]? = ys[index]?) :
    publishAt r file base t xs o = publishAt r file base t ys o := by
  have read : loadLocal t base xs i.val o = loadLocal t base ys i.val o := by
    simp only [loadLocal,idx,word]
  rw [publishAt,publishAt,physical,bind_ok,bind_ok,read]

theorem NameParts.independent (parts : NameParts d n r j flags fs ss bs t ps)
    (dir : Directory ss d n r j total bs t) :
    Worker.Independent SlotWrite.slot slotWord (writeSlot r t) (carries d n r)
      (finalWord ss (d.route n) r) (slotWrites ps) := by
  intro a mem s word
  obtain ⟨shard,valid⟩ := parts.visit mem
  obtain ⟨i,pos,call⟩ := valid.publish
  obtain ⟨k,physical,idx⟩ := valid.physical.index
  let x := a.visit.row
  let id := Keys.idFor ss (d.route n x.spelling.bytes)
  change (s x.file)[x.index]? = (carries d n r x.file)[x.index]? at word
  have read := publish_frame (base := a.base) (t := t) physical idx word
  have inside : i.val < (s x.file).length := by
    have validWord : (s x.file)[x.index]? = some (carried (d.route n x.spelling.bytes)) := by
      have present : (inputNames r x.file)[x.index]? = some x.spelling := active_slot valid.active
      rw [word,carries,labelsFor,List.getElem?_map,List.getElem?_map,present]
      rfl
    rw [pos]
    exact (List.getElem?_eq_some_iff.mp validWord).choose
  refine ⟨storeId s x.file i.val id,?_,?_⟩
  · rw [writeSlot,read,call,bind_ok]
    exact ite_eq_left inside
  · have expected : (fileIds ss (d.route n) r x.file)[x.index]? = some id := (dir.row valid.active).1
    change Worker.Effect _ _ _ (x.file,x.index) (((fileIds ss (d.route n) r x.file)[x.index]?).map some)
    rw [expected,← show i.val = x.index from pos]
    exact store_slot inside id

end LinkReference.Batch
