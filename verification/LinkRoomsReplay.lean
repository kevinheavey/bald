import LinkAllocation

namespace LinkRooms
open LinkAllocation LinkAllocation.Mir

deriving instance DecidableEq for Bucket

structure Trace where
  q : Request
  skipBytes : Bool
  before : List Bucket
  cursor : Cursor
  hit : Bool
  address : Option Nat
  next : Cursor
  after : List Bucket

def validMiss (b : Bucket) :=
  match b.miss with
  | none => true
  | some q => decide (scan q b.rooms = none)

def wellFormed (b : Bucket) :=
  validMiss b && b.rooms.all (fun r => decide (r.start + r.size < bound)) &&
  decide (b.rooms.Pairwise fun r s =>
    r.size < s.size ∨ (r.size = s.size ∧ r.start < s.start))

def check (t : Trace) : Bool :=
  let result := attempt t.skipBytes t.q t.before
  t.before.all wellFormed &&
    decide (t.cursor.next ≤ t.cursor.stop ∧ t.cursor.stop < bound) &&
    decide (result.1.isSome = t.hit ∧ result.2 = t.after) &&
    decide (allocate t.skipBytes t.q t.before t.cursor = (t.address,t.next))

private theorem ready {bs : List Bucket} (ok : bs.all wellFormed) : Ready bs := by
  intro b h
  have good := List.all_eq_true.mp ok b h
  simp only [wellFormed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
  refine ⟨?_,good.1.2⟩
  intro q eq
  simpa [validMiss,eq] using good.1.1

/-- For any accepted in-flight observation, the *observed* address
and state are those of the bounded allocator. An observed refusal has
an independent explanation in terms of aligned intervals. -/
theorem exact {t : Trace} (ok : check t) :
    Ready t.before ∧ Ready t.after ∧
    (attempt t.skipBytes t.q t.before).2 = t.after ∧
    allocate t.skipBytes t.q t.before t.cursor = (t.address,t.next) ∧
    (t.address = none ↔ Miss t.q (pool t.skipBytes t.q t.before) ∧ ¬Fits t.cursor.next t.cursor.stop t.q) ∧
    (t.address = none → t.next = t.cursor) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨valid,lo,hi⟩,_,after⟩,result⟩ := ok
  have pre := ready valid
  have post := attempt_ready t.skipBytes t.q t.before pre
  rw [after] at post
  have iff := refusal t.skipBytes t.q t.before pre t.cursor lo hi
  rw [result] at iff
  exact ⟨pre,post,after,result,iff⟩

/-- A successful recorded decision takes the first fitting room at its
least aligned address or reserves aligned cursor space after all misses. -/
theorem success {t : Trace} {p : Nat} (ok : check t) (hit : t.address = some p) :
    (t.hit = true ∧ t.next = t.cursor ∧
      ∃ pre room post, pool t.skipBytes t.q t.before = pre ++ room :: post ∧
        Miss t.q pre ∧ First room.start t.q.a p ∧ p + t.q.size ≤ room.start + room.size) ∨
    (t.hit = false ∧ Miss t.q (pool t.skipBytes t.q t.before) ∧
      First t.cursor.next t.q.a p ∧ t.next.next = p + t.q.size ∧
      t.next.next ≤ t.next.stop ∧ t.next.stop = t.cursor.stop) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨valid,lo,hi⟩,source,_⟩,result⟩ := ok
  have picked := choice t.skipBytes t.q t.before (ready valid)
  rw [allocate,hit] at result
  cases h : (attempt t.skipBytes t.q t.before).1 <;> rw [h] at picked source result
  · have safe := cursor_safe t.q t.cursor lo hi
    change Mir.append t.cursor t.q = (some p,t.next) at result
    rw [result] at safe
    exact .inr ⟨source.symm,picked,safe⟩
  · rename_i s
    obtain ⟨pre,post,eq,miss,_,first,tail,finish⟩ := picked
    change (some s.base,t.cursor) = (some p,t.next) at result
    obtain ⟨base,next⟩ := Prod.mk.inj result
    cases base
    exact .inl ⟨source.symm,next.symm,pre,s.source,post,eq,miss,first,by omega⟩

private def number (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (n < bound)
  return n

private def bit (s : String) : Option Bool :=
  if s == "0" then some false else if s == "1" then some true else none

private def pair (s : String) : Option (Nat × Nat) := do
  let [a,b] := s.splitOn "," | none
  return (← number a,← number b)

private def bucket (s : String) : Option (Nat × Bucket) := do
  let kind :: key :: entries := s.splitOn ":" | none
  let miss ← if key == "-" then pure none else do
    let (n,a) ← pair key
    guard (a > 0)
    pure (some (Request.mk n a))
  let rooms ← entries.mapM fun text => do
    let (n,x) ← pair text
    return Room.mk n x
  return (← number kind,⟨rooms,miss⟩)

private def buckets (s : String) : Option (List (Nat × Bucket)) := do
  if s == "_" then return []
  guard (s.endsWith ";")
  ((s.dropRight 1).splitOn ";").mapM bucket

private def interpret (args : List String) : Option Trace := do
  let [n,a,skip,x,y,old,h,addr,p,z,new] := args | none
  let before ← buckets old
  let after ← buckets new
  guard (before.map Prod.fst = after.map Prod.fst ∧ (before.map Prod.fst).Nodup)
  let [size,align,lo,hi,next,stop] ← [n,a,x,y,p,z].mapM number | none
  let [bytes,roomHit] ← [skip,h].mapM bit | none
  guard (!bypass bytes size || before.isEmpty)
  let address ← if addr == "-" then pure none else some <$> number addr
  return ⟨⟨size,max 1 align⟩,bytes,before.map Prod.snd,⟨lo,hi⟩,roomHit,address,
    ⟨next,stop⟩,after.map Prod.snd⟩

def parse (line : String) : Option Trace :=
  match line.splitOn " " with
  | "BALD_ROOM" :: args => interpret args
  | _ => none

end LinkRooms

open LinkRooms

def main : IO Unit := do
  let input ← IO.getStdin
  let mut hits := 0
  let mut reservations := 0
  let mut refusals := 0
  let mut nonempty := 0
  let mut emptySections := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some t := parse line.trim | throw (IO.userError s!"invalid observation {line}")
    unless check t do throw (IO.userError s!"allocation mismatch {line}")
    let wrong := if t.address.isSome then none else some 0
    if check {t with hit := !t.hit} || check {t with address := wrong} ||
        check {t with next := {t.next with next := t.next.next + 1}} ||
        check {t with after := ⟨[],none⟩ :: t.after} then
      throw (IO.userError "accepted an altered allocation")
    if t.before.any (!·.rooms.isEmpty) then nonempty := nonempty + 1
    if t.hit then hits := hits + 1
    else if t.address.isSome then
      reservations := reservations + 1
      if t.q.size == 0 then emptySections := emptySections + 1
    else refusals := refusals + 1
  let total := hits + reservations + refusals
  unless hits > 0 && reservations > emptySections do throw (IO.userError "missing room or cursor decisions")
  IO.println s!"Checked {total} in-flight allocations ({nonempty} with rooms), {hits} hits, {reservations} reservations ({emptySections} empty), {refusals} refusals."
