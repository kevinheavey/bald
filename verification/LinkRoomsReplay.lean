import LinkAllocation
import RelrObjects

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
  ((s.dropEnd 1 |>.toString).splitOn ";").mapM bucket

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

namespace LinkRooms
open LinkAllocation LinkAllocation.Mir Relr.Elf Relr.Elf.Objects Relr.Mapping

structure Area where
  base : Nat
  file : Nat
  used : Nat
  stop : Nat
  table : Nat
  size : Nat

/-- Read the writable extension from the committed executable, independently
of any cursor values in the observation stream. -/
def area (b : ByteArray) : Except String Area := do
  let f ← readInfoAs 8 2 b
  let [sym] := f.symbols.toList.filter (fun s => s.name == "table".toList.map Char.toNat)
    | throw "missing or ambiguous table"
  let some sec := f.sections[sym.sect]? | throw "missing table section"
  let some names := f.sections[Relr.Elf.Objects.sectionNames b]? | throw "missing section names"
  need (names.kind == 3 && names.start + names.size ≤ b.size) "bad string table"
  let sh := Relr.Elf.number b 40 8 + 64 * sym.sect
  let name ← nameAt b names (Relr.Elf.number b sh 4)
  let base := Relr.Elf.number b (sh+16) 8
  need (name == ".bald.data".toList.map Char.toNat && sec.kind == 1 &&
    sec.flags == 3 && sym.binding == 1 && sym.size > 0) "expected replacement data"
  let start := Relr.Elf.number b 32 8
  let n := Relr.Elf.number b 56 2
  need (start ≥ 64 && Relr.Elf.number b 54 2 == 56 && start + n*56 ≤ b.size) "bad PHDR extent"
  let ps := (List.range n).map (fun i => header b 8 (start + i*56))
  let [idx] := (List.range n).filter (fun i => hit base (header b 8 (start + i*56)))
    | throw "expected one data mapping"
  let seg := header b 8 (start + idx*56)
  need (layoutOk ps b.size && Relr.Elf.number b (start + idx*56 + 4) 4 == 6 &&
    seg.vaddr == base && seg.offset == sec.start && sec.size ≤ seg.filesz &&
    base ≤ sym.value && sym.value + sym.size == base + sec.size) "inconsistent data mapping"
  return ⟨base,sec.start,base + sec.size,base + seg.filesz,sym.value,sym.size⟩

def connects (old : Option Area) (a : Area) (t : Trace) : Bool :=
  let prior := old.map (·.used) |>.getD a.base
  (old.all fun o => o.base == a.base && o.file == a.file && o.stop == a.stop) &&
    check t && decide (t.hit = false ∧ t.address = some a.table ∧ t.q.size = a.size ∧
      t.cursor = ⟨prior,a.stop⟩ ∧ t.next.next = a.used)

/-- The published table starts at the first aligned address after prior
use, fits in the segment, and advances the section end by its exact size
plus any alignment padding. -/
theorem published {old : Option Area} {a : Area} {t : Trace} (ok : connects old a t) :
    First ((old.map (·.used)).getD a.base) t.q.a a.table ∧
    a.table + a.size = a.used ∧ a.used ≤ a.stop := by
  simp only [connects, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_,valid⟩,miss,addr,size,cursor,used⟩ := ok
  rcases success valid addr with h | ⟨_,_,first,next,fit,stop⟩
  · simp [miss] at h
  · rw [cursor] at first stop
    rw [used,size] at next
    rw [used,stop] at fit
    exact ⟨first,next.symm,fit⟩

def growth (paths : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let mut old : Option Area := none
  for path in paths do
    let a ← IO.ofExcept (area (← IO.FS.readBinFile path))
    let some t := parse (← stdin.getLine).trimAscii.toString | throw (IO.userError "missing table reservation")
    unless connects old a t do throw (IO.userError s!"unexpected table placement in {path}")
    if connects old {a with used := a.used+1} t || connects old {a with stop := a.stop+1} t ||
       connects old {a with table := a.table+1} t ||
       connects (old.map fun o => {o with used := o.used+1}) a t && old.isSome then
      throw (IO.userError "accepted an altered data extent")
    old := some a
  unless (← stdin.getLine).isEmpty do throw (IO.userError "extra reservations")
  IO.println s!"Matched {paths.length} table reservations to committed ELF section and segment extents."

end LinkRooms

open LinkRooms

def main (args : List String) : IO Unit := do
  if !args.isEmpty then return ← growth args
  let input ← IO.getStdin
  let mut hits := 0
  let mut reservations := 0
  let mut refusals := 0
  let mut nonempty := 0
  let mut emptySections := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some t := parse line.trimAscii.toString | throw (IO.userError s!"invalid observation {line}")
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
