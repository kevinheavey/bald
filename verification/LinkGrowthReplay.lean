import LinkAdoption
import LinkAllocation
import LinkPlacement
import LinkSnapshot

/-! Predict an expanding, pinned writable contribution. Its old range is
the only nonempty contribution of the edited file. The pin excludes it
from both reusable data buckets, even during a retry. -/
namespace LinkGrowth
open LinkAllocation LinkAllocation.Mir LinkObjects Relr.Elf Relr.Elf.Objects Relr.Mapping

structure Snapshot where
  invocation : Invocation
  image : ByteArray
  cache : ByteArray
  side : ByteArray

structure Window where
  base : Nat
  file : Nat
  cursor : Cursor
  deriving DecidableEq, Repr

structure Owner where
  sec : Nat
  size : Nat
  align : Nat
  payload : ByteArray

private def named (b : ByteArray) (f : FileInfo) (sec : Section) : Except String String := do
  let some names := f.sections[sectionNames b]? | throw "missing section names"
  need (names.kind == 3 && names.start+names.size ≤ b.size) "bad section names"
  let n ← nameAt b names (number b (number b 40 8 + 64*sec.index) 4)
  return String.ofList (n.map Char.ofNat)

private def table (f : FileInfo) : Except String Symbol := do
  let [sym] := f.symbols.toList.filter (fun s => s.name == "table".toList.map Char.toNat)
    | throw "ambiguous table"
  need (sym.binding == 1 && sym.size > 0) "expected a nonempty global"
  return sym

private def owner (v : Invocation) : Except String (Nat × Owner) := do
  let cmd ← LinkConfig.parse v.args
  need (!cmd.gc && cmd.script.isNone && cmd.setting.isNone && cmd.archive.isNone &&
    decide cmd.regular.Nodup) "expected distinct regular objects"
  let some name := cmd.regular.getLast? | throw "empty command"
  let b ← v.file name
  let f ← readInfoAs 8 1 b
  let s ← table f
  let [sec] := f.sections.toList.filter (fun x => x.flags &&& 2 != 0 && x.size != 0)
    | throw "expected single allocated contribution"
  need (s.sect == sec.index && sec.kind == 1 && sec.flags == 3 && s.value == 0 &&
    s.size == sec.size && sec.start+sec.size ≤ b.size && (← named b f sec) == ".data")
    "expected table spanning writable data"
  let a := number b (number b 40 8 + 64*sec.index + 48) 8
  return (cmd.regular.length-1,⟨sec.index,sec.size,max 1 a,b.extract sec.start (sec.start+sec.size)⟩)

private def roundUp (n page : Nat) := ((n+page-1)/page)*page

/-- Room for `n` bytes to change in: four times as much, within limits. -/
private def room (n least most : Nat) : Nat := min most (max least (4*n))

/-- The first replacement layout with retained EH tables, no dynamic
tables, and a trailing extensible string table. Check this layout's
section inventory before using its reserve formulas. -/
private def initial (b : ByteArray) (f : FileInfo) : Except String Window := do
  let sections := f.sections.toList
  let names ← sections.mapM (named b f)
  need (names == ["",".text",".eh_frame_hdr",".eh_frame",".data",".bss",".symtab",
    ".strtab",".shstrtab"]) "unexpected full layout"
  let some strings := f.sections[7]? | throw "missing strings"
  let endNames := strings.start + strings.size
  need (strings.size > 0 && endNames ≤ number b 40 8 &&
    sections.all (fun s => s.index == 8 || s.kind == 8 || s.size == 0 || s.start < endNames))
    "string table cannot grow"
  let ph := number b 32 8
  let loads := (List.range (number b 56 2)).map (fun i => ph+56*i) |>.filter (fun p => number b p 4 == 1)
  let page := loads.foldl (fun n p => max n (number b (p+48) 8)) 4096
  let top := loads.foldl (fun n p => max n (number b (p+16) 8 + number b (p+40) 8)) 0
  let file := max b.size (endNames+strings.size/4+room strings.size (2^14) (2^16))
  let sizes := sections.map Section.size
  let text := sizes[1]?.getD 0
  let written := sizes[4]?.getD 0 + sizes[5]?.getD 0
  let code := roundUp (max (text/2) (room text (2^19) (2^21))) page
  -- Dynamic relocations, then constants, of which this layout has none.
  let read := roundUp (65536 + room 0 (2^18) (2^20)) page
  let data := roundUp (max (written/4) (room written (2^16) (2^18))) page
  let base := roundUp top page + page + code + read
  return ⟨base,roundUp file page + code + read,⟨base,base+data⟩⟩

private def existing (s : Snapshot) (f : FileInfo) : Except String Window := do
  let b := s.image
  let state := s.side
  need (Placement.current s.cache state && state.size ≥ 128) "stale growth state"
  let base := number state 96 8
  let file := number state 104 8
  let used := number state 112 8
  let capacity := number state 120 8
  let ph := number b 32 8
  let [p] := (List.range (number b 56 2)).map (fun i => ph+56*i) |>.filter
      (fun p => number b p 4 == 1 && number b (p+16) 8 == base)
    | throw "missing writable load"
  let sym ← table f
  let some sec := f.sections[sym.sect]? | throw "missing output section"
  need ((← named b f sec) == ".bald.data" && sec.flags == 3 && sec.kind == 1 &&
    number b (number b 40 8 + 64*sec.index+16) 8 == base && sec.start == file &&
    sec.size == used && sym.value+sym.size == base+used && base ≤ sym.value &&
    number b (p+4) 4 == 6 && number b (p+8) 8 == file && number b (p+32) 8 == capacity &&
    number b (p+40) 8 == capacity && used ≤ capacity) "inconsistent writable load"
  return ⟨base,file,⟨base+used,base+capacity⟩⟩

/-- Check the pin against both the cache's physical owner and the
symbol in the executable, including the contribution's complete bytes. -/
def prior (s : Snapshot) : Except String (Window × Nat × Nat) := do
  let (idx,o) ← owner s.invocation
  let f ← readInfoAs 8 2 s.image
  let sym ← table f
  let m ← Placement.decode s.invocation s.image s.cache s.side
  let [p] := m.pieces.filter (fun p => p.base.id / LinkIndex.stride == idx)
    | throw "unexpected placement owner"
  need (p.base.id == o.sec + LinkIndex.stride * idx && p.size == o.size && sym.value == p.base.address &&
    sym.size == o.size && (s.image.extract p.base.file (p.base.file+o.size)).data == o.payload.data)
    "placement differs from pinned table"
  let w ← if s.side.isEmpty then initial s.image f else existing s f
  need (sym.value+sym.size ≤ w.cursor.next && w.cursor.next ≤ w.cursor.stop &&
    w.cursor.stop < LinkAllocation.Mir.bound) "invalid prior extent"
  return (w,sym.value,o.size)

structure Plan where
  window : Window
  request : Request
  address : Nat
  next : Cursor
  deriving DecidableEq, Repr

def plan (w : Window) (q : Request) : Option Plan :=
  match Mir.append w.cursor q with
  | (none,_) => none
  | (some p,c) => some ⟨w,q,p,c⟩

private def unchanged (s : Snapshot) (v : Invocation) : Except String Unit := do
  need (s.invocation.args == v.args) "changed command"
  let cmd ← LinkConfig.parse v.args
  for name in cmd.regular.dropLast do
    need ((← s.invocation.file name).data == (← v.file name).data) "another input changed"

def predict (s : Snapshot) (v : Invocation) : Except String Plan := do
  unchanged s v
  let (w,addr,n) ← prior s
  let (_,o) ← owner v
  need (decide (n < o.size ∧ addr+n ≤ w.cursor.next ∧ w.cursor.next ≤ w.cursor.stop ∧
    w.cursor.stop < LinkAllocation.Mir.bound)) "not a growing table in a valid window"
  let some p := plan w ⟨o.size,o.align⟩ | throw "no capacity"
  return p

theorem safe {w : Window} {q : Request} {p : Plan} (lo : w.cursor.next ≤ w.cursor.stop)
    (hi : w.cursor.stop < LinkAllocation.Mir.bound) (h : plan w q = some p) :
    p.window = w ∧ p.request = q ∧ First w.cursor.next q.a p.address ∧ p.next.next = p.address+q.size ∧
    p.next.next ≤ w.cursor.stop ∧ p.next.stop = w.cursor.stop := by
  have r := cursor_safe q w.cursor lo hi
  unfold plan at h
  cases a : Mir.append w.cursor q with
  | mk x c =>
    rw [a] at h r
    cases x with
    | none => contradiction
    | some x =>
      cases h
      exact ⟨rfl,rfl,r.1,r.2.1,Nat.le_trans r.2.2.1 (Nat.le_of_eq r.2.2.2),r.2.2.2⟩


private theorem bindOk {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a,rfl,h⟩

/-- An accepted prediction is disjoint from the old pinned range,
inside the derived area and minimal for the edited object's alignment.
No coordinates or decisions from the new output are premises. -/
theorem predicted {s v p} (ok : predict s v = .ok p) :
    ∃ w old n i o, prior s = .ok (w,old,n) ∧ owner v = .ok (i,o) ∧ n < o.size ∧
      p.window = w ∧ p.request.size = o.size ∧
      old+n ≤ p.address ∧ First w.cursor.next (max o.align 1) p.address ∧
      p.next.next = p.address+o.size ∧ p.next.next ≤ w.cursor.stop ∧
      p.next.stop = w.cursor.stop := by
  unfold predict at ok
  obtain ⟨_,_,ok⟩ := bindOk ok
  obtain ⟨⟨w,old,n⟩,pr,ok⟩ := bindOk ok
  obtain ⟨⟨i,o⟩,edit,ok⟩ := bindOk ok
  obtain ⟨_,valid,ok⟩ := bindOk ok
  simp [need] at valid
  split at ok
  · rename_i h
    cases ok
    obtain ⟨lt,before,lo,hi⟩ := valid
    obtain ⟨win,req,first,rest⟩ := safe lo hi h
    exact ⟨w,old,n,i,o,pr,edit,lt,win,congrArg Request.size req,Nat.le_trans before first.1,first,rest⟩
  · cases ok

private def observed (p : Plan) : String :=
  let c := p.window.cursor
  s!"BALD_ROOM {p.request.size} {p.request.a} 0 {c.next} {c.stop} 3:-;4:-; 0 " ++
    s!"{p.address} {p.next.next} {p.next.stop} 3:-;4:-;"

/-- Derive the complete ordered transcript before opening the observations
or the new output. This fixture has one edited owner and one other namer. -/
private def transcript (old : Snapshot) (v : Invocation) (p : Plan) :
    Except String (List String) := do
  let cmd ← LinkConfig.parse v.args
  let reg ← cmd.regular.mapM v.file
  let (source,_) ← decode reg [] none
  let (edited,_) ← owner v
  let ks := [key ("table".toUTF8.data.toList.map UInt8.toNat)]
  let [reader,provider] := LinkClosure.expected source.regular ks
    | throw "expected one reader and the edited table"
  let some user := cmd.regular[reader]? | throw "missing table reader"
  let some name := cmd.regular[provider]? | throw "missing table owner"
  unless provider == edited do throw "wrong edited table"
  let a := (← v.file name).size
  let b := (← v.file user).size
  let n := old.image.size
  unless LinkAdoption.Mir.budget false 2 (a+b) n false == .iterate do
    throw "movement exceeds budget"
  return [observed p, s!"BALD_ROUND begin 0 {n} 0 1 1 0 0",
    s!"BALD_ROUND before {name}:{a}:1", "BALD_ROUND prior", "BALD_ROUND required _start",
    "BALD_ROUND addresses table", "BALD_ROUND accumulated table",
    s!"BALD_ROUND users {user}:{b}", s!"BALD_ROUND objects 2 {LinkAdoption.Mir.objects n false}",
    s!"BALD_ROUND bytes {a+b} {LinkAdoption.Mir.bytes n false}",
    s!"BALD_ROUND after {name}:{a}:1 {user}:{b}:1", "BALD_ROUND done 1", observed p]

def agrees (p : Plan) (s : Snapshot) : Bool :=
  match prior s with
  | .error _ => false
  | .ok t => decide (t = ({p.window with cursor := p.next},p.address,p.request.size))

/-- Relate two decoded placements, rather than just the abstract plan.
Every accepted move leaves the old range behind, keeps the mapping and
capacity, and uses the first aligned space for the new payload. -/
theorem published {s t p} (pr : predict s t.invocation = .ok p) (ok : agrees p t) :
    ∃ w old n i o, prior s = .ok (w,old,n) ∧ owner t.invocation = .ok (i,o) ∧
      prior t = .ok ({w with cursor := p.next},p.address,o.size) ∧ n < o.size ∧
      old+n ≤ p.address ∧ LinkAllocation.First w.cursor.next (max o.align 1) p.address ∧
      p.next.next = p.address+o.size ∧ p.next.next ≤ w.cursor.stop ∧ p.next.stop = w.cursor.stop := by
  obtain ⟨w,addr,n,i,o,h,e,lt,win,size,rest⟩ := predicted pr
  refine ⟨w,addr,n,i,o,h,e,?_,lt,rest⟩
  unfold agrees at ok
  split at ok
  · contradiction
  · rename_i r hr
    rw [of_decide_eq_true ok,win,size] at hr
    exact hr

end LinkGrowth

open LinkGrowth LinkObjects

private def read (dir : System.FilePath) (v : Invocation) : IO Snapshot := do
  return ⟨v,← IO.FS.readBinFile (dir / "out"),← IO.FS.readBinFile (dir / "cache"),
    ← IO.FS.readBinFile (dir / "replace")⟩

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut old : Option Snapshot := none
  let mut moves := 0
  let mut calls := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let _ :: _ :: _ :: path :: args := line.trimAscii.toString.splitOn " " | throw (IO.userError "bad command")
    let dir : System.FilePath := path
    let v ← snapshot dir args
    match old with
    | none => old := some (← read dir v)
    | some prev =>
      let p ← IO.ofExcept (predict prev v)
      let expected ← IO.ofExcept (transcript prev v p)
      let traces := (← IO.FS.lines (dir / "reservations")).toList
      unless traces == expected do
        throw (IO.userError s!"{dir}: expected {expected}, saw {traces}")
      let next ← read dir v
      unless agrees p next do throw (IO.userError s!"{dir}: prediction differs")
      let corrupt := next.side.set! 112 (next.side[112]! ^^^ 1)
      if agrees {p with address := p.address+1} next ||
          agrees {p with request := {p.request with size := p.request.size+1}} next ||
          agrees p {next with side := corrupt} || agrees p prev then
        throw (IO.userError "accepted a changed placement, size, state or stale predecessor")
      old := some next
      moves := moves+1
      calls := calls+(traces.filter (·.startsWith "BALD_ROOM ")).length
  unless moves > 0 do throw (IO.userError "empty growth history")
  IO.println s!"Predicted {moves} table moves and {calls} nonempty reservations from previous files and edited input"
