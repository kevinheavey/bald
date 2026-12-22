import IndexedList
import LinkPlacement
import LinkSnapshot

/-! Independently reconstruct the prior owner and its remaining space
from the preceding cache, executable and current input section. Only
after prediction consult the reported pin or the published placement. -/
namespace LinkObjects.Pins
open Placement LinkPlan Relr.Elf Relr.Elf.Objects

structure Frame where
  source : Inputs
  job : Job
  parts : List Piece
  jumps : List (Nat × Piece)
  definitions : List Definition

structure Claim where
  value : Nat
  address : Nat
  room : Nat
  deriving DecidableEq, Repr

def expected (old : Piece) (v : Nat) : Claim :=
  ⟨v,old.base.address+v,old.size-v⟩

def Fits (x : Piece) (size align : Nat) (cs : List Claim) :=
  0 < size ∧ size ≤ x.size ∧ 0 < align ∧ x.base.address % align = 0 ∧
  cs ≠ [] ∧ ∀ c ∈ cs, c.value ≤ size ∧ c.address = x.base.address + c.value ∧
    x.size - c.value ≤ c.room ∧ c.address + c.room ≤ 2^64

instance (x size align cs) : Decidable (Fits x size align cs) := by
  unfold Fits
  infer_instance

/-- Each definition independently gives the same start and end of the
old room or a larger historical capacity. Subtraction needs no wrapping and all new bytes are owned. -/
theorem bounds {x size align cs} (ok : Fits x size align cs) {c} (hc : c ∈ cs) :
    c.value ≤ c.address ∧ c.address - c.value = x.base.address ∧
    x.base.address + x.size ≤ c.address + c.room ∧ size - c.value ≤ c.room ∧
    x.base.address + size ≤ c.address + c.room := by
  obtain ⟨_,le,_,_,_,each⟩ := ok
  obtain ⟨v,addr,room,_⟩ := each c hc
  omega

def place (x : Piece) (id size : Nat) : Piece :=
  ⟨{x.base with id},size⟩

theorem exclusive {ps x size align cs} (safe : Safe (fun _ => false) ps) (hx : x ∈ ps)
    (ok : Fits x size align cs) (id : Nat) {y} (hy : y ∈ ps) (ne : x ≠ y) :
    (place x id size).apart y := by
  have disjoint := ((safe x hx).2.2 y hy).resolve_left ne
  simp only [Bool.false_eq_true,false_and,or_false,Piece.apart] at disjoint
  have := ok.2.1
  simp only [place,Piece.apart]
  omega

def Frame.owners (f : Frame) := f.parts ++ f.jumps.map Prod.snd

structure Reservation where
  owner : Piece
  id : Nat
  size : Nat
  align : Nat
  claims : List Claim

structure Report where
  address : Nat
  size : Nat
  align : Nat
  claims : List Claim

def acceptPin (prior now : Frame) (r : Reservation) (s : Report) := decide (
  Safe (fun _ => false) prior.owners ∧ Safe (fun _ => false) now.owners ∧
  r.owner ∈ prior.owners ∧ Fits r.owner r.size r.align r.claims ∧
  s.address = r.owner.base.address ∧ s.size = r.size ∧ s.align = r.align ∧
  s.claims.Perm r.claims ∧ place r.owner r.id r.size ∈ now.parts)

/-- The reported reservation is aligned, every pin independently
certifies its extent, and the published piece is disjoint from all other
owners before and after the edit, including reserved jump capacity. -/
theorem accepted {prior now r s} (h : acceptPin prior now r s) :
    let p := place r.owner r.id r.size
    p ∈ now.parts ∧ s.address = p.base.address ∧ s.address % s.align = 0 ∧
    (∀ c ∈ s.claims, c.address - c.value = s.address ∧
      s.address + s.size ≤ c.address + c.room ∧ c.address + c.room ≤ 2^64) ∧
    (∀ y ∈ prior.owners, r.owner ≠ y → p.apart y) ∧
    (∀ y ∈ now.owners, p ≠ y → p.apart y) := by
  obtain ⟨old,fresh,hx,fits,addr,size,align,perm,mem⟩ := of_decide_eq_true h
  intro p
  refine ⟨mem,addr,by rw [addr,align]; exact fits.2.2.2.1,?_,?_,?_⟩
  · intro c hc
    have b := bounds fits (perm.mem_iff.mp hc)
    rw [addr,size]
    exact ⟨b.2.1,b.2.2.2.2,(fits.2.2.2.2.2 c (perm.mem_iff.mp hc)).2.2.2⟩
  · exact fun _ hy ne => exclusive old hx fits r.id hy ne
  · intro y hy ne
    have hp : p ∈ now.owners := List.mem_append_left _ mem
    simpa using ((fresh _ hp).2.2 y hy).resolve_left ne

private def num (s : String) : ResultOf Nat := do
  let some n := s.toNat? | throw "invalid pin row"
  return n

private def claim (s : String) : ResultOf Claim := do
  let [v,a,n,"0"] := s.splitOn "," | throw "expected nonshared pin"
  return ⟨← num v,← num a,← num n⟩

-- Locate the previous storage by its *input* names. Derive the old
-- coordinates and extent without taking an address from the observer.
private def predict (prior : Frame) (p : Part) : ResultOf (Piece × List Claim) := do
  let mut owner := none
  let mut cs := []
  for sym in p.labels do
    if sym.binding == 0 then continue
    let some d := oracle prior.job.source.input (key sym.name) | throw "new pin label"
    let [body] := prior.parts.filter (fun x => x.base.id == d.sectionId) | throw "no prior owner"
    let x := (prior.jumps.lookup d.key).getD body
    need (d.value == sym.value && (owner.isNone || owner == some x)) "inconsistent pin source"
    owner := some x
    -- The name can remember more capacity than the current body
    -- occupies. Only use the owned extent to establish exclusivity.
    let pin := expected x sym.value
    let defs := prior.definitions.filter fun defn =>
      defn.entry == pin.address && key (defn.name.toList.map Char.toNat) == d.key
    match defs with
    | [] => cs := pin :: cs
    | [defn] => cs := {pin with room := defn.room} :: cs
    | _ => throw "ambiguous old room"
  let some x := owner | throw "missing old pin"
  return (x,cs)

private def audit (prior now : Frame) (input : ByteArray) (line : String) : ResultOf Nat := do
  let "BALD_PIN" :: _ :: sec :: addr :: len :: align :: claims := line.splitOn " "
    | throw "missing pin observation"
  let i ← num sec
  let files := now.source.regular ++ now.source.archive
  let [(idx,_)] := files.indexed.filter (fun row => row.2.data == input.data)
    | throw "missing or ambiguous pinned input"
  let f ← readInfoAs 8 1 input
  let some hdr := f.sections[i]? | throw "bad pin section"
  let a := number input (number input 40 8 + i*64 + 48) 8
  let id := i + LinkIndex.stride * idx
  let [p] := now.job.parts.filter (fun p => p.block.id == id) | throw "pin is not live"
  let (x,cs) ← predict prior p
  let size := hdr.size
  let seen : Report := ⟨← num addr,← num len,← num align,← claims.mapM claim⟩
  need (acceptPin prior now ⟨x,id,size,a,cs⟩ seen) "pin disagrees with previous or published owner"
  return cs.length

private def reservations (b : ByteArray) (job : Job) (m : Placement.Metadata) : ResultOf (List (Nat × Piece)) := do
  let mut slots := []
  for r in m.replaced do
    for d in r.defs do
      if d.entry == d.body then continue
      let k := key (d.name.toList.map Char.toNat)
      let some win := oracle job.source.input k | throw "unresolved forwarding symbol"
      need (win.value == 0 && target (layout job m) win == d.body &&
        d.room ≥ 5 && Forward.followEntry b d.entry == some (Int.ofNat d.body))
        "wrong forwarding body"
      let some off := Forward.executable b d.entry d.room | throw "unmapped forwarding room"
      slots := (k, Piece.mk ⟨win.sectionId,d.entry,off⟩ d.room) :: slots
  need (decide ((slots.map Prod.fst).Nodup ∧ Safe (fun _ => false) (m.pieces ++ slots.map Prod.snd)))
    "forwarding room overlaps another owner"
  return slots

private def read (dir : System.FilePath) (path : String) (args : List String) : IO Frame := do
  let v ← snapshot dir args
  let cmd ← IO.ofExcept (LinkConfig.parse args)
  let src ← IO.ofExcept (v.inputs cmd)
  let job ← IO.ofExcept src.read
  let b ← IO.FS.readBinFile path
  let m ← IO.ofExcept (Placement.decode v b
    (← IO.FS.readBinFile (dir / "cache")) (← IO.FS.readBinFile (dir / "replace")))
  unless decide (Matches job (layout job m) m) do throw (IO.userError "unexpected pin layout")
  return ⟨src,job,m.pieces,← IO.ofExcept (reservations b job m),m.replaced.flatMap Replacement.defs⟩

def replay : IO Unit := do
  let stdin ← IO.getStdin
  let mut last := none
  let mut total := 0
  let mut claims := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let route :: path :: _ :: root :: args := line.trimAscii.toString.splitOn " " | throw (IO.userError "bad link")
    let dir := System.FilePath.mk root
    let events := (← IO.FS.lines (dir / "pins")).toList
    let captures := (← dir.readDir).toList.filter (·.fileName.startsWith "obs-pin-")
    unless captures.length == events.length do throw (IO.userError "missing pin capture")
    if route == "rejected" then
      unless events.isEmpty do throw (IO.userError "unverified pin on rejection")
      continue
    let now ← read dir path args
    for (k,event) in events.indexed do
      let some old := last | throw (IO.userError "pin without previous output")
      unless route == "replace" && event.startsWith s!"BALD_PIN {k} " do
        throw (IO.userError "unexpected pin sequence")
      let input ← IO.FS.readBinFile (dir / s!"obs-pin-{k}")
      match audit old now input event with
      | .error e => throw (IO.userError s!"{path} {event}: {e}")
      | .ok n => claims := claims + n
      let row := event.splitOn " "
      for pos in [3,4,5,6] do
        let bad := String.intercalate " " (row.set pos (if pos == 6 then "0,0,0,0" else "0"))
        unless (audit old now input bad).toOption.isNone do throw (IO.userError "accepted wrong pin")
      total := total + 1
    last := some now
  unless claims > total && total > 0 do throw (IO.userError "missing multi-label pin")
  IO.println s!"Predicted {total} pinned placements and {claims} definition ranges from prior ownership."

end LinkObjects.Pins

def main : IO Unit := LinkObjects.Pins.replay
