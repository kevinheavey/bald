import LinkReferenceDynamicRuntimePositions
import LinkReferenceDynamicRuntimeFields

/-! Follow the actual x86-64 glibc entry in both executables. A system
startup object may call through the GOT while the reference calls a PLT
entry. Resolve the branch to the versioned request in either case. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open Relr.Dynamic.PltX86 (rip fits disp)
open TlsCompare (initial)

structure Entry where
  start : Nat
  main : Position
  indirect : Bool
  slot : Nat
  index : Nat

def Entry.field (e : Entry) := e.start + Libc.mainPC + (if e.indirect then 2 else 1)

def mains (x : Subject) := x.labels.filter fun a => a.kind == 2 && a.name == ascii "main"

def Entry.Valid (e : Entry) (x : Subject) (o : Image) (rs : List Record) (ref : Bool) :=
  let p := number o.src.bytes 24 8
  let endbr := [0xf3,0x0f,0x1e,0xfa]
  let m := initial o
  (∃ a ∈ x.job.startup.toList, Interpreter o a.1) ∧
  (e.start = p ∨ (e.start = p+4 ∧ Code o rs p 4 ∧ read m p 4 = endbr)) ∧
  Code o rs e.start (Libc.mainPC + (if e.indirect then 7 else 6)) ∧
  read m e.start Libc.prologue.length = Libc.prologue ∧
  e.main.Valid x o rs ref ∧ mains x = [e.main.label] ∧
  Target o (e.start+Libc.prologue.length) e.main.address ∧
  (if e.indirect then peek 2 m (e.start+Libc.mainPC) = 0x15ff else m (e.start+Libc.mainPC) = 0xe8) ∧
  m (e.field+4) = 0xf4 ∧ Branch o rs e.field e.indirect e.slot e.index ∧ Imported o e.index Libc.start

instance (e : Entry) (x o rs ref) : Decidable (e.Valid x o rs ref) := by
  unfold Entry.Valid
  infer_instance

variable {x : Subject} {b : ByteArray}

def inspectEntry (s : Scan x b) (ref : Bool) : Except String {e : Entry // e.Valid x s.obj s.rows ref} := do
  let o := s.obj
  let [f] := mains x
    | throw "expected one sized main"
  let main ← position x o (symbols o) ref f
  let entry := number o.src.bytes 24 8
  let m := initial o
  let p := entry + if peek 4 m entry == 0xfa1e0ff3 then 4 else 0
  let indirect := m (p+Libc.mainPC) == 0xff
  let e : Entry := ⟨p,main,indirect,0,o.raw.findIdx (·.name == Libc.start.name)⟩
  let e := {e with slot := cell o e.field indirect}
  if h : e.Valid x o s.rows ref then return ⟨e,h⟩
  throw "invalid glibc startup or main address"

def Started (s : Scan x b) (ref : Bool) :=
  if x.job.startup.isSome then ∃ e : Entry, e.Valid x s.obj s.rows ref
  else number b 24 8 = 0 ∧ (s.obj.dir.ss.any (·.kind == 3)) = false

def checkEntry (s : Scan x b) (ref : Bool) : Except String (PLift (Started s ref)) := by
  unfold Started
  split
  · exact do
      let ⟨e,h⟩ ← inspectEntry s ref
      return ⟨e,h⟩
  · exact Extended.require _ "unexpected language DSO entry"

end LinkReference.Dynamic.RuntimeCompare
