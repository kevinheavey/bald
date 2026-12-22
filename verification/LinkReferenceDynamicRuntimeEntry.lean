import LinkReferenceDynamicRuntimePositions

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

def dest (o : Image) (p : Nat) := rip (p+4) (peek 4 (initial o) p)

/-- Instructions can have an immediate after disp32. Frame records
use the field address for pcrel and the header base for datarel. -/
def Relative (m : File) (field base target : Nat) :=
  fits target base ∧ peek 4 m field = disp target base

instance (m p q v) : Decidable (Relative m p q v) := by unfold Relative fits; infer_instance

def Target (o : Image) (p v : Nat) :=
  Relative (initial o) p (p+4) v

instance (o p v) : Decidable (Target o p v) := by unfold Target; infer_instance

def Imported (o : Image) (i : Nat) (a : Import) :=
  0 < i ∧ a.provider ∈ o.dir.needed ∧ o.raw[i]? = some ⟨a.name,0x10+a.kind,0,0,0⟩ ∧
  o.ver.entries[i]? = some (a.version.map fun v => ⟨v,false,some a.provider⟩)

instance (o i a) : Decidable (Imported o i a) := by unfold Imported; infer_instance

def cell (o : Image) (p : Nat) (indirect : Bool) :=
  let q := dest o p
  if indirect then q else dest o (q+2)

def Branch (o : Image) (rs : List Record) (p : Nat) (indirect : Bool) (slot i : Nat) :=
  Code o rs p 4 ∧
  if indirect then
    Target o p slot ∧ Record.mk slot 6 i 0 false ∈ rs
  else
    let q := dest o p
    Target o p q ∧ Code o rs q 6 ∧ peek 2 (initial o) q = 0x25ff ∧
    Target o (q+2) slot ∧ (Record.mk slot 7 i 0 true ∈ rs ∨ Record.mk slot 6 i 0 false ∈ rs)

instance (o rs p indirect slot i) : Decidable (Branch o rs p indirect slot i) := by
  unfold Branch
  infer_instance

def Interpreter (o : Image) (loader : Name) :=
  ∃ h ∈ o.dir.ss, o.dir.ss.filter (·.kind == 3) = [h] ∧
    h.filesz = loader.length+1 ∧ h.offset+h.filesz ≤ o.src.bytes.size ∧
    read (bytes o.src.bytes) h.offset h.filesz = loader ++ [0]

instance (o loader) : Decidable (Interpreter o loader) := by unfold Interpreter; infer_instance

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

structure Pair (x : Subject) (b : ByteArray) where
  reference : ByteArray
  linked : x.link = .ok reference
  left : Scan x reference
  right : Scan x b
  leanStart : Started left true
  otherStart : Started right false

def pair (x : Subject) (b : ByteArray) : Except String (Pair x b) := do
  let ⟨ref,h⟩ ← Extended.witness x.link
  let l ← scan x ref
  let r ← scan x b
  let ⟨hl⟩ ← checkEntry l true
  let ⟨hr⟩ ← checkEntry r false
  return ⟨ref,h,l,r,hl,hr⟩

end LinkReference.Dynamic.RuntimeCompare
