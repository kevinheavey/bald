-- Successful write specification. aeneas/VersionTables.lean proves that the shipped writers produce the bytes that `DynWriter` lists.
import RelrCodec

namespace Relr.Dynamic.Writer

structure Aux where
  hash : Nat
  flags : Nat
  index : Nat
  name : Nat

structure VerNeed where
  file : Nat
  auxes : List Aux

structure VerDef where
  ndx : Nat
  flags : Nat
  hash : Nat
  name : Nat
  parents : List Nat

structure Copy where
  start : Nat
  stop : Nat
  bytes : List Nat

namespace Mir

def symRequired (n : Nat) := n * 2
def needRequired (v : VerNeed) := v.auxes.length * 16 + 16
def defRequired (v : VerDef) := 28 + v.parents.length * 8
def count (v : VerDef) := v.parents.length + 1
def defSize (v : VerDef) := 20 + count v * 8

def need (v : VerNeed) (last : Bool) :=
    octets 2 1 ++
    octets 2 v.auxes.length ++
    octets 4 v.file ++
    octets 4 16 ++
    octets 4 (if last then 0 else 16 + v.auxes.length * 16)

def aux (v : Aux) (last : Bool) :=
    octets 4 v.hash ++
    octets 2 v.flags ++
    octets 2 v.index ++
    octets 4 v.name ++
    octets 4 (if last then 0 else 16)

def header (v : VerDef) (last : Bool) :=
    octets 2 1 ++
    octets 2 v.flags ++
    octets 2 v.ndx ++
    octets 2 (count v) ++
    octets 4 v.hash ++
    octets 4 20 ++
    octets 4 (if last then 0 else defSize v)

def own (v : VerDef) :=
    octets 4 v.name ++
    octets 4 (if v.parents.isEmpty then 0 else 8)

def parent (name : Nat) (last : Bool) :=
    octets 4 name ++
    octets 4 (if last then 0 else 8)

def syms (base i : Nat) : List Nat → List Copy
  | [] => []
  | x :: xs =>
    let p := base + i * 2
    ⟨p, p+2, octets 2 x⟩ :: syms base (i+1) xs

def auxes (p : Nat) : List Aux → List Copy
  | [] => []
  | a :: rest => ⟨p, p+16, aux a rest.isEmpty⟩ :: auxes (p+16) rest

def needs (p : Nat) : List VerNeed → List Copy
  | [] => []
  | v :: vs =>
    let start := p+16
    ⟨p, p+16, need v vs.isEmpty⟩ ::
      (auxes start v.auxes ++ needs (start + v.auxes.length*16) vs)

def parents (p i : Nat) : List Nat → List Copy
  | [] => []
  | n :: ns =>
    let pos := p+28+i*8
    ⟨pos, pos+8, parent n ns.isEmpty⟩ :: parents p (i+1) ns

def defs (p : Nat) : List VerDef → List Copy
  | [] => []
  | v :: vs =>
    ⟨p, p+20, header v vs.isEmpty⟩ :: ⟨p+20, p+28, own v⟩ ::
      (parents p 0 v.parents ++ defs (p + defSize v) vs)

end Mir
end Relr.Dynamic.Writer
