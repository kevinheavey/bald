-- Writer decisions checked in verification/aeneas/control/Flow.lean.
import DynEmitMir

namespace Relr.Dynamic.Flow
open Emit

inductive Kind where
  | addr | addrAt | tp | tpAt | gd | ld | desc | dtp | dtpAt
  deriving DecidableEq

structure Entry where
  kind : Kind
  slot : Nat
  globalTarget : Bool
  flags : Nat
  sym : Nat
  value : Nat
  addend : Nat
  addends : Bool
  found : Bool

structure Cfg where
  got : Nat
  base : Nat
  plt : Bool
  loader : Bool
  shared : Bool
  lld : Bool
  lazyDesc : Bool

inductive Path where
  | skip | ordinary | fast | sizeError | offsetError | boundsError
  deriving DecidableEq

structure Trace where
  rows : List Request
  failed : Bool

def done : Trace := ⟨[], false⟩
def missing : Trace := ⟨[], true⟩
def put (x : Request) (t : Trace) : Trace := ⟨x :: t.rows, t.failed⟩

structure Offer where
  entry : Entry
  addressIndex : Bool
  inBounds : Bool
  occupied : Bool
  vacant : Bool

inductive Insert where
  | dense | sparse | duplicate
  deriving DecidableEq

structure Primary where
  address : Nat
  sym : Nat
  duplicate : Bool

structure Alias (ps : List Primary) where
  index : Fin ps.length
  sym : Nat
  copyRecord : Bool

inductive Call where
  | imports | tls | fail
  deriving DecidableEq

inductive ImportAction where
  | emit | skip | error
  deriving DecidableEq

namespace CfgMir

def symbol (e : Entry) : Bool :=
  (if !e.globalTarget then false else ((e.flags &&& 1) != 0))

def own (c : Cfg) : Bool :=
  (if c.shared then true else (if c.lld then false else true))

def bound (e : Entry) : Bool :=
  (if !e.globalTarget then false else (if (e.flags &&& 1) != 0 then true else false))

def spanSlot (e : Entry) (first i : Nat) : Bool :=
  (if e.kind == .tp then (if bound e then (e.slot == (first + i*8) % 2^64) else false) else false)

def span (word : Nat) (xs : List Entry) : Bool :=
  (if word != 8 then false else (if xs.isEmpty || !(((List.range xs.length).zip xs).all fun p => spanSlot p.2 (xs.headD p.2).slot p.1) then false else true))

def indexed (fixed present empty : Bool) (mode : Nat) : Bool :=
  match mode with
  | 0 => (if fixed then (if present then empty else false) else false)
  | 1 => (if fixed then (if present then empty else false) else false)
  | _ => false

def value (globalTarget : Bool) (globalValue localValue : Nat) : Nat :=
  (if !globalTarget then localValue else globalValue)

def insert (mode : Nat) (o : Offer) : Insert :=
  match o.entry.kind with
  | .addr => (if o.addressIndex then (if o.occupied then .duplicate else .dense) else (if o.vacant then .sparse else .duplicate))
  | .addrAt => (if false then (if o.occupied then .duplicate else .dense) else (if o.vacant then .sparse else .duplicate))
  | .tp => (if (if !o.entry.globalTarget then false else (if mode == 2 then o.inBounds else false)) then (if o.occupied then .duplicate else .dense) else (if o.vacant then .sparse else .duplicate))
  | .tpAt => (if false then (if o.occupied then .duplicate else .dense) else (if o.vacant then .sparse else .duplicate))
  | .gd => (if false then (if o.occupied then .duplicate else .dense) else (if o.vacant then .sparse else .duplicate))
  | .ld => (if false then (if o.occupied then .duplicate else .dense) else (if o.vacant then .sparse else .duplicate))
  | .desc => (if false then (if o.occupied then .duplicate else .dense) else (if o.vacant then .sparse else .duplicate))
  | .dtp => (if false then (if o.occupied then .duplicate else .dense) else (if o.vacant then .sparse else .duplicate))
  | .dtpAt => (if false then (if o.occupied then .duplicate else .dense) else (if o.vacant then .sparse else .duplicate))

def route (c : Cfg) (onlyAddr : Bool) (word p cap : Nat) (xs : List Entry) : Path :=
  (if onlyAddr then .skip else (if c.plt then .ordinary else (if xs.length ≥ 64 then (if span word xs then (if xs.length*24 ≥ 2^64 then .sizeError else (if p + xs.length*24 ≥ 2^64 then .offsetError else (if p + xs.length*24 > cap then .boundsError else .fast))) else .ordinary) else .ordinary)))

def slot (c : Cfg) (e : Entry) : Trace :=
  match e.kind with
  | .addr => done
  | .addrAt => done
  | .tp => (if c.plt then done else (if !true then missing else (if symbol e then put (.tp c.got e.slot e.sym 0) (done) else (if c.shared then put (.tpLocal c.got e.slot e.value c.base 0) (done) else done))))
  | .tpAt => (if c.plt then done else (if !(if !e.addends then false else e.found) then missing else (if symbol e then put (.tp c.got e.slot e.sym e.addend) (done) else (if c.shared then put (.tpLocal c.got e.slot e.value c.base e.addend) (done) else done))))
  | .gd => (if c.plt then done else (if symbol e then put (.moduleId c.got e.slot e.sym) (put (.moduleOff c.got e.slot e.sym) (done)) else (if c.loader then (if own c then put (.own c.got e.slot) (done) else done) else done)))
  | .ld => (if c.plt then done else (if c.loader then (if own c then put (.ld c.got e.slot) (done) else done) else done))
  | .desc => (if c.plt then (if symbol e then put (.desc c.got e.slot e.sym) (done) else put (.descLocal c.got e.slot e.value c.base) (done)) else (if c.lazyDesc then done else (if symbol e then put (.desc c.got e.slot e.sym) (done) else put (.descLocal c.got e.slot e.value c.base) (done))))
  | .dtp => (if c.plt then done else (if !true then missing else (if symbol e then put (.dtp c.got e.slot e.sym 0) (done) else done)))
  | .dtpAt => (if c.plt then done else (if !(if !e.addends then false else e.found) then missing else (if symbol e then put (.dtp c.got e.slot e.sym e.addend) (done) else done)))

def nextOffset (p cap : Nat) : Option Nat :=
  if 2^64 ≤ p+24 then none else if p+24 ≤ cap then some (p+24) else none

def dispatch (sec nobits inputOnly importError tlsError : Bool) : List Call :=
  (if sec then (if nobits then [] else (if inputOnly then [] else .imports :: ((if importError then [.fail] else .tls :: ((if tlsError then [.fail] else [])))))) else [])

def pltStart (sec nobits : Bool) (offset count : Nat) : Option Nat :=
  (if sec && !nobits then (some (offset + count*24)) else none)

def importAction (present addends auth : Bool) : ImportAction :=
  (if present then .emit else (if addends then .skip else (if auth then .skip else .error)))

def importAt (atSlot found globalTarget member : Bool) : Bool :=
  (if atSlot then (if found then (if !globalTarget then false else (if member then true else false)) else false) else false)

def glob (got slot sym add : Nat) : List Nat :=
  [(got + slot), ((sym <<< 32) ||| 6), add]

def dynamicIndex (id : Nat) (bias symbol : Option Nat) : Option Nat :=
  (if id == 2^32-2 then (if bias.isNone then none else bias) else (if id == 2^32-1 then (some 0) else (if symbol.isNone then none else symbol)))

def symbolic (site sym kind add : Nat) : List Nat :=
  [site, ((sym <<< 32) ||| kind), add]

def primary (p : Primary) : List Request :=
  if !p.duplicate then [.copy p.address p.sym] else []

def aliasRow (ps : List Primary) (a : Alias ps) : List Request :=
  if a.copyRecord then [.copy (ps.get a.index).address a.sym] else []

def iplt (sec empty sections inDyn standalone nobits : Bool) : Bool :=
  (if sec then (if empty then false else (if sections then (if inDyn then false else (if standalone then false else (if nobits then false else true))) else false)) else false)

def dyn (empty sections inDyn : Bool) : Bool :=
  (if empty then false else (if sections && inDyn then true else false))

def plt (ibt marked : Bool) (got i sym base : Nat) : Request :=
  if ibt then (if marked then .ibtMarked got i sym base else .ibt got i sym)
  else (if marked then .jumpMarked got i sym base else .jump got i sym)

def hooks (h : Hooks) : List Nat :=
  (if h.init.isSome then 12 :: ([]) else []) ++
  (if h.fini.isSome then 13 :: ([]) else []) ++
  (if h.pre.isSome then 32 :: (33 :: ([])) else []) ++
  (if h.ctors.isSome then 25 :: (27 :: ([])) else []) ++
  (if h.dtors.isSome then 26 :: (28 :: ([])) else [])

end CfgMir
end Relr.Dynamic.Flow
