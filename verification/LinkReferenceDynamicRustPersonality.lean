import LinkReferenceDynamicRuntimeTables

/-! The Rust 1.100 DWARF personality on x86-64 Linux. PC offsets
refer to instructions inside a call. If libgcc supplies the return
address instead, the caller must first subtract one. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality
open Exceptions (Table)
open Relr.Elf (bytes)

inductive Action where
  | terminate
  | propagate
  | cleanup (pad : Nat)
  | handler (pad : Nat)
  | filter (pad : Nat)
  deriving DecidableEq, Repr

inductive Phase where
  | search
  | cleanup
  | forced
  deriving DecidableEq, Repr

inductive Reply where
  | fatalSearch
  | fatalCleanup
  | resume
  | found
  | install (pad : Nat)
  deriving DecidableEq, Repr

/-- In the supported Rust LSDA subset both SLEBs occupy one byte.
A nonzero successor makes the combined action a catch, even when
the first filter by itself would mean cleanup or filter. -/
def record (b : ByteArray) (atByte pad : Nat) : Action :=
  if bytes b (atByte+1) ≠ 0 then .handler pad
  else if bytes b atByte = 0 then .cleanup pad
  else if bytes b atByte < 64 then .handler pad
  else .filter pad

def atSite (b : ByteArray) (t : Table) (c : Exceptions.CallSite) : Action :=
  if c.pad = 0 then .propagate
  else if c.action = 0 then .cleanup c.pad
  else record b (t.start+c.action-1) c.pad

def inspect (b : ByteArray) (t : Table) (off : Nat) : Action :=
  match select t off with
  | none => .terminate
  | some c => atSite b t c

def respond : Phase → Action → Reply
  | .search, .terminate => .fatalSearch
  | _, .terminate => .fatalCleanup
  | _, .propagate => .resume
  | .search, .cleanup _ => .resume
  | .search, .handler _ | .search, .filter _ => .found
  | .forced, .filter _ => .resume
  | _, .cleanup pad | _, .handler pad | _, .filter pad => .install pad

def run (a : Source) (data : List Nat) (off : Nat) (phase : Phase) : Option Reply := do
  guard (a.language.rustStd && off < a.body.row.span.size)
  let t ← (a.decode data).toOption
  return respond phase (inspect (array data) t off)

end LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality
