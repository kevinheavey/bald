import LinkReferenceDynamicRuntimeEntry
import LinkReferenceDynamicTlsCrt

/-! GNU x86-64 startup objects can add one initializer and one
finalizer of their own. Recognize their actual instructions, hook
slots and local control transfers independently of the section table.
These are the only additional callbacks allowed in a comparison. -/
namespace LinkReference.Dynamic.RuntimeCompare.Crt
open Relr.Elf
open Relr.Dynamic.Runtime (Record)
open Relr.Dynamic.PltX86 (rip)
open Relr.Store (read)
open TlsCompare (initial)

structure View where
  obj : Relr.Dynamic.Mixed.Image
  rows : List Record

def view {x : Subject} {b : ByteArray} (s : Scan x b) : View := ⟨s.obj,s.rows⟩

def skip (s : View) (p : Nat) :=
  if peek 4 (initial s.obj) p == 0xfa1e0ff3 then p+4 else p

def bytesAt (s : View) (p : Nat) (bs : List Nat) :=
  read (initial s.obj) p bs.length == bs

def hook (s : View) (name : String) (p : Nat) :=
  let i := s.obj.raw.findIdx (·.name == ascii name)
  s.obj.raw[i]?.any (TlsCrt.hook s.obj i) &&
    s.rows.contains ⟨p,6,i,0,false⟩

/-- The optional gmon call and the two stack adjustments in crti.o
and crtn.o. Some distributions include the CET landing instruction. -/
def init (s : View) (p : Nat) :=
  let q := skip s p
  decide (Code s.obj s.rows p (q-p+23)) &&
    bytesAt s q [0x48,0x83,0xec,8,0x48,0x8b,5] &&
    hook s "__gmon_start__" (dest s.obj (q+7)) &&
    bytesAt s (q+11) [0x48,0x85,0xc0,0x74,2,0xff,0xd0,0x48,0x83,0xc4,8,0xc3]

def fini (s : View) (p : Nat) :=
  let q := skip s p
  decide (Code s.obj s.rows p (q-p+9)) &&
    bytesAt s q [0x48,0x83,0xec,8,0x48,0x83,0xc4,8,0xc3]

def direct (s : View) :=
  match s.obj.dir.ts.lookup 12, s.obj.dir.ts.lookup 13 with
  | none, none => true
  | some a, some z => init s a && fini s z
  | _, _ => false

/-- In a link without transaction clones both address computations
point to the same boundary. The condition skips the optional call. -/
def clones (s : View) (p : Nat) (register : Bool) :=
  let last := if register then 56 else 40
  decide (Code s.obj s.rows p (last+1)) &&
    bytesAt s p [0x48,0x8d,0x3d] &&
    bytesAt s (p+7) [0x48,0x8d,if register then 0x35 else 5] &&
    dest s.obj (p+3) == dest s.obj (p+10) &&
    bytesAt s (p+last) [0xc3] &&
    if register then
      bytesAt s (p+14) [0x48,0x29,0xfe,0x48,0x89,0xf0,0x48,0xc1,0xee,0x3f,
        0x48,0xc1,0xf8,3,0x48,1,0xc6,0x48,0xd1,0xfe,0x74,0x14,0x48,0x8b,5] &&
      hook s "_ITM_registerTMCloneTable" (dest s.obj (p+39)) &&
      bytesAt s (p+43) [0x48,0x85,0xc0,0x74,8,0xff,0xe0]
    else
      bytesAt s (p+14) [0x48,0x39,0xf8,0x74,0x15,0x48,0x8b,5] &&
      hook s "_ITM_deregisterTMCloneTable" (dest s.obj (p+22)) &&
      bytesAt s (p+26) [0x48,0x85,0xc0,0x74,9,0xff,0xe0]

def frameDummy (s : View) (p : Nat) :=
  let q := skip s p
  bytesAt s q [0xe9] &&
    clones s (dest s.obj (q+1)) true

def finalizer (s : View) (guard stub : Nat) :=
  let p := skip s stub
  let q := if initial s.obj p == 0xf2 then p+1 else p
  let target := dest s.obj (q+2)
  let i := s.obj.raw.findIdx (·.name == TlsCrt.finalize)
  hook s "__cxa_finalize" guard && decide (Code s.obj s.rows stub (q-stub+6)) &&
    bytesAt s q [0xff,0x25] && (target == guard || s.rows.contains ⟨target,7,i,0,true⟩)

/-- The guard and the store must name the same completion byte.
Check both calls and the self-reference passed to __cxa_finalize. -/
def destructors (s : View) (p : Nat) :=
  let q := skip s p
  let m := initial s.obj
  let flag := rip (q+7) (peek 4 m (q+2))
  let guard := rip (q+18) (peek 4 m (q+13))
  let handle := dest s.obj (q+26)
  bytesAt s q [0x80,0x3d] && bytesAt s (q+6) [0,0x75,0x2b,0x55,0x48,0x83,0x3d] &&
    bytesAt s (q+17) [0,0x48,0x89,0xe5,0x74,0x0c,0x48,0x8b,0x3d] &&
    s.rows.contains ⟨handle,8,0,handle,false⟩ &&
    bytesAt s (q+30) [0xe8] && finalizer s guard (dest s.obj (q+31)) &&
    bytesAt s (q+35) [0xe8] && clones s (dest s.obj (q+36)) false &&
    bytesAt s (q+40) [0xc6,5] && rip (q+47) (peek 4 m (q+42)) == flag &&
    Relr.Dynamic.Runtime.permission s.obj flag 1 1 && m flag == 0 &&
    decide (Stable s.obj s.rows flag 1) &&
    bytesAt s (q+46) [1,0x5d,0xc3] && bytesAt s (q+52) [0xc3]

def extent (s : View) (k : LinkArrays.Family) (p : Nat) :=
  skip s p - p + (if k == .init then 5 else 53)

def supplemental (s : View) (k : LinkArrays.Family) (p : Nat) :=
  decide (Code s.obj s.rows p (extent s k p)) && match k with
  | .preinit => false
  | .init => frameDummy s p
  | .fini => destructors s p

end LinkReference.Dynamic.RuntimeCompare.Crt
