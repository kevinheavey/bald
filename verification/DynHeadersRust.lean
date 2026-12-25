-- Program header and allocation contract checked by Aeneas.
import DynPlaceMir

namespace Relr.Dynamic.Headers
open Place

def ehdr (small : Bool) : Nat := if small then 52 else 64
def phdr (small : Bool) : Nat := if small then 32 else 56
def shdr (small : Bool) : Nat := if small then 40 else 64
def sym (small : Bool) : Nat := if small then 16 else 24
def room (size : Nat) := size / 2 + max 4096 (min size 65536)

structure Features where
  lld : Bool
  normal : Bool := true
  nmagic : Bool := false
  headerless : Bool := false
  interp : Bool := false
  dynamic : Bool := false
  tls : Bool := false
  notes : Nat := 0
  property : Bool := false
  stack : Bool := false
  sframe : Bool := false
  eh_frame : Bool := false
  exidx : Bool := false
  riscv : Nat := 0
  mbind : List Nat := []
  relro : Bool := false
  pgste : Bool := false
  nobtcfi : Bool := false
  wxneeded : Bool := false
  spare : Nat := 0
  deriving Repr

def bit (b : Bool) := if b then 1 else 0
def opt (b : Bool) (tag : Nat) := List.replicate (bit b) tag

def interpreter (f : Features) :=
  f.interp && !(f.lld && (f.headerless || f.nmagic))

def advertise (f : Features) :=
  if f.lld && (f.headerless || f.nmagic) then false
  else interpreter f || (f.lld && f.normal && !f.headerless)

def initial (f : Features) :=
  opt (advertise f) 6 ++ opt (interpreter f) 3

def beforeTls (f : Features) (n : Nat) := initial f ++
  -- LLD writes PT_TLS first. uClibc-ng's loader needs PT_DYNAMIC before it.
  if f.lld then List.replicate n 1 ++ opt f.dynamic 2
  else List.replicate f.riscv 1879048195 ++ List.replicate n 1 ++ opt f.dynamic 2 ++ List.replicate f.notes 4

def afterTls (f : Features) :=
  (if f.lld then opt f.relro 1685382482 ++ opt f.eh_frame 1685382480 ++ opt f.sframe 1685382484 ++ opt f.stack 1685382481 ++ opt f.nobtcfi 1705237480 ++ opt f.wxneeded 1705237479 ++ opt f.property 1685382483 ++ List.replicate f.notes 4 ++ opt f.exidx 1879048193 ++ List.replicate f.riscv 1879048195
   else opt f.property 1685382483 ++ opt f.eh_frame 1685382480 ++ opt f.sframe 1685382484 ++ opt f.exidx 1879048193 ++ opt f.stack 1685382481 ++ opt f.nobtcfi 1705237480 ++ opt f.wxneeded 1705237479 ++ f.mbind ++ opt f.relro 1685382482) ++ opt f.pgste 1879048192

def ordered (f : Features) (n : Nat) :=
  beforeTls f n ++ opt f.tls 7 ++ afterTls f ++ List.replicate f.spare 0

def count (f : Features) (n : Nat) :=
  f.mbind.length + bit f.stack + bit f.pgste + bit f.nobtcfi + bit f.wxneeded +
  f.riscv + bit f.tls + bit f.eh_frame + f.notes + bit f.property +
  bit f.sframe + bit f.relro + bit f.exidx + bit f.dynamic + bit (interpreter f) + bit (advertise f) + f.spare + n

def reserve (small : Bool) (num : Nat) := ehdr small + num * phdr small

def symStart (endPos : Nat) := Mir.up endPos 8
def namesStart (strEnd symbols : Nat) (ext : Bool) :=
  if ext then Mir.up strEnd 4 + symbols * 4 else strEnd
def shStart (names bytes : Nat) := Mir.up (names + bytes) 8
def sectionCount (n : Nat) (tabs ext : Bool) :=
  n + (if tabs then 4 else 2) + bit ext

end Relr.Dynamic.Headers
