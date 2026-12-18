-- TLS layout and writer contracts checked in verification/aeneas.
import RelrCodec

namespace Relr.Dynamic.TlsLayout.Mir

def limit := 2^64

structure Section where
  flags : Nat
  addr : Nat
  lma : Nat
  offset : Nat
  size : Nat
  align : Nat
  nobits : Bool
  inputs : Bool
  deriving Repr, DecidableEq

structure Acc where
  vaddr : Nat
  paddr : Nat
  offset : Nat
  align : Nat
  fileEnd : Nat
  memEnd : Nat

structure Header where
  vaddr : Nat
  paddr : Nat
  offset : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  deriving Repr, DecidableEq

def chosen (lld : Bool) (s : Section) : Bool :=
  (if ((s.flags &&& 1024) != 0) then (if (s.size != 0) then true else (if lld then s.inputs else false)) else false)

def present (lld : Bool) (s : Section) : Bool :=
  (if (s.size != 0) then (if s.inputs then true else (if s.nobits then true else (if lld then true else (if lld then s.inputs else false)))) else (if lld then s.inputs else false))

def reserves (lld : Bool) (s : Section) : Bool :=
  (if ((s.flags &&& 1024) != 0) then (present lld s) else false)

def initial (s : Section) : Acc := ⟨s.addr, s.lma, s.offset, 1, 0, 0⟩

def advance (a : Acc) (s : Section) : Acc :=
  ⟨if (s.addr < a.vaddr) then s.addr else a.vaddr,
    if (s.addr < a.vaddr) then s.lma else a.paddr,
    if (s.addr < a.vaddr) then s.offset else a.offset,
    (max a.align s.align),
    if s.nobits then a.fileEnd else (max a.fileEnd (s.addr + s.size)),
    (max a.memEnd (s.addr + s.size))⟩

def finish (a : Acc) : Header := ⟨a.vaddr, a.paddr, a.offset, (a.fileEnd - a.vaddr), (a.memEnd - a.vaddr), a.align⟩

def layout (lld : Bool) (xs : List Section) : Option Header :=
  match xs.filter (chosen lld) with
  | [] => none
  | s::ss => some (finish ((s::ss).foldl advance (initial s)))

/-- Script-assigned PT_TLS members retain their original section indices.
Membership is independent of the size and ordinary flag test. -/
def includeAt (lld : Bool) (members : List Nat) (i : Nat) (s : Section) :=
  chosen lld s || members.contains i

def selectedFrom {T : Type} (view : T → Section) (lld : Bool) (members : List Nat) :
    Nat → List T → List T
  | _, [] => []
  | i, s :: ss =>
    let tail := selectedFrom view lld members (i+1) ss
    if includeAt lld members i (view s) then s :: tail else tail

def layoutIn (lld : Bool) (members : List Nat) (xs : List Section) : Option Header :=
  match selectedFrom id lld members 0 xs with
  | [] => none
  | s::ss => some (finish ((s::ss).foldl advance (initial s)))

theorem ordinary (lld : Bool) (xs : List Section) : layoutIn lld [] xs = layout lld xs := by
  have eq (i : Nat) : selectedFrom id lld [] i xs = xs.filter (chosen lld) := by
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih => cases h : chosen lld x <;> simp [selectedFrom, includeAt, List.filter, ih, h]
  unfold layoutIn layout
  rw [eq]

def roundUp (x n : Nat) := (((x + (n - 1)) % limit) &&& ((limit - 1) ^^^ (n - 1)))
def threadPointer (h : Header) := (roundUp (h.vaddr + h.memsz) h.align)

def programHeader (h : Header) : List Nat :=
  octets 4 7 ++
    octets 4 4 ++
    octets 8 h.offset ++
    octets 8 h.vaddr ++
    octets 8 h.paddr ++
    octets 8 h.filesz ++
    octets 8 h.memsz ++
    octets 8 h.align

def includeFile (lo hi : Nat) (s : Section) : Bool :=
  (if s.nobits then false else (if (s.size != 0) then (if ((s.flags &&& 2) != 0) then (if (s.addr ≥ lo) then (s.addr < hi) else false) else false) else false))

def clippedEnd (hi : Nat) (s : Section) := (s.offset + (min s.size (hi - s.addr)))

def scriptSize (lo hi start : Nat) (throughLast : List Section) :=
  ((throughLast.filter (includeFile lo hi)).map (clippedEnd hi)).foldl max start - start

def dtpBase (lld shared executable : Bool) (tp weakBase : Nat) :=
  (if lld then weakBase else (if shared then weakBase else (if executable then tp else weakBase)))

def widths : List Nat := [4, 8, 4, 8]

def tpOff (tlsSymbol addend tp : Nat) := ((((tlsSymbol + addend) % limit) + limit - tp) % limit)
def dtpOff (symbol addend base : Nat) := ((((symbol + addend) % limit) + limit - base) % limit)
def relaxedLld (tlsSymbol addend tp : Nat) := ((((tlsSymbol + limit - tp) % limit) + ((addend + 4) % limit)) % limit)

end Relr.Dynamic.TlsLayout.Mir
