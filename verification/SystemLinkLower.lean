import SystemLinkLive
import LinkTlsForms

/-! Code changes that a program without a loader depends on. They come
before the scan, so that the plan only sees the relocations which remain.

`_start` finds `main` and the C library through the GOT, before anything
has relocated it. A GOT access to a symbol of the image therefore
becomes a direct one.

The program owns every thread-local variable, and its startup code
cannot process TLS relocations. Each access becomes local-exec. The
instruction forms and their proofs are shared with `LinkTlsLower`. -/
namespace SystemLink.Lower
open LinkReference.TlsLower

/-- A replacement for the code at `start` and for its relocations. -/
structure Change where
  start : Nat
  code : List Nat
  relocs : List Reloc

/-- What the rewriting needs to know about a symbol of the object. -/
structure Target where
  name : String
  /-- The definition moves together with the code. -/
  near : Bool

variable (c : Contribution)

def before (p n : Nat) : List Nat :=
  if n ≤ p then ((c.data.extract (p-n) p).toList).map UInt8.toNat else []
def after (p n : Nat) : List Nat := ((c.data.extract p (p+n)).toList).map UInt8.toNat

/-- A TPOFF32 field at the position that the form gives. -/
def Change.of (f : Form) (r : Reloc) (base : Bool) : Change :=
  let start := r.offset-f.back
  ⟨start,f.code,match f.imm with
    | some i => if base then [] else [{offset := start+i, code := 23, symbol := r.symbol, addend := 0}]
    | none => []⟩

/-- An access and the call to `__tls_get_addr` in the next relocation. -/
def pair (target : Nat → Target) (r s : Reloc) : Option Change := do
  guard (r.addend == -4)
  let next := after c (r.offset+4) 15
  let (f,callee) ← match r.code with
    | 19 => (gdForm (before c r.offset 4) next).or (gdForm (before c r.offset 3) next)
    | 20 => ldForm (before c r.offset 3) next
    | _ => none
  guard (s.offset == r.offset+callee.delta && callee.codes.contains s.code &&
    (s.addend % 2^64).toNat == callee.addend && (target s.symbol).name == "__tls_get_addr")
  return .of f r false

/-- A byte that can change the meaning of the next instruction. At an
ambiguous boundary the GOT access stays. -/
def prefixed (p : Nat) : Bool := (before c p 1).any fun b =>
  (0x40 ≤ b && b ≤ 0x4f) || [0x26,0x2e,0x36,0x3e,0x64,0x65,0x66,0x67,0xf0,0xf2,0xf3].contains b

/-- A load through the GOT becomes LEA, and an indirect call or jump a
direct one. The operand and the next instruction stay in place. -/
def direct (r : Reloc) : Option Change := do
  match r.code, before c r.offset 3, before c r.offset 2 with
  | 42, [rex,0x8b,m], _ =>
    guard ((rex == 0x48 || rex == 0x4c) && m &&& 0xc7 == 5 && !prefixed c (r.offset-3))
    return ⟨r.offset-2,[0x8d],[{r with code := 2}]⟩
  | 41, _, [0xff,0x15] =>
    guard (!prefixed c (r.offset-2))
    return ⟨r.offset-2,[0x67,0xe8],[{r with code := 4}]⟩
  | 41, _, [0xff,0x25] =>
    guard (!prefixed c (r.offset-2))
    return ⟨r.offset-2,[0x67,0xe9],[{r with code := 4}]⟩
  | _, _, _ => none

/-- Offsets in code follow a module base that is now the thread pointer. -/
def single (target : Nat → Target) (r : Reloc) : Option Change := do
  match r.code with
  | 21 => return ⟨r.offset,[],[{r with code := 23}]⟩
  | 17 => return ⟨r.offset,[],[{r with code := 18}]⟩
  | 35 =>
    guard (after c r.offset 2 == [0xff,0x10])
    return ⟨r.offset,[0x66,0x90],[]⟩
  | code =>
    guard (r.addend == -4)
    if (target r.symbol).near then
      if let some x := direct c r then return x
    let f ← match code with
      | 22 => ieForm (before c r.offset 3)
      | 34 => descForm (before c r.offset 3)
      | 44 => apxForm 0x8b (before c r.offset 4)
      | 45 => apxForm 0x8d (before c r.offset 4)
      | 50 => evexForm (before c r.offset 6)
      | _ => none
    return .of f r ((target r.symbol).name == moduleBase)

/-- Codes that need a loader, or a module base that has been rewritten.
Other accesses in an unknown form can still read a GOT entry. -/
def needed (code : Nat) : Bool := [20,34,35,45,48,51].contains code

def step (target : Nat → Target) : List Reloc → List Change → Array Reloc →
    Result (List Change × Array Reloc)
  | [], cs, out => .ok (cs,out)
  | r::rest, cs, out =>
    let one := fun (_ : Unit) => match single c target r with
      | some x => step target rest (x::cs) (out ++ x.relocs.toArray)
      | none =>
        if needed r.code then .error s!"unrecognized TLS instruction sequence for relocation type {r.code} in {c.name}"
        else step target rest cs (out.push r)
    match rest with
    | s::tail => match pair c target r s with
      | some x => step target tail (x::cs) (out ++ x.relocs.toArray)
      | none => one ()
    | [] => one ()

def patch (data : ByteArray) (x : Change) : ByteArray :=
  x.code.zipIdx.foldl (fun d (v,i) => d.set! (x.start+i) (UInt8.ofNat v)) data

/-- No two replacements share a byte, and all lie in the section. -/
def separate (size : Nat) (cs : List Change) : Bool :=
  let order := cs.mergeSort fun x y => x.start ≤ y.start
  order.all (fun x => x.start+x.code.length ≤ size) &&
    (order.zip (order.drop 1)).all fun (x,y) => x.start+x.code.length ≤ y.start

/-- Only code has instructions to rewrite. Offsets in data keep their
distance from the start of the template. -/
def run (target : Nat → Target) : Result Contribution :=
  if !(c.code && c.relocs.any fun r => codes.contains r.code) then .ok c else do
    let (cs,relocs) ← step c target c.relocs.toList [] #[]
    require (separate c.data.size cs) s!"overlapping TLS instructions in {c.name}"
    return {c with data := cs.foldl patch c.data, relocs}
where
  codes : List Nat := [17,19,20,21,22,34,35,41,42,44,45,48,50,51]

/-- Do without the calls of `__tls_get_addr` in a program that a loader starts. A variable of the program has a fixed distance
from the thread pointer, and that of another module (`foreign`) is in the GOT. Offsets then count from the thread pointer. -/
def shed (target : Nat → Target) (foreign : Nat → Bool) : List Reloc → List Change → Array Reloc → Result (List Change × Array Reloc)
  | r::s::rest, cs, out => match pair c target r s with
    | some x =>
      let x := if foreign r.symbol then
        -- mov %fs:0,%rax and add x@gottpoff(%rip),%rax
        {x with code := loadTP ++ [0x48,0x03,0x05,0,0,0,0] ++ x.code.drop 16
                relocs := [{offset := x.start+12, code := 22, symbol := r.symbol, addend := -4}]} else x
      shed target foreign rest (x::cs) (out ++ x.relocs.toArray)
    | none => shed target foreign (s::rest) cs (out.push (moved r))
  | [r], cs, out => .ok (cs,out.push (moved r))
  | [], cs, out => .ok (cs,out)
where
  local_ : Bool := c.relocs.any (·.code == 20)
  moved (r : Reloc) : Reloc :=
    if local_ && r.code == 21 then {r with code := 23} else if local_ && r.code == 17 then {r with code := 18} else r

def runShed (target : Nat → Target) (foreign : Nat → Bool) : Result Contribution :=
  if !(c.code && c.relocs.any fun r => r.code == 19 || r.code == 20) then .ok c else do
    let (cs,relocs) ← shed c target foreign c.relocs.toList [] #[]
    require (relocs.all (·.code != 20)) s!"unrecognized TLS instruction sequence for relocation type 20 in {c.name}"
    require (separate c.data.size cs) s!"overlapping TLS instructions in {c.name}"
    return {c with data := cs.foldl patch c.data, relocs}

end SystemLink.Lower
