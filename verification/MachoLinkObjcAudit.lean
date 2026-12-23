import MachoLinkOutput

/-! Find what `MachoLinkObjc` added in the finished bytes. -/
namespace MachoLink
open CoreLink

namespace Objc

/-- Where a selector stub goes once it has the selector. -/
inductive Jump where
  /-- To the address in a cell. -/
  | cell (address : Nat)
  | code (address : Nat)
  deriving DecidableEq, Repr

def Jump.cell? : Jump → Option Nat
  | .cell a => some a
  | .code _ => none

/-- What the machine code of a stub at an address and a file position does: it loads the
register of a call's second argument, x1 or %rsi, from the first address and jumps. -/
def dispatch (b : ByteArray) (arch : Arch) (address p : Nat) : Option (Nat × Jump) :=
  let word := fun i => Relr.Elf.number b (p+4*i) 4
  let page := fun i => (address+4*i)/4096*4096+4096*extend 21 (4*Image.bits (word i) 5 19+Image.bits (word i) 29 2)
  -- movq reference(%rip), %rsi; jmpq *cell(%rip)
  if arch = .x64 then
    let near := fun k => ((address+k+4 : Nat)+extend 32 (Relr.Elf.number b (p+k) 4)).toNat
    if p+13 ≤ b.size ∧ Relr.Elf.number b p 3 = 0x358b48 ∧ Relr.Elf.number b (p+7) 2 = 0x25ff then
      some (near 3,.cell (near 9)) else none
  -- adrp x1, reference; ldr x1, [x1, reference]
  else if p+12 ≤ b.size ∧ word 0 &&& 0x9f00001f = 0x90000001 ∧ word 1 &&& 0xffc003ff = 0xf9400021 then
    let reference := (page 0+8*Image.bits (word 1) 10 12).toNat
    -- b code
    if word 2 &&& 0xfc000000 = 0x14000000 then
      some (reference,.code (((address+8 : Nat) : Int)+4*extend 26 (Image.bits (word 2) 0 26)).toNat)
    -- adrp x16, page; then ldr x16, [x16, cell] or add x16, x16, code; br x16
    else if p+20 ≤ b.size ∧ word 2 &&& 0x9f00001f = 0x90000010 ∧ word 4 = 0xd61f0200 then
      let low := Image.bits (word 3) 10 12
      if word 3 &&& 0xffc003ff = 0xf9400210 then some (reference,.cell (page 2+8*low).toNat)
      else if word 3 &&& 0xffc003ff = 0x91000210 then some (reference,.code (page 2+low).toNat)
      else none
    else none
  else none

end Objc

namespace Output
variable (x : Output)

/-- The address that a symbol has in the image itself. -/
def address (r : Referent) : Option Nat :=
  match (x.resolve r).map Reloc.Resolved.home with
  | some (.image a) => some a.toNat
  | _ => none

/-- A selector whose stub is in the image, with the addresses of the stub, the
reference that it loads and the selector's name. -/
structure Message where
  selector : String
  stub : Nat
  reference : Nat
  text : Nat
  deriving Repr, Inhabited

/-- One for each stub that something needs. There is none at all if a stub misses a part. -/
def messages : Option (List Message) :=
  match x.job.resolved.made with
  | none => some []
  | some file =>
    let symbols := x.files[file]!.symbols
    let live := (List.range (symbols.size/3)).filter fun i => (x.address (.own file (Objc.stubOf i))).isSome
    live.mapM fun i => do
      return ⟨← Objc.selector? symbols[Objc.stubOf i]!.name,← x.address (.own file (Objc.stubOf i)),
        ← x.address (.own file (Objc.referenceOf i)),← x.address (.own file (Objc.nameOf i))⟩

/-- Where every stub has to go. -/
def dispatcher : Option Objc.Jump :=
  let r := x.job.resolved.named Objc.dispatcher
  if x.job.arch == .x64 then (x.slot r).map .cell
  else if x.job.options.smallStubs then ((x.stub r).or (x.address r)).map .code
  else if x.job.settled r then (x.address r).map .code
  else (x.slot r).map .cell

/-- One stub: calls of `_objc_msgSend$SELECTOR` reach it, and it passes on the reference to that name. -/
structure Sends (b : ByteArray) (v : View) (jump : Option Objc.Jump) (references : Std.HashMap Nat Nat) (m : Message) : Prop where
  named : x.address (.global s!"_objc_msgSend${m.selector}") = some m.stub
  known : references[m.reference]? = some m.text
  code : ∃ at_ ∈ v.position m.stub (Objc.code x.job.arch x.job.options.smallStubs).size, ∃ j ∈ jump,
    Objc.dispatch b x.job.arch m.stub at_ = some (m.reference,j)
  /-- The name ends in a zero, and nothing can change it. -/
  text : ∃ s ∈ v.segments.toList, s.region.write = false ∧ ∃ at_ ∈ s.region.position m.text ((plain m.selector).size+1),
    (b.extract at_ (at_+((plain m.selector).size+1))).data = ((plain m.selector).push 0).data

def references (ms : List Message) : Std.HashMap Nat Nat := .ofList (ms.map fun m => (m.reference,m.text))

/-- The pointers at some addresses. -/
def among (references : Std.HashMap Nat Nat) (ps : List Pointer) : List Pointer :=
  Pointer.sorted (ps.filter (references.contains ·.address))

/-- The image's records about compilers, as sizes, versions and flags. -/
def records (b : ByteArray) (v : View) : List (Nat × Option Nat × Option Nat) :=
  let number := fun a => (v.position a 4).map (Relr.Elf.number b · 4)
  (v.sections.toList.filter (·.name == "__objc_imageinfo")).map fun s => (s.size,number s.address,number (s.address+4))

/-- What Objective-C needs besides the contents of the inputs. -/
structure Dispatches (b : ByteArray) (v : View) (ms : List Message) (jump : Option Objc.Jump)
    (references : Std.HashMap Nat Nat) : Prop where
  sends : ∀ m ∈ ms, x.Sends b v jump references m
  /-- Each reference holds the address of the name, and nothing else. -/
  pointers : among references v.pointers.toList = Pointer.sorted (references.toList.map fun (r,t) => { address := r, word := .rebase t })
  cell : ∀ c ∈ jump.bind Objc.Jump.cell?, (c,x.job.resolved.named Objc.dispatcher) ∈ x.cells
  /-- There is one record, which combines those of the inputs. -/
  info : (Objc.needs x.job.resolved.given).toOption.map (fun n => n.info.toList.map fun flags => (8,some 0,some flags)) =
    some (records b v)

def Messages (b : ByteArray) (v : View) : Prop :=
  ∃ ms, x.messages = some ms ∧ x.Dispatches b v ms x.dispatcher (references ms)

instance (b : ByteArray) (v : View) (j : Option Objc.Jump) (r : Std.HashMap Nat Nat) (m : Message) : Decidable (x.Sends b v j r m) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.named,h.known,h.code,h.text⟩⟩

def auditMessages (b : ByteArray) (v : View) : Result (PLift (x.Messages b v)) :=
  match found : x.messages with
  | none => .error "internal error: a selector stub is incomplete"
  | some ms => do
    let jump := x.dispatcher
    let table := references ms
    let sends ← CoreLink.needAll ms (x.Sends b v jump table) fun m => s!"internal error: the stub for {m.selector} is wrong"
    let pointers ← CoreLink.need _ "internal error: a selector reference is wrong"
    let cell ← CoreLink.need _ "internal error: selector stubs use the wrong cell"
    let info ← CoreLink.need _ "internal error: __objc_imageinfo is wrong"
    return ⟨ms,found,{ sends := sends.down, pointers := pointers.down, cell := cell.down, info := info.down }⟩

end Output
end MachoLink
