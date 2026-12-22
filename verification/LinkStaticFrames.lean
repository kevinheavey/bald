import LinkReferencePacking
import LinkCfiStream
import LinkReferenceOrigin

/-! Unwind records of a fixed executable, copied without interpreting
their instructions. An FDE for a discarded function is removed with its
bytes. The remaining contributions form one gap-free table: a gap would
read as the zero length that ends it. -/
namespace LinkReference.StaticFrames
open LinkObjects LinkPlan Relr.Elf

/-- Rebuild the input bytes. A relocated field reads as zero. The object
reader has checked that no relocation covers a length or CIE pointer. -/
def raw (p : Part) : ByteArray := Id.run do
  let mut out : ByteArray := ⟨Array.replicate p.size 0⟩
  for a in p.block.sites do
    if a.kind == .literal then out := out.set! a.offset a.addend.toNat.toUInt8
  return out

/-- Pair each surviving record with its new start. -/
def pack : Nat → List Cfi.Entry → List (Cfi.Entry × Nat)
  | _, [] => []
  | n, e :: es => (e,n) :: pack (n+e.size) es

def total (es : List Cfi.Entry) := (es.map Cfi.Entry.size).sum

/-- A label stays with the bytes that follow it. -/
def moved (rows : List (Cfi.Entry × Nat)) (stop v : Nat) : Nat :=
  match rows.find? fun (e,_) => v < e.finish with
  | some (e,n) => n + (v-e.start)
  | none => stop

/-- Section offsets of whole words, for one lookup per site. -/
def wordMap (size : Nat) (rows : List (Cfi.Entry × Nat)) : Array (Option (Cfi.Entry × Nat)) := Id.run do
  let mut out := Array.replicate (size/4) none
  for (e,n) in rows do
    for k in [e.start/4:e.finish/4] do out := out.set! k (some (e,n))
  return out

def shift (rows : List (Cfi.Entry × Nat)) (words : Array (Option (Cfi.Entry × Nat))) (a : Site) : Option Site := do
  let (e,n) ← (words[a.offset/4]?).join
  let off := n + (a.offset-e.start)
  if let .fde owner := e.kind then
    let at' := a.offset-e.start
    if a.kind == .literal && 4 ≤ at' && at' < 8 then
      let (_,cie) ← rows.find? fun (x,_) => x.start == owner
      return {a with offset := off, addend := (((n+4-cie) >>> (8*(at'-4))) &&& 0xff : Nat)}
  return {a with offset := off}

def alive (live : Site → Bool) (code : Std.HashMap Nat Site) (e : Cfi.Entry) : Bool :=
  match e.kind with
  | .fde _ => (code[e.start+8]?).any live
  | _ => true

/-- Drop the FDEs whose code did not reach the image. -/
def compact (live : Site → Bool) (p : Part) : ResultOf Part := do
  let some es := Cfi.entries (raw p) 0 p.size | throw "invalid unwind records"
  need p.got.isEmpty "GOT reference in an unwind record"
  let refs := p.block.sites.filter fun a => a.kind != .literal
  let code := Std.HashMap.ofList (refs.map fun a => (a.offset,a))
  let kept := es.filter (alive live code)
  if kept.length == es.length then return p
  let rows := pack 0 kept
  let size := total kept
  let words := wordMap p.size rows
  let sites := p.block.sites.filterMap (shift rows words)
  let labels := p.labels.map fun s => {s with value := moved rows size s.value,size := 0}
  let q := {p with block := {p.block with sites}, size, labels}
  need ((Cfi.entries (raw q) 0 size).any fun out => out.map Cfi.Entry.size == kept.map Cfi.Entry.size)
    "changed unwind records"
  return q

def ends (p : Part) : Bool :=
  (Cfi.entries (raw p) 0 p.size).any fun es => es.any fun e => e.kind == .stop

/-- Input order, with the terminator last. All sizes and hence all
starts are multiples of four, so weakening the alignment closes gaps. -/
def join (ps : List Part) : ResultOf (Option Packing.Group) := do
  let (last,body) := ps.partition ends
  need (last.tail.all fun p => p.size == 4) "unwind records after the end of the table"
  let first :: rest := body ++ last | return none
  need ((first :: rest).all fun p => p.size % 4 == 0) "misaligned unwind records"
  let first := {first with alignment := max 8 first.alignment}
  let rest := rest.map fun p => {p with alignment := 4}
  if h : ∀ p ∈ rest, Packing.alike first p then return some { first, rest, compatible := h }
  throw "incompatible unwind sections"

end LinkReference.StaticFrames
