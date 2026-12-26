import LinkZstdEntropy

/-! RFC 8878 section 3.1.1.3.2. Sequence tables and repeat offsets
survive block boundaries, including intervening raw and RLE blocks. -/
namespace LinkZstd
open LinkObjects Relr.Elf

-- Predefined distributions and extra bit counts, in symbol order.
def ll := spread 6 #[4,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2,2,2,3,2,1,1,1,1,1,-1,-1,-1,-1]
def ml := spread 6 #[1,4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
  1,1,1,1,1,1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1]
def off := spread 5 #[1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1]

def lengths (first : Nat) (widths : Array Nat) : Array (Nat × Nat) := Id.run do
  let mut base := first
  let mut out := #[]
  for w in widths do
    out := out.push (base,w)
    base := base + (1 <<< w)
  return out

def literalLengths := lengths 0 (Array.replicate 16 0 ++ #[1,1,1,1,2,2,3,3,4,6,7,8,9,10,11,12,13,14,15,16])
def matchLengths := lengths 3 (Array.replicate 32 0 ++ #[1,1,1,1,2,2,3,3,4,4,5,7,8,9,10,11,12,13,14,15,16])

structure History where
  lit : Option Table := none
  dist : Option Table := none
  len : Option Table := none
  huff : Option Table := none
  a : Nat := 1
  b : Nat := 4
  c : Nat := 8

def select (b : ByteArray) (p mode log symbols : Nat) (standard : ResultOf Table)
    (prev : Option Table) : ResultOf (Table × Nat) := do
  match mode with
  | 0 => return (← standard,p)
  | 1 =>
    let sym := le b p 1
    need (p < b.size && sym < symbols) "invalid zstd RLE symbol"
    return (⟨0,#[⟨sym,0,0⟩]⟩,p+1)
  | 2 => distribution b p log symbols
  | _ =>
    let some t := prev | throw "missing previous zstd sequence table"
    return (t,p)

/-- Zero literal length shifts the repeat codes by one. Code four then
means the most recent distance minus one, inserted as a new distance. -/
def distance (h : History) (code lit : Nat) : Nat × History :=
  if code > 3 then (code-3,{h with a := code-3, b := h.a, c := h.b})
  else match code + (if lit == 0 then 1 else 0) with
    | 1 => (h.a,h)
    | 2 => (h.b,{h with a := h.b, b := h.a})
    | 3 => (h.c,{h with a := h.c, b := h.a, c := h.b})
    | _ => (h.a-1,{h with a := h.a-1, b := h.a, c := h.b})

def execute (data lit out : ByteArray) (n window limit : Nat) (h : History)
    (l d m : Table) : Back (ByteArray × History) := do
  let mut x ← l.first data
  let mut y ← d.first data
  let mut z ← m.first data
  let mut out := out
  let mut h := h
  let mut p := 0
  for i in [:n] do
    let code := (1 <<< y.sym) + (← bits data y.sym)
    let (base,w) := matchLengths[z.sym]!
    let count := base + (← bits data w)
    let (base,w) := literalLengths[x.sym]!
    let size := base + (← bits data w)
    if p+size > lit.size || out.size+size+count > limit then throw "invalid zstd sequence lengths"
    for j in [p:p+size] do out := out.push (lit.get! j)
    p := p+size
    let (dist,next) := distance h code size
    h := next
    if dist == 0 || dist > out.size || dist > window then throw "invalid zstd offset"
    for _ in [:count] do out := out.push (out.get! (out.size-dist))
    if i+1 < n then
      x ← l.next data x
      z ← m.next data z
      y ← d.next data y
  if (← get) != 0 || out.size+lit.size-p > limit then throw "invalid zstd sequence end"
  for j in [p:lit.size] do out := out.push (lit.get! j)
  return (out,h)

def sequences (b lit out : ByteArray) (p window limit : Nat) (h : History) : ResultOf (ByteArray × History) := do
  need (p < b.size) "missing zstd sequences"
  let x := le b p 1
  if x == 0 then
    need (p+1 == b.size && out.size+lit.size ≤ limit) "invalid zstd literals end"
    return (out ++ lit,h)
  let (n,q) := if x < 128 then (x,p+1) else if x < 255 then ((x-128)*256+le b (p+1) 1,p+2)
    else (32512+le b (p+1) 2,p+3)
  let flags := le b q 1
  need (q < b.size && n > 0 && flags%4 == 0) "invalid zstd sequence header"
  let (l,q) ← select b (q+1) (flags/64) 9 36 ll h.lit
  let (d,q) ← select b q (flags/16%4) 8 32 off h.dist
  let (m,q) ← select b q (flags/4%4) 9 53 ml h.len
  let data := b.extract q b.size
  let h := {h with lit := some l, dist := some d, len := some m}
  return (← execute data lit out n window limit h l d m (← start data)).1

end LinkZstd
