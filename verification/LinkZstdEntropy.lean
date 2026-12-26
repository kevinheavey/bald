import LinkObjects

/-! RFC 8878 sections 4 and 5. Table descriptions run forwards, but the
entropy streams run backwards from a one-bit end marker. -/
namespace LinkZstd
open LinkObjects Relr.Elf

def le (b : ByteArray) (p n : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [:n] do
    if h : p+i < b.size then x := x + (b[p+i].toNat <<< (8*i))
  return x

/-- Callers check the bit range, except for zero extension of a lookup. -/
def peek (b : ByteArray) (p n : Nat) :=
  (le b (p/8) ((p%8+n+7)/8) >>> (p%8)) % (1 <<< n)

def start (b : ByteArray) : ResultOf Nat := do
  let last := le b (b.size-1) 1
  need (last != 0) "missing zstd end marker"
  return (b.size-1)*8 + last.log2

abbrev Back := StateT Nat ResultOf

def bits (b : ByteArray) (n : Nat) : Back Nat := do
  let p ← get
  if n > p then throw "short zstd bit stream"
  set (p-n)
  return peek b (p-n) n

structure Entry where
  sym : Nat
  width : Nat
  base : Nat
  deriving Inhabited

structure Table where
  log : Nat
  rows : Array Entry
  deriving Inhabited

def Table.first (t : Table) (b : ByteArray) : Back Entry := do
  return t.rows[← bits b t.log]!

def Table.next (t : Table) (b : ByteArray) (e : Entry) : Back Entry := do
  return t.rows[e.base + (← bits b e.width)]!

/-- A normalized frequency of -1 reserves a slot at the high end. The
remaining symbols occupy the permutation with stride 5/8 of the size + 3. -/
def spread (log : Nat) (counts : Array Int) : ResultOf Table := do
  let size := 1 <<< log
  let mut high := size
  let mut syms := Array.replicate size 0
  for i in [:counts.size] do
    if counts[i]! < 0 then
      high := high-1
      syms := syms.set! high i
  let mut pos := 0
  for i in [:counts.size] do
    for _ in [:counts[i]!.toNat] do
      syms := syms.set! pos i
      for _ in [:size] do
        pos := (pos + size/2 + size/8 + 3) % size
        if pos < high then break
  need (pos == 0) "invalid zstd distribution"
  let mut next := counts.map Int.natAbs
  let mut rows := #[]
  for sym in syms do
    let n := next[sym]!
    next := next.set! sym (n+1)
    let width := log-n.log2
    rows := rows.push (Entry.mk sym width ((n <<< width)-size))
  return ⟨log,rows⟩

/-- Truncated binary probabilities, biased by one. A zero is followed
by a run of further zeros in groups of up to three. -/
def distribution (b : ByteArray) (atByte maxLog symbols : Nat) : ResultOf (Table × Nat) := do
  let log := 5 + peek b (8*atByte) 4
  need (log ≤ maxLog) "oversized zstd FSE table"
  let mut left := 1 <<< log
  let mut p := 8*atByte+4
  let mut counts : Array Int := #[]
  for _ in [:symbols] do
    if left == 0 then break
    need (counts.size < symbols && p < 8*b.size) "short zstd distribution"
    let k := (left+1).log2
    let cut := (2 <<< k)-left-2
    let mut x := peek b p k
    p := p+k
    if x ≥ cut then
      if peek b p 1 == 1 then x := x + (1 <<< k) - cut
      p := p+1
    counts := counts.push (Int.ofNat x - 1)
    left := left - (if x == 0 then 1 else x-1)
    if x == 1 then
      for _ in [:symbols] do
        let run := peek b p 2
        p := p+2
        need (counts.size+run ≤ symbols) "long zstd zero run"
        for _ in [:run] do counts := counts.push 0
        if run < 3 then break
  need (left == 0 && p ≤ 8*b.size) "incomplete zstd distribution"
  return (← spread log counts,(p+7)/8)

/-- Two interleaved FSE states. When one would read past the beginning,
the other contributes its last symbol without a transition. -/
def weights (b : ByteArray) : ResultOf (Array Nat) := do
  let (t,p) ← distribution b 0 6 12
  let data := b.extract p b.size
  let read : Back (Array Nat) := do
    let mut a ← t.first data
    let mut c ← t.first data
    let mut out := #[]
    for _ in [:254] do
      out := out.push a.sym
      if a.width > (← get) then return out.push c.sym
      let n ← t.next data a
      a := c
      c := n
    throw "too many zstd Huffman weights"
  return (← read (← start data)).1

/-- The omitted final weight must fill the code space exactly. -/
def tree (b : ByteArray) (p : Nat) : ResultOf (Table × Nat) := do
  let h := le b p 1
  let n := h-127
  let len := if h < 128 then h else (n+1)/2
  need (p+1+len ≤ b.size) "short zstd tree"
  let mut ws ← if h < 128 then weights (b.extract (p+1) (p+1+len)) else
    pure ((Array.range n).map fun i => peek b (8*(p+1+i/2)+4*(1-i%2)) 4)
  let total := ws.foldl (fun s w => s + (1 <<< w)/2) 0
  let log := total.log2+1
  let rest := (1 <<< log)-total
  need (total > 0 && log ≤ 11 && rest == 1 <<< rest.log2) "invalid zstd tree"
  ws := ws.push (rest.log2+1)
  need (ws.contains 1) "nonminimal zstd tree"
  let mut rows := #[]
  for w in [1:log+1] do
    for i in [:ws.size] do
      if ws[i]! == w then
        for _ in [:(1 <<< (w-1))] do rows := rows.push (Entry.mk i (log+1-w) 0)
  return (⟨log,rows⟩,p+1+len)

def literals (t : Table) (b : ByteArray) (n : Nat) : ResultOf ByteArray := do
  let mut p ← start b
  let mut out := ByteArray.empty
  for _ in [:n] do
    let k := min t.log p
    let e := t.rows[peek b (p-k) k <<< (t.log-k)]!
    need (p ≥ e.width) "short zstd literal stream"
    p := p-e.width
    out := out.push e.sym.toUInt8
  need (p == 0) "extra zstd literal bits"
  return out

end LinkZstd
