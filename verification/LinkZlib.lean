import LinkObjects

/-! The zlib container (RFC 1950) around DEFLATE (RFC 1951), as used by
SHF_COMPRESSED sections. The reader accepts every block type and checks the
Adler-32 sum. The writer uses one block with the fixed Huffman code and is
accepted only after its output has been read back. -/
namespace LinkZlib
open LinkObjects Relr.Elf

structure Bits where
  pos : Nat
  hold : UInt64 := 0
  count : UInt64 := 0

abbrev Read := StateT Bits ResultOf

/-- Little-endian bits, at most 16 in one call. -/
@[inline] def bits (b : ByteArray) (n : UInt64) : Read UInt64 := do
  let mut s ← get
  if s.count < n then
    for _ in [:3] do
      if s.count < n then
        if h : s.pos < b.size then
          s := ⟨s.pos+1,s.hold ||| (b[s.pos].toUInt64 <<< s.count),s.count+8⟩
        else throw "truncated DEFLATE data"
  set (Bits.mk s.pos (s.hold >>> n) (s.count-n))
  return s.hold &&& ((1 <<< n)-1)

/-- A canonical Huffman code: the number of codes of each length and the
symbols in code order. -/
structure Code where
  count : Array Nat
  symbol : Array Nat

def code (lengths : Array Nat) : ResultOf Code := do
  let mut count := Array.replicate 16 0
  for n in lengths do
    need (n < 16) "invalid Huffman code length"
    count := count.modify n (·+1)
  let mut left := 1
  let mut offsets := Array.replicate 16 0
  for len in [1:16] do
    left := 2*left
    need (count[len]! ≤ left) "over-subscribed Huffman code"
    left := left-count[len]!
    if len < 15 then offsets := offsets.set! (len+1) (offsets[len]!+count[len]!)
  let mut symbol := Array.replicate lengths.size 0
  for h : i in [:lengths.size] do
    let n := lengths[i]
    if n != 0 then
      symbol := symbol.set! offsets[n]! i
      offsets := offsets.modify n (·+1)
  return ⟨count,symbol⟩

/-- Decoders refuse a code that leaves bit patterns unused. A block that needs
one literal or distance code can give it a single bit. -/
def full (lengths : Array Nat) (single : Bool) : Bool :=
  lengths.foldl (fun n k => if k == 0 then n else n+2^(15-k)) 0 == 2^15 ||
    single && lengths.all (· ≤ 1) && lengths.foldl (· + ·) 0 ≤ 1

def symbol (b : ByteArray) (c : Code) : Read Nat := do
  let mut word := 0
  let mut first := 0
  let mut index := 0
  for len in [1:16] do
    word := word + (← bits b 1).toNat
    let n := c.count[len]!
    if word < first+n then return c.symbol[index+(word-first)]!
    index := index+n
    first := 2*(first+n)
    word := 2*word
  throw "invalid Huffman code"

def lengthBase := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def lengthBits := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
def distanceBase := #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,
  6145,8193,12289,16385,24577]
def distanceBits := #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]

/-- `limit` is the declared size, so corrupt data cannot expand forever. -/
def codes (b : ByteArray) (limit : Nat) (lit dist : Code) (start : ByteArray) : Read ByteArray := do
  let mut out := start
  for _ in [:limit+1] do
    let s ← symbol b lit
    if s < 256 then
      if out.size ≥ limit then throw "DEFLATE data exceeds its declared size"
      out := out.push s.toUInt8
    else if s == 256 then return out
    else
      let some base := lengthBase[s-257]? | throw "invalid DEFLATE length"
      let len := base+(← bits b lengthBits[s-257]!.toUInt64).toNat
      let d ← symbol b dist
      let some base := distanceBase[d]? | throw "invalid DEFLATE distance"
      let back := base+(← bits b distanceBits[d]!.toUInt64).toNat
      if back > out.size || out.size+len > limit then throw "invalid DEFLATE match"
      for _ in [:len] do out := out.push (out.get! (out.size-back))
  throw "unterminated DEFLATE block"

def fixedLengths := Array.replicate 144 8 ++ Array.replicate 112 9 ++ Array.replicate 24 7 ++ Array.replicate 8 8

def order := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

def dynamic (b : ByteArray) : Read (Code × Code) := do
  let nlen := (← bits b 5).toNat+257
  let ndist := (← bits b 5).toNat+1
  let ncode := (← bits b 4).toNat+4
  if nlen > 286 || ndist > 30 then throw "invalid DEFLATE table"
  let mut lens := Array.replicate 19 0
  for i in [:ncode] do lens := lens.set! order[i]! (← bits b 3).toNat
  let c ← code lens
  if !full lens false then throw "incomplete Huffman code"
  let mut all := #[]
  for _ in [:nlen+ndist] do
    if all.size ≥ nlen+ndist then break
    let s ← symbol b c
    if s < 16 then all := all.push s
    else
      let (value,n) ← if s == 16 then do
          let some v := all.back? | throw "invalid DEFLATE repeat"
          pure (v,3+(← bits b 2).toNat)
        else if s == 17 then pure (0,3+(← bits b 3).toNat)
        else pure (0,11+(← bits b 7).toNat)
      all := all ++ Array.replicate n value
  if all.size != nlen+ndist || all[256]! == 0 then throw "invalid DEFLATE table"
  let (lits,dists) := (all.extract 0 nlen,all.extract nlen all.size)
  if !full lits true || !full dists true then throw "incomplete Huffman code"
  return (← code lits,← code dists)

def stored (b : ByteArray) (limit : Nat) (out : ByteArray) : Read ByteArray := do
  let s ← get
  -- A partial byte is dropped. Whole bytes read ahead are returned.
  let p := s.pos-(s.count/8).toNat
  if p+4 > b.size then throw "truncated DEFLATE block"
  let n := Relr.Elf.number b p 2
  if n+Relr.Elf.number b (p+2) 2 != 65535 then throw "invalid stored DEFLATE block"
  if p+4+n > b.size || out.size+n > limit then throw "invalid stored DEFLATE extent"
  set (Bits.mk (p+4+n) 0 0)
  return out ++ b.extract (p+4) (p+4+n)

def blocks (b : ByteArray) (limit : Nat) : Read ByteArray := do
  let mut out := ByteArray.empty
  for _ in [:8*b.size+1] do
    let last ← bits b 1
    let kind ← bits b 2
    if kind == 0 then out ← stored b limit out
    else if kind == 1 then out ← codes b limit (← code fixedLengths) (← code (Array.replicate 30 5)) out
    else if kind == 2 then
      let (lit,dist) ← dynamic b
      out ← codes b limit lit dist out
    else throw "invalid DEFLATE block"
    if last == 1 then return out
  throw "unterminated DEFLATE stream"

def adler (b : ByteArray) : Nat := Id.run do
  let mut lo : UInt32 := 1
  let mut hi : UInt32 := 0
  for x in b do
    lo := (lo+x.toUInt32) % 65521
    hi := (hi+lo) % 65521
  return hi.toNat*65536+lo.toNat

def inflate (b : ByteArray) (size : Nat) : ResultOf ByteArray := do
  need (b.size ≥ 6 && b.get! 0 &&& 15 == 8 && b.get! 0 < 128 && (b.get! 0).toNat*256+(b.get! 1).toNat == ((b.get! 0).toNat*256+(b.get! 1).toNat)/31*31 &&
    b.get! 1 &&& 32 == 0) "unsupported zlib header"
  let (out,s) ← (blocks b size).run {pos := 2}
  let p := s.pos-(s.count/8).toNat
  need (out.size == size && p+4 ≤ b.size) "wrong decompressed size"
  let sum := (List.range 4).foldl (fun n i => 256*n+(b.get! (p+i)).toNat) 0
  need (sum == adler out) "wrong Adler-32 checksum"
  return out

/-! ## Writer -/

structure Sink where
  out : ByteArray
  hold : UInt64 := 0
  count : UInt64 := 0

@[inline] def Sink.put (s : Sink) (value : UInt64) (n : UInt64) : Sink := Id.run do
  let mut out := s.out
  let mut hold := s.hold ||| (value <<< s.count)
  let mut count := s.count+n
  for _ in [:4] do
    if count ≥ 8 then
      out := out.push hold.toUInt8
      hold := hold >>> 8
      count := count-8
  return ⟨out,hold,count⟩

/-- Huffman codes are packed from their most significant bit. -/
def Sink.huffman (s : Sink) (word n : Nat) : Sink := Id.run do
  let mut rev : UInt64 := 0
  for i in [:n] do
    if word.testBit i then rev := rev ||| (1 <<< (n-1-i).toUInt64)
  return s.put rev n.toUInt64

def Sink.literal (s : Sink) (x : Nat) : Sink :=
  if x < 144 then s.huffman (0x30+x) 8
  else if x < 256 then s.huffman (0x190+(x-144)) 9
  else if x < 280 then s.huffman (x-256) 7
  else s.huffman (0xc0+(x-280)) 8

def slot (bases : Array Nat) (v : Nat) : Nat := Id.run do
  let mut k := 0
  for h : i in [:bases.size] do
    if bases[i] ≤ v then k := i
  return k

def Sink.copy (s : Sink) (len dist : Nat) : Sink :=
  let l := slot lengthBase len
  let d := slot distanceBase dist
  ((s.literal (257+l)).put (len-lengthBase[l]!).toUInt64 lengthBits[l]!.toUInt64).huffman d 5
    |>.put (dist-distanceBase[d]!).toUInt64 distanceBits[d]!.toUInt64

def matchLength (b : ByteArray) (p q : Nat) : Nat := Id.run do
  for i in [:min 258 (b.size-q)] do
    if b.get! (p+i) != b.get! (q+i) then return i
  return min 258 (b.size-q)

def deflateRaw (b : ByteArray) : ByteArray := Id.run do
  let mut s : Sink := (Sink.mk ⟨#[0x78,0x9c]⟩ 0 0).put 3 3
  let mut recent : Array Nat := Array.replicate 65536 0
  let mut skip := 0
  for q in [:b.size] do
    let mut found := 0
    let mut before := 0
    if q+4 ≤ b.size then
      let h : UInt32 := (((b.get! q).toUInt32 ||| ((b.get! (q+1)).toUInt32 <<< 8) ||| ((b.get! (q+2)).toUInt32 <<< 16) |||
        ((b.get! (q+3)).toUInt32 <<< 24))*(0x9e3779b1 : UInt32)) >>> 16
      before := recent[h.toNat]!
      recent := recent.set! h.toNat (q+1)
      if skip == 0 && before != 0 && q+1-before ≤ 32768 then found := matchLength b (before-1) q
    if skip > 0 then skip := skip-1
    else if found ≥ 4 then
      s := s.copy found (q+1-before)
      skip := found-1
    else s := s.literal (b.get! q).toNat
  s := s.literal 256
  s := s.put 0 7
  let sum := adler b
  return (((s.out.push (sum/2^24).toUInt8).push (sum/65536).toUInt8).push (sum/256).toUInt8).push sum.toUInt8

def deflate (b : ByteArray) : ResultOf ByteArray := do
  let z := deflateRaw b
  let back ← inflate z b.size
  need (decide (back = b)) "compressed section does not read back"
  return z

private theorem bound {α β : Type} {x : ResultOf α} {f : α → ResultOf β} {y : β} (ok : (x >>= f) = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

private theorem tested {b : Bool} {reason : String} {u : Unit} (ok : need b reason = .ok u) : b := by
  cases b
  · cases ok
  · rfl

theorem deflate_sound {b z : ByteArray} (ok : deflate b = .ok z) : inflate z b.size = .ok b := by
  unfold deflate at ok
  obtain ⟨back,read,rest⟩ := bound ok
  obtain ⟨_,same,done⟩ := bound rest
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst z
  rw [read,of_decide_eq_true (tested same)]

end LinkZlib
