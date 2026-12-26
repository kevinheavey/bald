import LinkZstdSequences

/-! One dictionary-free Zstandard frame (RFC 8878) in an ELF section.
The ELF size bounds every block. Never allocate from a frame size field. -/
namespace LinkZstd
open LinkObjects Relr.Elf

def streams (t : Table) (data : ByteArray) (size : Nat) (four : Bool) : ResultOf ByteArray := do
  if !four then return ← literals t data size
  let n := (size+3)/4
  need (size ≥ 6 && data.size ≥ 6) "short zstd jump table"
  let mut p := 6
  let mut out := ByteArray.empty
  for i in [:4] do
    let endPos := if i == 3 then data.size else p+le data (2*i) 2
    need (p < endPos && endPos ≤ data.size) "invalid zstd jump"
    out := out ++ (← literals t (data.extract p endPos) (if i == 3 then size-3*n else n))
    p := endPos
  return out

def compressed (b out : ByteArray) (window limit : Nat) (h : History) : ResultOf (ByteArray × History) := do
  let header := le b 0 5
  let kind := header%4
  let form := header/4%4
  if kind < 2 then
    let n := if form%2 == 0 then 1 else if form == 1 then 2 else 3
    let size := header % (1 <<< (8*n)) / (if n == 1 then 8 else 16)
    let p := n + (if kind == 0 then size else 1)
    need (p < b.size && out.size+size ≤ limit) "invalid zstd literal size"
    let lit := if kind == 0 then b.extract n p else ByteArray.mk (Array.replicate size (b.get! n))
    return ← sequences b lit out p window limit h
  let width := if form < 2 then 10 else if form == 2 then 14 else 18
  let n := (4+2*width)/8
  let size := (header >>> 4) % (1 <<< width)
  let stop := n + (header >>> (4+width)) % (1 <<< width)
  need (stop < b.size && out.size+size ≤ limit) "invalid zstd compressed literals"
  let (t,p) ← if kind == 2 then tree b n else do
    let some t := h.huff | throw "missing previous zstd literal tree"
    pure (t,n)
  need (p < stop) "missing zstd literal bits"
  let lit ← streams t (b.extract p stop) size (form != 0)
  sequences b lit out stop window limit {h with huff := some t}

def decode (b : ByteArray) (size : Nat) : ResultOf ByteArray := do
  need (b.size ≥ 5 && le b 0 4 == 0xfd2fb528) "invalid zstd frame magic"
  let tag := le b 4 1
  need (tag &&& 8 == 0) "reserved zstd frame bit"
  need (tag%4 == 0) "unsupported zstd dictionary ID"
  need (tag &&& 4 == 0) "unsupported zstd content checksum"
  let single := tag &&& 32 != 0
  let d := le b 5 1
  let base := 1024 <<< (d/8)
  let window := if single then size else base + base/8*(d%8)
  let maxBlock := min window 131072
  let field := if tag < 64 && !single then 0 else 1 <<< (tag/64)
  let pos := if single then 5 else 6
  let declared := le b pos field + (if field == 2 then 256 else 0)
  need (pos+field ≤ b.size && (field == 0 || declared == size)) "wrong zstd frame size"
  let mut p := pos+field
  let mut out := ByteArray.empty
  let mut h : History := {}
  for _ in [:b.size/3] do
    need (p+3 ≤ b.size) "truncated zstd block header"
    let header := le b p 3
    p := p+3
    let kind := header/2%4
    let n := header/8
    let stop := p + (if kind == 1 then 1 else n)
    need (kind != 3 && n ≤ maxBlock && stop ≤ b.size) "invalid zstd block"
    let limit := min size (out.size+maxBlock)
    if kind == 2 then
      let (more,next) ← compressed (b.extract p stop) out window limit h
      out := more
      h := next
    else
      need (out.size+n ≤ size) "oversized zstd block"
      if kind == 0 then out := out ++ b.extract p stop
      else for _ in [:n] do out := out.push (b.get! p)
    p := stop
    if header%2 == 1 then
      need (p == b.size) "trailing zstd data"
      return out
  throw "missing final zstd block"

def inflate (b : ByteArray) (size : Nat) : ResultOf ByteArray := do
  let out ← decode b size
  if out.size = size then return out
  throw "wrong decompressed zstd size"

theorem inflate_size {b out : ByteArray} {size : Nat} (ok : inflate b size = .ok out) :
    out.size = size := by
  unfold inflate at ok
  cases h : decode b size with
  | error e => rw [h] at ok; cases ok
  | ok data =>
    rw [h] at ok
    change (if data.size = size then Except.ok data else Except.error _) = _ at ok
    split at ok
    · cases ok; assumption
    · cases ok

-- No advertised frame size. A raw block "a" and an RLE block "bbb".
private def sample := ByteArray.mk #[0x28,0xb5,0x2f,0xfd,0,0,8,0,0,97,27,0,0,98]

example : (inflate sample 4).toOption = some (ByteArray.mk #[97,98,98,98]) := by decide +kernel
example : (inflate sample 3).isOk = false := by decide +kernel
example : (inflate sample 5).isOk = false := by decide +kernel
example : (inflate (sample.push 0) 4).isOk = false := by decide +kernel
example : (inflate (sample.extract 0 13) 4).isOk = false := by decide +kernel

end LinkZstd
