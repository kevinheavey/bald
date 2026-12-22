import MachoLinkRuntimeHeader
import MachoLinkRuntimeSha

/-! The code signature, read as the kernel reads it before it maps a page. -/
namespace MachoLink.Runtime
open CoreLink Sha

/-- A big-endian number, as used throughout the signature. -/
def big (b : ByteArray) (p n : Nat) : Nat :=
  (List.range n).foldl (fun v i => 256*v+(b.get! (p+i)).toNat) 0

/-- The code directory: where its hashes are and what they cover. -/
structure Directory where
  /-- File position of the directory. -/
  start : Nat
  size : Nat
  version : Nat
  flags : Nat
  /-- File position of the first page's hash. -/
  hashes : Nat
  count : Nat
  /-- Bytes of the file that the hashes cover. -/
  limit : Nat
  page : Nat
  identifier : String
  deriving Repr, Inhabited, DecidableEq

/-- The bytes that the hash of page `i` covers. The last page stops at the limit. -/
def Directory.bytes (d : Directory) (b : ByteArray) (i : Nat) : ByteArray :=
  b.extract (i*d.page) (min d.limit ((i+1)*d.page))

def Directory.hash (d : Directory) (b : ByteArray) (i : Nat) : ByteArray :=
  b.extract (d.hashes+32*i) (d.hashes+32*i+32)

/-- What the kernel requires of the byte at file position `p` when a program touches it. -/
def Directory.Admits (d : Directory) (b : ByteArray) (p : Nat) : Prop :=
  p < d.limit ∧ p/d.page < d.count ∧ d.hash b (p/d.page) = sha256 (d.bytes b (p/d.page))

private def readDirectory (b : ByteArray) (h : Header) (at_ size : Nat) : Result Directory := do
  require (88 ≤ size && big b at_ 4 == 0xfade0c02) "invalid code directory"
  let length := big b (at_+4) 4
  require (88 ≤ length && length ≤ size) "code directory outside the signature"
  let version := big b (at_+8) 4
  require (0x20400 ≤ version && version < 0x30000) "unsupported code directory version"
  let hashes := big b (at_+16) 4
  let ident := big b (at_+20) 4
  let special := big b (at_+24) 4
  let count := big b (at_+28) 4
  require (b.get! (at_+36) == 32 && b.get! (at_+37) == 2) "page hashes are not SHA-256"
  require (b.get! (at_+38) == 0) "signature for a platform binary"
  let shift := (b.get! (at_+39)).toNat
  require (shift == 12 || shift == 14) "unsupported page size in the signature"
  require (big b (at_+40) 4 == 0 && big b (at_+44) 4 == 0) "scattered page hashes are unsupported"
  require (88+32*special ≤ hashes && hashes+32*count ≤ length) "page hashes outside the code directory"
  let limit := let long := big b (at_+56) 8; if long == 0 then big b (at_+32) 4 else long
  require (88 ≤ ident && ident < length) "signing identifier outside the code directory"
  let name := b.extract (at_+ident) (at_+length)
  require (name.toList.contains 0) "unterminated signing identifier"
  let some main := h.segments.find? (·.region.name == "__TEXT") | throw "signature without __TEXT"
  require (big b (at_+64) 8 == main.region.offset && big b (at_+72) 8 == main.region.stored)
    "signature describes another executable segment"
  require ((big b (at_+80) 8)%2 == if h.kind == Header.kindExecute then 1 else 0)
    "signature disagrees about the main executable"
  return ⟨at_,length,version,big b (at_+12) 4,at_+hashes,count,limit,2^shift,text name 0 name.size⟩

/-- Find the code directory in the signature's list of parts. -/
def Directory.read (b : ByteArray) (h : Header) (at_ size : Nat) : Result Directory := do
  require (at_%16 == 0 && 12 ≤ size && at_+size ≤ b.size) "invalid signature position"
  require (big b at_ 4 == 0xfade0cc0) "invalid signature"
  let length := big b (at_+4) 4
  let parts := big b (at_+8) 4
  require (length ≤ size && 12+8*parts ≤ length) "signature parts outside the signature"
  let mut found := none
  for i in [:parts] do
    let offset := big b (at_+12+8*i+4) 4
    require (12+8*parts ≤ offset && offset+8 ≤ length && offset+big b (at_+offset+4) 4 ≤ length)
      "signature part outside the signature"
    let kind := big b (at_+12+8*i) 4
    require (kind < 0x1000) "alternate code directories are unsupported"
    if kind == 0 then
      require found.isNone "more than one code directory"
      found := some (← readDirectory b h (at_+offset) (length-offset))
  match found with
  | some d => return d
  | none => throw "signature without a code directory"

/-- The signature starts right after the last byte that it covers, and
every other loaded byte comes earlier. -/
structure Directory.Valid (d : Directory) (b : ByteArray) (h : Header) (blob : Blob) : Prop where
  read : Directory.read b h blob.offset blob.size = .ok d
  admits : ∀ p, p < blob.offset → d.Admits b p
  /-- There is no hash for a page that does not exist. -/
  exactly : d.count = (d.limit+d.page-1)/d.page
  /-- Nothing follows the signature, so no loaded byte lacks a hash but its own. -/
  final : blob.offset+blob.size = b.size

private theorem Directory.pages {d : Directory} {b : ByteArray} (page : 0 < d.page)
    (count : d.count = (d.limit+d.page-1)/d.page)
    (ok : ∀ i, i < d.count → d.hash b i = sha256 (d.bytes b i)) {p : Nat} (lt : p < d.limit) :
    d.Admits b p := by
  have below : p/d.page < d.count := by
    rw [count]
    have : p/d.page+1 ≤ (d.limit+d.page-1)/d.page := by
      rw [← Nat.add_div_right _ page]
      exact Nat.div_le_div_right (by omega)
    omega
  exact ⟨lt,below,ok _ below⟩

def Directory.check (b : ByteArray) (h : Header) (blob : Blob) : Result {d : Directory // d.Valid b h blob} :=
  match read : Directory.read b h blob.offset blob.size with
  | .error e => .error e
  | .ok d => do
    let ⟨page⟩ ← need (0 < d.page) "empty pages in the signature"
    let ⟨limit⟩ ← need (d.limit = blob.offset) "signature does not cover the file up to itself"
    let ⟨final⟩ ← need (blob.offset+blob.size = b.size) "data after the signature"
    let ⟨count⟩ ← need (d.count = (d.limit+d.page-1)/d.page) "wrong number of page hashes"
    let ⟨pages⟩ ← needBelow d.count (fun i => d.hash b i = sha256 (d.bytes b i)) fun i => s!"wrong hash for page {i}"
    return ⟨d,read,fun _ lt => Directory.pages page count pages (limit ▸ lt),count,final⟩

def Directory.signature (d : Directory) (b : ByteArray) : Signature :=
  ⟨d.identifier,d.flags,d.limit,d.page,(Array.range d.count).map (d.hash b)⟩

end MachoLink.Runtime
