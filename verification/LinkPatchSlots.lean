import RelrElf

/-! Read only the columns used by the x86-64 same-slot builder. Offsets
of sparse fields are derived independently from the flag bytes, including
absent fields in sections with only a window hash. -/
namespace LinkPatch.Stored
open Relr.Elf

structure Entry where
  name : String
  record : Nat
  base : Nat
  blob : ByteArray

def entries (cache : ByteArray) (size : Nat) : Except String (List Entry) := do
  let start := 248+1026*8
  let n := number cache 16 8
  let stop := start+n*152
  need ((cache.extract 0 8).data == "BALDHCF\x00".toUTF8.data && number cache 8 4 == 152 &&
    stop ≤ cache.size && number cache 24 8 == cache.size && number cache 120 8 == size &&
    number cache 216 16 + number cache 232 16 == 2^128-1) "invalid placement cache"
  let mut es := []
  for i in [:n] do
    let p := start+i*152
    let off := number cache p 8
    let len := number cache (p+8) 4
    let data := number cache (p+136) 8
    let last := data + number cache (p+144) 4
    need (off+len ≤ cache.size && last ≤ cache.size) "invalid placement entry"
    let some name := String.fromUTF8? (cache.extract off (off+len)) | throw "bad cache key"
    es := Entry.mk name p data (cache.extract data last) :: es
  return es.reverse

structure Job where
  sec : Nat
  size : Nat
  file : Nat
  deriving Repr

structure Blob where
  data : ByteArray
  flags : List Nat
  sizes : Nat
  sections : Nat
  windows : Nat
  jobs : List Job

def mode (flag : Nat) := flag &&& 56
def sized (flag : Nat) := mode flag == 0 || mode flag == 8
def hashed (flag : Nat) := mode flag == 0
def relocated (flag : Nat) := flag &&& 4 != 0
private def round8 (n : Nat) := ((n+7)/8)*8

def decode (incremental : Bool) (b : ByteArray) : Except String Blob := do
  let n := number b 0 4
  let count := number b 4 4
  need (112+n ≤ b.size && bytes b 24 &&& 1 == incremental.toNat && bytes b 25 == 2)
    "invalid static placement header"
  let flags := Relr.Store.read (bytes b) 112 n
  need (flags.all fun f => [0,8,16,32].contains (mode f)) "conflicting cache modes"
  let sizes := 112+round8 n
  let sections := sizes+round8 (4*(flags.filter sized).length)
  let windows := sections+8*(flags.filter hashed).length
  let snapshots := if incremental then 2*round8 (4*n) else 0
  let sym := windows+8*(flags.filter relocated).length+snapshots+round8 (4*number b 28 4)
  let start := sym + 8*(number b 32 4 + number b 44 4) + 16*number b 68 4
  need (start+16*count ≤ b.size) "truncated placement jobs"
  let mut jobs := []
  for i in [:count] do
    let p := start+16*i
    let sec := number b p 4
    let size := number b (p+4) 4
    let file := number b (p+8) 8
    need (sec > 0 && sec < n && (size == 0) == (file == 2^64-1)) "invalid copy job"
    jobs := Job.mk sec size file :: jobs
  return ⟨b,flags,sizes,sections,windows,jobs.reverse⟩

structure Cell where
  value : Nat
  offset : Nat
  deriving Repr, DecidableEq

def field (data : ByteArray) (base width : Nat) (earlier : List Nat) (flag : Nat)
    (present : Nat → Bool) : Cell :=
  if present flag then
    let off := base + width*(earlier.filter present).length
    ⟨number data off width,off⟩
  else ⟨0,0⟩

structure Previous where
  flag : Nat
  size : Cell
  hash : Cell
  window : Cell
  region : Option (Nat × Nat)
  table : Bool
  deriving Repr

def row (b : Blob) (i f : Nat) : Previous :=
  let prefixFlags := b.flags.take i
  let region := (b.jobs.reverse.find? (·.sec == i)).map (fun j => (j.file,j.size))
  let sym := number b.data 26 2
  let eh := number b.data 64 4
  ⟨f,field b.data b.sizes 4 prefixFlags f sized,field b.data b.sections 8 prefixFlags f hashed,
    field b.data b.windows 8 prefixFlags f relocated,region,
    (sym != 65535 && i == sym) || (eh != 2^32-1 && i == eh)⟩

end LinkPatch.Stored
