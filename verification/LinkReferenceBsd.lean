import LinkReferenceBsdOrder

/-! BSD ar can use a space-padded header name or embed a longer name.
Its little-endian ranlib records point to physical 60-byte headers.
Read them independently of the walk that assigns ELF input slots. -/
namespace LinkReference.Bsd
open LinkObjects Relr.Elf Relr.Elf.Objects

def extended (b : ByteArray) (pos : Nat) :=
  (b.extract pos (pos+3)).data == "#1/".toUTF8.data &&
    48 ≤ bytes b (pos+3) && bytes b (pos+3) ≤ 57

/-- Short BSD names occupy all 16 columns or have trailing spaces.
A slash belongs to the GNU archive grammar or a BSD extended name. -/
def shortName (b : ByteArray) (pos : Nat) : ByteArray :=
  let field := (b.extract pos (pos+16)).data.toList
  ⟨(field.reverse.dropWhile (· == 32)).reverse.toArray⟩

def short (b : ByteArray) (pos : Nat) :=
  let name := shortName b pos
  !name.data.isEmpty && name.data.all fun c => c != 47 && c != 0 && c != 10

def recognizes (b : ByteArray) := extended b 8 || short b 8

def nameWidth (b : ByteArray) (pos : Nat) : ResultOf Nat := do
  if extended b pos then
    let n ← Ar.decimal b (pos+3) 13
    need (0 < n) "bad BSD archive extent"
    return n
  need (short b pos) "bad BSD archive name"
  return 0

structure Header where
  offset : Nat
  next : Nat
  label : ByteArray
  data : ByteArray

/-- The decimal name length includes any NULs inserted for alignment.
A filename can contain spaces. Embedded NULs cannot hide a suffix. -/
def header (b : ByteArray) (pos : Nat) : ResultOf Header := do
  need (pos + 60 ≤ b.size &&
    bytes b (pos+58) == 96 && bytes b (pos+59) == 10) "bad BSD archive header"
  let width ← nameWidth b pos
  let n ← Ar.decimal b (pos+48) 10
  let stop := pos + 60 + n
  need (width < n && stop ≤ b.size &&
    (n % 2 == 0 || (stop < b.size && bytes b stop == 10))) "bad BSD archive extent"
  let name := if width == 0 then shortName b pos else b.extract (pos+60) (pos+60+width)
  let len := (name.data.toList.takeWhile (· != 0)).length
  need (len > 0 && (name.data.toList.drop len).all (· == 0)) "bad BSD archive name"
  return ⟨pos,stop + n%2,name.extract 0 len,b.extract (pos+60+width) stop⟩

def ranlib (b : ByteArray) (w strings stop : Nat) :
    Nat → Nat → Nat → List Ar.Entry → ResultOf (List Ar.Entry)
  | 0, _, cursor, acc => do
    need (cursor == stop) "extra BSD archive strings"
    return acc.reverse
  | n+1, p, cursor, acc => do
    need (cursor < stop && strings + number b p w == cursor) "bad BSD ranlib name offset"
    let name ← stringAt b cursor stop
    need (!name.isEmpty) "empty BSD archive symbol"
    let entry := Ar.Entry.mk (number b (p+w) w) (key name)
    ranlib b w strings stop n (p+2*w) (cursor+name.length+1) (entry::acc)

/-- ranlib's first word counts bytes of pairs, the next size counts
string bytes. Only final zero padding to an eight-byte boundary is allowed. -/
def readIndex (b : ByteArray) (order : Order) (wide : Bool) : ResultOf (List Ar.Entry) := do
  let w := if wide then 8 else 4
  need (2*w ≤ b.size) "truncated BSD archive index"
  let extent := number b 0 w
  let strings := 2*w+extent
  need (extent % (2*w) == 0 && strings ≤ b.size) "bad BSD ranlib size"
  let stop := strings + number b (w+extent) w
  need (stop ≤ b.size && (stop == b.size || (stop+7)/8*8 == b.size) &&
    (b.extract stop b.size).data.all (· == 0)) "bad BSD archive string extent"
  match order with
  | .physical => ranlib b w strings stop (extent/(2*w)) w strings []
  | .sorted => sortedPairs b w strings stop (extent/(2*w))

structure Directory where
  entries : Option (List Ar.Entry)
  order : Order
  start : Nat

def directory (b : ByteArray) (whole : Bool) : ResultOf Directory := do
  need ((b.extract 0 8).data == "!<arch>\n".toUTF8.data) "bad archive magic"
  let h ← header b 8
  if let some (order,wide) := indexKind h.label then
    return ⟨some (← readIndex h.data order wide),order,h.next⟩
  need whole "expected BSD archive index"
  return ⟨none,.physical,8⟩

def scan (b : ByteArray) : Nat → Nat → ResultOf (List Header)
  | 0, pos => do
    need (pos == b.size) "trailing BSD archive data"
    return []
  | fuel+1, pos => do
    if pos == b.size then return []
    let h ← header b pos
    return h :: (← scan b fuel h.next)

def rows (b : ByteArray) (d : Directory) := scan b ((b.size-d.start)/60) d.start

def member (decode : Ar.Reader) (mode : ReadMode) (base : Nat) (x : Nat × Header) :
    ResultOf Ar.Member := do
  let u ← decode (base+x.1) x.2.data mode
  return ⟨x.2.offset,x.2.data,Ar.published mode u.object,x.2.label⟩

def indexedMembers (b : ByteArray) (base : Nat) (whole : Bool) (mode : ReadMode)
    (decode : Ar.Reader) : ResultOf (List Header × List Ar.Member) := do
  let d ← directory b whole
  let hs ← rows b d
  let ms ← hs.indexed.mapM (member decode mode base)
  need (d.entries.all fun es => decide (canonical d.order es = canonical d.order (Ar.expected ms))) "BSD archive index mismatch"
  return (hs,ms)

def members (b : ByteArray) (base : Nat) (whole : Bool) (mode : ReadMode)
    (decode : Ar.Reader) : ResultOf (List ByteArray) := do
  return (← indexedMembers b base whole mode decode).1.map Header.data

end LinkReference.Bsd
