import LinkReferenceDynamicTlsUse
import LinkReferenceDynamicPack

/-! Local-dynamic and private global-dynamic accesses use this DSO's
module number. Pair their resolver calls separately from the
interposable TLSGD rows. Bound offsets by the original contribution. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Runtime (Record record)
open TlsUse (resolverName viaGot)

/-- GNU2 local-dynamic code requests the base of this module through
a descriptor and adds its DTPOFF32 fields separately. -/
def moduleName := ascii "_TLS_MODULE_BASE_"

def moduleSymbol (s : Objects.Symbol) :=
  s.name == moduleName && s.info == 0x16 && s.other == 0 && s.sect == 0 &&
    s.value == 0 && s.size == 0

structure Location where
  label : String
  value : Nat

structure Access where
  field : Nat
  symbol : Nat
  addend : Nat
  lookup : Bool
  label : String
  withinPart : Nat
  initial : Nat
  callKind : Nat
  gd : Bool := false

def callDelta (kind : Nat) := if viaGot kind then 6 else 5

def Access.start (u : Access) := u.field - if u.gd then 4 else if u.lookup then 3 else 0
def Access.delta (u : Access) := if u.gd then 8 else callDelta u.callKind
def Access.callField (u : Access) := u.field + u.delta
def Access.stop (u : Access) := (if u.lookup then u.callField else u.field)+4

def Access.input (u : Access) (helper : Nat) : List Record :=
  if u.lookup then
    [⟨u.field,if u.gd then 19 else 20,u.symbol,2^64-4,false⟩,⟨u.callField,u.callKind,helper,2^64-4,false⟩]
  else [⟨u.field,21,u.symbol,u.addend,false⟩]

def Access.call (u : Access) (i : Nat) : Reference := ⟨u.callField,i,".text",2^64-4⟩
def Access.indirect (u : Access) (i : Nat) : Dynamic.Access := ⟨u.callField,i,.call⟩

def Access.offset (u : Access) (m : Map) := addr m u.label - tlsBase m + u.withinPart

def targetByte (gs : List Batch.Group) (t : Location) (addend : Int) :
    Except String (Nat × Nat) := do
  let some g := gs.find? (·.piece.label == t.label) | throw "missing local TLS definition"
  let some x := g.slots.find? (fun p => p.addr ≤ t.value && t.value < p.addr+p.part.size)
    | throw "missing local TLS contribution"
  need (LinkObjects.isTls x.part.flags) "expected private STT_TLS"
  let v := (t.value : Int) + addend
  need (x.addr ≤ v && v < x.addr+x.part.size) "local TLS addend outside contribution"
  return (v.toNat,g.piece.content.getD v.toNat 0)

def decode (b : ByteArray) (f : FileInfo) (gs : List Batch.Group) (text : Section)
    (locate : Objects.Symbol → Except String Location) (r : Record) (k : Nat) :
    Except String Access := do
  let some sym := f.symbols[r.index]? | throw "bad local TLS symbol"
  let t ← locate sym
  let q := text.start+r.offset
  let gd := r.kind == 19
  let lookup := gd || r.kind == 20
  need ((lookup || r.kind == 21) && r.offset+4 ≤ text.size && number b q 4 == 0)
    "expected private TLS field"
  if gd then
    let use : TlsUse.Use := ⟨r.offset,r.index,⟨sym.name,.gd⟩,[],[],k⟩
    need (TlsUse.instructions b text use) "invalid private global-dynamic instruction sequence"
  else if lookup then
    need (k == 4 || viaGot k) "unpaired TLSLD relocation"
    need (r.offset ≥ 3 && r.offset+callDelta k+4 ≤ text.size &&
      number b (q-3) 3 == 0x3d8d48 &&
      ((k == 4 && number b (q+4) 5 == 0xe8) ||
        (viaGot k && number b (q+4) 6 == 0x15ff))) "invalid local-dynamic instruction sequence"
  let (v,initial) ← targetByte gs t (if lookup then 0 else LinkLayout.signed64 r.addend)
  return ⟨r.offset,r.index,r.addend,lookup,t.label,v,initial,k,gd⟩

def accesses (b : ByteArray) (f : FileInfo) (gs : List Batch.Group) (text : Section)
    (locate : Objects.Symbol → Except String Location) (rs : List Record) (helper : Nat) :
    Except String (List Access) := do
  let us ← (TlsUse.primary rs).mapM fun (r,k) => decode b f gs text locate r k
  need (rs == us.flatMap (·.input helper)) "unpaired TLSLD relocation or wrong addend"
  need (decide (us.Pairwise fun u v => u.stop ≤ v.start ∨ v.stop ≤ u.start))
    "overlapping local-dynamic fields"
  return us

def complete (us : List Access) :=
  let ld := us.filter (!·.gd)
  ld.isEmpty || (ld.any (·.lookup) && ld.any (!·.lookup))

def selectedRows (b : ByteArray) (ps : List Nat) (privateGD : Nat → Bool := fun _ => false) :=
  let gd := (ps.filter fun p => number b (p+8) 4 == 19 && privateGD (number b (p+12) 4)).map
    fun p => number b p 8
  let starts := (ps.filter fun p => number b (p+8) 4 == 20).map fun p => number b p 8
  ps.partition fun p =>
    let r := record b p false
    r.kind == 20 || r.kind == 21 || (r.kind == 19 && privateGD r.index) ||
      ((r.kind == 4 || viaGot r.kind) && ((gd.any fun off => r.offset == off+8) ||
        starts.any fun off => r.offset == off+callDelta r.kind))

def separate (b : ByteArray) (f : FileInfo) (gs : List Batch.Group) (text : Section)
    (locate : Objects.Symbol → Except String Location) (ps : List Nat) :
    Except String (List Access × List Nat) := do
  let (selected,rest) := selectedRows b ps fun i =>
    f.symbols[i]?.any fun s => (locate s).isOk
  if selected.isEmpty then return ([],rest)
  need (text.kind == 1 && text.flags &&& 7 == 6) "expected local TLS access in code"
  let some helper := f.symbols.toList.findIdx? fun s =>
    s.name == resolverName && s.sect == 0 && s.binding == 1 && (s.kind == 0 || s.kind == 2)
    | throw "missing local TLS resolver"
  let us ← accesses b f gs text locate (selected.map fun p => record b p false) helper
  return (us,rest)

end LinkReference.Dynamic.TlsLocal
