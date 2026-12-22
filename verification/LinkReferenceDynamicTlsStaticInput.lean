import LinkReferenceDynamicTlsLocalInput

/-! A DSO can bind an IE slot or a descriptor to a local or hidden
definition. GNU2 also permits a module-base descriptor followed by
DTPOFF32 operands. There is no symbol lookup or resolver import. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Runtime (Record record)

inductive StaticForm where
  | ie | desc | dtp
  deriving DecidableEq

abbrev PrivateTarget := Option (String × Nat)

structure StaticKey where
  form : StaticForm
  target : PrivateTarget
  deriving DecidableEq

def StaticKey.width (k : StaticKey) := if k.form == .ie then 8 else 16
def StaticKey.kind (k : StaticKey) := if k.form == .ie then 18 else 36

structure StaticAccess where
  field : Nat
  key : StaticKey
  initial : Nat
  before : List Nat
  after : List Nat

def StaticAccess.start (u : StaticAccess) := u.field-u.before.length
def StaticAccess.stop (u : StaticAccess) := u.field+4+u.after.length
def StaticAccess.direct (u : StaticAccess) := u.key.form == .dtp

def staticDecode (b : ByteArray) (f : FileInfo) (gs : List Batch.Group) (text : Section)
    (locate : Objects.Symbol → Except String Location) (r : Record) :
    Except String (StaticAccess × List Record) := do
  if r.kind == 21 then
    let d ← decode b f gs text locate r 4
    return (⟨r.offset,⟨.dtp,some (d.label,d.withinPart)⟩,d.initial,[],[]⟩,d.input 0)
  let some s := f.symbols[r.index]? | throw "bad private TLS symbol index"
  need (r.kind == 22 || r.kind == 34) "unexpected private TLS marker"
  let desc := r.kind == 34
  let use : TlsUse.Use := ⟨r.offset,r.index,⟨s.name,if desc then .desc else .ie⟩,[],[],4⟩
  need (TlsUse.instructions b text use) "invalid private TLS instruction sequence"
  let before := Relr.Store.read (bytes b) (text.start+use.start) 3
  let after := if desc then [0xff,0x10] else []
  if moduleSymbol s then
    need desc "expected a module-base descriptor"
    return (⟨r.offset,⟨.desc,none⟩,0,before,after⟩,use.input 0)
  let t ← locate s
  let (v,initial) ← targetByte gs t 0
  let k : StaticKey := ⟨if desc then .desc else .ie,some (t.label,v)⟩
  return (⟨r.offset,k,initial,before,after⟩,use.input 0)

def separateStatic (b : ByteArray) (f : FileInfo) (gs : List Batch.Group) (text : Section)
    (locate : Objects.Symbol → Except String Location) (ps : List Nat) :
    Except String (List StaticAccess × List Nat) := do
  let base := ps.any fun p =>
    let r := record b p false
    r.kind == 34 && f.symbols[r.index]?.any moduleSymbol
  let (selected,rest) := ps.partition fun p =>
    let r := record b p false
    (base && r.kind == 21) || ([22,34,35].contains r.kind &&
      f.symbols[r.index]?.any fun s => moduleSymbol s || (locate s).isOk)
  if selected.isEmpty then return ([],rest)
  need (text.kind == 1 && text.flags &&& 7 == 6) "expected private TLS accesses in code"
  let rs := selected.map fun p => record b p false
  need (base == rs.any (·.kind == 21)) "incomplete private module descriptor"
  let uses ← (TlsUse.primary rs).mapM fun (r,_) => staticDecode b f gs text locate r
  need (rs == uses.flatMap Prod.snd) "unpaired private TLS relocation or wrong addend"
  return (uses.map Prod.fst,rest)

end LinkReference.Dynamic.TlsLocal
