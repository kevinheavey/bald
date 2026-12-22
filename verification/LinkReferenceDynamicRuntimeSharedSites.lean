import LinkReferenceDynamicRuntimeLoad

/-! TLS in a language DSO. Named accesses can bind inside this object
or elsewhere in the namespace. Private GD and LD use a module-only
relocation, with a fixed second word, even in a preemptible DSO. -/
namespace LinkReference.Dynamic.RuntimeCompare.Shared
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open TlsCompare (initial)
open TlsUse (Use viaGot)

deriving instance DecidableEq for TlsLocal.Access
deriving instance DecidableEq for TlsLocal.StaticAccess

variable {x : Subject} {b : ByteArray}

def exports (x : Subject) := x.job.exports.filter (·.kind == 6)

def Defined (x : Subject) (o : Image) (v : Template) (i : Nat) (d : Relr.Dynamic.DynSym) :=
  0 < d.shndx ∧ d.shndx < 0xff00 ∧ d.value+o.size i ≤ v.size ∧
  ∃ e ∈ exports x, e.name = d.name ∧ e.size = o.size i ∧ 0 < e.size ∧
    ∃ l ∈ x.labels, l.name = e.name ∧ l.kind = 6 ∧ l.size = e.size ∧
      addr x.layout.spots l.label+l.offset = tlsBase x.layout.spots+d.value

def Symbol (x : Subject) (o : Image) (v : Template) (i : Nat) (d : Relr.Dynamic.DynSym) :=
  0 < i ∧ i ∉ o.ver.locals ∧ o.ver.entries[i]? = some none ∧
  d.info = 0x16 ∧ d.visibility = 0 ∧
  if (exports x).any (·.name == d.name) then Defined x o v i d
  else d.shndx = 0 ∧ d.value = 0

instance (x o v i d) : Decidable (Symbol x o v i d) := by unfold Symbol Defined; infer_instance

def Public (x : Subject) (o : Image) (v : Template) :=
  ((TlsUse.Public.definitions o).map (·.name)).Perm ((exports x).map (·.name)) ∧
  ∀ p ∈ o.raw.indexed, p.2.info%16 = 6 → Symbol x o v p.1 p.2

instance (x o v) : Decidable (Public x o v) := by unfold Public; infer_instance

def Named (s : Scan x b) (v : Template) (ref : Bool) (u : Use) (p : ImportSite) :=
  let a := p.access
  Caller s ref p.caller ∧ Footprint p.caller.label u ∧
  a.pc = p.caller.pc u.field ∧ (ref = true → a.relaxed = false) ∧
  (if a.relaxed then TlsCompare.Rewrite u (initial s.obj) a.pc
   else TlsCompare.original u (initial s.obj) a.pc) ∧
  Code s.obj s.rows (a.field u) 4 ∧ Target s.obj (a.field u) a.slot ∧
  (∃ d ∈ s.obj.raw[a.sym]?, d.name = u.slot.name ∧ Symbol x s.obj v a.sym d) ∧
  TlsUse.RowsAt (a.model u) a.slot a.sym a.plt s.rows ∧
  (a.model u = .ie → ((s.obj.dir.ts.lookup 30).getD 0).testBit 4 = true) ∧
  (a.model u = .gd → Imported s.obj a.helper TlsUse.service ∧
    Branch s.obj s.rows (a.pc+8) (viaGot u.callKind) a.cell a.helper)

instance (s : Scan x b) (v ref u p) : Decidable (Named s v ref u p) := by
  dsimp only [Named,TlsCompare.Rewrite]
  infer_instance

def offset (x : Subject) (u : TlsLocal.Access) := u.offset x.layout.spots

def Inside (x : Subject) (v : Template) (u : TlsLocal.Access) :=
  let i := offset x u
  i < v.size ∧ (if i < v.filesz then v.data[i]? else some 0) = some u.initial

def lookupSlot (o : Image) (p : Position) (u : TlsLocal.Access) := dest o (p.pc u.field)

def Private (s : Scan x b) (v : Template) (ref : Bool) (u : TlsLocal.Access) (p : Position) :=
  let o := s.obj
  let m := initial o
  let field := p.pc u.field
  let call := p.pc u.callField
  let q := lookupSlot o p u
  let i := o.raw.findIdx (·.name == TlsUse.resolverName)
  Caller s ref p ∧ covers p.label u.start (u.stop-u.start) = true ∧ Code o s.rows field 4 ∧
  if u.lookup then
    (if u.gd then
      peek 4 m (field-4) = 0x3d8d4866 ∧
      peek 4 m (field+4) = (if viaGot u.callKind then 0x15ff4866 else 0xe8486666) ∧ Inside x v u
    else peek 3 m (field-3) = 0x3d8d48) ∧
    Target o field q ∧ Record.mk q 16 0 0 false ∈ s.rows ∧
    Mapped o s.rows (q+8) 8 ∧ peek 8 m (q+8) = (if u.gd then offset x u else 0) ∧
    Imported o i TlsUse.service ∧
    Branch o s.rows call (viaGot u.callKind) (cell o call (viaGot u.callKind)) i
  else peek 4 m field = offset x u ∧ offset x u < 2^31 ∧ Inside x v u

instance (s : Scan x b) (v ref u p) : Decidable (Private s v ref u p) := by
  unfold Private Inside
  infer_instance

/-- GNU ld can use the IE cell of a private definition in place of
its descriptor. The rewritten call must be exactly a two-byte NOP. -/
def staticUse (o : Image) (p : Position) (u : TlsLocal.StaticAccess) :=
  if u.key.form == .desc && u.key.target.isSome && peek 3 (initial o) (p.pc u.field-3) == 0x058b48 then
    {u with key := {u.key with form := .ie}, before := [0x48,0x8b,5], after := [0x66,0x90]}
  else u

def Static (s : Scan x b) (v : Template) (ref : Bool) (u : TlsLocal.StaticAccess) (p : Position) :=
  let o := s.obj
  let m := initial o
  let field := p.pc u.field
  let q := dest o field
  let a := staticUse o p u
  let i := u.offset x.layout.spots
  Caller s ref p ∧ covers p.label u.start (u.stop-u.start) = true ∧ Code o s.rows field 4 ∧
  i < v.size ∧
  (if u.key.target.isSome then (if i < v.filesz then v.data[i]? else some 0) = some u.initial
   else u.key.form = .desc ∧ i = 0) ∧
  if u.direct then peek 4 m field = i ∧ i < 2^31
  else
    (ref = true → a = u) ∧
    Relr.Store.read m (field-a.before.length) a.before.length = a.before ∧
    Relr.Store.read m (field+4) a.after.length = a.after ∧ Target o field q ∧
    (∃ r ∈ s.rows, r = Record.mk q a.key.kind 0 i r.plt) ∧
    (a.key.form = .ie → ((o.dir.ts.lookup 30).getD 0).testBit 4 = true)

instance (s : Scan x b) (v ref u p) : Decidable (Static s v ref u p) := by
  unfold Static
  infer_instance

/-- If a private GD target also uses IE, GNU ld can replace the
entire 16-byte pair. The IE displacement occupies the old call field. -/
def gdAccess (u : TlsLocal.Access) : TlsLocal.StaticAccess :=
  ⟨u.field+8,⟨.ie,some (u.label,u.withinPart)⟩,u.initial,
    ExecTls.tpLoad ++ [0x48,0x03,0x05],[]⟩

def gdRewritten (o : Image) (p : Position) (u : TlsLocal.Access) :=
  u.gd && peek 4 (initial o) (p.pc u.field-4) == 0x048b4864

def Local (s : Scan x b) (v : Template) (ref : Bool) (u : TlsLocal.Access) (p : Position) :=
  if gdRewritten s.obj p u then
    ref = false ∧ u.lookup = true ∧ u.gd = true ∧ Static s v ref (gdAccess u) p
  else Private s v ref u p

instance (s : Scan x b) (v ref u p) : Decidable (Local s v ref u p) := by
  unfold Local
  infer_instance

def Used (o : Image) (named : List (Use × ImportSite)) (locals : List (TlsLocal.Access × Position))
    (fixed : List (TlsLocal.StaticAccess × Position)) (r : Record) :=
  (named.any fun p => p.2.uses p.1 r) ||
  (r.index == 0 && fixed.any fun p => !p.1.direct && (staticUse o p.2 p.1).key.kind == r.kind &&
    dest o (p.2.pc p.1.field) == r.offset) ||
  (r.index == 0 && locals.any fun p => p.1.lookup &&
    if gdRewritten o p.2 p.1 then
      r.kind == 18 && dest o (p.2.pc (gdAccess p.1).field) == r.offset
    else r.kind == 16 && lookupSlot o p.2 p.1 == r.offset)

structure Sites (s : Scan x b) (v : Template) (ref : Bool) where
  named : List (Use × ImportSite)
  locals : List (TlsLocal.Access × Position)
  fixed : List (TlsLocal.StaticAccess × Position)
  allNamed : named.map Prod.fst = x.imports
  allPrivate : locals.map Prod.fst = x.privateSites
  allFixed : fixed.map Prod.fst = x.staticSites
  definitions : Public x s.obj v
  valid : ∀ p ∈ named, Named s v ref p.1 p.2
  hidden : ∀ p ∈ locals, Local s v ref p.1 p.2
  installed : ∀ p ∈ fixed, Static s v ref p.1 p.2
  covered : ∀ r ∈ s.rows, tlsRow r = true → Used s.obj named locals fixed r = true

def sites (s : Scan x b) (v : Template) (ref : Bool) : Except String (Sites s v ref) := do
  let syms := s.syms
  let us ← x.imports.mapM fun u => do
    let f ← findCaller x s.obj syms ref u.start u.stop
    return (u,ImportSite.mk f (TlsCompare.atPC s.obj s.rows u (f.pc u.field)))
  let ls ← x.privateSites.mapM fun u => do
    let f ← findCaller x s.obj syms ref u.start u.stop
    return (u,f)
  let fs ← x.staticSites.mapM fun u => do
    let f ← findCaller x s.obj syms ref u.start u.stop
    return (u,f)
  let ⟨named⟩ ← Extended.require (us.map Prod.fst = x.imports) "missing shared TLS access"
  let ⟨privateSites⟩ ← Extended.require (ls.map Prod.fst = x.privateSites) "missing private TLS access"
  let ⟨fixed⟩ ← Extended.require (fs.map Prod.fst = x.staticSites) "missing private static TLS access"
  let ⟨defs⟩ ← Extended.require (Public x s.obj v) "different public TLS definitions"
  let ⟨ok⟩ ← Extended.require (∀ p ∈ us, Named s v ref p.1 p.2) "different named TLS access"
  let ⟨hidden⟩ ← Extended.require (∀ p ∈ ls, Local s v ref p.1 p.2) "different private TLS access"
  let ⟨installed⟩ ← Extended.require (∀ p ∈ fs, Static s v ref p.1 p.2) "different private static TLS access"
  let ⟨all⟩ ← Extended.require (∀ r ∈ s.rows, tlsRow r = true → Used s.obj us ls fs r = true)
    "unexpected shared TLS request"
  return ⟨us,ls,fs,named,privateSites,fixed,defs,ok,hidden,installed,all⟩

end LinkReference.Dynamic.RuntimeCompare.Shared
