import IndexedList
import DynScanFlow

/-! Scan, generate, order, publish and recover data/GOT relocation bytes.
The command-specified data and GOT bases are inputs to the plan. -/
namespace Relr.Dynamic.Scan
open Wire Order Portable Elf

structure Command where
  arch : Arch
  mode : Mode
  data : Nat
  got : Nat

structure Plan where
  obj : UnitFile
  groups : List (Group Row Use)
  frame : Frame
  files : Order.Runs

def Plan.table (p : Plan) := pool p.obj.arch p.frame p.files false

def plan (c : Command) (src : ByteArray) : Except String Plan := do
  let o ← parse c.arch src
  let gs ← scan o c.data
  let f := prepare o.arch c.mode.lld c.got gs
  let fs := Backend.runs o.arch {lld := c.mode.lld} [dataSites gs]
  return ⟨o,gs,f,fs⟩

def namesMatch (p : Plan) (c : Command) (img : Image) :=
  let dyn := dynsyms p.obj
  img.raw.length == dyn.length+1 && dyn.indexed.all fun z =>
    let s := z.2
    img.raw[z.1+1]?.any fun t => t.name == s.name && t.info == s.info &&
      (if s.shndx == 0 then t.shndx == 0 else t.shndx != 0 && t.value == c.data+s.value)

def readImplicit (img : Image) (r : Record) : Option Nat := do
  let t := img.hdr.arch
  let p ← Mapping.mapRange img.hdr.dir.ss img.src.bytes.size r.site t.width
  return uint img.src.bytes t.be p t.width

def output (a : Arch) (m : Mode) (syms : Symbols) (p : Pool) :=
  reorder a m syms p.records

def compareTable (a : Arch) (m : Mode) (img : Image) (p : Pool) :
    Except String (List Parity.Request) := do
  let tab ← span img.src img.hdr false
  let rs := output a m (Link.symbols img) p
  let t := (layout a).t
  need (img.hdr.arch == t && p.records.all (Link.writable a) &&
    tab.size == p.records.length*(layout a).step &&
    Store.read (bytes img.src.bytes) tab.base (data a rs).length == data a rs &&
    (!t.rel || rs.all (fun r => readImplicit img r == some (bits t r))))
    "physical table or implicit addend mismatch"
  Parity.requests img false

def verify (c : Command) (src disk : ByteArray) :
    Except String (Plan × Image × List Parity.Request) := do
  let p ← plan c src
  let img ← Parity.parseObject ⟨disk,0,none⟩
  need (namesMatch p c img) "symbol assignment mismatch"
  let qs ← compareTable p.obj.arch c.mode img p.table
  pure (p,img,qs)

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

theorem publication {a : Arch} {m : Mode} {img : Image} {p : Pool} {qs : List Parity.Request}
    (ok : compareTable a m img p = .ok qs) :
    let rs := output a m (Link.symbols img) p
    let t := (layout a).t
    (∃ tab, span img.src img.hdr false = .ok tab ∧
      tab.size = p.records.length * (layout a).step ∧
      Store.read (bytes img.src.bytes) tab.base (data a rs).length = data a rs) ∧
    rs.Perm (p.files.flatten.map Prod.snd ++ p.additional) ∧ qs.length = rs.length ∧
    ∀ i r, rs[i]? = some r → ∃ q, qs[i]? = some q ∧ q.ordinal = i ∧ q.plt = false ∧
      Decoded t r q ∧ (t.rel → readImplicit img r = some (bits t r)) := by
  unfold compareTable at ok
  obtain ⟨tab,ht,ok⟩ := Dir.bound ok
  obtain ⟨_,h,ok⟩ := Dir.bound ok
  have tests := passed h
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at tests
  obtain ⟨⟨⟨⟨arch,fit⟩,sz⟩,disk⟩,implicit⟩ := tests
  have valid : ∀ r ∈ p.records, Typed r ∧ Fits (layout a).t r := by
    intro r hr
    simpa only [Link.writable,Typed,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,
      acceptance] using fit r hr
  obtain ⟨perm,count,exactAt⟩ := Order.published a p m (Link.symbols img)
    img tab valid arch disk ht sz qs ok
  refine ⟨⟨tab,ht,sz,disk⟩,Order.exact_pool ..,count.trans perm.length_eq.symm,?_⟩
  intro i r hr
  obtain ⟨q,hq,ord,plt,dec⟩ := exactAt i r hr
  refine ⟨q,hq,ord,plt,dec,fun rel => ?_⟩
  exact (implicit.resolve_left (by simp [rel])) r (List.mem_iff_getElem?.mpr ⟨i,hr⟩)

theorem verified {c : Command} {src disk : ByteArray} {p : Plan} {img : Image} {qs : List Parity.Request}
    (ok : verify c src disk = .ok (p,img,qs)) :
    let rs := output p.obj.arch c.mode (Link.symbols img) p.table
    parse c.arch src = .ok p.obj ∧ p.obj.arch = c.arch ∧ p.obj.bytes = src ∧
    Parity.parseObject ⟨disk,0,none⟩ = .ok img ∧ img.src.bytes = disk ∧
    (∃ tab, span img.src img.hdr false = .ok tab ∧
      tab.size = p.table.records.length * (layout p.obj.arch).step ∧
      Store.read (bytes disk) tab.base (data p.obj.arch rs).length = data p.obj.arch rs) ∧
    Trace (policy p.obj c.data) (rows p.obj) p.groups ∧
    flattened p.groups = rows p.obj ∧ namesMatch p c img ∧
    p.files = Backend.runs p.obj.arch {lld := c.mode.lld} [dataSites p.groups] ∧
    p.frame = prepare p.obj.arch c.mode.lld c.got p.groups ∧
    valid p.frame ∧
    p.groups.map Group.lead = rows p.obj ∧
    qs.length + (gotUses p.groups).length =
      (rows p.obj).length + (distinct (gotUses p.groups)).length ∧
    rs.Perm (p.files.flatten.map Prod.snd ++ p.table.additional) ∧
    ∀ i r, rs[i]? = some r → ∃ q, qs[i]? = some q ∧ q.ordinal = i ∧ q.plt = false ∧
      Decoded (layout p.obj.arch).t r q ∧
      ((layout p.obj.arch).t.rel → readImplicit img r = some (bits (layout p.obj.arch).t r)) := by
  unfold verify at ok
  obtain ⟨pp,planOk,ok⟩ := Dir.bound ok
  obtain ⟨out,outOk,ok⟩ := Dir.bound ok
  obtain ⟨_,symbols,ok⟩ := Dir.bound ok
  obtain ⟨actual,ha,ok⟩ := Dir.bound ok
  cases ok
  obtain ⟨table,perm,count,rowsOk⟩ := publication ha
  have diskOk : img.src.bytes = disk := by rw [(Parity.parsed outOk).1]
  rw [diskOk] at table
  rw [perm.length_eq,List.length_append,List.length_map] at count
  unfold plan at planOk
  obtain ⟨o,ho,planOk⟩ := Dir.bound planOk
  obtain ⟨gs,hg,planOk⟩ := Dir.bound planOk
  cases planOk
  obtain ⟨_,walk,all⟩ := scanned hg
  obtain ⟨leads,total,files,refs⟩ := coverage walk c.mode.lld
  obtain ⟨arch,input,_⟩ := origin ho
  refine ⟨ho,arch,input,outOk,diskOk,table,walk,all,passed symbols,rfl,rfl,(prepared ..).1,leads,?_,perm,rowsOk⟩
  rw [count]
  simp only [Plan.table,generated refs]
  simp only [pool,files]
  omega

end Relr.Dynamic.Scan
