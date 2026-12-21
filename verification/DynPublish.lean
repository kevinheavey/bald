import IndexedList
import DynDemand
import DynLinkImage

/-! Join DSO demand with placement, provider lookup, physical symbol and
version words, merged payload, and ordered symbolic and relative records.
One public data export follows the import prefix. -/
namespace Relr.Dynamic.Publish
open Select Demand Elf

/-- In GNU mode the native x86-64 scan assigns slots on the first
live relocation. LLD uses global insertion ranks from the symbol
tables. Declarations may precede uses in a different order. -/
def firstUse (c : Options) (os : List Gc.UnitFile) :=
  let xs := Link.slots c.cmd os
  os.flatMap fun o => (Link.references xs o).filterMap fun r =>
    let i := (Flow.Input.relAt o.b r.table r.index).sym
    o.symbols[i]?.map Gc.Sym.name

def imports (c : Options) (os : List Gc.UnitFile) :=
  let ns := ((names c os).filter (alive os c.cmd.gc)).eraseDups
  if c.cmd.lld then ns else
    let uses := firstUse c os
    ns.mergeSort (fun x y => uses.idxOf x ≤ uses.idxOf y)

def command (c : Options) (os : List Gc.UnitFile) : Link.Cmd :=
  {c.cmd with imports := imports c os}

def binding (c : Options) (scope : List Library) (img : Mixed.Image) (e : Nat × NameBytes) : Bool :=
  let n := e.2
  let q := query c n
  match Select.resolve scope q, img.raw[e.1+1]?, img.ver.entries[e.1+1]?.join with
  | some (d,s), some r, some v =>
    r.name == n && r.info == 16 + (metadata scope q).kind && r.shndx == 0 &&
    some v.name == s.version && v.provider == some d.soname && !v.hidden &&
    img.ver.requirements.contains (d.soname,v.name)
  | _,_,_ => false

def Bound (c : Options) (libs : List Library) (img : Mixed.Image) (e : Nat × NameBytes) : Prop :=
  let n := e.2
  let q := query c n
  ∃ d s r v, Select.resolve libs q = some (d,s) ∧
    (∃ pre post, libs = pre ++ d::post ∧ ∀ a ∈ pre, definition a n = none) ∧
    img.raw[e.1+1]? = some r ∧ r.name = n ∧ r.info = 16 + (metadata libs q).kind ∧ r.shndx = 0 ∧
    img.ver.entries[e.1+1]?.join = some v ∧ some v.name = s.version ∧ v.provider = some d.soname ∧
    v.hidden = false ∧ (d.soname,v.name) ∈ img.ver.requirements

theorem bound {c : Options} {libs : List Library} {img : Mixed.Image} {e : Nat × NameBytes}
    (h : binding c libs img e) : Bound c libs img e := by
  unfold binding at h
  dsimp only at h
  split at h
  · rename_i d s r v found row ver
    simp at h
    obtain ⟨⟨⟨⟨⟨⟨n,k⟩,z⟩,a⟩,b⟩,hidden⟩,req⟩ := h
    exact ⟨d,s,r,v,found,((Select.winner ..).mp found).2,row,n,k,z,ver,a,b,hidden,req⟩
  · contradiction

def expected (c : Options) (os : List Gc.UnitFile) (ds : List Library) :=
  let qs := (imports c os).map (query c)
  LayoutWriter.words 0 false (qs.map (item (scope c os ds)) ++ [.definition false false none none])

def physical (img : Mixed.Image) : Option (List Nat) := do
  let va ← img.dir.ts.lookup 0x6ffffff0
  let off ← Mapping.mapRange img.dir.ss img.src.bytes.size va (img.raw.length*2)
  return (List.range img.raw.length).map fun i => number img.src.bytes (off+i*2) 2

structure Result where
  mixed : Mixed.Image
  plan : Link.Plan
  image : Portable.Image
  records : List Parity.Request

def verify (c : Options) (x : Link.Input) (ds : List Library) (b : ByteArray) :
    Except String Result := do
  let img ← Mixed.image ⟨b,0,none⟩
  let os ← Demand.verify c x ds img
  let ns := imports c os
  need (c.sweep && !ns.isEmpty && img.raw.length == ns.length+2 &&
    ns.indexed.all (binding c (scope c os ds) img) && img.ver.weakRequirements.isEmpty &&
    physical img == some (expected c os ds)) "version or provider differs"
  let (p,out,rs) ← Link.verify (command c os) x b
  return ⟨img,p,out,rs⟩

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

theorem verified {c : Options} {x : Link.Input} {ds : List Library} {b : ByteArray} {r : Result}
    (ok : verify c x ds b = .ok r) :
    let os := r.plan.os
    let cmd := command c os
    let rows := Link.rows .X86_64 cmd.options cmd.mode r.image r.plan.files
    Demand.verify c x ds r.mixed = .ok os ∧
    r.mixed.dir.needed = (scope c os ds).map Library.soname ∧
    physical r.mixed = some (expected c os ds) ∧
    (∀ e ∈ cmd.imports.indexed, Bound c (scope c os ds) r.mixed e) ∧
    Link.Planned cmd x r.plan ∧
    (∃ ss d, Flow.Input.sections b false = .ok ss ∧ Flow.Input.find ss ".data" 1 = .ok d ∧
      d.addr = r.plan.row.v ∧ d.off = r.plan.row.f ∧ d.size = r.plan.payload.length ∧
      Store.read (bytes b) d.off d.size = r.plan.payload) ∧
    rows.Perm ((Backend.runs .X86_64 cmd.options r.plan.files).flatten.map Prod.snd) ∧
    r.records.length = rows.length ∧ ∀ i rec, rows[i]? = some rec →
      Link.Origin .X86_64 cmd.options r.plan.files rec ∧
      ∃ q, r.records[i]? = some q ∧ q.ordinal = i ∧ q.plt = false ∧
        Wire.Decoded (Wire.layout .X86_64).t rec q := by
  unfold verify at ok
  obtain ⟨img,_,ok⟩ := Dir.bound ok
  obtain ⟨os,hd,ok⟩ := Dir.bound ok
  dsimp only at ok
  obtain ⟨_,checks,ok⟩ := Dir.bound ok
  obtain ⟨⟨p,out,rs⟩,hv,ok⟩ := Dir.bound ok
  cases ok
  have facts := passed checks
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at facts
  obtain ⟨_,_,loaded,needed,_⟩ := Demand.verified hd
  obtain ⟨_,hp,_,_,data,_,pub⟩ := Link.verified hv
  have same : Link.units c.cmd x = .ok p.os := hp.chosen
  rw [loaded] at same
  cases same
  exact ⟨hd,needed,facts.2,fun e he => bound (facts.1.1.2 e he),hp,data,pub⟩

end Relr.Dynamic.Publish
