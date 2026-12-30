import LinkPicAuditPie
import LinkPicRuntime
import LinkPicDirectLoad
import LinkReferenceFrameAudit
import RelrByteStore

/-! Audit a file from another linker that combines GOT references with a
TLS template or compact unwind tables. The startup code of a static PIE
is outside this contract, as in the plain PIC audit. The program headers
give the template, the unwind index and the relative relocations. The
input objects and their recovered addresses give every expected value. -/
namespace LinkReference.Pic.Audit.External
open LinkObjects LinkPlan LinkLayout Relr.Elf

/-- `body` holds the parts with an address in a load. TLS parts have a
place in the template and `all` holds both. -/
structure View where
  body : Job
  all : Job
  tls : List Part

def View.of (job : Job) : View :=
  let (tls,rest) := job.parts.partition fun p => isTls p.flags
  let of := fun ps : List Part => {job with parts := ps, source := {job.source with blocks := ps.map Part.block}}
  ⟨of rest,of (rest ++ tls),tls⟩

/-- Lower the TLS references of the input against the observed template.
Frame records replace whole unwind sections. -/
def view (src : Runtime.ScriptFrames.Input) (h : Tls.Audit.Template) : View :=
  let tp := Tls.Audit.pointer h
  let lower := fun p : Part => { p with block := { p.block with
    sites := p.block.sites.map (Combined.lowerTls (LinkResolve.lookup src.job.source.input) tp
      (Tls.Audit.start h) p) } }
  let parts := (src.job.parts.filter fun p => !p.block.unwind).map lower
  .of {src.job with parts, threadPointer := some tp, source := {src.job.source with gc := false}}

/-- The same references as a plain fixed executable resolves them. No
boundary symbol is supplied here, so only a definition or a missing weak
symbol permits a direct load. -/
def View.resolution (v : View) : Fixed.Resolution := ⟨v.all,false,[],[],[]⟩

/-- GNU ld can turn a GOT load of a fixed executable into a direct one. -/
def Reads (relax pie : Bool) (v w : View) : Prop :=
  w = v ∨ pie = false ∧ ∃ opcode q, DirectLoad.alternate v.resolution relax opcode = some q ∧ w = .of q

/-- Code and data come from labels or incoming references, as in a plain
PIC file. Then place each TLS part in the template. -/
def locate (v : View) (h : Tls.Audit.Template) (b : ByteArray) (relax pie stripped : Bool) :
    ResultOf Layout := do
  let ps := segments b
  let rounds := v.all.parts.length
  let discover := Audit.discover v.all b ps relax rounds
  let kind := if pie then 3 else 2
  let notes ← NoteAudit.hints v.body b stripped kind
  let follow := fun _ (_ : Nat) => discover
  let known ← if stripped then do
      let some xs := StartupAudit.extend v.body b ps discover (discover (Stripped.seed v.body b ++ notes))
        | throw "cannot recover PIC startup fragments"
      pure xs
    else pure (notes ++ v.body.options.hints)
  let placed ← if stripped then do
      let some l := v.body.parts.mapM (Stripped.base ps known)
        | throw "cannot locate every PIC contribution from the entry point"
      pure (l ++ v.body.absoluteBases)
    else
      -- A .tdata initializer can hold the only pointer to other data.
      placementsFollowing v.body [] b pie follow (discover (Stripped.seed v.body b ++ known))
  if v.tls.isEmpty then return placed
  let hints := if stripped then known else discover (placed.map fun p => (p.id,p.address))
  let table ← if stripped then pure none else some <$> Tls.Audit.symbols b h kind
  let positions ← v.tls.mapM fun p => do
    let hint := hints.lookup p.block.id
    let found ← match table with
      | some f => labelBase v.all p f hint
      | none => pure hint
    let some pos := found | throw "unlocated TLS contribution"
    return Base.mk p.block.id pos (Tls.Audit.file h + (pos - Tls.Audit.start h))
  return positions ++ placed

/-- Every loaded part has its place, permissions and alignment, and each
retained slot has eight writable bytes. -/
def Placed (v : View) (b : ByteArray) (x : Placement) (pie : Bool) : Prop :=
  if pie then
    Stripped.bounded b ∧ b.size ≤ Relr.Mapping.limit ∧
    number b 24 8 = target x.layout v.body.start ∧
    Aligned v.body x.layout (loads b) ∧ DynamicMapped (loads b) ∧
    (∀ h ∈ loads b, h.segment.kind = 2 ∨
      Static b.size h v.body x.layout (Packing.ScriptLayout.tableSize b)) ∧
    (loads b).Pairwise NextLoad ∧
    (∀ p ∈ v.body.parts, LinkReference.Placement (roles v.body.options.sharedCode (loads b)) p (atId x.layout p.block.id))
  else Mapping v.body x.layout b

instance (v b x pie) : Decidable (Placed v b x pie) := by
  unfold Placed
  infer_instance

/-- An FDE covers bytes of one live code part. -/
def InCode (v : View) (rs : List Frames.Record) : Prop :=
  ∀ r ∈ rs, ∃ p ∈ v.body.parts, p.block.id = r.code ∧
    partPermissions p = 5 ∧ p.zeroFill = false ∧ 0 < r.len ∧ r.addend+r.len ≤ p.size

instance (v rs) : Decidable (InCode v rs) := by
  unfold InCode
  infer_instance

/-- What an accepted file means. The image covers the fields of code,
data and TLS initializers together with every slot. -/
structure Verified (v : View) (rs : List Frames.Record) (b : ByteArray) (h : Tls.Audit.Template)
    (x : Placement) (t : Unwind.Tables) (relax pie : Bool) : Prop where
  supported : Supported v.body
  placed : Placed v b x pie
  slots : ∀ k ∈ gotKeys v.all relax, ∃ s ∈ loads b, Houses (synthetic v.all 0 ".got" 8 3 8) (x.slot k) s
  fields : Valid (image v.all b x relax)
  template : Tls.Audit.Valid b v.tls x.layout h none 1
  code : InCode v rs
  /-- Code that subtracts a distance from the thread pointer reaches the
  start of the block, where the offsets after it begin. -/
  base : ∀ g ∈ v.all.options.moduleGap, g = 0 ∨ Tls.Audit.start h + g = Tls.Audit.pointer h
  frames : Frames.Stream.Correct b (rs.map (Frames.Audit.placed x.layout)) t

private def test (p : Prop) [Decidable p] (reason : String) : ResultOf (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error reason

/-- GNU ld can reserve a PLT relocation for a call to `__tls_get_addr` that
it then relaxes. The row stays as R_X86_64_NONE, which does nothing.
Leave such a table out of the directory, so that the strict reader sees
every row that acts. It still rejects a table with any other row. -/
def acting (b : ByteArray) : ResultOf ByteArray := do
  let (_,ss,dyn,ts) ← Relr.Elf.directory b
  let some p := ts.lookup 23 | return b
  let some n := ts.lookup 2 | throw "incomplete PLT relocation tags"
  let some off := Relr.Mapping.mapRange ss b.size p n | throw "unmapped PLT relocations"
  need (n % 24 == 0 && ts.lookup 20 == some 7 && (List.range (n/24)).all fun i =>
    number b (off+24*i+8) 8 == 0) "static PIE has PLT relocations"
  let rows := ts.filter fun t => ![2,3,20,23].contains t.1
  let wire := Relr.serialize 8 false (rows.flatMap fun t => [t.1,t.2])
  let some out := Relr.ByteStore.batch b
      [⟨dyn.offset,wire ++ List.replicate (dyn.filesz-wire.length) 0⟩]
    | throw "invalid dynamic directory"
  return out

/-- GNU ld can also keep the GOT slot of a call that it relaxed, together
with its relative relocation. No input refers to that slot. An action on
eight file-backed bytes of a writable load is harmless when they belong
to no contribution and no used slot. The unwind tables are read-only. -/
def Spare (v : View) (x : Placement) (b : ByteArray) (relax : Bool) (site : Nat) : Prop :=
  (∃ h ∈ loads b, h.segment.kind = 1 ∧ h.flags = 6 ∧
    h.segment.vaddr ≤ site ∧ site+8 ≤ h.segment.vaddr+h.segment.filesz) ∧
  (∀ p ∈ v.all.parts, let start := (atId x.layout p.block.id).address
    site+8 ≤ start ∨ start+p.size ≤ site) ∧
  ∀ k ∈ gotKeys v.all relax, site+8 ≤ (x.slot k).address ∨ (x.slot k).address+8 ≤ site

instance (v x b relax site) : Decidable (Spare v x b relax site) := by
  unfold Spare
  infer_instance

/-- Candidate fields for the actions which no input explains. -/
def surplus (fs : Manifest) (b : ByteArray) : Manifest :=
  match Relr.Elf.parse b with
  | .error _ => []
  | .ok e => (e.ops.filter fun a => !fs.any (·.site == a.site)).map fun a =>
    match a.explicitValue with
    | some v => ⟨a.site,.explicit,v⟩
    | none => ⟨a.site,.implicit,(field b e a.site).getD 0⟩

def merge (fs more : Manifest) : Manifest :=
  if more.isEmpty then fs else (fs ++ more).mergeSort fun a b => decide (a.site ≤ b.site)

/-- The loader directory has the relative actions that moving pointers
and slots need. Any other action is on spare bytes. -/
def Relocated (v : View) (x : Placement) (b : ByteArray) (relax pack : Bool) : Prop :=
  ∃ fs c more, relativeWords v.all x relax pack = .ok fs ∧ acting b = .ok c ∧
    (∀ f ∈ more, Spare v x b relax f.site) ∧ verifyRelative (merge fs more) c = true

private def relocated (v : View) (x : Placement) (b : ByteArray) (relax pie pack : Bool) :
    ResultOf (PLift (pie = true → Relocated v x b relax pack)) :=
  match pie with
  | false => .ok ⟨nofun⟩
  | true => match words : relativeWords v.all x relax pack with
    | .error e => .error e
    | .ok fs => match rows : acting b with
      | .error e => .error e
      | .ok c =>
        let more := surplus fs c
        if same : (∀ f ∈ more, Spare v x b relax f.site) ∧ verifyRelative (merge fs more) c = true then
          .ok ⟨fun _ => ⟨fs,c,more,words,rows,same.1,same.2⟩⟩
        else .error "inconsistent static PIE relocation table"

structure Accepted (src : Runtime.ScriptFrames.Input) (b : ByteArray) (relax pie pack : Bool) where
  template : Tls.Audit.Template
  observed : Tls.Audit.extract b = .ok template
  input : View
  reads : Reads relax pie (view src template) input
  placement : Placement
  stream : Frames.Stream.Snapshot
  decoded : Frames.Stream.read b src.records.length input.all.options.sharedCode = .ok stream
  verified : Verified input src.records b template placement stream.tables relax pie
  relative : pie = true → Relocated input placement b relax pack

def verify (src : Runtime.ScriptFrames.Input) (b : ByteArray) (h : Tls.Audit.Template)
    (observed : Tls.Audit.extract b = .ok h) (v : View) (relax pie pack stripped : Bool)
    (reads : Reads relax pie (view src h) v) : ResultOf (Accepted src b relax pie pack) := do
  need (!stripped || pcOnly v.all) "stripped GOT audit requires PC-relative uses"
  PropertyAudit.verify v.body b stripped (if pie then 3 else 2)
  let ⟨s,decoded⟩ ← Frames.Stream.readWithProof b src.records.length v.all.options.sharedCode
  let l ← locate v h b relax pie stripped
  let x := Audit.locate v.all b l (← tableBase v.all b pie) relax
  let supported ← test (Supported v.body) "unsupported runtime PIC input"
  let code ← test (InCode v src.records) "unsupported FDE range"
  let base ← test (∀ g ∈ v.all.options.moduleGap, g = 0 ∨ Tls.Audit.start h + g = Tls.Audit.pointer h)
    "wrong distance to the TLS module base"
  let template ← test (Tls.Audit.Valid b v.tls x.layout h none 1)
    "TLS template does not cover the selected contributions"
  let placed ← test (Placed v b x pie) "invalid runtime PIC program map"
  let slots ← test (∀ k ∈ gotKeys v.all relax, ∃ s ∈ loads b,
    Houses (synthetic v.all 0 ".got" 8 3 8) (x.slot k) s) "misplaced runtime GOT slot"
  let fields ← test (Valid (image v.all b x relax)) "observed bytes do not implement runtime PIC input"
  let frames ← test (Frames.Stream.Correct b (src.records.map (Frames.Audit.placed x.layout)) s.tables)
    "wrong live frames, unwind program or index order"
  let relative ← relocated v x b relax pie pack
  return ⟨h,observed,v,reads,x,s,decoded,⟨supported.down,placed.down,slots.down,fields.down,template.down,
    code.down,base.down,frames.down⟩,relative.down⟩

/-- Read the opcode at the candidate address of each load. The second
attempt checks every byte again. -/
@[macro_inline] private def opcodes (v : View) (h : Tls.Audit.Template) (b : ByteArray) (relax stripped : Bool) :
    LinkPlan.Site → Option Nat :=
  let known := match locate v h b relax false stripped with
    | .ok l => l.map fun (x : Base) => (x.id,x.address)
    | .error _ => []
  let ps := segments b
  fun a => (known.lookup a.owner).bind fun owner => word b 1 ps (owner+a.offset-2)

def check (src : Runtime.ScriptFrames.Input) (b : ByteArray) (relax pie pack stripped : Bool) :
    ResultOf (Accepted src b relax pie pack) :=
  match observed : Tls.Audit.extract b with
  | .error e => .error e
  | .ok h =>
    let v := view src h
    match verify src b h observed v relax pie pack stripped (.inl rfl) with
    | .ok x => .ok x
    | .error reason =>
      if fixed : pie = false then
        let opcode := opcodes v h b relax stripped
        match direct : DirectLoad.alternate v.resolution relax opcode with
        | none => .error reason
        | some q => match verify src b h observed (.of q) relax pie pack stripped
            (.inr ⟨fixed,opcode,q,direct,rfl⟩) with
          | .ok x => .ok x
          | .error _ => .error reason
      else .error reason

/-- From the start of the TLS block to the thread pointer. -/
def blockSize (b : ByteArray) : Nat :=
  match Tls.Audit.extract b with
  | .ok h => Tls.Audit.pointer h - Tls.Audit.start h
  | .error _ => 0

/-- An external image keeps its own layout and its own startup code. -/
def audit (opts : Options) (r : Request) (b : ByteArray) (stripped : Bool) : ResultOf Unit := do
  need r.options.script.isNone "external scripted runtime PIC audit is unsupported"
  let _ ← check (← Combined.input r) b opts.relax opts.pie opts.pack stripped

end LinkReference.Pic.Audit.External
