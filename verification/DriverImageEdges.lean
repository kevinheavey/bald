import DriverScopeJoinMeaning
import DriverImageEdgesNames
import DriverImageEdgesStores
import DriverPCNumberExamples
import DriverScopeJoinWriter
import FieldMeans

/-! Read the selected PC32 use on the very case that owes Contents.edges.
The displacement is signed and the two addresses need not be adjacent.
The linker-defined names are checked separately on this same case. -/
namespace LinkReference.Equivalence.DriverImageEdges
open SystemLink SystemLink.Meaning Relr.Mapping
open DriverPCNumber.Examples (pc32 code livePair)
open DriverProductionObserve DriverScopeJoin
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure Readback (l : Placement) (f : File) : Prop where
  edges : (placed l f).edges = true
  row : (placed l f).data 0 = code ∧ code.relocs = #[pc32]
  resolved : (placed l f).place ((placed l f).link.key 0 pc32.symbol) = .inside 1 1 0
  source : (placed l f).home (0,1) 0 = some l.caller
  target : (placed l f).home (1,1) 0 = some l.provider
  position : (placed l f).near (l.caller+3) 4 = some l.offset
  word : (placed l f).number (l.caller+3) 4 =
    some (CoreLink.Patch.word 4 (delta l.caller l.provider))
  signed : (placed l f).displacement (l.caller+3) 4 = some (delta l.caller l.provider)
  leads : (placed l f).leads (l.caller+3) = some l.provider
  field : (placed l f).field l.caller 0 ((placed l f).data 0) pc32 DriverSignedDisp.pc = some (3,4)
  changes : (placed l f).changes l.caller 0 ((placed l f).data 0) = some [(3,4)]

variable {l : Placement} {f : File} {b : ByteArray}

private theorem selected (h : Located l b) (f : File) :
    let c := placed l f
    c.place (c.link.key 0 pc32.symbol) = .inside 1 1 0 ∧
    FieldMeans.Reaches c 0 (c.data 0) pc32 l.provider := by
  let c := placed l f
  let k := c.link.key 0 pc32.symbol
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,place⟩ := livePair
  have loc : c.place k = .inside 1 1 0 := place
  have dyn : c.dynamic k = false := by
    rw [Case.dynamic,show c.plan.dynamic k = false by
      change pilot.plan.dynamic (pilot.link.key 0 pc32.symbol) = false
      kernel_rfl,Bool.false_and]
  have direct : c.indirect k = false := by
    rw [Case.indirect,show (c.plan.kind k == 10) = false by
      change (pilot.plan.kind (pilot.link.key 0 pc32.symbol) == 10) = false
      kernel_rfl,Bool.false_and]
  have moves : c.immobile k = false := by rw [Case.immobile,loc,Bool.and_false]
  have ordinary : Case.mergeable (c.link.source.files[1]!.sections[1]!) = false := by
    change Case.mergeable (pilot.link.source.files[1]!.sections[1]!) = false
    kernel_rfl
  have home : c.home (1,1) 0 = some l.provider := by
    simp only [Case.home,show c.places = l.places from rfl,h.target,Option.map_some,Nat.add_zero]
  have stands (n : Int) (seen : Bool) : c.stands k l.provider n seen = true := by
    simp only [Case.stands,loc,dyn,direct,ordinary,Bool.false_eq_true,ite_false,home,beq_self_eq_true]
  refine ⟨loc,?_⟩
  change FieldMeans.Reaches c 0 (c.data 0) pc32 l.provider
  unfold FieldMeans.Reaches
  split
  · change c.reaches k l.provider = true
    simp only [Case.reaches,dyn,Bool.false_eq_true,ite_false,loc,moves,stands]; rfl
  · exact ⟨moves,stands _ _⟩

private theorem walk {c : Case} {src : Nat} {part : SystemLink.Contribution}
    (one : part.relocs = #[pc32])
    (field : c.field src 0 part pc32 DriverSignedDisp.pc = some (3,4)) :
    c.changes src 0 part = some [(3,4)] := by
  have step := SectionMeans.walk (c := c) (base := src) (file := 0) (d := part)
    (start := none) (keeps := fun _ => false) (joins := fun _ => false)
    (what := fun _ => (3,4)) ?_ (fun _ => rfl) ?_ (fun _ _ => rfl)
  · rw [step,one]; rfl
  · intro n lt mark
    rw [one] at lt mark
    have : n = 0 := by simp at lt; omega
    subst n
    simp [SectionMeans.anchors,pc32] at mark
  · intro n lt _
    rw [one] at lt
    have : n = 0 := by simp at lt; omega
    subst n
    rw [one]
    exact ⟨rfl,DriverSignedDisp.pc,rfl,field⟩

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {r : Sites T ε G P R D L}
  {calls : LinkRoutes.Calls T} {x us} {prep : DriverProductionObserve.Prepared calls x us} {a : R} {d : D}

theorem read (o : Output r prep a d) (h : Located l o.jobs.image)
    (patch : Patch o l.offset (delta l.caller l.provider))
    (fit : -2^31 ≤ delta l.caller l.provider ∧ delta l.caller l.provider < 2^31)
    (opened : File.open o.jobs.image l.places.startup = .ok f) : Readback l f := by
  let c := placed l f
  obtain ⟨bytes,_,segs,tags,entries⟩ := h.view opened
  have mem : l.text ∈ c.view.segments := segs.symm ▸ h.textRow
  have low := h.low
  have high := h.high
  have near : c.near (l.caller+3) 4 = some l.offset :=
    (certified_iff f.read.layout).mpr ⟨_,mem,h.textLoad,by omega,by omega,by omega,rfl⟩
  have well := List.all_eq_true.mp f.read.layout _ mem
  simp only [h.textLoad,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at well
  obtain ⟨sz,top,_⟩ := of_decide_eq_true well.1
  have small : l.provider < 2^64 := by
    have := h.providerHigh
    unfold limit at top
    omega
  have num : c.number (l.caller+3) 4 = some (CoreLink.Patch.word 4 (delta l.caller l.provider)) := by
    rw [Case.number,near,Option.map_some,show c.bytes = o.jobs.image from bytes,written o patch fit]
  have signed : c.displacement (l.caller+3) 4 = some (delta l.caller l.provider) := by
    rw [Case.displacement,num,Option.map_some,FieldMeans.signed_back (.inr (.inr (.inl rfl))) fit.1 fit.2]
  have stable : f.still (l.caller+3) 4 = true := by
    unfold File.still View.writes
    rw [tags,entries]
    split <;> rfl
  obtain ⟨resolved,reaches⟩ := selected h f
  have field : c.field l.caller 0 (c.data 0) pc32 DriverSignedDisp.pc = some (3,4) :=
    FieldMeans.relative (.inr (.inr (.inl rfl))) small rfl fit.1 fit.2 ⟨num,stable⟩ reaches
  have row : c.data 0 = code := by change part 0 = code; kernel_rfl
  have one : code.relocs = #[pc32] := by kernel_rfl
  refine ⟨h.edges opened,⟨row,one⟩,resolved,?_,?_,near,num,signed,?_,field,
    walk (row ▸ one) field⟩
  · change (l.places.base[(0,1)]?).map (·+0) = _
    rw [h.source]; rfl
  · change (l.places.base[(1,1)]?).map (·+0) = _
    rw [h.target]; rfl
  · change c.leads _ = _
    rw [Case.leads,signed,Option.map_some]
    unfold delta
    congr 1
    omega

/-- Other conditions remain on the same reader. In particular the section
proof may use the computed change list without repeating the PC32 check. -/
structure Remaining (c : Case) : Prop where
  layout : DriverOwesJoin.Layout c
  sections : c.sections = true
  routines : c.routines = true
  slots : c.slots = true
  featured : c.featured = true
  resolvers : c.resolvers = true
  guarded : c.guarded = true
  arrays : c.startsAndStops = true

def image (o : Output r prep a d) (h : Located l o.jobs.image)
    (patch : Patch o l.offset (delta l.caller l.provider))
    (fit : -2^31 ≤ delta l.caller l.provider ∧ delta l.caller l.provider < 2^31)
    (kind : Relr.Elf.number o.jobs.image 16 2 = 2)
    (interp : DriverNoInterpreter.NoInterp o.jobs.image) (count : l.places.count = 0)
    (bare : DriverTraceOwes.noHeader o.jobs.image = true)
    (rest : ∀ f, File.open o.jobs.image l.places.startup = .ok f →
      Readback l f → Remaining (placed l f)) : DriverScopeJoin.Image o.jobs.image where
  extra := []
  places := l.places
  startup := l.startup
  allowed := rfl
  empty := h.empty
  headers := h.headers
  kind := kind
  interp := interp
  count := count
  bare := bare
  fields := by
    intro file opened
    have pc := read o h patch fit opened
    have q := rest file opened pc
    exact ⟨q.layout,⟨q.sections,q.routines,pc.edges,q.slots,q.featured,q.resolvers,q.guarded⟩,q.arrays⟩

/-- Project the native assignment once. The caller and staged link return
the very buffer that is opened, at the projected startup endpoints. -/
theorem returned {n : Native T ε G P R D L} {u : Caller n}
    {front : DriverProductionRoot.Front T} {tail : LinkRoutes.Calls T} {fs : CoreLink.Files}
    (e : Execution u front tail fs) (bound : n.bind e.pop = .ok a)
    (checked : n.diagnose e.pop a = .ok d) (o : Output n e.prep a d)
    (project : T.Shape → T.Addresses → Placement)
    (h : Located (project o.plan.frames o.plan.addresses) o.jobs.image)
    (scalar : Scalar o l.offset l.caller l.provider) (span : l.text.filesz ≤ 2^31)
    (native : project (n.frames o.native) (n.addresses o.native) = l) :
    u.run fs DriverFreshExits.argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (DriverProductionRoot.calls front tail) fs DriverFreshExits.argv =
      some o.jobs.image ∧
    ∃ file, File.open o.jobs.image l.places.startup = .ok file ∧
      file.bytes = o.jobs.image ∧ Readback l file := by
  rw [o.frames,o.addresses] at native
  rw [native] at h
  have fit : -2^31 ≤ delta l.caller l.provider ∧ delta l.caller l.provider < 2^31 := by
    have := h.low
    have := h.high
    have := h.providerLow
    have := h.providerHigh
    unfold delta
    omega
  obtain ⟨run,link⟩ := e.image bound checked o
  obtain ⟨file,opened,bytes,_⟩ := h.headers.opened l.startup
  rw [← h.empty] at opened
  exact ⟨run,link,file,opened,bytes,read o h scalar.patch fit opened⟩

#print axioms read
#print axioms image
#print axioms returned
end LinkReference.Equivalence.DriverImageEdges
