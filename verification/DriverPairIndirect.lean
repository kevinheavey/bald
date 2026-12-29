import DriverImageSlotsInventory
import DriverImageResolvers

/-! The stripped ld.bfd caller. Project the GOT and per-file IFUNC rows
together at the scan passed to shape. Project IPLT, IGOT and the optional
RELA index together at the layout passed to emit. -/
namespace LinkReference.Equivalence.DriverPairIndirect
open DriverPositiveExample DriverProductionObserve DriverScopeJoin
open DriverProductionRoot (Front calls)
open DriverImageResolvers SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

structure Sections where
  iplt : Nat
  igot : Nat
  rela : Option Nat

abbrev Rows := Nat → Option (Nat × Nat)

/-- assign-sections on x86-64. Only absence defaults to zero. A missing
row for a selected section cannot witness a successful assignment. -/
def address (row : Rows) (index : Option Nat) : Option Nat :=
  match index with
  | none => some 0
  | some i => (row i).map Prod.fst

structure Layout (T : LinkRoutes.Types) (L : Type) where
  sections : L → Option Sections
  row : T.Addresses → Rows
  iplt : L → Nat
  igot : L → Nat

variable {T : LinkRoutes.Types} {ε G P R D L K X B : Type} {r : Native T ε G P R D L}
  {u : Caller r} {f : Front T} {t : LinkRoutes.Calls T} {fs : CoreLink.Files}
  {e : Execution u f t fs} {a : R} {d : D}
  (v : View T L K) (l : Layout T L) (o : Output r e.prep a d)

/-- The section IDs here are the three fields of configure_ifunc_sections.
In particular, a present selector with no rela_iplt still owns an IGOT. -/
structure Assigned : Prop where
  selector : v.ifunc o.native = (l.sections o.native).map Sections.rela
  rows : v.sectionAt o.plan.addresses = l.row (r.addresses o.native)
  code : some (l.iplt o.native) =
    address (l.row (r.addresses o.native)) ((l.sections o.native).map Sections.iplt)
  words : some (l.igot o.native) =
    address (l.row (r.addresses o.native)) ((l.sections o.native).map Sections.igot)
  range : (placed v o).startup =
    bounds (l.row (r.addresses o.native)) ((l.sections o.native).map Sections.rela)

/-- X is the batch slice, B the collected GotTable. Instantiate returned
with the conjunction of batch and collect equations in
DriverImageSlots.production. Keep the resolver projection on that slice,
even when its provider contributed no requests. -/
structure ScanReturn (returned : X → B → Prop) (project : X → List (Scan K))
    (table : T.Slots → B) : Prop where
  install : ∀ xs b, returned xs b →
    (DriverImageSlots.scan o).map (fun s => (v.scans s,table s)) = some (project xs,b)
  count : ∀ xs b, returned xs b → (project xs).length = (r.postObjects d).length
  dispatched : ∀ xs b, returned xs b → ∀ s ∈ project xs,
    s.targets ≠ [] ∨ s.canonical.isSome = true →
      enabled ((r.postObjects d).map v.kindsOf) = true
  gathered : ∀ xs b, returned xs b → ∀ k ∈ v.keys o.plan.slots,
    ∃ s ∈ project xs, s.targets ≠ []
  parsed : (e.batch.map DriverProductionRoot.Raw.bytes).mapM kinds =
    some ((r.postObjects d).map v.kindsOf)
  configure : ∃ rest : Option Sections, l.sections o.native =
    if (v.keys o.plan.slots).isEmpty then none else rest

variable {returned : X → B → Prop} {project : X → List (Scan K)} {table : T.Slots → B}
  (h : ScanReturn v l o returned project table) (layout : Assigned v l o)
  {xs : X} {b : B} (ran : returned xs b)

include h in
theorem installed :
    ∀ ys g, returned ys g → (DriverImageSlots.scan o).map table = some g := by
  intro ys g run
  have pair := h.install ys g run
  erw [DriverImageSlots.scan,o.plan.hscan,Option.map_some] at pair ⊢
  exact congrArg some (congrArg Prod.snd (Option.some.inj pair))

include h layout ran in
theorem trace : Trace v o := by
  have pair := h.install xs b ran
  erw [DriverImageSlots.scan,o.plan.hscan,Option.map_some] at pair
  have same := congrArg Prod.fst (Option.some.inj pair)
  change v.scans o.plan.slots = project xs at same
  refine ⟨h.parsed,by rw [same]; exact h.count xs b ran,
    by rw [same]; exact h.dispatched xs b ran,
    by rw [same]; exact h.gathered xs b ran,?_,?_⟩
  · obtain ⟨rest,config⟩ := h.configure
    refine ⟨rest.map Sections.rela,?_⟩
    rw [layout.selector,config]
    split <;> rfl
  · rw [layout.rows,layout.selector,layout.range]

/-- The place argument for DriverImageSlots.production. -/
def place (shape : T.Shape) (addresses : T.Addresses) :=
  v.places o.plan.slots (t.sections shape) addresses

include h layout ran in
theorem paired (reads : DriverScopeDisk.Reads fs .caller) :
    table o.plan.slots = b ∧ project xs = [⟨[],none⟩,⟨[],none⟩] ∧
    v.keys o.plan.slots = [] ∧ l.sections o.native = none ∧
    l.iplt o.native = 0 ∧ l.igot o.native = 0 ∧
    (DriverImageSlots.assigned o (place (T := T) v o)).startup = some (0,0) := by
  obtain ⟨scans,keys,absent,empty⟩ := selected v o reads (trace v l o h layout ran)
  have pair := h.install xs b ran
  erw [DriverImageSlots.scan,o.plan.hscan,Option.map_some,scans] at pair
  have eq := Option.some.inj pair
  rw [layout.selector,Option.map_eq_none_iff] at absent
  have code := layout.code
  have words := layout.words
  rw [absent] at code words
  exact ⟨congrArg Prod.snd eq,(congrArg Prod.fst eq).symm,keys,absent,
    Option.some.inj code,Option.some.inj words,empty⟩

include h layout ran in
theorem written (reads : DriverScopeDisk.Reads fs .caller)
    (bound : r.bind e.pop = .ok a) (diagnosed : r.diagnose e.pop a = .ok d)
    (headers : DriverOpenStatic.Headers o.jobs.image) :
    u.run fs DriverFreshExits.argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (calls f t) fs DriverFreshExits.argv = some o.jobs.image ∧
    (∃ file, File.open o.jobs.image (placed v o).startup = .ok file ∧ file.bytes = o.jobs.image) ∧
    ∀ file, File.open o.jobs.image (placed v o).startup = .ok file →
      file.view.entries = [] ∧ ∀ extra, PC.program.allows extra = true →
        let c : Case := ⟨PC.program.grown extra,placed v o,file⟩
        c.slots = true ∧ c.resolvers = true := by
  obtain ⟨run,link,empty,opened,check⟩ := DriverImageResolvers.written v o reads
    (trace v l o h layout ran) bound diagnosed headers
  refine ⟨run,link,opened,fun file read => ⟨(check file read).1,fun extra allowed => ?_⟩⟩
  exact ⟨DriverImageSlots.slots o (place (T := T) v o) allowed (start := 0) empty read,
    (check file read).2 extra⟩

#print axioms installed
#print axioms trace
#print axioms paired
#print axioms written
end LinkReference.Equivalence.DriverPairIndirect
