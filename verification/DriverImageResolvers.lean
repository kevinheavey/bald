import DriverScopeJoinWriter
import DriverScopeJoinMeaning
import DriverScopeDisk

/-! The IFUNC part of the stripped GNU writer. Keep the scan vector in
file order, including the provider with no relocation. The selector's
outer option denotes IfuncSections, its inner option rela_iplt. -/
namespace LinkReference.Equivalence.DriverImageResolvers
open DriverPositiveExample DriverProductionObserve DriverScopeJoin
open DriverProductionRoot (Front Raw calls)
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- SymbolFeatures.observe reads the low nibble, including undefined symbols.
Do not treat a failed object read as an empty symbol table. -/
def kinds (b : ByteArray) : Option (List Nat) :=
  (Relr.Elf.Objects.readInfoAs 8 1 b).toOption.map fun f => f.symbols.toList.map (·.kind)

theorem symbols : kinds PC.first = some [0,0,0] ∧ kinds LinkShared.second = some [0,0] := by
  decide +kernel

variable {T : LinkRoutes.Types} {ε G P R D L K : Type} {r : Native T ε G P R D L}
  {u : Caller r} {f : Front T} {t : LinkRoutes.Calls T} {fs : CoreLink.Files}
  {e : Execution u f t fs} {a : R} {d : D}

/-- The two buffers are the ones handed to eager, even with unrelated
files on the disk and arbitrary object stamps. -/
theorem inputs (e : Execution u f t fs) (reads : DriverScopeDisk.Reads fs .caller) :
    e.batch.map Raw.bytes = [PC.first,LinkShared.second] := by
  obtain ⟨len,rows⟩ := DriverProductionRoot.expand_iff.mp e.opened
  obtain ⟨b,x,ha,_,left⟩ := rows 0 (by decide)
  obtain ⟨c,y,hb,_,right⟩ := rows 1 (by decide)
  have ba : b = PC.first := Option.some.inj (ha.symm.trans reads.readA)
  have cb : c = LinkShared.second := Option.some.inj (hb.symm.trans reads.readB)
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  match i with
  | 0 => rw [left,ba]; rfl
  | 1 => rw [right,cb]; rfl
  | i+2 =>
    change e.batch.length = 2 at len
    rw [List.getElem?_eq_none (by omega)]
    rfl

structure Scan (K : Type) where
  targets : List K
  canonical : Option (List K)

/-- Projections of the native values. Keep absent section distinct from
a failed section lookup. The latter cannot supply startup endpoints. -/
structure View (T : LinkRoutes.Types) (L K : Type) where
  kindsOf : T.Object → List Nat
  scans : T.Slots → List (Scan K)
  keys : T.Slots → List K
  ifunc : L → Option (Option Nat)
  sectionAt : T.Addresses → Nat → Option (Nat × Nat)
  places : T.Slots → T.Sections → T.Addresses → SystemLink.Meaning.Places

def bounds (row : Nat → Option (Nat × Nat)) (sections : Option (Option Nat)) :
    Option (Nat × Nat) :=
  match sections.join with
  | none => some (0,0)
  | some i => (row i).map fun (addr,size) => (addr,addr+size)

def enabled (xs : List (List Nat)) : Bool := xs.any (·.contains 10)

variable (v : View T L K) (o : Output r e.prep a d)

def placed : SystemLink.Meaning.Places :=
  v.places o.plan.slots (t.sections (r.frames o.native)) (r.addresses o.native)

/-- Local transport obligations at the post-diagnosis scan, gather and
assignment. The x86 loop's only pushes to either field are in scan_ifunc,
under IFUNCS. Gather needs an origin for each new key, even after alias
sharing and retain_direct. The nonempty configure arm is unrestricted.
These are caller contracts, not a translation of the Rust functions. -/
structure Trace : Prop where
  parsed : (e.batch.map Raw.bytes).mapM kinds =
    some ((r.postObjects d).map v.kindsOf)
  count : (v.scans o.plan.slots).length = (r.postObjects d).length
  dispatched : ∀ s ∈ v.scans o.plan.slots, s.targets ≠ [] ∨ s.canonical.isSome = true →
    enabled ((r.postObjects d).map v.kindsOf) = true
  gathered : ∀ k ∈ v.keys o.plan.slots, ∃ s ∈ v.scans o.plan.slots, s.targets ≠ []
  configure : ∃ rest : Option (Option Nat), v.ifunc o.native =
    if (v.keys o.plan.slots).isEmpty then none else rest
  assign : (placed v o).startup = bounds (v.sectionAt o.plan.addresses) (v.ifunc o.native)

theorem selected (reads : DriverScopeDisk.Reads fs .caller) (h : Trace v o) :
    v.scans o.plan.slots = [⟨[],none⟩,⟨[],none⟩] ∧ v.keys o.plan.slots = [] ∧
    v.ifunc o.native = none ∧ (placed v o).startup = some (0,0) := by
  have parse := h.parsed
  rw [inputs e reads] at parse
  simp only [List.mapM_cons,symbols.1,symbols.2,List.mapM_nil,Option.bind_eq_bind,
    Option.bind,Option.pure_def,Option.some.injEq] at parse
  have off : enabled ((r.postObjects d).map v.kindsOf) = false := by rw [← parse]; rfl
  have quiet : ∀ s ∈ v.scans o.plan.slots, s = ⟨[],none⟩ := by
    intro s mem
    have stop := mt (h.dispatched s mem) (by simp [off])
    simp only [not_or,Option.isSome_iff_exists,not_exists] at stop
    cases s with
    | mk ts cs =>
      have empty : ts = [] := Classical.byContradiction stop.1
      have absent : cs = none := by
        cases cs with
        | none => rfl
        | some xs => exact False.elim (stop.2 xs rfl)
      rw [empty,absent]
  have no : v.keys o.plan.slots = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k mem
    obtain ⟨s,m,ne⟩ := h.gathered k mem
    exact ne (by rw [quiet s m])
  obtain ⟨_,config⟩ := h.configure
  rw [no] at config
  have absent : v.ifunc o.native = none := config
  refine ⟨?_,no,absent,by rw [h.assign,absent]; rfl⟩
  have n : (v.scans o.plan.slots).length = 2 := by
    rw [h.count]
    exact (List.length_map (as := r.postObjects d) v.kindsOf).symm.trans
      (congrArg List.length parse.symm)
  exact (List.eq_replicate_iff (n := 2) (a := Scan.mk [] none)).mpr ⟨n,quiet⟩

/-- Return the file from the actual writer, and discharge the resolver
field for every permitted growth and every successful opening of it. -/
theorem written (reads : DriverScopeDisk.Reads fs .caller) (h : Trace v o)
    (bound : r.bind e.pop = .ok a) (diagnosed : r.diagnose e.pop a = .ok d)
    (headers : DriverOpenStatic.Headers o.jobs.image) :
    u.run fs DriverFreshExits.argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (calls f t) fs DriverFreshExits.argv = some o.jobs.image ∧
    (placed v o).startup = some (0,0) ∧
    (∃ file, File.open o.jobs.image (placed v o).startup = .ok file ∧ file.bytes = o.jobs.image) ∧
    ∀ file, File.open o.jobs.image (placed v o).startup = .ok file →
      file.view.entries = [] ∧ ∀ extra,
        Case.resolvers ⟨PC.program.grown extra,placed v o,file⟩ = true := by
  obtain ⟨run,link⟩ := e.image bound diagnosed o
  have empty := (selected v o reads h).2.2.2
  obtain ⟨file,read,bytes,_,_,_,entries⟩ := headers.opened 0
  rw [← empty] at read
  refine ⟨run,link,empty,⟨file,read,bytes⟩,?_⟩
  intro other opened
  have same : other = file := Except.ok.inj (opened.symm.trans read)
  subst other
  refine ⟨entries,fun extra => ?_⟩
  unfold Case.resolvers
  change file.view.entries.all _ = true
  rw [entries]
  rfl

/-- Exactly the remaining fields of the stripped image. The caller need
not provide startup bounds or a resolver verdict in the contents tuple. -/
def image (reads : DriverScopeDisk.Reads fs .caller) (h : Trace v o)
    (bound : r.bind e.pop = .ok a) (diagnosed : r.diagnose e.pop a = .ok d)
    (extra : List Section) (allowed : PC.program.allows extra = true)
    (headers : DriverOpenStatic.Headers o.jobs.image)
    (kind : Relr.Elf.number o.jobs.image 16 2 = 2)
    (interp : DriverNoInterpreter.NoInterp o.jobs.image)
    (count : (placed v o).count = 0)
    (bare : DriverTraceOwes.noHeader o.jobs.image = true)
    (rest : ∀ file, File.open o.jobs.image (placed v o).startup = .ok file →
      let c : Case := ⟨PC.program.grown extra,placed v o,file⟩
      DriverOwesJoin.Layout c ∧ c.sections = true ∧ c.routines = true ∧ c.edges = true ∧
      c.slots = true ∧ c.featured = true ∧ c.guarded = true ∧ c.startsAndStops = true) :
    Image o.jobs.image := by
  obtain ⟨_,_,empty,_,checked⟩ := written v o reads h bound diagnosed headers
  refine ⟨extra,placed v o,0,allowed,empty,headers,kind,interp,count,bare,?_⟩
  intro file read
  obtain ⟨layout,sections,routines,edges,slots,featured,guarded,ctors⟩ := rest file read
  exact ⟨layout,⟨sections,routines,edges,slots,featured,(checked file read).2 extra,guarded⟩,ctors⟩

#print axioms selected
#print axioms written
#print axioms image
end LinkReference.Equivalence.DriverImageResolvers
