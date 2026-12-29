import DriverImageFeatured
import DriverImageGuarded
import DriverImageHeaders

/-! The stripped ld.bfd pair. Use the placement and final stores already
needed by the headers proof. No second count, stack position, decoded LOAD
projection, or restriction on the opened startup interval is required. -/
namespace LinkReference.Equivalence.DriverPairProtection
open SystemLink.Meaning DriverPositiveExample DriverProductionObserve DriverScopeJoin
open DriverRouteEvidence.Witness (j1 o1)
open DriverFreshExits (argv)
open DriverImageHeaders DriverReadPages
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Even a nonempty relocation list is harmless here. In particular,
a lazy jump and a copy require writable memory, while an eager jump
and a slot would require sealing only under hard protection. -/
theorem soft (c : Case) (clear : c.sealed = none) (weak : c.options.protect = false) :
    c.guarded = true := by
  cases enabled : c.options.relro <;> simp [Case.guarded,enabled,weak,clear]
  intro e _
  split <;> simp

/-- Account for every non-LOAD before projecting the two reader views.
The optional program table row is allowed, including before the LOADs. -/
theorem kinds {native rows : List SystemLink.Segment} (placed : DriverImageHeaders.Placement native rows)
    {s : SystemLink.Segment} (mem : s ∈ rows) :
    s.kind = 1 ∨ s.kind = 6 ∨ s.kind = 0x6474e551 := by
  by_cases load : s.kind = 1
  · exact .inl load
  have other : s ∈ rows.filter (·.kind != 1) := List.mem_filter.mpr ⟨mem,by simp [load]⟩
  obtain ⟨stack,tag,_,one | ⟨table,two,phdr⟩⟩ := placed.extra
  · rw [one,List.mem_singleton] at other
    exact .inr (.inr (by rw [other,tag]))
  · rw [two,List.mem_cons,List.mem_singleton] at other
    rcases other with rfl | rfl
    · exact .inr (.inl phdr.1)
    · exact .inr (.inr tag)

theorem returned {native rows : List SystemLink.Segment} (placed : DriverImageHeaders.Placement native rows)
    {b : ByteArray} (bytes : Serialized b rows) :
    DriverFeaturePair.NoProperty b ∧
    ∀ row ∈ DriverLoadAlign.rows b, row.1.kind ≠ 0x6474e552 := by
  have access : DriverLoadAlign.rows b = rows.map fun s => (seg (program s),s.flags,s.align) := by
    change (parsed b).map (fun h => (seg h,h.flags,h.align)) = _
    have table : parsed b = rows.map program := decode bytes placed.small placed.fit
    rw [table,List.map_map]
    rfl
  unfold DriverFeaturePair.NoProperty
  rw [access]
  constructor
  · intro hit
    obtain ⟨row,m,h⟩ := List.mem_map.mp hit
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp m
    change s.kind = 0x6474e553 at h
    have := kinds placed mem
    omega
  · intro row m
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp m
    change s.kind ≠ 0x6474e552
    have := kinds placed mem
    omega

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {r : Native T ε G P R D L}
  {u : Caller r} {f : DriverProductionRoot.Front T} {t : LinkRoutes.Calls T} {fs : CoreLink.Files}
  (e : Execution u f t fs) {a : R} {d : D} (o : Output r e.prep a d)

/-- The GNU binner recognizes properties by name. A section type
test alone would not justify dropping its Property items. -/
def candidates (names : List String) := names.filter (· == ".note.gnu.property")

def directory (obj : SystemLink.ObjectFile) := obj.sections.toList.map (·.name)

/-- The observations needed from SameOptions and the eager readers.
No feature or property result is required of either reader. -/
structure Notes (finish : T.Settings → LinkFinish.Options)
    (names : T.Object → List String) : Prop where
  command : ∀ x, f.command fs argv = some (x,paths) →
    ∃ state, (DriverGnuDomain.inv.interpret argv : CoreLink.Snapshot _).run fs = .ok state ∧
      finish x = state.job.finish
  worker : ∀ i (h : i < paths.length) b obj, fs.read paths[i] = some b →
    f.eager (r.settings e.g) i paths[i] b = some obj →
    (SystemLink.Finish.edit (finish (r.settings e.g)) o1 paths[i] false b).map directory =
      .ok (names obj)

variable {finish : T.Settings → LinkFinish.Options} {names : T.Object → List String}

include o in
theorem inputs (disk : DriverScopeDisk.Reads fs .caller) (source : Notes e finish names) :
    let cfg := finish (r.settings e.g)
    cfg.strip = .all ∧ cfg.buildId = none ∧ cfg.package = none ∧
    (r.postObjects d).map (fun obj => candidates (names obj)) = [[],[]] := by
  obtain ⟨st,parsed,same⟩ := source.command _ e.cmd
  have eq := Except.ok.inj (parsed.symm.trans (DriverScopeDisk.parsed fs))
  rw [eq,DriverRouteEvidence.Witness.job_] at same
  dsimp only
  rw [same,o.objects,e.files,List.map_map]
  refine ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,?_⟩
  obtain ⟨len,rows⟩ := DriverProductionRoot.expand_iff.mp e.opened
  obtain ⟨b,x,rd,run,hx⟩ := rows 0 (by decide)
  obtain ⟨b',y,rd',run',hy⟩ := rows 1 (by decide)
  have nx := source.worker 0 (by decide) b x rd run
  have ny := source.worker 1 (by decide) b' y rd' run'
  have left : b = PC.first := Option.some.inj (rd.symm.trans disk.readA)
  have right : b' = LinkShared.second := Option.some.inj (rd'.symm.trans disk.readB)
  subst b b'
  rw [same,show paths[0] = "a.o" from rfl,PC.edit_a] at nx
  rw [same,show paths[1] = "b.o" from rfl,PC.edit_b] at ny
  have first : candidates (names x) = [] := by
    have h : directory PC.a = names x := Except.ok.inj nx
    rw [← h]
    kernel_rfl
  have second : candidates (names y) = [] := by
    have h : directory SystemExample.b = names y := Except.ok.inj ny
    rw [← h]
    kernel_rfl
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  match i with
  | 0 => rw [hx]; exact congrArg some first
  | 1 => rw [hy]; exact congrArg some second
  | i+2 => rw [List.getElem?_eq_none (by rw [len]; simp [paths])]; rfl

/-- Each Property item supplied by serial or parallel binning must
identify an actual file and an actual section of that file. -/
def Origin {α : Type} (files : List α) (names : α → List String) (id : Nat × Nat) : Prop :=
  ∃ obj, files[id.1]? = some obj ∧ (names obj)[id.2]? = some ".note.gnu.property"

theorem noItems {α : Type} {names : α → List String} {files : List α} {items : List (Nat × Nat)}
    (empty : files.map (fun obj => candidates (names obj)) = [[],[]])
    (physical : ∀ id ∈ items, Origin files names id) : items = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro id mem
  obtain ⟨obj,atFile,atSection⟩ := physical id mem
  have inFiles := List.mem_of_getElem? atFile
  have hit := List.mem_map_of_mem (f := fun obj => candidates (names obj)) inFiles
  have none : candidates (names obj) = [] := by simpa [empty] using hit
  have found : ".note.gnu.property" ∈ candidates (names obj) :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? atSection,by decide⟩
  simp [none] at found

/-- Projection of ExtraHeaders.count for the fixed x86 pair. The
other extras are off and the stack contributes one row. Keep both
note terms, since a property can also contribute a PT_NOTE group.
The two provenance obligations are specific to this command, which
has no option synthesizing a property or Android memtag. -/
structure Reservation (cfg : LinkFinish.Options) (items : List (Nat × Nat))
    (native rows : List SystemLink.Segment) (groups : Nat) (property : Bool) : Prop where
  count : rows.length = native.length + 1 + groups + property.toNat
  groupSource : 0 < groups → cfg.buildId.isSome ∨ cfg.package.isSome ∨ items ≠ []
  propertySource : property = true → items ≠ []
  fit : ∀ s ∈ rows, Fits s
  loaded : rows.filter (·.kind == 1) = native
  permissions : native.map (·.flags) = [4,5,6]
  front : ∃ s ∈ native, s.offset = 0 ∧ 288 ≤ s.filesz
  stack : ∃ s ∈ rows, s.kind = 0x6474e551 ∧ s.flags = 6

theorem placement {cfg items native rows groups property}
    (h : Reservation cfg items native rows groups property)
    (id : cfg.buildId = none) (package : cfg.package = none) (plain : items = []) :
    groups = 0 ∧ property = false ∧ rows.length = 4 ∧ DriverImageHeaders.Placement native rows := by
  have zero : groups = 0 := by
    by_cases nz : groups = 0
    · exact nz
    have src := h.groupSource (by omega)
    simp [id,package,plain] at src
  have off : property = false := Bool.eq_false_iff.mpr fun on => h.propertySource on plain
  have three : native.length = 3 := by simpa using congrArg List.length h.permissions
  have four : rows.length = 4 := by rw [h.count,three,zero,off]; rfl
  exact ⟨zero,off,four,DriverImageHeaders.Placement.gnu h.fit h.loaded h.permissions four h.front h.stack⟩

theorem pilot (disk : DriverScopeDisk.Reads fs .caller) (source : Notes e finish names)
    (bound : r.bind e.pop = .ok a) (diag : r.diagnose e.pop a = .ok d)
    (loadsOf : T.Addresses → List SystemLink.Segment) (rows : L → List SystemLink.Segment)
    (stores : Encoding o.jobs.five (rows o.native))
    (items : L → List (Nat × Nat))
    (physical : ∀ id ∈ items o.native, Origin (r.postObjects d) names id)
    (groups : L → Nat) (property : L → Bool)
    (reserved : Reservation (finish (r.settings e.g)) (items o.native)
      (loadsOf o.plan.addresses) (rows o.native) (groups o.native) (property o.native))
    (places : L → SystemLink.Meaning.Places) (extra : List Section) :
    let cfg := finish (r.settings e.g)
    cfg.strip = .all ∧ cfg.buildId = none ∧ cfg.package = none ∧
    items o.native = [] ∧ groups o.native = 0 ∧ property o.native = false ∧
    (rows o.native).length = 4 ∧
    u.run fs argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (DriverProductionRoot.calls f t) fs argv = some o.jobs.image ∧
    ∀ file, File.open o.jobs.image (places o.native).startup = .ok file →
      let c : Case := ⟨PC.program.grown extra,places o.native,file⟩
      SystemLink.properties c.plan = [] ∧ SystemLink.features c.plan = 0 ∧
      c.promised = some 0 ∧ c.sealed = none ∧
      c.featured = true ∧ c.guarded = true := by
  intro cfg
  obtain ⟨strip,id,package,plain⟩ := inputs e o disk source
  obtain ⟨run,link⟩ := e.image bound diag o
  have noInputs := noItems plain physical
  obtain ⟨zero,off,four,placed⟩ := placement reserved id package noInputs
  refine ⟨strip,id,package,noInputs,zero,off,four,run,link,?_⟩
  obtain ⟨bytes,_⟩ := serializedFront o stores
  obtain ⟨missing,unsealed⟩ := returned placed bytes
  intro file read c
  have promise : c.promised = some 0 := by
    rw [Case.promised,show c.view.access.filter (·.1.kind == 0x6474e553) = []
      from DriverFeaturePair.missing read missing]
  have clear : c.sealed = none := by
    have segments : c.view.segments = (DriverLoadAlign.rows o.jobs.image).map Prod.fst := by
      rw [← (DriverLoadAlign.opened read).1,(DriverReadPages.opened read).2.1,List.map_map]
      exact (DriverReadPages.opened read).1
    have absent : c.view.segments.find? (·.kind == 0x6474e552) = none := by
      rw [segments,List.find?_eq_none]
      intro s mem
      obtain ⟨row,m,rfl⟩ := List.mem_map.mp mem
      simp [unsealed row m]
    rw [Case.sealed,absent]; rfl
  obtain ⟨_,mask,props⟩ := DriverImageFeatured.mask e disk extra
  have same : SystemLink.features c.plan = 0 := mask
  exact ⟨props,same,promise,clear,by rw [Case.featured,promise,same]; simp,
    soft c clear (DriverImageGuarded.options extra).2⟩

#print axioms soft
#print axioms kinds
#print axioms returned
#print axioms inputs
#print axioms noItems
#print axioms placement
#print axioms pilot
end LinkReference.Equivalence.DriverPairProtection
