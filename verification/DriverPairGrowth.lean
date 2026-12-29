import DriverImageGrowthWriter
import DriverImageWalked

/-! The stripped GNU caller uses one list of additional input sections,
computed from the writer's placement tables before address decoding. -/
namespace LinkReference.Equivalence.DriverPairGrowth
open SystemLink SystemLink.Meaning DriverPositiveExample DriverScopeJoin
open DriverImageGrowth
open DriverFreshExits (argv)
open DriverProductionObserve (Native Output)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {T : LinkRoutes.Types} {ε G P R D L : Type}
  {r : Native T ε G P R D L} {u : Caller r} {front : DriverProductionRoot.Front T}
  {t : LinkRoutes.Calls T} {fs : CoreLink.Files} (e : Execution u front t fs)
  (reads : DriverScopeDisk.Reads fs .caller)
  {a : R} {d : D} (bound : r.bind e.pop = .ok a) (checked : r.diagnose e.pop a = .ok d)
  (o : Output r e.prep a d) (tables : T.Shape → List Table)
  (assigned : T.Addresses → Assignment)
  (stores : FromStores (tables (r.frames o.native)))
  {rows : List (Section × Nat)}
  (decoded : (occupied (tables (r.frames o.native))).mapM
    (resolve (assigned (r.addresses o.native)).rooms) = some rows)
  (headers : DriverOpenStatic.Headers o.jobs.image) {start : Nat}
  (empty : (assigned o.plan.addresses).other.startup = some (start,start))

include reads bound checked stores decoded headers empty

/-- Independent of the remaining layout and contents checks. Even an
unplaced legacy marker would violate the atom exclusion below. -/
theorem readback :
    let extra := added (tables o.plan.frames)
    let w := install (assigned o.plan.addresses) rows
    AsksSystemFor (.driver "ld.bfd") fs argv PC.program ∧
    u.run fs argv = .ok o.jobs.image ∧
    PC.program.allows extra = true ∧
    (∀ atom ∈ (PC.program.grown extra).atoms, atom.data.name ∉ DriverImageWalked.families) ∧
    ((occupied (tables o.plan.frames)).mapM
      (resolve (assigned o.plan.addresses).rooms)).map (install (assigned o.plan.addresses)) =
        some w ∧
    ∃ f, File.open o.jobs.image w.startup = .ok f ∧ f.bytes = o.jobs.image ∧
      (Case.mk (PC.program.grown extra) w f).walked = true := by
  rw [o.frames] at stores decoded
  rw [o.addresses] at decoded
  have allowed := stores.growth.1
  obtain ⟨asks,run,f,opened,bytes,walk⟩ := DriverImageWalked.production e reads bound checked o
    (fun addr => install (assigned addr) rows) allowed headers (start := start) empty
  rw [o.addresses] at opened walk
  exact ⟨asks,run,allowed,DriverImageWalked.absent allowed,by rw [decoded]; rfl,
    f,opened,bytes,walk⟩

/-- The eight remaining layout checks on the same opened file. -/
structure Remaining (c : Case) : Prop where
  listed : c.listed = true
  apart : c.apart = true
  required : c.required = true
  enters : c.enters = true
  ranges : c.ranges = true
  headers : c.headers = true
  stepped : c.stepped = true
  pages : c.pages = true

/-- Supply walked to the growth writer. Determinism of File.open ties
the caller readback to the file quantified over by Image.fields. -/
theorem image
    (kind : Relr.Elf.number o.jobs.image 16 2 = 2)
    (interp : DriverNoInterpreter.NoInterp o.jobs.image)
    (count : (assigned o.plan.addresses).other.count = 0)
    (bare : DriverTraceOwes.noHeader o.jobs.image = true)
    (fields : ∀ f, File.open o.jobs.image (assigned o.plan.addresses).other.startup = .ok f →
      let k : Case := ⟨PC.program.grown (added (tables o.plan.frames)),
        install (assigned o.plan.addresses) rows,f⟩
      Remaining k ∧ DriverOwesJoin.Contents k ∧ k.startsAndStops = true) :
    AsksSystemFor (.driver "ld.bfd") fs argv PC.program ∧
    u.run fs argv = .ok o.jobs.image ∧ Shows PC.program o.jobs.image ∧
    ∃ i : Image o.jobs.image, i.extra = added (tables o.plan.frames) ∧
      i.places = install (assigned o.plan.addresses) rows ∧
      ∀ atom ∈ (PC.program.grown i.extra).atoms, atom.data.name ∉ DriverImageWalked.families := by
  obtain ⟨asks,run,_,absent,placed,f,opened,_,walk⟩ :=
    readback e reads bound checked o tables assigned stores decoded headers empty
  obtain ⟨_,i,extra,places,_⟩ := DriverImageGrowth.writer (r := r) (p := e.prep)
    tables assigned o stores decoded start empty headers
    kind interp count bare (by
      intro g read
      have eq : f = g := Except.ok.inj (opened.symm.trans read)
      subst g
      obtain ⟨l,contents,ctors⟩ := fields f read
      have trace := stores
      rw [o.frames] at trace
      rw [← trace.growth.2]
      exact ⟨⟨l.listed,l.apart,l.required,l.enters,l.ranges,walk,l.headers,l.stepped,l.pages⟩,
        contents,ctors⟩)
  exact ⟨asks,run,i.shows,i,extra,Option.some.inj (places.symm.trans placed),by rw [extra]; exact absent⟩

#print axioms readback
#print axioms image
end LinkReference.Equivalence.DriverPairGrowth
