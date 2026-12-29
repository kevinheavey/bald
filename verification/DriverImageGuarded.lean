import DriverImageGuardedRows
import DriverProductionObserveCalls
import DriverPositiveExampleCommand
import DriverOwesJoinStatic
import DriverLoadAlign
import DriverNoChangeBytes

/-! Protection for the stripped GNU pair. The native placement supplies
the LOADs and Places. Only the final header job supplies the table start,
count and stack type. No reference addresses or payload bytes are used. -/
namespace LinkReference.Equivalence.DriverImageGuarded
open SystemLink.Meaning DriverPositiveExample DriverProductionObserve
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The parsed -z noexecstack command uses default RELRO without an
explicit -z relro. Growth does not change either decision. -/
theorem options (extra : List Section) :
    (PC.program.grown extra).options.relro = true ∧
    (PC.program.grown extra).options.protect = false := by
  change PC.program.options.relro = true ∧ PC.program.options.protect = false
  constructor <;> kernel_rfl

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {c : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : DriverProductionObserve.Prepared c x us} {a : R} {d : D} (o : DriverProductionObserve.Output r p a d)
  (native : L → List LinkReference.Program)
  {point : Nat}

/-- The projection equality is Readback.table.loaded for the final
buffer. The store obligations concern 14 bytes of the last job. -/
structure Evidence : Prop where
  headers : DriverOpenStatic.Headers o.jobs.image
  loaded : (loads o.jobs.image).filter (·.segment.kind == 1) = native o.native
  front : Front o.jobs.five (native o.native).length

variable {o native}

private theorem absent (h : Evidence o native) {f : File}
    (read : File.open o.jobs.image (some (point,point)) = .ok f) :
    ∀ s ∈ f.view.segments, s.kind ≠ 0x6474e552 := by
  obtain ⟨g,opened,_,_,segmentsEq,_⟩ := h.headers.opened point
  have eq : f = g := Except.ok.inj (read.symm.trans opened)
  rw [eq,segmentsEq]
  intro s mem
  have kinds := h.front.kinds h.headers.bounded h.loaded s mem
  omega

/-- Supply DriverPcContents.Headers.noRelro, including every non-LOAD. -/
theorem Evidence.noRelro (h : Evidence o native) {f : File}
    (read : File.open o.jobs.image (some (point,point)) = .ok f) :
    ∀ row ∈ DriverLoadAlign.rows o.jobs.image, row.1.kind ≠ 0x6474e552 := by
  have reads := (DriverNoChangeBytes.reader read).2.1
  have rows : f.view.segments = (DriverLoadAlign.rows o.jobs.image).map Prod.fst := by
    rw [← (DriverLoadAlign.opened read).1,reads.access,reads.segments,List.map_map]
    rfl
  intro row mem
  exact absent h read row.1 (by rw [rows]; exact List.mem_map_of_mem mem)

/-- Use the actual opening required by DriverScopeJoin.Image.fields.
With no sealed interval and no startup entries, no contribution needs
a separate page or permissions hypothesis. -/
theorem Evidence.guarded (h : Evidence o native) (extra : List Section)
    {w : SystemLink.Meaning.Places} (empty : w.startup = some (point,point))
    (f : File) (read : File.open o.jobs.image w.startup = .ok f) :
    (Case.mk (PC.program.grown extra) w f).guarded = true := by
  rw [empty] at read
  have entries := (StaticNoDynamic.startup read).2.2.2 rfl
  let audit : Case := ⟨PC.program.grown extra,w,f⟩
  have clear : audit.sealed = none := by
    have none : audit.view.segments.find? (·.kind == 0x6474e552) = none := by
      change f.view.segments.find? (·.kind == 0x6474e552) = none
      simpa [List.find?_eq_none] using absent h read
    rw [Case.sealed,none]; rfl
  have enabled : audit.options.relro = true := (options extra).1
  have soft : audit.options.protect = false := (options extra).2
  change audit.view.entries = [] at entries
  change audit.guarded = true
  simp [Case.guarded,enabled,soft,clear,entries]

/-- Consume the remaining fields on the same native placement and
opened file. The empty startup interval also discharges resolvers. -/
theorem Evidence.contents (h : Evidence o native) (places : L → SystemLink.Meaning.Places)
    (extra : List Section) (empty : (places o.native).startup = some (point,point))
    (f : File) (read : File.open o.jobs.image (places o.native).startup = .ok f)
    (rest : let k : Case := ⟨PC.program.grown extra,places o.native,f⟩
            k.sections = true ∧ k.routines = true ∧ k.edges = true ∧ k.slots = true ∧
            k.featured = true) :
    DriverOwesJoin.Contents ⟨PC.program.grown extra,places o.native,f⟩ := by
  obtain ⟨sections,routines,edges,slots,featured⟩ := rest
  refine ⟨sections,routines,edges,slots,featured,?_,h.guarded extra empty f read⟩
  rw [empty] at read
  have entries := (StaticNoDynamic.startup read).2.2.2 rfl
  rw [Case.resolvers,Case.view,entries]
  rfl

#print axioms Evidence.noRelro
#print axioms Evidence.guarded
#print axioms Evidence.contents
end LinkReference.Equivalence.DriverImageGuarded
