import DriverWriterApart
import DriverTablesReturn

/-! The stripped directory trace explicitly writes the alignment gap.
Use its producer and the prefix recorded by the ELF header callback,
without equating this trace to the four-piece symbol table model. -/
namespace LinkReference.Equivalence.DriverWriterApart
open LinkRoutes DriverWriters
open DriverStoreBounds (Share)
open DriverProductionObserve DriverEmptyDynamic DriverStaticSchedule DriverTablesReturn

variable {T : Types} {c : Calls T} {x : T.Settings} {us : List T.Object}
  {b : T.Binding} {f : T.Shape} {v : T.Addresses} {w : Writers c x us b f v}
  {ε G P R U L D F S Par I A : Type} {r : Sites T ε G P R U L}
  {p : DriverProductionObserve.Prepared c x us} {a : R} {d : U} {capture : L → Capture D F S Par I ε A}

/-- The length taken from the produced header and the cut of the
write_parallel borrow are the only boundaries. Placement is checked on
whole copies, never on the flattened list of applied stores. -/
structure Stripped (w : Writers c x us b f v) (job : BufferChain.Job ε)
    (produce : Except ε DriverTablesReturn.Directory) where
  front : Nat
  mid : List UInt8
  shares : List Share
  notes : Pieces
  order : front ≤ job.cut
  copies : Plan.Inside front job.cut (shares.map fun j => (j.start,j.source))
  applied : ∀ j ∈ shares, ∃ out, CoreLink.Patch.puts j.source j.edits = .ok out
  placed : Plan.Inside front job.cut notes
  start : ∀ dir, produce = .ok dir → job.cut ≤ dir.start
  contents : c.contents x us b (c.sections f) v =
    some ⟨shares.flatMap Share.trace,stores notes⟩
  tables : c.tables x us b (c.sections f) v = trace produce
  headers : c.headers x us b (c.sections f) v = some (DriverWriters.emit 0 (mid.take front))

/-- The returned table job rules out a failed producer and a backwards
alignment gap. No separate success, row bound or padding premise. -/
theorem tail {produce : Except ε DriverTablesReturn.Directory} {ws : Stores} {cut : Nat}
    (query : trace produce = some ws)
    (start : ∀ dir, produce = .ok dir → cut ≤ dir.start) :
    ∀ x ∈ ws, cut ≤ x.1 := by
  cases produce with
  | error => contradiction
  | ok dir =>
    have lo := start dir rfl
    by_cases aligned : dir.namesEnd ≤ dir.shoff
    · simp [trace,Except.toOption,guard,aligned] at query
      subst ws
      intro x hit
      have fits : Plan.Inside cut (dir.shoff + dir.rows.size) dir.pieces :=
        dir.fits ⟨lo,aligned,Nat.le_refl _⟩
      exact (fits.bounds hit).1
    · simp [trace,Except.toOption,guard,aligned] at query
      contradiction

theorem Stripped.queueApart {job : BufferChain.Job ε} {produce : Except ε DriverTablesReturn.Directory}
    (s : Stripped w job produce) (dyn : w.two = []) (eh : w.three = []) :
    LinkRoutes.Apart (queue w) := by
  have one := Option.some.inj (w.contents.symm.trans s.contents)
  have four := tail (s.tables.symm.trans w.tables) s.start
  have five := Option.some.inj (w.headers.symm.trans s.headers)
  rw [queue,dyn,eh,one,five]
  apply partition s.order
  · intro x hit
    rcases List.mem_append.mp hit with copy | note
    · obtain ⟨j,m,h⟩ := List.mem_flatMap.mp copy
      obtain ⟨_,ok⟩ := s.applied j m
      have localFit := Share.interval ok h
      have span : s.front ≤ j.start ∧ j.start + j.source.size ≤ job.cut :=
        s.copies (j.start,j.source) (List.mem_map_of_mem m)
      omega
    · exact s.placed.bounds note
  · exact four
  · intro x hit
    have hi := (emit_range hit).2
    rw [List.length_take] at hi
    omega

variable {job : L → BufferChain.Job ε} {produce : L → Except ε DriverTablesReturn.Directory}

theorem stripped (e : Evidence r p a d capture)
    (s : Stripped e.jobs (job e.native) (produce e.native)) :
    e.schedule.result = e.jobs.image :=
  e.result (s.queueApart e.output.staticImage e.output.noFrames)

open DriverScopeJoin
open DriverProductionRoot (Front calls)
open DriverFreshExits (argv)

/-- Both caller returns are the result of this very schedule, on the
layout chosen by the successful diagnosis and assignment. -/
theorem image {n : Native T ε G P R U L} {u : Caller n} {front : Front T} {t : Calls T}
    {fs : CoreLink.Files} (exec : Execution u front t fs)
    (bound : n.bind exec.pop = .ok a) (diag : n.diagnose exec.pop a = .ok d)
    (e : Evidence n exec.prep a d capture)
    (s : Stripped e.jobs (job e.native) (produce e.native)) :
    u.run fs argv = .ok e.schedule.result ∧
    LinkRoutes.Stage.link (calls front t) fs argv = some e.schedule.result := by
  rw [stripped e s]
  exact exec.image bound diag e.output

#print axioms Stripped.queueApart
#print axioms stripped
#print axioms image
end LinkReference.Equivalence.DriverWriterApart
