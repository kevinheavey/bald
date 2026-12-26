import DriverProductionMissingPolicy

/-! Interfaces for the driver join. The live-site facts do not depend
on the diagnostic implementation. The model attaches the executable
check to existing Calls without changing any selection function. -/
namespace LinkReference.Equivalence.DriverProductionMissing
open SystemLink SystemLink.Meaning SystemLink.Stages DriverMissingStrong DriverGnuDomain
open DriverGnuDomain.MissingPair.Direct (references)

variable {i : Between} {c : LinkRoutes.Calls i.types} {x : LinkRoutes.Program i.types}
    {fs : CoreLink.Files} {xs : List String}
    {p : Selection} {a : Atom} {r : Reloc} {ch : Chosen}

/-- The original section is allocated, survived COMDAT and remains
live at the exact file and section indices. Its input row is unchanged.
No requirements on any diagnostic flags, table or result. -/
theorem eligible (ask : AsksSystemFor inv fs xs p)
    (raw : ∀ file ∈ p.link.source.files, regular file.bytes = true)
    (mem : a ∈ p.atoms) (rel : r ∈ a.data.relocs)
    (sel : LinkRoutes.Stage.inputs c fs xs = some x) (m : NoGC c x p) :
    Live.Place p.link.source a.file a.data.index ∧
    (Chosen.original p a).alloc = true ∧
    p.link.source.dropped[a.file]!.contains a.data.index = false ∧
    x.live a.file a.data.index = true ∧
    r ∈ (Chosen.original p a).relocs ∧ r.code = 2 := by
  have orig := selected ask raw mem
  have yes := liveSite sel m orig
  have cand := orig.candidate
  have place := Live.candidate_place cand
  simp only [Live.candidate,Bool.and_eq_true,Bool.not_eq_true'] at cand
  exact ⟨place,cand.1.1,cand.2,yes,orig.rows ▸ rel,orig.pc r rel⟩

/-- The stage projection accepts any error type. In particular, an
adapter for a reached translated call need only project its Rust Result. -/
def withDiagnostic {ε : Type} (c : LinkRoutes.Calls i.types)
    (run : LinkRoutes.Program i.types → Except ε _root_.Unit) : LinkRoutes.Calls i.types :=
  {c with undefined := fun settings files binding live => finish (run ⟨settings,files,binding,live⟩)}

theorem projects {ε : Type} (run : LinkRoutes.Program i.types → Except ε _root_.Unit) :
    Projects (withDiagnostic c run) run := fun _ => rfl

theorem inputs {ε : Type} (run : LinkRoutes.Program i.types → Except ε _root_.Unit) :
    LinkRoutes.Stage.inputs (withDiagnostic c run) fs xs = LinkRoutes.Stage.inputs c fs xs := rfl

theorem reachedError {ε : Type} {run : LinkRoutes.Program i.types → Except ε _root_.Unit}
    (sel : LinkRoutes.Stage.inputs c fs xs = some x)
    (err : ∃ e, run x = .error e) :
    (withDiagnostic c run).undefined x.settings x.files x.binding x.live = none ∧
      (driven (withDiagnostic c run)).link fs xs = none := by
  have fail := propagated (c := withDiagnostic c run) (x := x) (projects run) err
  exact ⟨fail,linkNone (c := withDiagnostic c run) sel fail⟩

/-- A view of input objects in the same order as the reference. Only
the relevant section directory needs to agree. -/
def check (rows : LinkRoutes.Program i.types → Table)
    (objects : LinkRoutes.Program i.types → List ObjectFile) (x : LinkRoutes.Program i.types) :=
  diagnose (rows x) (references (objects x) x.live)

theorem refusal {rows : LinkRoutes.Program i.types → Table}
    {objects : LinkRoutes.Program i.types → List ObjectFile} {u : ObjectFile}
    (orig : Original p a) (mem : a ∈ p.atoms) (rel : r ∈ a.data.relocs)
    (lack : p.plan.lacks (p.link.key a.file r.symbol) = true)
    (early : Early p (p.link.key a.file r.symbol))
    (sel : LinkRoutes.Stage.inputs c fs xs = some x)
    (m : Masks c x p ch) (fit : ch.Fits p) (track : Tracks p ch (rows x))
    (slot : (objects x)[a.file]? = some u)
    (same : u.sections = p.link.source.files[a.file]!.sections) :
    let calls := withDiagnostic c (check rows objects)
    calls.undefined x.settings x.files x.binding x.live = none ∧
      (driven calls).link fs xs = none := by
  obtain ⟨yes,keep⟩ := retained sel m orig
  have ev := orig.evidence mem rel keep fit lack
  have seen := enumerated orig rel slot same yes
  have fail := handoff (x := x) (rows := rows) (uses := fun z => references (objects z) z.live)
    (projects (c := c) (check rows objects)) ev track seen early
  exact ⟨fail,linkNone (c := withDiagnostic c (check rows objects)) sel fail⟩

/-- A missing-use arm for the model. Failure to select already refuses.
For a selected program the obligations concern only inputs and rows. -/
theorem missing {rows : LinkRoutes.Program i.types → Table}
    {objects : LinkRoutes.Program i.types → List ObjectFile}
    (ask : AsksSystemFor inv fs xs p)
    (raw : ∀ file ∈ p.link.source.files, regular file.bytes = true)
    (mem : a ∈ p.atoms) (rel : r ∈ a.data.relocs)
    (lack : p.plan.lacks (p.link.key a.file r.symbol) = true)
    (early : Early p (p.link.key a.file r.symbol))
    (observe : ∀ x, LinkRoutes.Stage.inputs c fs xs = some x →
      ∃ ch u, Masks c x p ch ∧ ch.Fits p ∧ Tracks p ch (rows x) ∧
        (objects x)[a.file]? = some u ∧ u.sections = p.link.source.files[a.file]!.sections) :
    (driven (withDiagnostic c (check rows objects))).link fs xs = none := by
  cases sel : LinkRoutes.Stage.inputs c fs xs with
  | none =>
    rw [driven_link]
    exact LinkRoutes.link_none_inputs (by rw [inputs,sel])
  | some x =>
    obtain ⟨_,_,m,fit,track,slot,same⟩ := observe x sel
    exact (refusal (rows := rows) (objects := objects) (selected ask raw mem) mem rel
      lack early sel m fit track slot same).2

/-- At the claim boundary, leave the write-time obligation explicit.
Any other missing use suffices to rule out output at this stage. -/
theorem missingOrDeferred {rows : LinkRoutes.Program i.types → Table}
    {objects : LinkRoutes.Program i.types → List ObjectFile}
    (miss : DriverAuditRefusal.Missing inv fs xs)
    (raw : ∀ q, AsksSystemFor inv fs xs q →
      ∀ file ∈ q.link.source.files, regular file.bytes = true)
    (observe : ∀ q, AsksSystemFor inv fs xs q →
      ∀ x, LinkRoutes.Stage.inputs c fs xs = some x →
        ∃ ch, Masks c x q ch ∧ ch.Fits q ∧ Tracks q ch (rows x) ∧
          ∀ f, f < q.link.source.files.size → ∃ u, (objects x)[f]? = some u ∧
            u.sections = q.link.source.files[f]!.sections) :
    (driven (withDiagnostic c (check rows objects))).link fs xs = none ∨
      ∃ q, AsksSystemFor inv fs xs q ∧ ∃ b ∈ q.atoms, ∃ t ∈ b.data.relocs,
        let k := q.link.key b.file t.symbol
        q.plan.lacks k = true ∧ q.link.source.globals[k]!.visibility = 0 ∧
          (q.link.name k = "__tls_get_addr" ∨ q.link.name k = "___tls_get_addr") := by
  obtain ⟨q,ask,b,mem,t,rel,_,lack⟩ := miss
  by_cases early : Early q (q.link.key b.file t.symbol)
  · left
    apply missing ask (raw q ask) mem rel lack early
    intro x sel
    obtain ⟨ch,m,fit,track,slots⟩ := observe q ask x sel
    obtain ⟨u,slot,same⟩ := slots b.file
      (Live.candidate_place (selected ask (raw q ask) mem).candidate).1
    exact ⟨ch,u,m,fit,track,slot,same⟩
  · right
    refine ⟨q,ask,b,mem,t,rel,lack,?_,?_⟩
    · exact Classical.byContradiction fun ne => early (.inl ne)
    · exact Classical.byContradiction fun ne =>
        early (.inr ⟨fun h => ne (.inl h),fun h => ne (.inr h)⟩)

#print axioms missingOrDeferred
#print axioms eligible
#print axioms projects
#print axioms inputs
#print axioms reachedError
#print axioms refusal
#print axioms missing
end LinkReference.Equivalence.DriverProductionMissing
