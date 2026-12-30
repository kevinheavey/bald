import EdgeParts
import LinkedOrder
import WindowStage

/-! `Addressed` as a whole. The layout of the output sections (`Sited`), which `OrdinaryStage.placed` gives, settles most of its
fields. The hypotheses say what the other parts of stage 85 have to add. -/
open Relr.Dynamic
namespace AddressedStage
open LinkObjects LinkPlan LinkReference BaldStage
open LinkResolve hiding Demand
variable {σ : Type} [bald_output_apply_types.Foreign σ]
  {d : BaldStage.Demand} {raw : List ByteArray} {m : Match} {b : Binding σ} {s : Sections} {a : Addresses} {t : Target} {g : Plan} {sizes : List Nat}

/-- What stage 85 says about the values of symbols. -/
structure Valued (d : BaldStage.Demand) (raw : List ByteArray) (m : Match) (a : Addresses) (t : Target) (g : Plan) : Prop where
  /-- `ImageNames` proves it for names such as `_end`. -/
  placed : t.placed (g.layout a t) a.loads
  /-- `GlobalStage.values` for names, `LocalStage` for the rest. -/
  values : ∀ file sym v, SameUse d raw m file sym v → ∀ c,
    (if v.binding = 0 then c.sectionId = v.sect + LinkIndex.stride * m.slots.getD file 0 ∧ c.value = v.value
      else t.Uses v.name ∧ oracle t.job.source.input (key v.name) = some c) →
    ∀ n, g.address (g.layout a t) c = some n → a.values file sym = n
  /-- `GlobalStage.missing`. -/
  missing : ∀ file sym v, SameUse d raw m file sym v → v.binding ≠ 0 → t.Uses v.name →
      oracle t.job.source.input (key v.name) = none → a.values file sym = 0
  /-- `GlobalStage.entry`. -/
  entry : a.entry = target (g.layout a t) (g.cut t).start

/-- What stage 85 says about thread-local storage and the index of the unwind records. -/
structure Headed (s : Sections) (a : Addresses) (t : Target) (g : Plan) : Prop where
  /-- `LayoutStage.framed`. -/
  framed : ∀ p, a.index = some p → ∃ o e, Framed s a p o e
  thread : ∀ h ∈ a.tls, h.paddr = h.vaddr
  ordinary : t.runtime = none → a.tls = none
  /-- `TlsStage.template`. -/
  template : ∀ x, t.runtime = some x → ∀ f, Table a f → a.finish ≤ f.size → f.size ≤ Relr.Mapping.limit →
    Tls.Audit.Serves f (Frames.Audit.initial x g.stored) (g.layout a t) a.block

/-- The output section of each part is loaded. -/
theorem loaded (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (sited : LayoutStage.Sited s.outputs a) :
    ∀ p ∈ g.parts t, ∀ o, a.outputs[(g.place p.block.id).1]? = some o → o.flags.val.testBit 1 := fun p mem o here => by
  obtain ⟨⟨x,was,-,-⟩,memory⟩ := fits arranged merged mem
  rw [(sited.same.2 _ _ _ was here).1]
  exact (memory _ was).1

/-- **`Addressed` for a target.** `sited`, `extent` and `held` come from `OrdinaryStage.placed`, `sparing` from `WindowStage.sparing`, `sorted` from `LinkedOrder.sorted` and `climbs` from `climbs_alone` or `climbs_addressed`. -/
theorem addressed (selects : Selects d t) (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (sited : LayoutStage.Sited s.outputs a) (extent : ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ a.finish)
    {low top over most : Nat} (held : LayoutStage.Held low top over a) (near : low ≤ 2^22)
    (header : a.block = TlsLayout.Mir.layout false (a.outputs.map TlsStage.view))
    (threads : ∀ o ∈ a.outputs, o.flags.val.testBit 10 → o.size.val ≠ 0 →
      o.flags.val.testBit 1 ∧ (∃ n, o.align.val = 2^n) ∧ o.align.val ≤ most)
    (some_ : 1 ≤ most) (small : top + over + most < TlsLayout.Mir.limit)
    (sparing : top + over + most ≤ low + Equivalence.room d (g.whole t a.block))
    {key : Nat → Nat × Nat} (climbs : LinkedOrder.Climbs g a t key) (sorted : LinkedOrder.Sorted g t key)
    (headed : Headed s a t g) (valued : Valued d raw m a t g) : Addressed d raw m s a t g :=
  have ⟨aligned,carried,away⟩ := EdgeParts.spots selects arranged merged sited
  { same := sited.same, aligned, carried := fun p mp live o at_ => (carried p mp live o at_).imp fun _ h => ⟨mem_roles h.1,h.2⟩, apart := away, files := sited.files, segments := sited.segments, extent, order := sited.order
    framed := fun p h => (headed.framed p h).imp fun _ => .imp fun _ f => f.weaken _, thread := headed.thread, ordinary := headed.ordinary, template := headed.template
    linked := LinkedOrder.linked arranged merged sited.same climbs sorted
    compact := WindowStage.compact arranged merged sited.same
      (WindowStage.window held _ (loaded arranged merged sited) header threads some_ small) near sparing
    placed := valued.placed, values := valued.values, missing := valued.missing, entry := valued.entry }

#print axioms addressed
end AddressedStage
