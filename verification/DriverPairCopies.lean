import DriverImageEdges
import DriverPairCopiesStores
import DriverPairCopiesMap

/-! Stripped ld.bfd a.o b.o. One projection of the final assignment
fixes both the relocated caller and the section and edge readers. -/
namespace LinkReference.Equivalence.DriverPairCopies
open DriverPositiveExample DriverImageEdges DriverProductionObserve DriverScopeJoin
open SystemLink.Meaning Relr.Mapping
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {J : Type} {q : Dispatch J} {l : DriverImageEdges.Placement} {s : DriverImageSections.Sites J}

/-- Local results of the input jobs, before concatenation. There is no
separate parameter for the displacement or for the edited four bytes. -/
structure Slices (q : Dispatch J) (l : DriverImageEdges.Placement) (s : DriverImageSections.Sites J) : Prop where
  members : s.caller ∈ q.checked ∧ s.firstData ∈ q.checked ∧
    s.provider ∈ q.checked ∧ s.secondData ∈ q.checked
  code : q.out s.caller = caller l.caller l.provider
  first : q.out s.firstData = PC.first.extract 72 73
  provider : q.out s.provider = LinkShared.second.extract 496 497
  second : q.out s.secondData = LinkShared.second.extract 497 498

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {a : R} {d : D}

section
variable {r : Sites T ε G P R D L} {c : LinkRoutes.Calls T} {x us}
  {prep : DriverProductionObserve.Prepared c x us} (o : Output r prep a d)
  (h : Located l o.jobs.image) (span : l.text.filesz ≤ 2^31)
  (run : Serial q o.jobs.size o.jobs.one o.jobs.four o.jobs.five)
  (jobs : Map l o.jobs.image q.start s) (slices : Slices q l s)

include h run jobs slices in
theorem store : Scalar o l.offset l.caller l.provider := by
  have pos : l.offset = q.start s.caller + 3 := by
    rw [jobs.caller,DriverImageEdges.Placement.offset,translate,translate]
    have := h.low
    omega
  rw [pos]
  exact scalar o run slices.members.1 slices.code

include h span jobs slices in
theorem copies :
    DriverImageSections.Copies (q.batch o.jobs.one o.jobs.four o.jobs.five) s := by
  let batch := q.batch o.jobs.one o.jobs.four o.jobs.five
  have actual : ∀ j ∈ batch.checked, DriverImageSections.Returned batch j (q.out j) :=
    fun _ m => DriverImageSections.serial m rfl rfl
  have fit : -2^31 ≤ delta l.caller l.provider ∧ delta l.caller l.provider < 2^31 := by
    have := h.low
    have := h.high
    have := h.providerLow
    have := h.providerHigh
    unfold delta
    omega
  refine DriverImageSections.fromSlices (v := delta l.caller l.provider) actual slices.members (jobs.dst.symm ▸ small h)
    (by rw [jobs.src,jobs.dst]; rfl) fit ?_ slices.first slices.provider slices.second
  rw [slices.code]
  simp only [CoreLink.Patch.puts,List.foldlM_cons,List.foldlM_nil]
  rw [show DriverImageSections.encoded = encoded from rfl,patch]
  rfl

end

/-- Both results hold on the identical file opened from the caller's
return. No second publication, independent Scalar or Copies is needed. -/
theorem returned {n : Native T ε G P R D L} {u : Caller n}
    {front : DriverProductionRoot.Front T} {tail : LinkRoutes.Calls T} {fs : CoreLink.Files}
    (e : Execution u front tail fs) (bound : n.bind e.pop = .ok a)
    (checked : n.diagnose e.pop a = .ok d) (o : Output n e.prep a d)
    (project : T.Shape → T.Addresses → DriverImageEdges.Placement)
    (native : project (n.frames o.native) (n.addresses o.native) = l)
    (h : Located (project o.plan.frames o.plan.addresses) o.jobs.image)
    (span : l.text.filesz ≤ 2^31)
    (run : Serial q o.jobs.size o.jobs.one o.jobs.four o.jobs.five)
    (jobs : Map l o.jobs.image q.start s) (slices : Slices q l s) :
    u.run fs DriverFreshExits.argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (DriverProductionRoot.calls front tail) fs DriverFreshExits.argv =
      some o.jobs.image ∧
    ∃ file, File.open o.jobs.image l.places.startup = .ok file ∧
      file.bytes = o.jobs.image ∧ Readback l file ∧ (placed l file).sections = true ∧
      file.bytes.extract (q.start s.caller) (q.start s.caller+8) = caller l.caller l.provider := by
  have same := native
  rw [o.frames,o.addresses] at same
  have atPlan : Located l o.jobs.image := same ▸ h
  obtain ⟨result,link,file,opened,bytes,edges⟩ := DriverImageEdges.returned e bound checked o
    project h (store o atPlan run jobs slices) span native
  have pub := publish o run
  refine ⟨result,link,file,opened,bytes,edges,DriverImageSections.sections pub atPlan.empty opened
    (located atPlan jobs opened) (copies o atPlan span jobs slices),?_⟩
  have all := whole o run slices.members.1
  rw [slices.code,(CoreLink.Patch.put_exact (patch l.caller l.provider)).1,
    show (PC.first.extract 64 72).size = 8 by kernel_rfl] at all
  rw [bytes]
  exact all

#print axioms store
#print axioms copies
#print axioms returned
end LinkReference.Equivalence.DriverPairCopies
