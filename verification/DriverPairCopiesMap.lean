import DriverImageEdgesNames
import DriverImageSections
import DriverProtectPairCore

/-! Use the LOADs of the opened executable for all four contributions.
The job starts are file offsets. The bases are virtual addresses. -/
namespace LinkReference.Equivalence.DriverPairCopies
open DriverImageEdges SystemLink.Meaning Relr.Mapping
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {J : Type} {l : DriverImageEdges.Placement} {b : ByteArray} {f : File}

/-- The two code bases are already present in Located. Require the
remaining two lookups and the actual offsets of the four jobs. -/
structure Map (l : DriverImageEdges.Placement) (b : ByteArray) (start : J → Nat)
    (s : DriverImageSections.Sites J) : Prop where
  src : s.src = l.caller
  dst : s.dst = l.provider
  first : l.places.base[(0,3)]? = some s.first
  second : l.places.base[(1,2)]? = some s.second
  caller : start s.caller = translate l.text l.caller
  provider : start s.provider = translate l.text l.provider
  firstData : start s.firstData = translate l.data s.first
  secondData : start s.secondData = translate l.data s.second
  rx : ∃ i, (l.text,5,i) ∈ DriverLoadAlign.rows b
  rw : ∃ i, (l.data,6,i) ∈ DriverLoadAlign.rows b
  safe : DriverProtectPair.wx (DriverLoadAlign.rows b) = true

private theorem load (h : Located l b) (opened : File.open b l.places.startup = .ok f)
    {t : Segment} (row : t ∈ segments b) (kind : t.kind = 1) :
    t ∈ f.view.segments ∧ t.filesz ≤ t.memsz ∧ t.vaddr+t.memsz ≤ limit := by
  have m : t ∈ f.view.segments := by rw [(h.view opened).2.2.1]; exact row
  have well := List.all_eq_true.mp f.read.layout _ m
  simp only [kind,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at well
  obtain ⟨size,top,_⟩ := of_decide_eq_true well.1
  exact ⟨m,size,top⟩

theorem small (h : Located l b) : l.provider < 2^64 := by
  obtain ⟨f,opened,_⟩ := h.headers.opened l.startup
  rw [← h.empty] at opened
  obtain ⟨_,size,top⟩ := load h opened h.textRow h.textLoad
  have := h.providerHigh
  unfold limit at top
  omega

private theorem mapped (h : Located l b) (opened : File.open b l.places.startup = .ok f)
    (safe : DriverProtectPair.wx (DriverLoadAlign.rows b) = true)
    {t : Segment} {flags a n p : Nat} (row : t ∈ segments b) (kind : t.kind = 1)
    (access : ∃ i, (t,flags,i) ∈ DriverLoadAlign.rows b)
    (lo : t.vaddr ≤ a) (hi : a+n ≤ t.vaddr+t.filesz) (pos : 0 < n)
    (offset : p = translate t a) :
    DriverImageSections.Mapped (DriverImageSections.audit l.places f) a p n flags := by
  obtain ⟨m,size,_⟩ := load h opened row kind
  obtain ⟨i,mem⟩ := access
  have allowed : f.view.allows flags a n = true := by
    rw [SystemLink.View.allows,(DriverLoadAlign.opened opened).1]
    exact List.any_eq_true.mpr ⟨_,mem,by simp [kind,lo,show a+n ≤ t.vaddr+t.memsz by omega]⟩
  refine ⟨(certified_iff f.read.layout).mpr ⟨_,m,kind,lo,by omega,hi,offset.symm⟩,allowed,?_⟩
  rintro rfl
  exact DriverProtectPair.locked opened safe allowed

theorem located {x : DriverImageSections.Batch J} {s : DriverImageSections.Sites J}
    (h : Located l b) (jobs : Map l b x.start s)
    (opened : File.open b l.places.startup = .ok f) :
    DriverImageSections.Located x s l.places f := by
  obtain ⟨left,right⟩ := h.bytes (0,3) (by simp) _ jobs.first
  obtain ⟨lo,hi⟩ := h.bytes (1,2) (by simp) _ jobs.second
  refine ⟨by rw [jobs.src]; exact h.source,by rw [jobs.dst]; exact h.target,
    jobs.first,jobs.second,?_,?_,?_,?_⟩
  · rw [jobs.src]
    exact mapped h opened jobs.safe h.textRow h.textLoad jobs.rx h.low h.high (by decide) jobs.caller
  · exact mapped h opened jobs.safe h.dataRow h.dataLoad jobs.rw left right (by decide) jobs.firstData
  · rw [jobs.dst]
    exact mapped h opened jobs.safe h.textRow h.textLoad jobs.rx h.providerLow h.providerHigh
      (by decide) jobs.provider
  · exact mapped h opened jobs.safe h.dataRow h.dataLoad jobs.rw lo hi (by decide) jobs.secondData

#print axioms small
#print axioms located
end LinkReference.Equivalence.DriverPairCopies
