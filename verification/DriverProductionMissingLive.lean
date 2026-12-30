import DriverProductionMissing
import DriverPairClashDomain

/-! Two ways of retaining a use. An entry lookup supplies a named root.
For no-GC inputs we can instead read the actual COMDAT mask and keep
even unreferenced code. Neither argument uses scan or output. -/
namespace LinkReference.Equivalence.DriverProductionMissing
open SystemLink SystemLink.Meaning SystemLink.Stages DriverGnuDomain DriverMissingStrong
open DriverGnuDomain.MissingPair.Direct (references)
open LinkRoutes
variable {p : Selection} {a : Atom} {r : Reloc} {ch : Chosen}

theorem Original.rootUse (h : Original p a) (mem : a ∈ p.atoms) (rel : r ∈ a.data.relocs)
    (real : p.options.machine.marker r.code = false)
    {k off} (entry : p.link.source.index[p.options.entry.getD "_start"]? = some k)
    (place : p.link.place k = .inside a.file a.data.index off) : RootUse p a r :=
  ⟨mem,rel,real,h.ordinary,h.rows ▸ rel,
    k,List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,List.mem_cons_self,entry⟩),off,place⟩

/-- Obtain precisely the strict missing witness consumed by the existing
route interface. Only the entry's index and location are needed. -/
theorem entryMissing {fs xs} (domain : Domain fs xs) (ask : AsksSystemFor inv fs xs p)
    (raw : ∀ file ∈ p.link.source.files, regular file.bytes = true)
    (mem : a ∈ p.atoms) (rel : r ∈ a.data.relocs)
    (lack : p.plan.lacks (p.link.key a.file r.symbol) = true)
    {k off} (entry : p.link.source.index[p.options.entry.getD "_start"]? = some k)
    (place : p.link.place k = .inside a.file a.data.index off) :
    Strict.Missing fs xs p a r := by
  have h := selected ask raw mem
  have covers : Covers p.options = true := by cases ask; assumption
  have real : p.options.machine.marker r.code = false := by
    rw [eq_of_beq (Bool.and_eq_true_iff.mp covers).1,h.pc r rel]; rfl
  exact ⟨.inl domain,ask,h.rootUse mem rel real entry place,lack⟩

variable {i : Between} {c : LinkRoutes.Calls i.types} {x : LinkRoutes.Program i.types}
    {fs : CoreLink.Files} {xs : List String}

/-- File ordinals are those of direct input selection. These comparisons
concern only masks on allocated input sections, independently of names. -/
structure NoGC (c : LinkRoutes.Calls i.types) (x : LinkRoutes.Program i.types)
    (p : Selection) : Prop where
  off : c.collects x.settings = false
  drops : ∀ d, c.comdat x.settings x.files = some d →
    ∀ f n, Live.Place p.link.source f n → c.kept d f n = !p.link.source.dropped[f]!.contains n

structure Masks (c : LinkRoutes.Calls i.types) (x : LinkRoutes.Program i.types)
    (p : Selection) (ch : Chosen) : Prop extends NoGC c x p where
  report : ∀ f n, Live.Place p.link.source f n →
    (Live.at' p.link.source f n).alloc = true → ch.keeps p (f,n) = x.live f n

theorem liveSite (sel : Stage.inputs c fs xs = some x) (m : NoGC c x p)
    (orig : Original p a) : x.live a.file a.data.index = true := by
  obtain ⟨⟨_,cmd⟩,objects,binding,live⟩ := LinkRoutes.known sel
  simp only [Ideal.live,Ideal.dropped,cmd,objects,binding,m.off,Bool.false_eq_true,ite_false,
    Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at live
  obtain ⟨d,drop,same⟩ := live
  have place := Live.candidate_place orig.candidate
  have cand := orig.candidate
  simp only [Live.candidate,Bool.and_eq_true] at cand
  rw [← same,m.drops _ drop _ _ place]
  exact cand.2

theorem retained (sel : Stage.inputs c fs xs = some x) (m : Masks c x p ch)
    (orig : Original p a) :
    x.live a.file a.data.index = true ∧ ch.keeps p (a.file,a.data.index) = true := by
  have yes := liveSite sel m.toNoGC orig
  have cand := orig.candidate
  have place := Live.candidate_place cand
  simp only [Live.candidate,Bool.and_eq_true] at cand
  exact ⟨yes,(m.report _ _ place cand.1.1).trans yes⟩

/-- Inclusion of the one live site in the actual reference enumeration.
It suffices to compare the section directory at its file ordinal. -/
theorem enumerated {us : List ObjectFile} {u : ObjectFile} {live : Nat → Nat → Bool}
    (orig : Original p a) (rel : r ∈ a.data.relocs)
    (slot : us[a.file]? = some u) (same : u.sections = p.link.source.files[a.file]!.sections)
    (yes : live a.file a.data.index = true) :
    (a.file,r) ∈ references us live := by
  have place := Live.candidate_place orig.candidate
  refine List.mem_flatMap.mpr ⟨(u,a.file),List.mem_zipIdx_iff_getElem?.mpr slot,?_⟩
  refine List.mem_flatMap.mpr ⟨Chosen.original p a,?_,?_⟩
  · rw [Array.mem_toList_iff,same]
    unfold Chosen.original
    rw [getElem!_pos p.link.source.files[a.file]!.sections a.data.index place.2]
    exact Array.getElem_mem _
  · simp only [orig.index,yes,ite_true]
    exact List.mem_map.mpr ⟨r,Array.mem_toList_iff.mpr (orig.rows ▸ rel),rfl⟩

/-- A retained section need not itself be a root. Use the same
diagnostic Evidence as the rooted case. -/
theorem Original.evidence (orig : Original p a) (mem : a ∈ p.atoms)
    (rel : r ∈ a.data.relocs) (yes : ch.keeps p (a.file,a.data.index) = true)
    (fits : ch.Fits p) (lack : p.plan.lacks (p.link.key a.file r.symbol) = true) :
    Evidence p ch a r := by
  have use : (a.file,r) ∈ ch.uses p := by
    refine List.mem_flatMap.mpr ⟨a,Array.mem_toList_iff.mpr mem,?_⟩
    unfold Chosen.keeps at yes
    simp only [orig.ordinary,Bool.false_eq_true,ite_false,yes,ite_true]
    exact List.mem_map.mpr ⟨r,Array.mem_toList_iff.mpr (orig.rows ▸ rel),rfl⟩
  unfold Plan.lacks at lack
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at lack
  obtain ⟨⟨⟨⟨global,place⟩,strong⟩,policy⟩,_⟩ := lack
  have used : p.link.key a.file r.symbol ∈ ch.used p := List.mem_filter.mpr
    ⟨List.mem_append_right _ (List.mem_map.mpr ⟨(a.file,r),use,rfl⟩),global⟩
  refine ⟨yes,use,of_decide_eq_true global,used,?_,strong,?_⟩
  · change p.link.place _ = .missing at place
    simpa only [Chosen.home,Chosen.homeIn,place] using fits.home used
  · by_cases shared : p.plan.shared = false
    · exact .inl shared
    by_cases defs : p.options.defs = true
    · exact .inr (.inl defs)
    refine .inr (.inr fun visible => ?_)
    change (p.plan.shared && !p.options.defs &&
      p.link.source.globals[p.link.key a.file r.symbol]!.visibility == 0) = false at policy
    exact shared (by simpa [defs,visible] using policy)

#print axioms entryMissing
#print axioms liveSite
#print axioms retained
#print axioms enumerated
#print axioms Original.evidence
end LinkReference.Equivalence.DriverProductionMissing
