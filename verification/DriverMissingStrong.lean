import DriverStages
import SelectionStage

/-! The missing-name branch of refusal. In particular, do not use
Chosen.Settled here: it requires a successful scan of these relocations. -/
namespace DriverMissingStrong
open SystemLink SystemLink.Meaning SystemLink.Stages LinkReference.Equivalence

variable {p : Selection} {a : Atom} {r : Reloc} {c : Chosen}

/-- Ordinary sections only. The input row is still present after trimming,
and a root points into the section. Frame records need a separate argument. -/
structure RootUse (p : Selection) (a : Atom) (r : Reloc) : Prop where
  atom : a ∈ p.atoms
  reloc : r ∈ a.data.relocs
  real : p.options.machine.marker r.code = false
  ordinary : Frames.named a.data = false
  original : r ∈ (Chosen.original p a).relocs
  root : ∃ k ∈ Chosen.roots p, ∃ off, p.link.place k = .inside a.file a.data.index off

theorem RootUse.kept (u : RootUse p a r) (fits : c.Fits p) :
    c.keeps p (a.file,a.data.index) = true := by
  obtain ⟨k,root,off,place⟩ := u.root
  have known : (Chosen.known p).contains (a.file,a.data.index) = true := by
    rw [Chosen.known,Std.HashSet.ofArray_eq_ofList,Std.HashSet.contains_ofList,
      List.contains_iff_mem,Array.mem_toList_iff,Array.mem_map]
    exact ⟨a,u.atom,rfl⟩
  have target : (a.file,a.data.index) ∈ Chosen.target p (Chosen.known p) k := by
    simp [Chosen.target,place,known]
  have empty : (c.lost p).isEmpty = true := fits _
    (List.getElem_mem (l := c.conditions p) (n := 5) (by simp [Chosen.conditions]))
  have keep := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp empty) (a.file,a.data.index) (by
    simp only [List.mem_append,List.mem_flatMap]
    exact .inr ⟨k,.inl (.inl root),.inl target⟩)
  simpa [Chosen.keeps] using keep

theorem RootUse.used (u : RootUse p a r) (fits : c.Fits p) :
    (a.file,r) ∈ c.uses p := by
  apply List.mem_flatMap.mpr
  refine ⟨a,Array.mem_toList_iff.mpr u.atom,?_⟩
  have keep := u.kept fits
  unfold Chosen.keeps at keep
  simp only [u.ordinary,Bool.false_eq_true,ite_false,keep,ite_true]
  exact List.mem_map.mpr ⟨r,Array.mem_toList_iff.mpr u.original,rfl⟩

/-- Facts at the selection boundary for the GNU diagnostic. Missing place
alone would include optional globals. A strong global alone would also
include ordinary imports allowed by the shared-output policy. -/
structure Evidence (p : Selection) (c : Chosen) (a : Atom) (r : Reloc) : Prop where
  kept : c.keeps p (a.file,a.data.index) = true
  use : (a.file,r) ∈ c.uses p
  global : p.link.key a.file r.symbol < p.link.source.globals.size
  used : p.link.key a.file r.symbol ∈ c.used p
  home : c.homes[p.link.name (p.link.key a.file r.symbol)]? = some .missing
  strong : p.link.source.globals[p.link.key a.file r.symbol]!.strong = true
  policy : p.plan.shared = false ∨ p.options.defs = true ∨
    p.link.source.globals[p.link.key a.file r.symbol]!.visibility ≠ 0

theorem evidence (u : RootUse p a r) (fits : c.Fits p)
    (lack : p.plan.lacks (p.link.key a.file r.symbol) = true) : Evidence p c a r := by
  let k := p.link.key a.file r.symbol
  change (p.link.isGlobal k && p.link.place k == .missing &&
    p.link.source.globals[k]!.strong &&
    !(p.plan.shared && !p.options.defs && p.link.source.globals[k]!.visibility == 0) && !p.plan.idle k) = true at lack
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at lack
  obtain ⟨⟨⟨⟨global,place⟩,strong⟩,policy⟩,_⟩ := lack
  have use := u.used fits
  have used : k ∈ c.used p := List.mem_filter.mpr
    ⟨List.mem_append_right _ (List.mem_map.mpr ⟨(a.file,r),use,rfl⟩),global⟩
  refine ⟨u.kept fits,use,of_decide_eq_true global,used,?_,strong,?_⟩
  · simpa only [Chosen.home,Chosen.homeIn,place] using fits.home used
  · by_cases shared : p.plan.shared = false
    · exact .inl shared
    by_cases defs : p.options.defs = true
    · exact .inr (.inl defs)
    refine .inr (.inr fun visible => ?_)
    change p.link.source.globals[k]!.visibility = 0 at visible
    exact shared (by simpa [defs,visible] using policy)

/-- The target check reports the missing name before any relocation-specific
processing. The caller is responsible for the opcode and field bounds. -/
theorem target_error {q : Plan} {k : Key} (lack : q.lacks k = true)
    (file : ObjectFile) (what : _root_.Unit → String) :
    q.checkTarget file what k =
      .error s!"{file.path}: undefined reference to `{q.link.name k}'" := by
  unfold Plan.lacks at lack
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at lack
  obtain ⟨⟨⟨⟨global,place⟩,strong⟩,policy⟩,_⟩ := lack
  simp only [Plan.checkTarget,Linkage.name,global,ite_true,place,beq_self_eq_true,
    strong,Bool.not_true,Bool.false_or,policy,Bool.and_false]
  rfl

/-- The success-only selection theorem cannot provide Fits on this path. -/
theorem not_settled (u : RootUse p a r)
    (lack : p.plan.lacks (p.link.key a.file r.symbol) = true) (o inputs named) :
    ¬ Chosen.Settled o inputs named p := by
  rintro ⟨_,_,q,ok⟩
  obtain ⟨scanned,opts,link,atoms⟩ := Plan.scan_ok ok
  obtain ⟨_,_,served⟩ := scanned.serves a (atoms.symm ▸ u.atom) r u.reloc
    (by rw [Plan.machine,opts]; exact u.real)
  have no := served.supplied
  unfold Plan.lacks Plan.idle Plan.place Plan.shared at no
  rw [opts,link] at no
  exact Bool.false_ne_true (no.symm.trans lack)

#print axioms not_settled
#print axioms target_error
#print axioms evidence
end DriverMissingStrong
