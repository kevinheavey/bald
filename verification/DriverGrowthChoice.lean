import DriverNoGrowthInputs
import DriverNoClones

/-! Recover the exact selection of a successful stage 122 witness. In particular,
the extra list is quantified by SelectClaim, not chosen by the scan proof. -/
namespace LinkReference.Equivalence.DriverGrowthChoice
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverNoGrowth
open CoreLink (Files bind_ok)

variable {σ τ υ : Type} {m : Meanings σ τ υ} {disk : Files} {args : List String}
  {p : Selection} {extra : List Section} {kept : Section → Bool} {x : σ} {c : Chosen}

/-- The command may have a driver selector. Only the selected headers and GC
setting matter after opening. For GNU reads, of_asks also derives the indices. -/
theorem selectedFor (choice : Chose m disk args p extra kept x)
    (off : p.options.gc = false) (nums : Numbered p.link.source) :
    DriverNoGrowth.Selected p := by
  obtain ⟨_,_,run,_,_⟩ := choice.linked.2.1
  unfold System.program at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := System.snap_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,_⟩,trimmed,run⟩ := bind_ok.mp run
  cases run
  exact gathered (trim_exact trimmed).1 off nums _

/-- Even with frames, the report and the existential choice cannot disagree
about extras. Within at this point is about the restored program. -/
theorem extension (choice : Chose m disk args p extra kept x)
    (sel : DriverNoGrowth.Selected p) (report : Chosen) :
    extra = report.extra p ∧ report.extra p = [] ∧ report.Within (p.grown extra) := by
  have eq := (sel.unique report extra).mp choice.allowed
  exact ⟨eq,sel.extra report,by rw [eq]; exact sel.within report⟩

/-- The representation obligation for an implementation's knowledge relation.
No agreement is needed for dropped sections or invalid file numbers. -/
def Reports (m : Meanings σ τ υ) (x : σ) (c : Chosen) : Prop :=
  ∀ q k, m.knows x q k → ∀ f n, Live.candidate q.link.source f n = true →
    k (f,n) = c.keeps q (f,n)

structure Same (p : Selection) (extra : List Section) (kept : Section → Bool) (c : Chosen) : Prop where
  actual : extra = c.extra p
  empty : c.extra p = []
  identity : p.grown extra = p
  within : c.Within p
  agrees : ∀ f n, Live.candidate p.link.source f n = true → kept (f,n) = c.keeps p (f,n)
  selected : DriverNoGrowth.Selected p
  plain : Frameless p.link.source

theorem Same.atoms (h : Same p extra kept c) (a : Atom) (mem : a ∈ p.atoms) :
    kept (position a) = c.keeps p (position a) :=
  h.agrees _ _ (h.selected.source a mem).1

theorem same (choice : Chose m disk args p extra kept x)
    (sel : DriverNoGrowth.Selected p) (plain : Frameless p.link.source)
    (report : Reports m x c) :
    Same p extra kept c ∧ m.knows x p kept := by
  obtain ⟨eq,empty,within⟩ := extension choice sel c
  have ident : p.grown extra = p := by rw [eq,sel.unchanged c plain]
  have knows := choice.knows
  rw [ident] at within knows
  have agrees := report p kept knows
  exact ⟨⟨eq,empty,ident,within,agrees,sel,plain⟩,knows⟩

/-- A candidate marked by the stage has a corresponding kept atom, at the
same file number and section index. No converse from mere presence is used. -/
theorem Same.kept_iff (h : Same p extra kept c) {f n : Nat}
    (cand : Live.candidate p.link.source f n = true) :
    kept (f,n) = true ↔ ∃ a ∈ p.atoms, position a = (f,n) ∧ c.keeps p (position a) = true := by
  rw [h.agrees _ _ cand]
  constructor
  · intro yes
    obtain ⟨a,mem,pos⟩ := mem_sections.mp (h.within f n cand yes)
    exact ⟨a,mem,pos,by rw [pos]; exact yes⟩
  · rintro ⟨a,_,pos,yes⟩
    rwa [pos] at yes

/-- Recover the actual ordered relocation list of the report from the
stage's kept predicate. This uses original contributions, even for atoms
whose instructions the reference edited. -/
theorem Same.uses (h : Same p extra kept c) :
    c.uses (p.grown extra) = p.atoms.toList.flatMap fun a =>
      if kept (position a) then (Chosen.original p a).relocs.toList.map (a.file,·) else [] := by
  rw [h.identity]
  unfold Chosen.uses
  refine congrArg List.flatten (List.map_congr_left fun a mem => ?_)
  have listed := Array.mem_toList_iff.mp mem
  obtain ⟨cand,name⟩ := h.selected.source a listed
  have no : Frames.named a.data = false := by
    unfold Frames.named
    rw [← name]
    exact h.plain _ _ cand
  rw [no,ite_eq_right Bool.false_ne_true,h.atoms a listed]
  rfl

/-- The same scan proof works in either direction. In particular, one can
supply ScanClaim.sound by checking just the report on the original atoms. -/
theorem Same.enough (h : Same p extra kept c) (slots : Slots) (changes : Section → Nat → Bool) :
    slots.Enough (p.grown extra) changes kept ↔ slots.Enough p changes (c.keeps p) := by
  rw [h.identity]
  constructor
  · intro ok a mem yes
    exact ok a mem ((h.atoms a mem).trans yes)
  · intro ok a mem yes
    exact ok a mem ((h.atoms a mem).symm.trans yes)

/-- Static regular input rows suffice to remove the kept guard altogether.
Use the integrated retention theorem on the original section numbers. -/
theorem Same.all_kept (h : Same p extra kept c) (reg : DriverNoClones.Regular p)
    (rows : DriverNoClones.Report p c) {s : Section} (mem : s ∈ p.sections) :
    kept s = true := by
  have yes := DriverNoClones.retained h.selected reg rows mem
  obtain ⟨a,ha,rfl⟩ := mem_sections.mp mem
  exact (h.atoms a ha).trans yes

/-- Neither frame expansion nor filtering changes the ordered list of uses
of these original sections. -/
theorem Same.all_uses (h : Same p extra kept c) (reg : DriverNoClones.Regular p)
    (rows : DriverNoClones.Report p c) :
    c.uses (p.grown extra) = p.atoms.toList.flatMap fun a =>
      (Chosen.original p a).relocs.toList.map (a.file,·) := by
  rw [h.uses]
  refine congrArg List.flatten (List.map_congr_left fun a mem => ?_)
  have yes := h.all_kept reg rows (mem_sections.mpr ⟨a,Array.mem_toList_iff.mp mem,rfl⟩)
  simp only [yes,↓reduceIte]

/-- In this fragment a scan of all original atoms is both necessary and sufficient. -/
theorem Same.all_enough (h : Same p extra kept c) (reg : DriverNoClones.Regular p)
    (rows : DriverNoClones.Report p c) (slots : Slots) (changes : Section → Nat → Bool) :
    slots.Enough (p.grown extra) changes kept ↔ slots.Enough p changes (fun _ => true) := by
  rw [h.identity]
  constructor
  · intro ok a mem _
    exact ok a mem (h.all_kept reg rows (mem_sections.mpr ⟨a,mem,rfl⟩))
  · intro ok a mem _
    exact ok a mem rfl

/-- Use the executable scan check on the original program, retaining the
very same witnesses that later stages quantify over in Owes. -/
theorem ready_of_lacking {s : Pipeline σ τ υ} {t : τ} (choice : Chose m disk args p extra kept x)
    (off : p.options.gc = false) (nums : Numbered p.link.source)
    (plain : Frameless p.link.source) (report : Reports m x c)
    (checked : (m.slots t).lacking p (m.changes x) (c.keeps p) = [])
    (ran : s.scan x = some t) {l : υ} (placed : s.place x t = some l) :
    Ready s m disk args p extra kept x t l := by
  have h := (same choice (selectedFor choice off nums) plain report).1
  exact ⟨choice,ran,(h.enough _ _).mpr (Slots.enough_of_lacking checked),placed⟩

end LinkReference.Equivalence.DriverGrowthChoice
