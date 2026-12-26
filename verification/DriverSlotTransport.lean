import DriverGrowthChoice
import DriverNoSlotPC

/-! Scan soundness from the original selection and the stage 122 report.
PC32 uses the direct route even when the writer reports other changes. -/
namespace LinkReference.Equivalence.DriverSlotTransport
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverGrowthChoice DriverNoSlotPC

/-- A joined TLS call can only add a way to serve PC32. The relative
rule itself does not consult either the current or previous change bit. -/
theorem transport {p : Selection} {a : Atom} {n : Nat} {s : Slots}
    (code : (Slots.source p a).relocs[n]!.code = 2)
    (served : Slots.serves p s unchanged a n = true) (changes : Section → Nat → Bool) :
    Slots.serves p s changes a n = true := by
  have marker : X86.marker 2 = false := rfl
  simp only [Slots.serves,code,marker,X86.rule,Rule.whole,unchanged,
    Bool.false_or,Bool.false_and,Bool.and_false] at served ⊢
  exact Bool.or_eq_true_iff.mpr (.inr served)

/-- Facts about the original inputs only, independent of the scan and writer. -/
structure Slice (p : Selection) : Prop where
  off : p.options.gc = false
  numbered : DriverNoGrowth.Numbered p.link.source
  regular : DriverNoClones.Regular p
  directRows : covers p (fun _ => true) = true

theorem Slice.enough {p : Selection} (h : Slice p) (s : Slots) (changes : Section → Nat → Bool) :
    s.Enough p changes (fun _ => true) := by
  have rows := h.directRows
  simp only [covers,Bool.and_eq_true,List.all_eq_true,Bool.not_true,Bool.false_or] at rows
  intro a mem live n lt
  have row := rows.2 a (Array.mem_toList_iff.mpr mem) n (List.mem_range.mpr lt)
  have code := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).1
  exact transport (beq_iff_eq.mp code) (DriverNoSlotPC.enough s h.directRows a mem live n lt) changes

variable {σ τ υ : Type} {m : Meanings σ τ υ} {files : CoreLink.Files} {args : List String}
  {p : Selection} {extra : List Section} {kept : Section → Bool} {x : σ}

/-- The stage need only explain knowledge of the original program. Growth
is eliminated before asking for the report, even for an arbitrary Chose. -/
theorem ofChose (choice : Chose m files args p extra kept x) (h : Slice p)
    (observe : m.knows x p kept → ∃ c, Reports m x c ∧ DriverNoClones.Report p c) (t : τ) :
    (m.slots t).Enough (p.grown extra) (m.changes x) kept := by
  have sel := selectedFor choice h.off h.numbered
  have ident : p.grown extra = p := by
    rw [(sel.unique {} extra).mp choice.allowed,sel.unchanged {} h.regular.plain]
  have knows := choice.knows
  rw [ident] at knows
  obtain ⟨c,report,rows⟩ := observe knows
  have agree := (same choice sel h.regular.plain report).1
  exact (agree.all_enough h.regular rows _ _).mpr (h.enough _ _)

/-- The sound field of ScanClaim. Completion is independent of this proof. -/
theorem sound (s : Pipeline σ τ υ) (m : Meanings σ τ υ)
    (domain : ∀ files args p, Linked m files args p → Slice p)
    (observe : ∀ p x kept, Slice p → m.knows x p kept →
      ∃ c, Reports m x c ∧ DriverNoClones.Report p c) :
    ∀ files args p extra kept x t, Chose m files args p extra kept x → s.scan x = some t →
      (m.slots t).Enough (p.grown extra) (m.changes x) kept := by
  intro files args p extra kept x t choice _
  have h := domain files args p choice.linked
  exact ofChose choice h (observe p x kept h) t

#print axioms transport
#print axioms Slice.enough
#print axioms ofChose
#print axioms sound
end LinkReference.Equivalence.DriverSlotTransport
