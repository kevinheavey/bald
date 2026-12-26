import ClaimStages

/-! The scan soundness obligation for direct x86-64 PC32 references.
Use the original relocation rows picked by Slots.source, even when the
reference has already rewritten the code in an atom. -/
namespace LinkReference.Equivalence.DriverNoSlotPC
open SystemLink SystemLink.Meaning SystemLink.Stages

def unchanged : Section → Nat → Bool := fun _ _ => false

/-- Require a definition inside this executable. A missing weak name
and a resolver are both outside this fragment. -/
def direct (p : Selection) (a : Atom) (n : Nat) : Bool :=
  let r := (Slots.source p a).relocs[n]!
  let k := p.link.key a.file r.symbol
  r.code == 2 && p.plan.kind k != 10 && (p.plan.place k matches .inside ..)

/-- Check the input and binding facts independently of the scan result. -/
def covers (p : Selection) (kept : Section → Bool) : Bool :=
  p.options.machine == .x86 && p.options.kind == .exec &&
    p.atoms.toList.all fun a => !kept (a.file,a.data.index) ||
      (List.range (Slots.source p a).relocs.size).all (direct p a)

/-- An in-file definition in an executable cannot be interposed, even
when the use and definition are in different objects. -/
theorem localTarget {p : Selection} {k : Key} {f i off : Nat}
    (exe : p.options.kind = .exec) (place : p.plan.place k = .inside f i off)
    (ordinary : p.plan.kind k ≠ 10) : Slots.near p k = true := by
  have fixed : p.plan.shared = false := by
    change (p.options.kind == .shared) = false
    rw [exe]
    rfl
  have resolved : p.plan.dynamic k = false := by
    simp [Plan.dynamic, place, fixed]
  simp [Slots.near, Slots.indirect, Slots.bound, resolved, ordinary]

/-- The PC32 rule can test either reached (call/jump) or addressed (data).
The same definition suffices for both, without inspecting a slot. -/
theorem serves {p : Selection} {a : Atom} {n : Nat} (s : Slots)
    (exe : p.options.kind = .exec) (row : direct p a n = true) :
    Slots.serves p s unchanged a n = true := by
  simp only [direct, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at row
  obtain ⟨⟨code, ordinary⟩, inside⟩ := row
  generalize loc : p.plan.place _ = where_ at inside
  cases where_ <;> try contradiction
  have near := localTarget exe loc ordinary
  simp [Slots.serves, code, X86.rule, Rule.whole, Slots.reached, Slots.addressed, near]

/-- Extra entries are immaterial. In particular the empty scan result works. -/
theorem enough {p : Selection} {kept : Section → Bool} (s : Slots)
    (ok : covers p kept = true) : Slots.Enough p s unchanged kept := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  intro a mem live n lt
  have rows := ok.2 a (Array.mem_toList_iff.mpr mem)
  simp only [live, Bool.not_true, Bool.false_or, List.all_eq_true] at rows
  exact serves s ok.1.2 (rows n (List.mem_range.mpr lt))

theorem noSlots {p : Selection} {kept : Section → Bool} (ok : covers p kept = true) :
    Slots.Enough p {} unchanged kept := enough {} ok

/-- Supply ScanClaim.sound on a domain whose selection relation establishes
the row facts and whose writer leaves instructions unchanged. No assumption
on the contents of the returned scan or on scan completion is needed. -/
theorem scanSound {σ τ υ : Type} (s : Pipeline σ τ υ) (m : Meanings σ τ υ)
    (domain : ∀ x q kept, m.knows x q kept → covers q kept = true ∧ m.changes x = unchanged) :
    ∀ files args p extra kept x t, Chose m files args p extra kept x → s.scan x = some t →
      Slots.Enough (p.grown extra) (m.slots t) (m.changes x) kept := by
  intro files args p extra kept x t chose _
  obtain ⟨ok, same⟩ := domain _ _ _ chose.knows
  rw [same]
  exact enough _ ok

#print axioms localTarget
#print axioms serves
#print axioms enough
#print axioms noSlots
#print axioms scanSound
end LinkReference.Equivalence.DriverNoSlotPC
