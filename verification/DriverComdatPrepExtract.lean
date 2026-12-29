import DriverComdatPrep
import SystemLinkInput

/-! Transfer from the group and section tables of the ELF reader.
SectionFeatures::observe ORs in LINKONCE (8) on a matching name.
The other observations and finish_names can change the other bits.
The test includes section zero, whose name is unrestricted by the
GNU domain's smallSection for SHT_NULL. -/
namespace LinkReference.Equivalence.DriverComdatPrep
open SystemLink (ObjectFile Contribution)

def observe (word : Nat) (s : Contribution) : Nat :=
  if s.name.startsWith ".gnu.linkonce." then word ||| 8 else word

def summary (ss : List Contribution) (other : Nat) : Nat :=
  ss.foldl observe (other &&& 0xfff7)

theorem legacyBit (ss : List Contribution) (other : Nat) :
    (summary ss other).testBit 3 = ss.any (fun s => s.name.startsWith ".gnu.linkonce.") := by
  have loop (xs : List Contribution) (w : Nat) :
      (xs.foldl observe w).testBit 3 =
        (w.testBit 3 || xs.any (fun s => s.name.startsWith ".gnu.linkonce.")) := by
    induction xs generalizing w with
    | nil => simp
    | cons s xs ih =>
      rw [List.foldl_cons,ih,List.any_cons,observe]
      split <;> simp_all only [Nat.testBit_or,show Nat.testBit 8 3 = true by decide,
        Bool.or_true,Bool.true_or,Bool.false_or]
  rw [summary,loop,Nat.testBit_and,show Nat.testBit 0xfff7 3 = false by decide]
  simp

/-- Require provenance of each recorded group, and the LINKONCE
observation over the same headers. No restriction on link order. -/
structure Extracted (h : Header) (f : ObjectFile) : Prop where
  group : ∀ i < h.groups, ∃ s ∈ f.sections.toList, s.kind = 17
  features : ∃ other, h.features = summary f.sections.toList other

def Clean (f : ObjectFile) : Prop :=
  f.groups = [] ∧ f.comdats = [] ∧
  f.sections.toList.any (fun s => s.kind == 17 || s.name.startsWith ".gnu.linkonce.") = false

theorem Extracted.plain {h f} (e : Extracted h f) (c : Clean f) : Plain h := by
  have each := List.any_eq_false.mp c.2.2
  constructor
  · apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨s,mem,kind⟩ := e.group 0 pos
    have bad := each s mem
    simp [kind] at bad
  · obtain ⟨other,eq⟩ := e.features
    rw [eq,legacyBit]
    apply List.any_eq_false.mpr
    intro s mem hit
    exact each s mem (by simp [hit])

/-- A concrete projection when using the reader's own group list.
The translated parser can instead provide Extracted from its header
and group scan. -/
def reference (f : ObjectFile) : Header :=
  ⟨f.groups.length,summary f.sections.toList 0,
    f.sections.toList.any (fun s => s.flags.testBit 7)⟩

theorem referencePlain {f : ObjectFile} (c : Clean f) : Plain (reference f) :=
  Extracted.plain ⟨by simp [reference,c.1],⟨0,rfl⟩⟩ c

/-- Initial selection can be read directly from successfully decoded
objects. No premise on the mask producer or the secondary passes. -/
theorem extracted {ε : Type} (b : Branches ObjectFile ε) {fs : List ObjectFile}
    (clean : ∀ f ∈ fs, Clean f) :
    dedup reference b fs = .ok (untouched fs.length) :=
  fast b fun f mem => referencePlain (clean f mem)

#print axioms legacyBit
#print axioms Extracted.plain
#print axioms referencePlain
#print axioms extracted
end LinkReference.Equivalence.DriverComdatPrep
