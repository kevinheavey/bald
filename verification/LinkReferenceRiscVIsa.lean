import LinkReferenceArchTypes

/-! EF_RISCV_RVC applies to the file. A local ISA mapping symbol can
further restrict individual instruction regions, including padding. -/
namespace LinkReference.RiscV.Isa
open Relr.Elf

private def versioned (ext label : List Nat) : Bool :=
  ext.isPrefixOf label && match (label.drop ext.length).head? with
    | none => true
    | some ch => 48 ≤ ch && ch ≤ 57

/-- Accept both the compact ISA spelling and the underscore-separated
versioned spelling. The c in zicsr does not grant compressed instructions. -/
def compressed (name : List Nat) : Bool :=
  let letters := ((name.drop 6).takeWhile (· != 46)).splitOn 95
  match letters with
  | [] => false
  | base :: extensions =>
    base.contains 99 || extensions.any fun s =>
      versioned (LinkReserved.ascii "c") s || versioned (LinkReserved.ascii "zca") s

def markers (labels : List Objects.Symbol) (off : Nat) :=
  labels.filter fun s => s.info == 0 && s.value ≤ off &&
    (LinkReserved.ascii "$xrv64").isPrefixOf s.name

/-- Read the latest mapping at the original site independent of symbol
table order. Conflicting descriptions at that position disable RVC. -/
def allowed (labels : List Objects.Symbol) (off : Nat) :=
  let xs := markers labels off
  let last := (xs.map Objects.Symbol.value).max?
  xs.all fun s => last != some s.value || compressed s.name

def flags (labels : List Objects.Symbol) (off input : Nat) :=
  if input % 2 == 1 && !allowed labels off then input-1 else input

theorem effective (labels : List Objects.Symbol) (off input : Nat) :
    flags labels off input % 2 = 1 ↔ input % 2 = 1 ∧
      ∀ s ∈ markers labels off, (∀ t ∈ markers labels off, t.value ≤ s.value) →
        compressed s.name = true := by
  have permit : flags labels off input % 2 = 1 ↔ input % 2 = 1 ∧ allowed labels off := by
    unfold flags
    cases allowed labels off <;> simp <;> split <;> omega
  rw [permit]
  apply and_congr_right
  intro _
  simp only [allowed,List.all_eq_true,Bool.or_eq_true,bne_iff_ne]
  constructor
  · intro h s mem last
    apply (h s mem).resolve_left
    intro neq
    apply neq
    exact List.max?_eq_some_iff.mpr ⟨List.mem_map_of_mem mem,by
      intro a ha
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ha
      exact last t mt⟩
  · intro h s mem
    by_cases last : ((markers labels off).map Objects.Symbol.value).max? = some s.value
    · exact Or.inr (h s mem fun t mt => (List.max?_eq_some_iff.mp last).2 _ (List.mem_map_of_mem mt))
    exact Or.inl last

end LinkReference.RiscV.Isa
