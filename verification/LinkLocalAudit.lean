import LinkSectionAudit

/-! Several objects can define the same local function and give it
different weak aliases. If one alias loses, another input's confirmed
local label can disambiguate the surviving symbol table rows. -/
namespace LinkObjects.LocalAudit
open Relr.Elf Relr.Elf.Objects

/-- A name already checked at the same offset in a located input
cannot identify a second, disjoint nonempty object. -/
def taken (parts : List Part) (known : Hints.Addresses) (s : Symbol) :=
  parts.any fun p => p.labels.any fun x =>
    x.binding == 0 && x.name == s.name && x.size == s.size &&
      (known.lookup p.block.id).any (fun a => a + x.value == s.value)

/-- Every byte of the proposed input must fit inside the output
section named by the symbol. The caller checks all labels at that
base and validates the load map and the relocated fields. -/
def within (b : ByteArray) (out : FileInfo) (p : Part) (x s : Symbol) :=
  let a := s.value - x.value
  let start := number b (number b 40 8 + 64*s.sect + 16) 8
  s.sect != 0 && x.value ≤ s.value && out.sections[s.sect]?.any (fun row =>
    row.kind == (if p.zeroFill then 8 else 1) && row.flags &&& outputMask == p.flags &&& outputMask &&
      start ≤ a && a + p.size ≤ start + row.size)

def eligible (p : Part) (x : Symbol) :=
  p.flags &&& 16 == 0 && (x.info == 1 || x.info == 2) &&
    x.size != 0 && x.value + x.size ≤ p.size

def compatible (b : ByteArray) (out : FileInfo) (p : Part) (x s : Symbol) :=
  x.name == s.name && x.info == s.info && x.size == s.size && within b out p x s

def remaining (b : ByteArray) (out : FileInfo) (parts : List Part) (known : Hints.Addresses)
    (p : Part) (rows : List Nat → List Symbol) (x : Symbol) : Option Nat :=
  if eligible p x then
    match (rows x.name).filter fun s => compatible b out p x s && !taken parts known s with
    | [s] => some (s.value - x.value)
    | _ => none
  else none

def base (b : ByteArray) (out : FileInfo) (parts : List Part) (known : Hints.Addresses)
    (p : Part) (rows : List Nat → List Symbol) :=
  p.labels.findSome? (remaining b out parts known p rows)

theorem unique {b out parts known p rows a} (ok : base b out parts known p rows = some a) :
    ∃ x ∈ p.labels, eligible p x ∧ ∃ s ∈ rows x.name,
      compatible b out p x s ∧ taken parts known s = false ∧ a + x.value = s.value ∧
      ∀ t ∈ rows x.name, compatible b out p x t → taken parts known t = false → t = s := by
  obtain ⟨x,m,found⟩ := List.exists_of_findSome?_eq_some ok
  unfold remaining at found
  split at found <;> try contradiction
  rename_i good
  split at found <;> try contradiction
  rename_i s eq
  cases found
  have inRows : s ∈ (rows x.name).filter (fun s => compatible b out p x s && !taken parts known s) :=
    by rw [eq]; simp
  obtain ⟨mem,valid⟩ := List.mem_filter.mp inRows
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at valid
  refine ⟨x,m,good,s,mem,valid.1,valid.2,?_,?_⟩
  · have fits := valid.1
    simp only [compatible,within,Bool.and_eq_true,decide_eq_true_eq] at fits
    exact Nat.sub_add_cancel fits.2.1.2
  intro t inTable comp free
  have h : t ∈ (rows x.name).filter (fun s => compatible b out p x s && !taken parts known s) :=
    List.mem_filter.mpr ⟨inTable,by simp [comp,free]⟩
  rwa [eq,List.mem_singleton] at h

end LinkObjects.LocalAudit
