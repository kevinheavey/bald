import LinkReferenceDynamicInput
import LinkReferenceDynamicProvider

/-! A COPY redirects all winning object names for one storage location.
Sharing an st_value in different DSOs is insufficient. Check both the
static precedence of the original definition and reverse runtime lookup. -/
namespace LinkReference.Dynamic.Copies
open Relr.Dynamic
open Relr.Dynamic.Runtime (Entry)

def key (a : Entry) : Import :=
  ⟨a.sym.name,a.raw.info%16,a.sym.owner,a.sym.versionName⟩

def object (a : Entry) :=
  publicRow a.sym && a.sym.visibility == 0 && a.raw.shndx < 0xff00 && a.raw.info%16 == 1

/-- Offer unqualified definitions only from the first provider of that
name. A hidden version is a candidate only for an explicit request. -/
def eligible (regular : List Name) (rows : List Entry) (s a : Entry) :=
  object a && a.sym.owner == s.sym.owner && a.sym.addr == s.sym.addr &&
  !regular.contains a.sym.name &&
  !(rows.takeWhile (·.sym.owner != s.sym.owner)).any fun r =>
    publicRow r.sym && r.sym.name == a.sym.name &&
      (if a.sym.hiddenVersion then r.sym.versionName == a.sym.versionName else !r.sym.hiddenVersion)

def Alias (p : Nat) (o : Mixed.Image) (rows scope : List Entry) (s a : Entry) :=
  a.size ≤ s.size ∧
  ∃ d ∈ Runtime.entries [o], d.sym.name = a.sym.name ∧ d.sym.defined ∧
    d.sym.versionName = a.sym.versionName ∧ d.raw.info = a.raw.info ∧
    d.size = a.size ∧ d.sym.addr = p ∧
    search false (rows.map Entry.sym) d.sym = some a.sym ∧
    search false (scope.map Entry.sym) a.sym = some d.sym

instance (p o rows scope s a) : Decidable (Alias p o rows scope s a) := by
  unfold Alias
  infer_instance

/-- An explicitly requested old version belongs to its address group
even if it first appeared in a different direct reference. -/
def Included (j : Job) (a : Entry) :=
  a.sym.hiddenVersion = false ∨ ∃ y ∈ j.copies, key a ∈ y.source::y.aliases

instance (j a) : Decidable (Included j a) := by
  unfold Included
  infer_instance

def Aliases (j : Job) (x : CopySlot) (p : Nat) (o : Mixed.Image)
    (rows scope : List Entry) (s : Entry) :=
  (∀ a ∈ rows, eligible j.regularNames rows s a → Included j a →
    key a ∈ x.source::x.aliases) ∧
  (∀ i ∈ x.source::x.aliases, ∃ a ∈ rows, key a = i ∧ eligible j.regularNames rows s a) ∧
  ∀ a ∈ rows, key a ∈ x.source::x.aliases → object a → Alias p o rows scope s a

instance (j x p o rows scope s) : Decidable (Aliases j x p o rows scope s) := by
  unfold Aliases
  infer_instance

end LinkReference.Dynamic.Copies
