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

end LinkReference.Dynamic.Copies
