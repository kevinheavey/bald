import LinkPicAudit
import LinkReferenceEntityLink

/-! Static GOT users can address read-only strings and constants
directly as well. An external producer may pool individual strings.
Check every physical write with the regular GOT verifier and require
all logical fields, including the slot contents, to be present. -/
namespace LinkReference.Pic.Audit.SharingCheck
open LinkObjects LinkPlan LinkResolve Relr.Elf

/-- Subdivision can redirect an ordinary incoming reference. It must
preserve the identity and addend of every GOT operation. -/
def Unchanged (j : Job) (es : List Entities.Entry) :=
  ∀ p ∈ j.parts, ∀ a ∈ p.block.sites,
    (p.got.lookup a.offset).isSome → Entities.move (oracle j.source.input) es a = a

instance (j : Job) (es : List Entities.Entry) : Decidable (Unchanged j es) := by
  unfold Unchanged
  infer_instance

def expand (j : Job) : Option Job := do
  let es := Entities.entries j
  guard (!es.isEmpty && decide (Entities.Safe j es) && decide (Unchanged j es))
  return Entities.lower j es

def Pooled (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :=
  let xs := Sharing.aliases j (some x.layout)
  let q := Sharing.physical j xs
  Sharing.Preserves j xs x.layout ∧ Sharing.Housed j x.layout (roles j.options.sharedCode (loads b)) ∧
  Verified q b x relax ∧
    ∀ f ∈ (image j b x relax).fields, f ∈ (image q b x relax).fields

instance (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :
    Decidable (Pooled j b x relax) := by
  unfold Pooled
  simp only
  rw [← Sharing.containsFields_iff]
  infer_instance

def Checked (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :=
  Verified j b x relax ∨ (j.parts.any Sharing.eligible = true ∧ Pooled j b x relax)

instance (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :
    Decidable (Checked j b x relax) := by
  unfold Checked
  infer_instance

def attempt (j : Job) (provided : List (List Nat)) (b : ByteArray) (relax stripped : Bool) :
    ResultOf Placement := do
  let x ← placement j provided b relax stripped
  need (decide (Checked j b x relax)) "observed bytes or load map do not implement GOT references"
  return x

def audit (j : Job) (provided : List (List Nat)) (b : ByteArray) (relax stripped : Bool) :
    ResultOf Placement := do
  match attempt j provided b relax stripped with
  | .ok x => return x
  | .error reason =>
    if !Stripped.bounded b || !j.parts.any Sharing.eligible then throw reason
    let some q := expand j | throw reason
    attempt q provided b relax stripped

end LinkReference.Pic.Audit.SharingCheck
