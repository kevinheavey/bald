import LinkReferenceDynamicVersions

/-! A shared object can export a symbol for other objects while binding
its own references locally. Only the full policy changes lookup order
for the runtime loader. The function-only policy is a link-time choice. -/
namespace LinkReference.Dynamic

inductive LocalBinding where
  | ordinary | functions | all
  deriving DecidableEq

namespace LocalBinding

def includes (mode : LocalBinding) (kind : Nat) :=
  mode == .all || (mode == .functions && [2,10].contains kind)

def flag (d : Relr.Dynamic.DynDir) :=
  (d.ts.lookup 16).isSome || ((d.ts.lookup 30).getD 0).testBit 1

/-- Read the effective policy from the dynamic tags. For every defined
symbol in the selected class, rule out all remaining symbol-based
relocations, including GOT, PLT and absolute pointers. -/
def Matches (mode : LocalBinding) (o : Relr.Dynamic.Dso) :=
  flag o.dir = (mode == .all) ∧
  ∀ t ∈ o.raw.indexed, t.2.shndx ≠ 0 → mode.includes (t.2.info%16) →
    ∀ s ∈ o.symbols[t.1]?.toList, ∀ r ∈ o.rs, r.expr.ref ≠ some s

instance (mode o) : Decidable (Matches mode o) := by
  unfold Matches
  infer_instance

end LocalBinding
end LinkReference.Dynamic
