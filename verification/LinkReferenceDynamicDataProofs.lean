import LinkReferenceDynamicData

/-! The entire located contribution stays equal after any sequence of
modeled lazy calls. Initial data relocations have already taken effect. -/
namespace LinkReference.Dynamic.Compare
open Relr.Dynamic Relr.Store

variable {j : Job} {b : ByteArray} {p n : Nat}

def Payload (g : Group j b) (xs : List Nat) :=
  ∃ base size, region j g.main = .ok (base,size) ∧ xs.length = size ∧
    ∀ calls, read (g.after g.main calls).mem base size = xs

private theorem payload {g : Group j b} {xs : List Nat}
    (ok : observeData g = .ok xs) : Payload g xs := by
  unfold observeData at ok
  obtain ⟨⟨base,size⟩,location,ok⟩ := Dir.bound ok
  dsimp only at ok
  split at ok
  · rename_i gap
    cases ok
    exact ⟨base,size,location,read_length ..,fun calls =>
      Lazy.stableRange (policy := policy) (o := g.main) (scopeOf g.objects) (.inr (.inr gap)) calls⟩
  · contradiction

/-- The accepted pair has one common byte sequence including all
relocated data pointers. The two base addresses may differ. -/
theorem sameData (a : Agreement j b observeData) :
    Payload a.left a.values ∧ Payload a.right a.values :=
  ⟨payload a.lean,payload a.alternate⟩

end LinkReference.Dynamic.Compare
