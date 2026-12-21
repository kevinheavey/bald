import LinkReferenceDynamicData

/-! The entire located contribution stays equal after any sequence of
modeled lazy calls. Initial data relocations have already taken effect. -/
namespace LinkReference.Dynamic.Compare
open Relr.Dynamic Relr.Store

variable {j : Job} {b : ByteArray} {p n : Nat}

private theorem step (o : Dso) (scope : List Relr.Dynamic.Symbol)
    (away : Separate o p n) (st : Lazy.State) (r : Request) :
    read (Lazy.invoke policy scope o st r).2.mem p n = read st.mem p n := by
  unfold Lazy.invoke
  split
  · rename_i mem
    split <;> try rfl
    rename_i s eq
    have hit : (r.site,s) ∈ jumps o := by
      exact List.mem_filterMap.mpr ⟨r,by simpa using mem,by simp [eq]⟩
    have gap := away _ hit
    unfold Lazy.dispatch
    split
    · split
      · apply read_disjoint
        simpa only [word_size] using gap
      · rfl
    · rfl
  · rfl

private theorem stable (o : Dso) (scope : List Relr.Dynamic.Symbol)
    (away : Separate o p n) (calls : List Request) (st : Lazy.State) :
    read (calls.foldl (fun state r => (Lazy.invoke policy scope o state r).2) st).mem p n =
      read st.mem p n := by
  induction calls generalizing st with
  | nil => rfl
  | cons r rs ih => rw [List.foldl_cons,ih,step o scope away st r]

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
    exact ⟨base,size,location,read_length ..,fun calls => stable _ _ gap calls _⟩
  · contradiction

/-- The accepted pair has one common byte sequence including all
relocated data pointers. The two base addresses may differ. -/
theorem sameData (a : Agreement j b observeData) :
    Payload a.left a.values ∧ Payload a.right a.values :=
  ⟨payload a.lean,payload a.alternate⟩

end LinkReference.Dynamic.Compare
