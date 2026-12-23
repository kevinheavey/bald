import LinkReferenceDynamicChainProofs
import LinkReferenceDynamicChainMemoryProofs

/-! The same call trace determines the final value of every byte
written through a public name, even when the other layout witnesses
that name at a different address. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Elf Relr.Dynamic

variable {src : Source} {files : List Source} {g : Loaded src files} {c t : Cpu g}
    {xs : List Event} {m : View g} {n : Nat} {k : Label}

/-- Overlay the program's own writes on a real post-binding memory. -/
def modified (g : Loaded src files) (h : History g) (heap : Heap) (o : Member g) (p : Nat) :=
  (heap.lookup (o.val.dir.soname,p)).getD ((g.after o.val (h o)).mem p)

theorem scalarAfter (h : History g) {heap : Heap} {r : Region g} {off v : Nat}
    (ok : readScalar (initial g) heap r off n = .ok v) :
    off+n ≤ r.size ∧ Clean r.file.val (r.base+off) n ∧
    peek n (modified g h heap r.file) (r.base+off) = v := by
  rw [← loadedView g h] at ok
  unfold readScalar at ok
  obtain ⟨_,valid,done⟩ := Dir.bound ok
  cases done
  unfold readable at valid
  obtain ⟨_,test,clean⟩ := Dir.bound valid
  unfold need at test clean
  split at test <;> try contradiction
  rename_i room
  split at clean <;> try contradiction
  rename_i safe
  have sep := of_decide_eq_true safe
  refine ⟨of_decide_eq_true (Bool.and_eq_true .. |>.mp room).1,sep,?_⟩
  apply congrArg Relr.value
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have one : Clean r.file.val (r.base+off+i) 1 := by
    intro x hx
    have := sep x hx
    omega
  unfold modified contents
  cases heap.lookup (r.file.val.dir.soname,r.base+off+i) with
  | some => rfl
  | none => simp [one,live,peek,Relr.Store.read,List.range_succ,Relr.value]

theorem transition (ok : step m c = .ok (.more xs t)) :
    (∀ e ∈ updates xs, Approved g e) ∧ t.heap = commit (catalog g) (updates xs) c.heap := by
  unfold step at ok
  obtain ⟨a,_,h⟩ := Dir.bound ok
  cases a with
  | halt => cases h
  | more ys u =>
    dsimp only at h
    rw [c.labels.property] at h
    split at h <;> try contradiction
    cases h
    exact ⟨by assumption,rfl⟩

/-- Include the ending CPU in a terminating execution so a client
can observe the exact final object bytes. -/
inductive Finishes (g : Loaded src files) : Cpu g → List Event → Nat → Cpu g → Prop where
  | halt {c : Cpu g} {n : Nat} (exit : ∀ h, step (live g h) c = .ok (.halt n)) : Finishes g c [] n c
  | next {c t u : Cpu g} {xs rest : List Event} {n : Nat} (one : ∀ h, step (live g h) c = .ok (.more xs t))
      (later : Finishes g t rest n u) : Finishes g c (xs++rest) n u

theorem finalState (r : Run g c xs n) : ∃ t, Finishes g c xs n t := by
  induction r with
  | halt exit => exact ⟨_,.halt exit⟩
  | next one _ ih =>
    obtain ⟨_,later⟩ := ih
    exact ⟨_,.next one later⟩

theorem effects (r : Finishes g c xs n t) :
    (∀ e ∈ updates xs, Approved g e) ∧ t.heap = commit (catalog g) (updates xs) c.heap := by
  induction r with
  | halt => simp [updates,commit]
  | next one _ ih =>
    obtain ⟨ok,eq⟩ := transition (one (fun _ => []))
    simp only [updates,List.flatMap_append,List.mem_append] at ok ih eq ⊢
    exact ⟨fun e he => he.elim (ok e) (ih.1 e),
      by rw [ih.2,eq]; simp [commit,List.filterMap_append]⟩

theorem empty [Program src files] (ok : start g m = .ok c) : c.heap = [] := by
  unfold start at ok
  obtain ⟨_,_,h⟩ := Dir.bound ok
  obtain ⟨_,_,h⟩ := Dir.bound h
  obtain ⟨_,_,done⟩ := Dir.bound h
  cases done
  rfl

def Final [Program src files] (g : Loaded src files) (xs : List Event) (n : Nat) (t : Cpu g) :=
  ∃ c, (∀ h, start g (live g h) = .ok c) ∧ Finishes g c xs n t

theorem final [Program src files] (r : Exits g xs n) : ∃ t, Final g xs n t := by
  obtain ⟨c,beginAt,ran⟩ := r
  obtain ⟨t,finish⟩ := finalState ran
  exact ⟨t,c,beginAt,finish⟩

/-- Every permitted history at every step gives this final write map.
Before a byte's first write its value comes from the loaded object. -/
theorem outcome [Program src files] (r : Final g xs n t) (k : Label) :
    stored (updates xs) k = (locate (catalog g) k).bind (fun p => t.heap.lookup p) := by
  obtain ⟨_,entry,finish⟩ := r
  obtain ⟨ok,eq⟩ := effects finish
  rw [eq,empty (entry (fun _ => []))]
  exact lastWrite ok k

section Twin
variable {dst : Source} {others : List Source} [Program src files] [Program dst others]
  {left : Loaded src files} {right : Loaded dst others}

/-- The last value of every byte with a public name is the same in both. -/
theorem Twin.writes {fuel} (a : Twin left right n fuel) {l : Cpu left} {r : Cpu right}
    (one : Final left a.trace n l) (two : Final right a.trace n r) (k : Label) :
    (locate (catalog left) k).bind (fun p => l.heap.lookup p) =
    (locate (catalog right) k).bind (fun p => r.heap.lookup p) := by
  rw [← outcome one,← outcome two]

theorem Twin.state {fuel} (a : Twin left right n fuel) :
    ∃ l r, Final left a.trace n l ∧ Final right a.trace n r ∧
      ∀ k, (locate (catalog left) k).bind (fun p => l.heap.lookup p) =
        (locate (catalog right) k).bind (fun p => r.heap.lookup p) := by
  obtain ⟨_,one,two⟩ := a.exits
  obtain ⟨l,hl⟩ := final one
  obtain ⟨r,hr⟩ := final two
  exact ⟨l,r,hl,hr,a.writes hl hr⟩

end Twin

theorem sameWrites {j : Job} {b : ByteArray} {libs fuel} (a : AgreementAt j b libs n fuel)
    {l : Cpu a.left} {r : Cpu a.right}
    (left : Final a.left a.trace n l) (right : Final a.right a.trace n r) (k : Label) :
    (locate (catalog a.left) k).bind (fun p => l.heap.lookup p) =
    (locate (catalog a.right) k).bind (fun p => r.heap.lookup p) :=
  a.toTwin.writes left right k

theorem stateAgreement {j : Job} {b : ByteArray} {libs fuel} (a : AgreementAt j b libs n fuel) :
    ∃ l r, Final a.left a.trace n l ∧ Final a.right a.trace n r ∧
      ∀ k, (locate (catalog a.left) k).bind (fun p => l.heap.lookup p) =
        (locate (catalog a.right) k).bind (fun p => r.heap.lookup p) :=
  a.toTwin.state

theorem observed [Program src files] {v : Nat} (r : Final g xs n t) (w : stored (updates xs) k = some v) :
    ∃ p, locate (catalog g) k = some p ∧
      ∃ o : Member g, o.val.dir.soname = p.1 ∧ ∀ h, modified g h t.heap o p.2 = v := by
  have found := w
  rw [outcome r] at found
  cases pos : locate (catalog g) k with
  | none => simp [pos] at found
  | some p =>
    simp only [pos,Option.bind_some] at found
    obtain ⟨_,_,finish⟩ := r
    unfold stored at w
    obtain ⟨e,he,byte⟩ := List.exists_of_findSome?_eq_some w
    obtain ⟨_,_,names,_,o,ho,owner,_⟩ := approved ((effects finish).1 _ (List.mem_reverse.mp he))
    split at byte <;> try contradiction
    rename_i h
    rw [names,namedByte,pos] at h
    cases h
    exact ⟨_,rfl,⟨o,ho⟩,owner,fun _ => by simp [modified,owner,found]⟩

end LinkReference.Dynamic.Compare.Chain
