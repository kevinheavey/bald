import DynLazy

/-! GNU_RELRO protects complete pages after startup relocations.
Only deferred JUMP_SLOT writes may still change the image. Account for
a non-page-aligned segment start and an incomplete last page. -/
namespace Relr.Dynamic.Lazy
open Store Mapping

def jumpSlots (o : Dso) : List (Nat × Symbol) :=
  o.rs.filterMap fun r => match r.expr with
    | .jump s => some (r.site,s)
    | _ => none

def Preserved (policy : Policy) (o : Dso) (p n : Nat) :=
  eager policy o.dir.ts ∨ n = 0 ∨ ∀ x ∈ jumpSlots o, x.1+8 ≤ p ∨ p+n ≤ x.1

instance (policy o p n) : Decidable (Preserved policy o p n) := by
  unfold Preserved
  infer_instance

/-- Glibc rounds both absolute endpoints down before mprotect.
Return the offsets covered within the image, as a base and length. -/
def protectedPages (bias : Nat) (s : Segment) : Nat × Nat :=
  let page := fun v => (bias+v)/4096*4096 - bias
  let start := page s.vaddr
  (start,page (s.vaddr+s.memsz)-start)

def respectsRelro (policy : Policy) (o : Dso) : Bool :=
  o.dir.ss.all fun s =>
    let (p,n) := protectedPages o.src.bias s
    s.kind != 0x6474e552 || decide (Preserved policy o p n)

variable {policy : Policy} {o : Dso} {p n : Nat}

private theorem step (scope : List Symbol) (st : State) (r : Request)
    (away : ∀ x ∈ jumpSlots o, x.1+8 ≤ p ∨ p+n ≤ x.1) :
    read (invoke policy scope o st r).2.mem p n = read st.mem p n := by
  unfold invoke
  split
  · rename_i mem
    split <;> try rfl
    rename_i s eq
    have hit : (r.site,s) ∈ jumpSlots o := by
      exact List.mem_filterMap.mpr ⟨r,by simpa using mem,by simp [eq]⟩
    have gap := away _ hit
    unfold dispatch
    split
    · split
      · apply read_disjoint
        simpa only [word_size] using gap
      · rfl
    · rfl
  · rfl

private theorem cachedOnly (scope : List Symbol) (st : State) (r : Request)
    (done : ∀ i, st.pending i = false) : (invoke policy scope o st r).2 = st := by
  unfold invoke
  split
  · split <;> try rfl
    simp [dispatch,done]
  · rfl

/-- A protected region's relocated contents at startup survive an
arbitrary sequence of calls, including when it holds eager PLT slots. -/
theorem stableRange (scope : List Symbol) (h : Preserved policy o p n)
    (calls : List Request) :
    read (calls.foldl (fun st r => (invoke policy scope o st r).2)
      (start policy scope o)).mem p n = read (start policy scope o).mem p n := by
  rcases h with eager | rfl | away
  · induction calls with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons,cachedOnly scope _ r (fun i => by simp [start,eager])]
      exact ih
  · rfl
  · generalize start policy scope o = st
    induction calls generalizing st with
    | nil => rfl
    | cons r rs ih => rw [List.foldl_cons,ih,step scope st r away]

end Relr.Dynamic.Lazy
