import PeLinkLookup

/-! What a weak name of a PE link means: the same as the name of its fallback. The garbage collector follows weak names by such a table
(`Lookup.weak`), and `weak_means` proves that it finds what the link means. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- More steps find the same definition. -/
theorem _root_.PeLink.Resolved.follow_more {r : Resolved} : ∀ {fuel : Nat} {at_ d : Nat × Nat}, r.follow fuel at_ = some d → r.follow (fuel+1) at_ = some d
  | 0, _, _, h => by cases h
  | fuel+1, at_, d, h => by
    unfold Resolved.follow at h ⊢
    split at h
    · obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
      refine Option.bind_eq_some_iff.mpr ⟨s,hs,?_⟩
      split at h
      · rename_i own; rw [ite_eq_left own]; exact h
      · rename_i shared
        rw [ite_eq_right shared]
        obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
        refine Option.bind_eq_some_iff.mpr ⟨c,hc,?_⟩
        split at h
        · rename_i other; rw [ite_eq_left other]; exact Resolved.follow_more h
        · rename_i same
          rw [ite_eq_right same]
          split at h
          · exact Resolved.follow_more h
          · exact h
    · exact h

/-- **A weak definition is the one that counts for its name**, and other files can see its fallback, whose name is `m`. -/
structure Weakly (r : Resolved) (n m : String) (f k : Nat) (o : ObjectFile) (y z : Symbol) (w : Weak) : Prop where
  chosen : ∃ d, (r.table.find? n).bind (·.chosen) = some d ∧ d.file = f ∧ d.symbol = k
  file : r.files[f]? = some (.object o)
  symbol : o.symbols[k]? = some y
  shared : y.isGlobal = true
  name : y.name = n
  weak : y.weak = some w
  fallback : o.symbols[w.fallback]? = some z
  shared' : z.isGlobal = true
  name' : z.name = m

variable {r : Resolved} {n m : String} {f k : Nat} {o : ObjectFile} {y z : Symbol} {w : Weak}

/-- **Such a name leads where its fallback does.** -/
theorem Weakly.leads (h : Weakly r n m f k o y z w) {d : Nat × Nat} (to_ : r.named n = some d) : r.definition f w.fallback = some d ∧ r.definition f k = some d := by
  obtain ⟨c,hc,rfl,rfl⟩ := h.chosen
  have own : r.definition c.file c.symbol = some d := by
    unfold Resolved.named at to_
    rw [hc] at to_
    exact to_
  refine ⟨?_,own⟩
  unfold Resolved.definition at own ⊢
  unfold Resolved.follow at own
  simp only [h.file,h.symbol,h.shared,h.name,h.weak,hc,Option.bind_some,Option.bind_eq_bind,Bool.not_true,Bool.false_eq_true,ite_false,bne_self_eq_false] at own
  exact Resolved.follow_more own

/-- **So both names mean the same.** -/
theorem Weakly.same (h : Weakly r n m f k o y z w) {d : Nat × Nat} (to_ : r.named n = some d) : r.named m = some d := by
  have own := (h.leads to_).1
  unfold Resolved.definition Resolved.follow at own
  simp only [h.file,h.fallback,h.shared',h.name',Option.bind_some,Option.bind_eq_bind,Bool.not_true,Bool.false_eq_true,ite_false] at own
  obtain ⟨c,hc,own⟩ := Option.bind_eq_some_iff.mp own
  unfold Resolved.named
  rw [hc]
  show r.definition c.file c.symbol = some d
  split at own
  · exact Resolved.follow_more own
  · rename_i here
    -- The fallback is the definition that counts for its name.
    have here : (c.file,c.symbol) = (f,w.fallback) := by simpa using here
    obtain ⟨e,e'⟩ := Prod.mk.inj here
    rw [e,e']
    exact (h.leads to_).1

variable {x : Selected} {l : Link}

theorem Weakly.lies (weakly : Weakly l.resolved n m f k o y z w) {s : Nat × Nat} (h : l.Lies x n s) : l.Lies x m s := by
  obtain ⟨h,p,means,stands,inside⟩ := h
  refine ⟨h,p,?_,stands,inside⟩
  unfold Link.named at means ⊢
  split at means
  · next g j to_ => rw [weakly.same to_]; exact means
  · cases means

/-- **The rows for weak names are right** (`Lookup.Fits.weak`), and so are those for alternate names, if each has the fallback of the weak definition that counts
in the link. The Lean linker reads `/alternatename` as a file with such a definition. -/
theorem Lookup.weak_rows {row : String → Option String} {stays : Nat × Nat → Prop} {open_ : String → Prop}
    (table : ∀ n m, open_ n → row n = some m → (∃ s, l.Lies x n s) → ∃ f k o y z w, Weakly l.resolved n m f k o y z w) :
    ∀ n s m, l.Lies x n s → open_ n → row n = some m → stays s ∨ l.Lies x m s :=
  fun n s m lies no is => by
    obtain ⟨_,_,_,_,_,_,weakly⟩ := table n m no is ⟨s,lies⟩
    exact .inr (weakly.lies lies)

#print axioms Weakly.lies
#print axioms Lookup.weak_rows
end PeLink.Meaning
