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

variable {x : Selected} {l : Link}

/-- What stands for a place in a section of an object lies in that section for Bald, whatever way it is written. -/
theorem Sense.Is.within (hx : x.Fits l) {h h' : Sense} {p : Link.Referent} (is : h.Is x l p) (is' : h'.Is x l p) {s : Nat × Nat} (inside : x.within h = some s)
    (plain : ∀ t, p ≠ .imported t) : x.within h' = some s := by
  cases h with
  | symbol a j =>
    obtain ⟨f,o,y,hf,ho,hy,is⟩ := is
    obtain ⟨b,o',hb,ho',same⟩ := hx.same f a hf
    cases ho.symm.trans ho'
    obtain ⟨u,hu,_,_,kind⟩ := same.symbols j y hy
    simp only [Selected.within,hb,Option.bind_some,hu] at inside
    split at inside
    case h_2 => cases inside
    rename_i n loc
    cases inside
    rcases kind with ⟨e,_,small⟩ | ⟨e,_⟩
    case inr => rw [loc] at e; cases e
    have loc := e.symm.trans loc
    have small := small n loc
    rw [loc] at is
    dsimp only at is
    generalize y.value = v at is
    -- The place names the file and the section.
    have only {g m v} (e : p = .place (if (l.slotOf g m).isSome then .slot g m else .part g m) v) : g = f ∧ m = n := by
      rw [is] at e
      split at e <;> split at e <;> cases e <;> exact ⟨rfl,rfl⟩
    cases h' with
    | symbol a' j' =>
      obtain ⟨f',o2,z,hf',ho2,hz,is'⟩ := is'
      split at is'
      · rw [is] at is'; cases is'
      · rename_i n' loc'
        obtain ⟨rfl,rfl⟩ := only is'
        cases hf.symm.trans hf'
        cases ho.symm.trans ho2
        obtain ⟨u',hu',_,_,kind'⟩ := same.symbols j' z hz
        rcases kind' with ⟨e',_⟩ | ⟨_,_,n2,at_,far⟩
        · simp only [Selected.within,hb,Option.bind_some,hu',e'.trans loc']
        · cases loc'.symm.trans at_; omega
      · exact is'.elim
    | slot name =>
      obtain ⟨f',i,hi,_,is'⟩ := is'
      rw [is] at is'
      split at is' <;> cases is'
      simp [Link.object?,hi] at ho
    | jump name =>
      obtain ⟨f',i,hi,_,is'⟩ := is'
      rw [is] at is'
      split at is' <;> cases is'
    | data => obtain ⟨t,is',_⟩ := is'; exact (plain t is').elim
    | cell name =>
      obtain ⟨f',hc,is'⟩ := is'
      rw [is] at is'
      split at is' <;> cases is'
      rw [(hx.cells _ _ hc).1] at hf; cases hf
    | number => rw [is] at is'; cases is'
    | made => rw [is] at is'; split at is' <;> cases is'
    | own =>
      rw [is] at is'
      split at is' <;> cases is'
      rw [hx.own] at hf; cases hf
  | data => obtain ⟨t,is,_⟩ := is; exact (plain t is).elim
  | slot | jump | cell | number | made | own => cases inside

/-- A definition is no data of a DLL that nothing declares. -/
theorem Link.meaning_plain {g j : Nat} {p : Link.Referent} (means : l.meaning g j = .ok p) (t : Thing) : p ≠ .imported t := by
  rintro rfl
  unfold Link.meaning at means
  split at means
  · cases means
  · simp only [bind,Except.bind,pure,Except.pure] at means
    repeat' split at means
    all_goals first | cases means | skip
  · cases means

/-- **A weak name means what its fallback means**, as `Lookup.Fits.weak` has it. `real` says that what a name means is what it means in the link. -/
theorem Weakly.means (hx : x.Fits l) (weakly : Weakly l.resolved n m f k o y z w) (is : (x.object f).isSome = true) (met : l.resolved.unmet f w.fallback = false)
    (real : ∀ {n h s}, x.names n = some h → x.within h = some s → ∃ p, l.named n = .ok p ∧ h.Is x l p) {h : Sense} {s : Nat × Nat}
    (at_ : x.names n = some h) (inside : x.within h = some s) : ∃ h', x.names m = some h' ∧ x.within h' = some s := by
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp is
  obtain ⟨p,means,stands⟩ := real at_ inside
  have object : l.object? f = some o := by simp [Link.object?,weakly.file]
  obtain ⟨d,to_,means⟩ : ∃ d, l.resolved.named n = some d ∧ l.meaning d.1 d.2 = .ok p := by
    unfold Link.named at means
    split at means
    · next g j e => exact ⟨_,e,means⟩
    · cases means
  have refers : l.referent f w.fallback = .ok p := by
    unfold Link.referent
    rw [met,(weakly.leads to_).1]
    exact means
  obtain ⟨h',at',stands'⟩ := hx.names f i o w.fallback z p hi object weakly.fallback weakly.shared' refers
  exact ⟨h',weakly.name' ▸ at',stands.within hx stands' inside (Link.meaning_plain means)⟩

/-- **The rows for weak names are right** (`Lookup.Fits.weak`) if each has the fallback of the weak definition that counts in the link. The proof of
`bald_pe_weak::Selection` chooses that one (`names_chosen` in PeWeakAll). -/
theorem Lookup.weak_rows {T : Lookup} {stays : Nat × Nat → Prop} (hx : x.Fits l)
    (real : ∀ {n h s}, x.names n = some h → x.within h = some s → ∃ p, l.named n = .ok p ∧ h.Is x l p)
    (table : ∀ n m, T.definition n = none → T.weak n = some m → (x.names n).isSome = true →
      ∃ f k o y z w, Weakly l.resolved n m f k o y z w ∧ (x.object f).isSome = true ∧ l.resolved.unmet f w.fallback = false) :
    ∀ n h r m, x.names n = some h → x.within h = some r → T.definition n = none → T.weak n = some m → stays r ∨ ∃ h', x.names m = some h' ∧ x.within h' = some r :=
  fun n h r m is inside no weak => by
    obtain ⟨_,_,_,_,_,_,weakly,object,met⟩ := table n m no weak (by rw [is]; rfl)
    exact .inr (weakly.means hx object met real is inside)

#print axioms Weakly.means
#print axioms Lookup.weak_rows
end PeLink.Meaning
