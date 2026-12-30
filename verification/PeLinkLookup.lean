import PeLinkWalked

/-! How Bald's garbage collector finds the section of a name, and what its tables have to hold for that. See clanker-docs/pe-link-claim.md.

It walks before the layout, so it can't use the search of `Tables.Finds`. `Lookup` has its tables, `Lookup.Leads` is the search through them, which
the Rust's `Bindings::resolve` does, and `Lookup.Fits` says what the rows mean. `Lookup.agrees` then gives `Walked.Agrees`. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- The tables that the search reads. -/
structure Lookup where
  /-- What the objects define, with the section if there is one. -/
  definition : String → Option (Option (Nat × Nat))
  weak : String → Option String
  /-- An import record defines it: `__imp_NAME`, and `NAME` too if that is code. -/
  imported : String → Bool
  alternate : String → Option String

namespace Lookup
variable (T : Lookup)

/-- Neither an object nor an import record defines the name, not even as a weak one. -/
structure Open (n : String) : Prop where
  definition : T.definition n = none
  weak : T.weak n = none
  imported : T.imported n = false

/-- What the tables say of a name: that another stands for it, or where it ends. -/
inductive Says : String → String ⊕ Option (Nat × Nat) → Prop
  | definition {n r} (is : T.definition n = some r) : Says n (.inr r)
  | weak {n m} (no : T.definition n = none) (is : T.weak n = some m) : Says n (.inl m)
  | imported {n} (no : T.definition n = none) (no' : T.weak n = none) (is : T.imported n = true) : Says n (.inr none)
  | alternate {n m} (open_ : T.Open n) (is : T.alternate n = some m) : Says n (.inl m)
  /-- A pointer that the linker makes for a name of its own. -/
  | pointer {p} (open_ : T.Open ("__imp_" ++ p)) (no : T.alternate ("__imp_" ++ p) = none) : Says ("__imp_" ++ p) (.inl p)
  | nothing {n} (open_ : T.Open n) (no : T.alternate n = none) (plain : ∀ p, n ≠ "__imp_" ++ p) : Says n (.inr none)

/-- **The search** ends here, after so many other names. -/
inductive Leads : Nat → String → Option (Nat × Nat) → Prop
  | stop {n r} (last : T.Says n (.inr r)) : Leads 0 n r
  | go {i n m r} (next : T.Says n (.inl m)) (rest : Leads i m r) : Leads (i+1) n r

/-- One name leads to the other. -/
inductive Reach : String → String → Prop
  | one {a b} (next : T.Says a (.inl b)) : Reach a b
  | more {a b c} (next : T.Says a (.inl b)) (rest : Reach b c) : Reach a c

/-- What the collector's table of names has: where the search ends, or nothing if it never does. -/
def Finds (n : String) (r : Option (Nat × Nat)) : Prop :=
  (∃ i, T.Leads i n r) ∨ r = none ∧ ∃ c, (n = c ∨ T.Reach n c) ∧ T.Reach c c

variable {T}

private theorem cut {a b : String} (h : "__imp_" ++ a = "__imp_" ++ b) : a = b := by
  have h := congrArg String.toList h
  rw [String.toList_append,String.toList_append] at h
  exact String.toList_injective (List.append_cancel_left h)

theorem Says.unique {n : String} {a b} (h : T.Says n a) (h' : T.Says n b) : a = b := by
  cases h with
  | definition is => cases h' with
    | definition is' => simp_all
    | weak no | imported no => simp_all
    | alternate o | pointer o | nothing o => have := o.definition; simp_all
  | weak no is => cases h' with
    | definition is' => simp_all
    | weak _ is' => simp_all
    | imported _ no' => simp_all
    | alternate o | pointer o | nothing o => have := o.weak; simp_all
  | imported no no' is => cases h' with
    | definition is' => simp_all
    | weak _ is' => simp_all
    | imported => rfl
    | alternate o | pointer o | nothing o => have := o.imported; simp_all
  | alternate o is => cases h' with
    | definition is' => have := o.definition; simp_all
    | weak _ is' => have := o.weak; simp_all
    | imported _ _ is' => have := o.imported; simp_all
    | alternate _ is' => simp_all
    | pointer _ no | nothing _ no => simp_all
  | @pointer p o no =>
    generalize e : "__imp_" ++ p = n at h' o no
    cases h' with
    | definition is' => have := o.definition; simp_all
    | weak _ is' => have := o.weak; simp_all
    | imported _ _ is' => have := o.imported; simp_all
    | alternate _ is' => simp_all
    | pointer => rw [cut e]
    | nothing _ _ plain => exact absurd e.symm (plain p)
  | nothing o no plain => cases h' with
    | definition is' => have := o.definition; simp_all
    | weak _ is' => have := o.weak; simp_all
    | imported _ _ is' => have := o.imported; simp_all
    | alternate _ is' => simp_all
    | pointer => exact absurd rfl (plain _)
    | nothing => rfl

theorem Leads.unique {i j : Nat} {n : String} {r s} (h : T.Leads i n r) (h' : T.Leads j n s) : i = j ∧ r = s := by
  induction h generalizing j with
  | stop last => cases h' with
    | stop last' => cases last.unique last'; exact ⟨rfl,rfl⟩
    | go next => cases last.unique next
  | go next _ ih => cases h' with
    | stop last => cases next.unique last
    | go next' rest => cases next.unique next'; obtain ⟨rfl,rfl⟩ := ih rest; exact ⟨rfl,rfl⟩

/-- The end of one name is that of the other, which is closer to it. -/
theorem Reach.back {a b : String} (h : T.Reach a b) {i r} (leads : T.Leads i a r) : ∃ j < i, T.Leads j b r := by
  induction h generalizing i with
  | one next => cases leads with
    | stop last => cases next.unique last
    | go next' rest => cases next.unique next'; exact ⟨_,Nat.lt_succ_self _,rest⟩
  | more next _ ih => cases leads with
    | stop last => cases next.unique last
    | go next' rest => cases next.unique next'; obtain ⟨j,lt,h⟩ := ih rest; exact ⟨j,by omega,h⟩

/-- A name that runs into a cycle has no end. -/
theorem endless {n c : String} (to_ : n = c ∨ T.Reach n c) (again : T.Reach c c) {i r} : ¬T.Leads i n r := by
  intro h
  obtain ⟨j,h⟩ : ∃ j, T.Leads j c r := to_.elim (fun e => ⟨i,e ▸ h⟩) fun to_ => (to_.back h).imp fun _ h => h.2
  obtain ⟨k,lt,h'⟩ := again.back h
  have := (h.unique h').1
  omega

theorem Finds.unique {n : String} {r s} (h : T.Finds n r) (h' : T.Finds n s) : r = s := by
  rcases h with ⟨i,h⟩ | ⟨rfl,c,to_,again⟩ <;> rcases h' with ⟨j,h'⟩ | ⟨rfl,c',to',again'⟩
  · exact (h.unique h').2
  · exact (endless to' again' h).elim
  · exact (endless to_ again h').elim
  · rfl

/-- A name that gives way to another is found where that is. -/
theorem Finds.go {n m : String} {r} (next : T.Says n (.inl m)) (h : T.Finds m r) : T.Finds n r := by
  rcases h with ⟨i,h⟩ | ⟨rfl,c,to_,again⟩
  · exact .inl ⟨_,.go next h⟩
  · exact .inr ⟨rfl,c,.inr (to_.elim (fun e => e ▸ .one next) (.more next)),again⟩

/-- The name means something in this section of Bald's objects, as the link has it. -/
def _root_.PeLink.Meaning.Link.Lies (l : Link) (x : Selected) (n : String) (r : Nat × Nat) : Prop := ∃ h p, l.named n = .ok p ∧ h.Is x l p ∧ x.within h = some r

/-- **What the rows mean.** Only names count that mean something in a section of an input. `stays` is of sections that need no reference, or whose
place an import slot takes. -/
structure Fits (T : Lookup) (x : Selected) (l : Link) (stays : Nat × Nat → Prop) : Prop where
  definition : ∀ n r d, l.Lies x n r → T.definition n = some d → d = some r ∨ stays r
  /-- A name that gives way to another means what that does. -/
  weak : ∀ n r m, l.Lies x n r → T.definition n = none → T.weak n = some m → stays r ∨ l.Lies x m r
  alternate : ∀ n r m, l.Lies x n r → T.Open n → T.alternate n = some m → stays r ∨ l.Lies x m r
  /-- Import slots, jumps and pointers of the linker are in no section, and neither is what nothing defines. -/
  imported : ∀ n r, l.Lies x n r → T.definition n = none → T.weak n = none → T.imported n = true → stays r
  nothing : ∀ n r, l.Lies x n r → T.Open n → T.alternate n = none → stays r
  /-- What means something is defined by something. -/
  ends : ∀ n r, l.Lies x n r → stays r ∨ ∃ i e, T.Leads i n e
  /-- The linker makes a pointer only for a name that is left. -/
  cells : ∀ n, x.names ("__imp_" ++ n) = some (.cell n) → T.Open ("__imp_" ++ n) ∧ T.alternate ("__imp_" ++ n) = none

theorem Fits.leads {x : Selected} {l : Link} {stays : Nat × Nat → Prop} (fits : T.Fits x l stays) {i n e} (leads : T.Leads i n e) :
    ∀ {r}, l.Lies x n r → e = some r ∨ stays r := by
  induction leads with
  | stop last =>
    intro r lies
    cases last with
    | definition d => exact fits.definition _ _ _ lies d
    | imported no no' d => exact .inr (fits.imported _ _ lies no no' d)
    | nothing o no => exact .inr (fits.nothing _ _ lies o no)
  | go next _ ih =>
    intro r lies
    cases next with
    | weak no m => exact (fits.weak _ _ _ lies no m).elim .inr ih
    | alternate o m => exact (fits.alternate _ _ _ lies o m).elim .inr ih
    | pointer o no => exact .inr (fits.nothing _ _ lies o no)

/-- **The names of the walk are those of the link** if its tables are right. `real`: what Bald has for a name in use, the link has too. -/
theorem agrees {w : Walked} {x : Selected} {l : Link} (finds : ∀ n, T.Finds n (w.name n))
    (fits : T.Fits x l fun r => w.chosen r.1 r.2 = true ∧ w.root r.1 r.2 = true ∨ w.spared r.1 r.2 = true)
    (real : ∀ n h r, w.Uses x n → x.names n = some h → x.within h = some r → ∃ p, l.named n = .ok p ∧ h.Is x l p) : w.Agrees x where
  names n h r uses is inside := by
    obtain ⟨p,means,stands⟩ := real n h r uses is inside
    have lies : l.Lies x n r := ⟨h,p,means,stands,inside⟩
    rcases finds n with ⟨i,leads⟩ | ⟨none_,c,to_,again⟩
    · exact fits.leads leads lies
    · exact (fits.ends n r lies).elim .inr fun ⟨_,_,leads⟩ => (endless to_ again leads).elim
  cells n _ is := by
    obtain ⟨o,no⟩ := fits.cells n is
    exact (finds _).unique (.go (.pointer o no) (finds n))

end Lookup
end PeLink.Meaning
