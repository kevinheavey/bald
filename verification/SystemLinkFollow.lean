import SystemLinkTidy

/-! Which sections `follow` adds to a COMDAT group: those that describe a member with SHF_LINK_ORDER, also through others and in any order. -/
namespace SystemLink

/-- Section `n` is one of `members`, or it describes one that goes with them. -/
inductive Goes (links : List (Nat × Nat)) (members : List Nat) : Nat → Prop
  | member {n} : n ∈ members → Goes links members n
  | describes {n owner} : (n,owner) ∈ links → Goes links members owner → Goes links members n

private abbrev step (ms : List Nat) (l : Nat × Nat) : List Nat := if ms.contains l.2 && !ms.contains l.1 then ms++[l.1] else ms

private theorem Goes.mono {links : List (Nat × Nat)} {a b : List Nat} (h : ∀ n ∈ a, Goes links b n) {n : Nat} (g : Goes links a n) : Goes links b n := by
  induction g with
  | member m => exact h _ m
  | describes l _ ih => exact .describes l ih

private theorem round {all : List (Nat × Nat)} (links : List (Nat × Nat)) (sub : ∀ l ∈ links, l ∈ all) (ms : List Nat) : ∃ new, links.foldl step ms = ms ++ new ∧
    (∀ n ∈ new, n ∉ ms ∧ Goes all ms n ∧ ∃ owner, (n,owner) ∈ all) ∧ (new = [] → ∀ l ∈ links, l.2 ∈ ms → l.1 ∈ ms) := by
  induction links generalizing ms with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons l links ih =>
    rw [List.foldl_cons]
    have ih := ih fun k mem => sub k (.tail _ mem)
    by_cases go : l.2 ∈ ms ∧ l.1 ∉ ms
    · have one : step ms l = ms ++ [l.1] := by simp [step,go.1,go.2]
      obtain ⟨new,eq,why,_⟩ := ih (ms ++ [l.1])
      have here : Goes all ms l.1 := .describes (sub l List.mem_cons_self) (.member go.1)
      refine ⟨l.1::new,by rw [one,eq]; simp,fun n mem => ?_,by simp⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨go.2,here,l.2,sub l List.mem_cons_self⟩
      · obtain ⟨no,goes,link⟩ := why n mem
        refine ⟨fun h => no (by simp [h]),goes.mono fun k mk => ?_,link⟩
        rcases List.mem_append.mp mk with mk | mk
        · exact .member mk
        · cases List.mem_singleton.mp mk; exact here
    · have one : step ms l = ms := by simp only [step]; rw [ite_eq_right (by simpa using go)]
      obtain ⟨new,eq,why,closed⟩ := ih ms
      refine ⟨new,by rw [one,eq],why,fun none_ k mem has => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Classical.byContradiction fun no => go ⟨has,no⟩
      · exact closed none_ k mem has

private theorem spread_exact (links : List (Nat × Nat)) : ∀ (fuel : Nat) (ms : List Nat), (links.filter fun l => !ms.contains l.1).length ≤ fuel → ∀ n, n ∈ spread links fuel ms ↔ Goes links ms n
  | 0, ms, few, n => by
    refine ⟨.member,fun g => ?_⟩
    have all : ∀ l ∈ links, l.1 ∈ ms := by simpa using List.eq_nil_of_length_eq_zero (Nat.le_zero.mp few)
    induction g with
    | member m => exact m
    | describes l _ _ => exact all _ l
  | fuel+1, ms, few, n => by
    obtain ⟨new,eq,why,closed⟩ := round links (fun _ h => h) ms
    have reach : ∀ k ∈ ms ++ new, Goes links ms k := fun k mk => by
      rcases List.mem_append.mp mk with mk | mk
      · exact .member mk
      · exact (why k mk).2.1
    unfold spread
    change n ∈ (if (links.foldl step ms).length == ms.length then ms else spread links fuel (links.foldl step ms)) ↔ _
    rw [eq]
    by_cases none_ : new = []
    · subst none_
      simp only [List.append_nil,beq_self_eq_true,ite_true]
      refine ⟨.member,fun g => ?_⟩
      induction g with
      | member m => exact m
      | describes l _ ih => exact closed rfl _ l ih
    · have more : ((ms ++ new).length == ms.length) = false := by
        have := List.length_pos_iff.mpr none_
        simp; exact none_
      rw [more]
      simp only [Bool.false_eq_true,ite_false]
      rw [spread_exact links fuel (ms ++ new) ?_]
      · exact ⟨Goes.mono reach,Goes.mono fun k m => .member (List.mem_append_left _ m)⟩
      · -- One link fewer waits.
        obtain ⟨n,mem⟩ := List.exists_mem_of_ne_nil _ none_
        obtain ⟨no,_,owner,link⟩ := why n mem
        have twice : (links.filter fun l => !(ms ++ new).contains l.1) = (links.filter fun l => !ms.contains l.1).filter fun l => !(ms ++ new).contains l.1 := by
          rw [List.filter_filter]
          refine List.filter_congr fun l _ => ?_
          by_cases h : l.1 ∈ ms <;> simp [h]
        have less : ((links.filter fun l => !ms.contains l.1).filter fun l => !(ms ++ new).contains l.1).length < (links.filter fun l => !ms.contains l.1).length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨(n,owner),List.mem_filter.mpr ⟨link,by simpa using no⟩,by simp [mem]⟩
        rw [twice]; omega

/-- **`follow` adds exactly the sections that go with the members.** -/
theorem follow_exact (links : List (Nat × Nat)) (members : List Nat) (n : Nat) : n ∈ follow links members ↔ Goes links members n :=
  spread_exact links _ members (List.length_filter_le _ _) n

/-- Tidying leaves an object for x86-64 alone. -/
theorem tidy_x86 {file tidy : ObjectFile} (x86 : file.machine = .x86) (ok : Tidy.run file = .ok tidy) : tidy = file := by
  have : Tidy.run file = label file.path (.ok file) := by
    unfold Tidy.run
    simp only [x86]
    rfl
  rw [this] at ok
  cases ok; rfl

#print axioms follow_exact
#print axioms tidy_x86
end SystemLink
