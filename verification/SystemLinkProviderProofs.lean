import SystemLinkWinnerProofs

/-! Which library supplies a name that no object defines: the first one that loads and has it, whatever
its definition would do to tentative storage. Within a library it is the first symbol that answers to the name. -/
namespace SystemLink
open Std
open CoreLink (Offer Demand Summary Choice winner contest offersOf bind_ok)

/-- The symbol of the library answers to this name in a link with this outlook. -/
def SharedFile.answersTo (o : Outlook) (lib : SharedFile) (n : String) (i : Nat) : Bool :=
  let s := lib.symbols[i]!
  s.defined && (!s.hidden && !o.supplied.contains s.name && s.name == n || s.version.any fun v => s.name ++ "@" ++ v == n)

/-- The first symbol that does. -/
def SharedFile.supplier (o : Outlook) (lib : SharedFile) (n : String) : Option Nat :=
  (List.range lib.symbols.size).find? (lib.answersTo o n)

theorem SharedFile.first_offer (o : Outlook) (lib : SharedFile) (n : String) :
    ((lib.summary o).offers.toList.find? (·.name == n)).map (·.symbol) = lib.supplier o n := by
  unfold SharedFile.summary SharedFile.supplier
  rw [List.range_eq_range']
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Id.run_pure,Nat.add_sub_cancel,Nat.div_one,Nat.sub_zero]
  apply CoreLink.loop_run (P := fun is (r : Array (Offer Claim) × Array Demand) =>
    (r.1.toList.find? (·.name == n)).map (·.symbol) = is.find? (lib.answersTo o n))
  · rfl
  intro before i after r _ h
  by_cases d : lib.symbols[i]!.defined = false
  · have no : lib.answersTo o n i = false := by simp [SharedFile.answersTo,d]
    by_cases w : lib.symbols[i]!.binding = 2
    · exact ⟨r,by simp [d,w],by rw [List.find?_append,h]; simp [no]⟩
    · exact ⟨(r.1,r.2.push ⟨lib.symbols[i]!.wanted,i,true,false⟩),by simp [d,w],by rw [List.find?_append,h]; simp [no]⟩
  have d : lib.symbols[i]!.defined = true := by simpa using d
  let claim := Claim.shared (lib.symbols[i]!.meets o.lld)
  let bare := if lib.symbols[i]!.hidden = false ∧ lib.symbols[i]!.name ∉ o.supplied then #[Offer.mk lib.symbols[i]!.name i claim] else #[]
  let exact_ := (lib.symbols[i]!.version.map fun v => Offer.mk (lib.symbols[i]!.name ++ "@" ++ v) i claim).toArray
  refine ⟨(r.1++bare++exact_,r.2),?_,?_⟩
  · by_cases h1 : lib.symbols[i]!.hidden = false ∧ lib.symbols[i]!.name ∉ o.supplied <;>
      cases h2 : lib.symbols[i]!.version <;> simp [d,h1,h2,bare,exact_,claim]
  · rw [List.find?_append,← h]
    simp only [Array.toList_append,List.find?_append,Option.map_or]
    rw [Option.or_assoc]
    congr 1
    by_cases h1 : lib.symbols[i]!.hidden = false ∧ lib.symbols[i]!.name ∉ o.supplied
    · have c : o.supplied.contains lib.symbols[i]!.name = false := by simpa using h1.2
      have is : lib.answersTo o n i = (lib.symbols[i]!.name == n || lib.symbols[i]!.version.any fun v => lib.symbols[i]!.name ++ "@" ++ v == n) := by
        simp only [SharedFile.answersTo,d,h1.1,c,Bool.not_false,Bool.true_and]
      rw [List.find?_singleton,is]
      cases h2 : lib.symbols[i]!.version with
      | none => cases h3 : lib.symbols[i]!.name == n <;> simp [bare,exact_,h1,h2,h3]
      | some v =>
        cases h3 : lib.symbols[i]!.name == n <;> cases h4 : lib.symbols[i]!.name ++ "@" ++ v == n <;>
          simp [bare,exact_,h1,h2,h3,h4]
    · have c : (!lib.symbols[i]!.hidden && !o.supplied.contains lib.symbols[i]!.name) = false := by
        rw [← Bool.not_eq_true]; simpa using h1
      have is : lib.answersTo o n i = lib.symbols[i]!.version.any fun v => lib.symbols[i]!.name ++ "@" ++ v == n := by
        simp only [SharedFile.answersTo,d,c,Bool.false_and,Bool.false_or,Bool.true_and]
      rw [List.find?_singleton,is]
      have none_ : bare = #[] := ite_eq_right h1
      cases h2 : lib.symbols[i]!.version with
      | none => simp [none_,exact_,h2]
      | some v => cases h4 : lib.symbols[i]!.name ++ "@" ++ v == n <;> simp [none_,exact_,h2,h4]

/-- Among definitions of libraries the first wins. -/
theorem winner_shared {m : Bool} {n : String} {e : Nat × Offer Claim} {es : List (Nat × Offer Claim)}
    (all : ∀ x ∈ e::es, ∃ k, x.2.claim = .shared k) : winner (Claim.join m) n (e::es) = .ok (some ⟨e.1,e.2.symbol,e.2.claim⟩) := by
  have stay : ∀ (xs : List (Nat × Offer Claim)) (c : Choice Claim), (∃ k, c.claim = .shared k) → (∀ x ∈ xs, ∃ k, x.2.claim = .shared k) →
      xs.foldlM (contest (Claim.join m) n) (some c) = .ok (some c) := by
    intro xs
    induction xs with
    | nil => intro c _ _; rfl
    | cons x xs ih =>
      intro c hc hx
      obtain ⟨k,hk⟩ := hc
      obtain ⟨j,hj⟩ := hx x (by simp)
      rw [List.foldlM_cons]
      have : contest (Claim.join m) n (some c) x = .ok (some c) := by
        cases c; simp only at hk; subst hk
        simp [contest,Claim.join,hj]
      rw [this]
      exact ih c ⟨k,hk⟩ fun y hy => hx y (by simp [hy])
  unfold winner
  rw [List.foldlM_cons]
  exact stay es _ (all e (by simp)) fun x hx => all x (by simp [hx])

private theorem offersOf_split (ss : List (Summary Claim)) (s : Summary Claim) (ts : List (Summary Claim)) (n : String) :
    ∃ rest, offersOf (ss ++ s::ts) n = offersOf ss n ++ ((s.offers.toList.filter (·.name == n)).map (ss.length,·) ++ rest) := by
  refine ⟨(ts.zipIdx (ss.length+1)).flatMap fun (s,i) => (s.offers.toList.filter (·.name == n)).map (i,·),?_⟩
  simp only [offersOf,List.zipIdx_append,List.zipIdx_cons,List.flatMap_append,List.flatMap_cons,Nat.zero_add]

/-- The definitions of an entry for a name. -/
private def Entered.has (n : String) (e : Entered) : Bool := (e.summary.offers.toList.find? (·.name == n)).isSome

private theorem none_of {ss : List (Summary Claim)} {n : String} (h : ∀ s ∈ ss, (s.offers.toList.find? (·.name == n)).isSome = false) :
    offersOf ss n = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨i,o⟩ mem
  obtain ⟨s,hs,ho,eq⟩ := CoreLink.mem_offersOf.mp mem
  have := h s (List.mem_of_getElem? hs)
  rw [← Bool.not_eq_true,List.find?_isSome] at this
  exact this ⟨o,by simpa using ho,by simpa using eq⟩

/-- **The first library to load supplies the name.** Neither the script nor an object defines it. Later libraries do not count, whatever they have. -/
theorem Request.Chooses.provider {q : Request} {inputs : List Input} {c : Choosing} {es : List Entered} (h : q.Chooses inputs c es) {n : String}
    (script : n ∉ q.assigned) (objects : ∀ a b lost, Entered.object a b lost ∈ es → ∀ o ∈ (a.summary lost).offers, o.name ≠ n) :
    ((∀ l s, Entered.shared l s ∈ es → l.supplier q.supplied n = none) ∧ c.owner n = (.undefined,false)) ∨
      ∃ before l s after i k, es = before ++ Entered.shared l s::after ∧
        (∀ l' s', Entered.shared l' s' ∈ before → l'.supplier q.supplied n = none) ∧
        l.supplier q.supplied n = some i ∧ c.libraries[k]? = some l ∧ c.owner n = (.shared k i,false) := by
  have honest : ∀ l s, Entered.shared l s ∈ es → s = l.summary q.supplied := by
    intro l s mem
    obtain ⟨before,after,eq⟩ := List.append_of_mem mem
    obtain ⟨_,_,x,has,enters,_⟩ := h.why before _ after eq
    cases x with
    | object => cases enters
    | shared k always t =>
      obtain ⟨rfl,rfl⟩ := enters
      exact has.honest
  have scripted : (q.base.offers.toList.find? (·.name == n)).isSome = false := by
    rw [← Bool.not_eq_true,List.find?_isSome]
    rintro ⟨o,ho,eq⟩
    simp only [Request.base,List.mem_map] at ho
    obtain ⟨m,hm,rfl⟩ := ho
    exact script (by simpa using (beq_iff_eq.mp eq) ▸ hm)
  have plain : ∀ a b lost, Entered.object a b lost ∈ es → Entered.has n (.object a b lost) = false := by
    intro a b lost mem
    rw [← Bool.not_eq_true,Entered.has,List.find?_isSome]
    rintro ⟨o,ho,eq⟩
    exact objects a b lost mem o (by simpa [Entered.summary] using ho) (beq_iff_eq.mp eq)
  have same : ∀ l s, Entered.shared l s ∈ es → (s.offers.toList.find? (·.name == n)).map (·.symbol) = l.supplier q.supplied n := by
    intro l s mem; rw [honest l s mem]; exact l.first_offer _ _
  have absent : ∀ l s, Entered.shared l s ∈ es → Entered.has n (.shared l s) = false → l.supplier q.supplied n = none := by
    intro l s mem no
    rw [← same l s mem]
    simpa [Entered.has,Entered.summary] using no
  obtain ⟨ds,table,_⟩ := h.history.table
  have won := table.chosen n
  cases found : es.find? (Entered.has n) with
  | none =>
    have all := List.find?_eq_none.mp found
    have none_ : offersOf (q.base :: es.map Entered.summary) n = [] := none_of fun s hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · exact scripted
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
        simpa [Entered.has] using all e he
    rw [none_] at won
    have won := (Except.ok.inj won).symm
    exact .inl ⟨fun l s mem => absent l s mem (by simpa using all _ mem),by simp [Choosing.owner,won]⟩
  | some e =>
    obtain ⟨yes,before,after,rfl,no⟩ := List.find?_eq_some_iff_append.mp found
    cases e with
    | object a b lost => rw [plain a b lost (by simp)] at yes; cases yes
    | shared l s =>
      have nothing : offersOf (q.base :: before.map Entered.summary) n = [] := none_of fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs
        · exact scripted
        · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
          simpa [Entered.has] using no e he
      obtain ⟨rest,split⟩ := offersOf_split (q.base :: before.map Entered.summary) s (after.map Entered.summary) n
      have whole : offersOf (q.base :: (before ++ Entered.shared l s::after).map Entered.summary) n =
          (s.offers.toList.filter (·.name == n)).map (before.length+1,·) ++ rest := by
        rw [nothing] at split; simpa [Entered.summary] using split
      have from_ := same l s (by simp)
      obtain ⟨o,first⟩ := Option.isSome_iff_exists.mp yes
      simp only [Entered.summary] at first
      rw [first] at from_
      have head : ∃ more, s.offers.toList.filter (·.name == n) = o::more := by
        rw [← List.head?_filter] at first
        exact List.head?_eq_some_iff.mp first
      obtain ⟨more,head⟩ := head
      rw [head] at whole
      have shared : ∀ x ∈ offersOf (q.base :: (before ++ Entered.shared l s::after).map Entered.summary) n, ∃ k, x.2.claim = .shared k := by
        rintro ⟨i,x⟩ mem
        obtain ⟨t,ht,hx,name⟩ := CoreLink.mem_offersOf.mp mem
        have ht := List.mem_of_getElem? ht
        have has : (t.offers.toList.find? (·.name == n)).isSome = true := by
          rw [List.find?_isSome]; exact ⟨x,by simpa using hx,by simpa using name⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · rw [scripted] at has; cases has
        · obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
          cases e with
          | object a b lost =>
            have := plain a b lost he
            rw [Entered.has] at this
            rw [this] at has; cases has
          | shared l' s' => exact h.sorted.library l' s' he x hx
      rw [whole,List.map_cons,List.cons_append] at won shared
      rw [winner_shared shared] at won
      have won := (Except.ok.inj won).symm
      obtain ⟨k,order,libs⟩ := h.history.order before.length (.shared l s) (by simp)
      obtain ⟨m,claim⟩ := shared _ List.mem_cons_self
      refine .inr ⟨before,l,s,after,o.symbol,k,rfl,fun l' s' mem => absent l' s' (by simp [mem]) (by simpa using no _ mem),from_.symm,libs,?_⟩
      have order : c.order[before.length+1]! = .shared k := by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,order]
      simp only at claim
      simp [Choosing.owner,won,claim,order]

#print axioms Request.Chooses.provider
end SystemLink
