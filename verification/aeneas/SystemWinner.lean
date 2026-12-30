import SymbolWalk
import LinkResolveVisit
import SystemLinkWinnerProofs

/-! A walk over the symbols of one name ends with the definition that the Lean linker picks, for every kind of output. `SymbolWinner` says this about the older
rules for freestanding links. Here the other side is the contest of `SystemLinkResolve`, in which libraries and scripts take part. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open SystemLink (Claim Quiet Wins Greatest sizes aligns)
open CoreLink (Offer)
variable {σ : Type} [Foreign σ]

/-- What the symbol says to the other files. -/
def Visit.Claims (o : Visit σ) : Claim → Prop
  | .common size align _ => o.tentative = true ∧ size = o.sym.st_size.val ∧ align = o.sym.st_value.val
  | .regular true => o.weak = true
  | .regular false => o.strong = true
  | _ => False

/-- Objects make such claims, and libraries and scripts others. -/
def ofObject (e : Nat × Offer Claim) : Bool := 0 < e.2.claim.rank && e.2.claim.rank < 4

/-- **Both linkers have the same definitions of a name.** `es` are those that take part in the Lean linker's contest, in the order in which the files were loaded, which is also
that of `turn`. `place` says where the symbol of a visit is there. What libraries and scripts define is none of Bald's visits. -/
def Same (turn : Visit σ → Nat) (place : Visit σ → Nat × Nat) (os : List (Visit σ)) (es : List (Nat × Offer Claim)) : Prop :=
  ∃ loaded : List (Visit σ), loaded.Perm (os.filter (·.live)) ∧ loaded.Pairwise (fun a b => turn a < turn b) ∧
    List.Forall₂ (fun (o : Visit σ) (e : Nat × Offer Claim) => place o = (e.1,e.2.symbol) ∧ o.Claims e.2.claim) loaded (es.filter ofObject)

/-- **What Bald ends with is what the Lean linker picks.** If only a library defines the name, Bald's walk leaves it open. A script's names are set after the walk. -/
def Picks (place : Visit σ → Nat × Nat) (os : List (Visit σ)) (c : Choice) : Option (CoreLink.Choice Claim) → Prop
  | none => c = start
  | some x => match x.claim with
    | .regular weak => ∃ o ∈ os, place o = (x.file,x.symbol) ∧ c = ⟨if weak then 1 else 3,.Section o.source⟩
    | .common size align _ => ∃ s a, c = ⟨2,.Common s a⟩ ∧ s.val = size ∧ a.val = align
    | .shared _ => c = start
    | .assigned => True

namespace Visit
theorem kinds (o : Visit σ) : (o.strong = true → o.live = true ∧ o.weak = false ∧ o.tentative = false) ∧ (o.weak = true → o.live = true ∧ o.strong = false ∧ o.tentative = false) ∧
    (o.tentative = true → o.live = true ∧ o.strong = false ∧ o.weak = false) := by
  unfold Visit.strong Visit.weak Visit.tentative
  cases o.live <;> cases h : o.sym.st_shndx.val == 0xfff2 <;> cases k : o.sym.st_info.val / 16 == 2 <;> simp_all [bne]

/-- The rank of a claim is that of the symbol. -/
theorem Claims.rank {o : Visit σ} {c : Claim} (h : o.Claims c) : (o.strong = true ↔ c.rank = 3) ∧ (o.tentative = true ↔ c.rank = 2) ∧ (o.weak = true ↔ c.rank = 1) := by
  have k := o.kinds
  cases c with
  | regular w => cases w <;> simp only [Visit.Claims] at h <;> simp_all [Claim.rank]
  | common => obtain ⟨h,_⟩ := h; simp_all [Claim.rank]
  | shared | assigned => exact h.elim
end Visit

theorem first_least {turn : Visit σ → Nat} {p : Visit σ → Bool} {loaded os : List (Visit σ)} (perm : (loaded.filter p).Perm (os.filter p)) (sorted : loaded.Pairwise fun a b => turn a < turn b)
    {o t s rest} (head : loaded.filter p = o :: t) (at_ : os.filter p = s :: rest) : first turn rest s = o := by
  obtain ⟨mem,low⟩ := LinkResolve.Visit.least_first turn rest s
  change first turn rest s ∈ _ at mem
  change ∀ y ∈ _,turn (first turn rest s) ≤ _ at low
  rw [← at_] at mem low
  have rising := sorted.filter p
  rw [head] at rising perm
  have here := low o (perm.mem_iff.mp List.mem_cons_self)
  rcases List.mem_cons.mp (perm.mem_iff.mpr mem) with e | later
  · exact e
  · have := (List.pairwise_cons.mp rising).1 _ later
    omega

theorem largest_of {xs : List Nat} {n : Nat} (h : Greatest xs n) : largest xs = n := by
  have low : ∀ (ys : List Nat) (a : Nat), a ≤ n → (∀ y ∈ ys, y ≤ n) → n ∈ a :: ys → ys.foldl max a = n := by
    intro ys
    induction ys with
    | nil => intro a _ _ mem; simpa using (List.mem_singleton.mp mem).symm
    | cons y ys ih =>
      intro a la all mem
      rw [List.foldl_cons]
      have ly := all y List.mem_cons_self
      refine ih _ (by omega) (fun z hz => all z (.tail _ hz)) ?_
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons.mpr (.inl (by omega))
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact List.mem_cons.mpr (.inl (by omega))
        · exact .tail _ mem
  exact low xs 0 (Nat.zero_le _) h.2 (.tail _ h.1)

theorem matched {A B : Type} {R : A → B → Prop} : ∀ {l : List A} {m : List B}, List.Forall₂ R l m → ∀ {a}, a ∈ l → ∃ b ∈ m, R a b
  | _, _, .cons one rest, a, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨b,mb,r⟩ := matched rest mem
      exact ⟨b,.tail _ mb,r⟩

theorem parted {A B : Type} {R : A → B → Prop} : ∀ {bs cs : List B} {l : List A}, List.Forall₂ R l (bs ++ cs) → ∃ l1 l2, l = l1 ++ l2 ∧ List.Forall₂ R l1 bs ∧ List.Forall₂ R l2 cs
  | [], _, l, h => ⟨[],l,rfl,.nil,h⟩
  | b::bs, cs, _, .cons one rest => by
    obtain ⟨l1,l2,rfl,h1,h2⟩ := parted rest
    exact ⟨_::l1,l2,rfl,.cons one h1,h2⟩

/-- Both linkers have the same number of strong definitions. A second one is an error, unless an option allows it. -/
theorem Same.strong {turn : Visit σ → Nat} {place : Visit σ → Nat × Nat} {os : List (Visit σ)} {es : List (Nat × Offer Claim)} (same : Same turn place os es) :
    (os.filter (·.strong)).length = (es.filter (·.2.claim == .regular false)).length := by
  obtain ⟨loaded,perm,_,each⟩ := same
  have all : ∀ {l : List (Visit σ)} {fs : List (Nat × Offer Claim)}, List.Forall₂ (fun (o : Visit σ) (e : Nat × Offer Claim) => place o = (e.1,e.2.symbol) ∧ o.Claims e.2.claim) l fs →
      (l.filter (·.strong)).length = (fs.filter (·.2.claim == .regular false)).length := by
    intro l fs h
    induction h with
    | nil => rfl
    | @cons q f l fs one _ ih =>
      have : q.strong = (f.2.claim == .regular false) := by
        have r := one.2.rank.1
        rw [Bool.eq_iff_iff,r,beq_iff_eq]
        cases f.2.claim with
        | regular w => cases w <;> simp [Claim.rank]
        | common | shared | assigned => simp [Claim.rank]
      simp only [List.filter_cons,this]
      split <;> simp [ih]
  have kept : (loaded.filter (·.strong)).Perm (os.filter (·.strong)) := by
    refine (perm.filter _).trans (.of_eq ?_)
    rw [List.filter_filter]
    exact List.filter_congr fun o _ => by cases h : o.strong <;> simp [h,o.kinds.1]
  rw [← kept.length_eq,all each,List.filter_filter]
  congr 1
  refine List.filter_congr fun e _ => ?_
  cases h : e.2.claim == .regular false with
  | false => rfl
  | true => simp [ofObject,beq_iff_eq.mp h,Claim.rank]

/-- **For every kind of output Bald's walk over the symbols of a name ends with the definition that the Lean linker picks.** `quiet`: a library's definition changes no tentative
storage, unless an object's definition wins anyway. `many` is --allow-multiple-definition. -/
theorem system_exact {turn : Visit σ → Nat} {place : Visit σ → Nat × Nat} {many : Bool} {os : List (Visit σ)} {c : Choice} {es : List (Nat × Offer Claim)}
    (same : Same turn place os es) (settled : Settled turn many os c) {n : String} {r : Option (CoreLink.Choice Claim)}
    (picked : CoreLink.winner (Claim.join many) n es = .ok r) (quiet : Quiet es ∨ ∃ x, r = some x ∧ 2 < x.claim.rank) : Picks place os c r := by
  have counted := same.strong
  obtain ⟨loaded,perm,sorted,each⟩ := same
  -- The symbols of one kind, in both orders.
  have kind : ∀ {p : Visit σ → Bool}, (∀ o, p o = true → o.live = true) → (loaded.filter p).Perm (os.filter p) := fun {p} live => by
    refine (perm.filter p).trans (.of_eq ?_)
    rw [List.filter_filter]
    exact List.filter_congr fun o _ => by cases h : p o <;> simp [h,live o]
  have strong := kind (p := (·.strong)) fun o h => (o.kinds.1 h).1
  have weak := kind (p := (·.weak)) fun o h => (o.kinds.2.1 h).1
  have tentative := kind (p := (·.tentative)) fun o h => (o.kinds.2.2 h).1
  -- Nothing of a kind is there if no claim has its rank.
  have none_ : ∀ {p : Visit σ → Bool} {k : Nat}, (∀ (o : Visit σ) c, o.Claims c → (p o = true ↔ c.rank = k)) → (∀ e ∈ es, e.2.claim.rank ≠ k) → loaded.filter p = [] := by
    intro p k is no
    refine List.filter_eq_nil_iff.mpr fun o mem yes => ?_
    obtain ⟨e,me,_,claims⟩ := matched each mem
    exact no e (List.mem_filter.mp me).1 ((is o _ claims).mp yes)
  cases r with
  | none =>
    have empty : es = [] := by simpa using CoreLink.winner_some picked
    subst empty
    have : loaded = [] := by cases each; rfl
    subst this
    show c = start
    have s := strong.symm.eq_nil
    have t := tentative.symm.eq_nil
    have w := weak.symm.eq_nil
    simpa [Settled,s,t,w] using settled
  | some x =>
    have wins := SystemLink.wins_exact picked
    obtain ⟨before,e,after,rfl,file,symbol,rank,order⟩ := wins.first
    obtain ⟨less,most⟩ := order (quiet.imp_right fun ⟨_,h,high⟩ => by cases h; exact high)
    have top : ∀ f ∈ before ++ e :: after, f.2.claim.rank ≤ x.claim.rank := fun f mem => by
      rcases List.mem_append.mp mem with mem | mem
      · have := less f mem; omega
      · rcases List.mem_cons.mp mem with rfl | mem
        · omega
        · have := most f mem; omega
    -- The visit of the winner, if an object has it.
    have visit : ofObject e = true → ∃ lb o la, loaded = lb ++ o :: la ∧ place o = (x.file,x.symbol) ∧ o.Claims e.2.claim ∧
        ∀ q ∈ lb, ∃ f ∈ before, q.Claims f.2.claim := fun own => by
      rw [List.filter_append,List.filter_cons_of_pos own] at each
      obtain ⟨lb,l2,rfl,h1,h2⟩ := parted each
      cases h2 with
      | @cons o _ la _ one rest =>
        refine ⟨lb,o,la,rfl,by rw [one.1,file,symbol],one.2,fun q mem => ?_⟩
        obtain ⟨f,mf,_,claims⟩ := matched h1 mem
        exact ⟨f,(List.mem_filter.mp mf).1,claims⟩
    -- The winner is the first of its kind.
    have front : ∀ {p : Visit σ → Bool} {lb o la}, loaded = lb ++ o :: la → p o = true → (∀ q ∈ lb, p q = false) → loaded.filter p = o :: la.filter p := fun {p lb o la} is yes no => by
      rw [is,List.filter_append,List.filter_cons_of_pos yes,List.filter_eq_nil_iff.mpr fun q mem => by simp [no q mem],List.nil_append]
    unfold Picks
    dsimp only
    cases claim : x.claim with
    | assigned => trivial
    | shared m =>
      dsimp only
      have low : ∀ f ∈ before ++ e :: after, f.2.claim.rank = 0 := fun f mem => by have := top f mem; rw [claim] at this; simpa [Claim.rank] using this
      have s := none_ (p := (·.strong)) (k := 3) (fun o c h => h.rank.1) fun f mem => by rw [low f mem]; decide
      have t := none_ (p := (·.tentative)) (k := 2) (fun o c h => h.rank.2.1) fun f mem => by rw [low f mem]; decide
      have w := none_ (p := (·.weak)) (k := 1) (fun o c h => h.rank.2.2) fun f mem => by rw [low f mem]; decide
      rw [s] at strong; rw [t] at tentative; rw [w] at weak
      simpa [Settled,strong.symm.eq_nil,tentative.symm.eq_nil,weak.symm.eq_nil] using settled
    | regular soft =>
      dsimp only
      cases soft with
      | false =>
        have three : e.2.claim.rank = 3 := by rw [← rank,claim]; rfl
        obtain ⟨lb,o,la,is,where_,claims,earlier⟩ := visit (by simp [ofObject,three])
        have hard : o.strong = true := claims.rank.1.mpr three
        have head := front (p := (·.strong)) is hard fun q mem => by
          obtain ⟨f,mf,cf⟩ := earlier q mem
          cases h : q.strong with
          | false => rfl
          | true => have := cf.rank.1.mp h; have := less f mf; omega
        cases at_ : os.filter (·.strong) with
        | nil => rw [head,at_] at strong; exact absurd strong.eq_nil (by simp)
        | cons s rest =>
          simp only [Settled,at_] at settled
          have first_ := first_least strong sorted head at_
          have picked : (if many then first turn rest s else s) = o := by
            cases many with
            | true => exact first_
            | false =>
              -- There is only one.
              have one := wins.single rfl claim
              have few : (os.filter (·.strong)).length ≤ 1 := by rw [counted,one]
              rw [at_] at few
              have : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using few)
              subst this
              simpa [first] using first_
          rw [picked] at settled
          exact ⟨o,(List.mem_filter.mp (perm.mem_iff.mp (by rw [is]; simp))).1,where_,by simpa using settled⟩
      | true =>
        have one : e.2.claim.rank = 1 := by rw [← rank,claim]; rfl
        obtain ⟨lb,o,la,is,where_,claims,earlier⟩ := visit (by simp [ofObject,one])
        have soft : o.weak = true := claims.rank.2.2.mpr one
        have head := front (p := (·.weak)) is soft fun q mem => by
          obtain ⟨f,mf,cf⟩ := earlier q mem
          cases h : q.weak with
          | false => rfl
          | true => have := cf.rank.2.2.mp h; have := less f mf; omega
        have low : ∀ f ∈ before ++ e :: after, f.2.claim.rank ≤ 1 := fun f mem => by have := top f mem; omega
        have s := none_ (p := (·.strong)) (k := 3) (fun o c h => h.rank.1) fun f mem => by have := low f mem; omega
        have t := none_ (p := (·.tentative)) (k := 2) (fun o c h => h.rank.2.1) fun f mem => by have := low f mem; omega
        rw [s] at strong; rw [t] at tentative
        cases at_ : os.filter (·.weak) with
        | nil => rw [head,at_] at weak; exact absurd weak.eq_nil (by simp)
        | cons w ws =>
          have settled : c = ⟨1,.Section (first turn ws w).source⟩ := by simpa [Settled,strong.symm.eq_nil,tentative.symm.eq_nil,at_] using settled
          rw [first_least weak sorted head at_] at settled
          exact ⟨o,(List.mem_filter.mp (perm.mem_iff.mp (by rw [is]; simp))).1,where_,by simpa using settled⟩
    | common size align hidden =>
      dsimp only
      have two : e.2.claim.rank = 2 := by rw [← rank,claim]; rfl
      have quiet : Quiet (before ++ e :: after) := quiet.resolve_right fun ⟨_,h,high⟩ => by cases h; rw [claim] at high; simp [Claim.rank] at high
      obtain ⟨largest_size,largest_align⟩ := wins.storage quiet _ _ _ claim
      have low : ∀ f ∈ before ++ e :: after, f.2.claim.rank ≤ 2 := fun f mem => by have := top f mem; omega
      have s := none_ (p := (·.strong)) (k := 3) (fun o c h => h.rank.1) fun f mem => by have := low f mem; omega
      rw [s] at strong
      obtain ⟨lb,o,la,is,_,claims,_⟩ := visit (by simp [ofObject,two])
      have some_ : os.filter (·.tentative) ≠ [] := by
        have : o ∈ os.filter (·.tentative) := tentative.mem_iff.mp (List.mem_filter.mpr ⟨by rw [is]; simp,claims.rank.2.1.mpr two⟩)
        exact List.ne_nil_of_mem this
      -- The sizes and alignments are the same ones.
      have asks : ∀ {l : List (Visit σ)} {fs : List (Nat × Offer Claim)}, List.Forall₂ (fun (o : Visit σ) (e : Nat × Offer Claim) => place o = (e.1,e.2.symbol) ∧ o.Claims e.2.claim) l (fs.filter ofObject) →
          (l.filter (·.tentative)).map (·.sym.st_size.val) = sizes fs ∧ (l.filter (·.tentative)).map (·.sym.st_value.val) = aligns fs := by
        intro l fs h
        induction fs generalizing l with
        | nil => cases h; exact ⟨rfl,rfl⟩
        | cons f fs ih =>
          by_cases own : ofObject f = true
          · rw [List.filter_cons_of_pos own] at h
            cases h with
            | @cons q _ l _ one rest =>
              obtain ⟨i1,i2⟩ := ih rest
              have r := one.2.rank.2.1
              cases cf : f.2.claim with
              | common n a k =>
                have := one.2
                rw [cf] at this
                obtain ⟨yes,sz,al⟩ := this
                simp [sizes,aligns,cf,yes,← sz,← al] at i1 i2 ⊢; exact ⟨i1,i2⟩
              | regular w =>
                have no : q.tentative = false := by
                  rw [cf] at r
                  cases w <;> simpa [Claim.rank] using r
                simpa [sizes,aligns,cf,no] using ⟨i1,i2⟩
              | shared | assigned => have := one.2; rw [cf] at this; exact this.elim
          · rw [List.filter_cons_of_neg own] at h
            have : ∀ n a k, f.2.claim ≠ .common n a k := fun n a k w => own (by simp [ofObject,w,Claim.rank])
            obtain ⟨i1,i2⟩ := ih h
            cases cf : f.2.claim with
            | common n a k => exact absurd cf (this n a k)
            | regular | shared | assigned => simpa [sizes,aligns,cf] using ⟨i1,i2⟩
      obtain ⟨a1,a2⟩ := asks each
      have settled : ∃ s a, c = ⟨2,.Common s a⟩ ∧ s.val = largest ((os.filter (·.tentative)).map (·.sym.st_size.val)) ∧
          a.val = largest ((os.filter (·.tentative)).map (·.sym.st_value.val)) := by
        simpa [Settled,strong.symm.eq_nil,some_] using settled
      obtain ⟨s,a,is,hs,ha⟩ := settled
      have perm_ : ∀ {xs ys : List Nat}, xs.Perm ys → largest xs = largest ys := fun h =>
        h.foldl_eq (rcomm := ⟨fun a b c => by simp [Nat.max_assoc,Nat.max_comm b c]⟩) 0
      refine ⟨s,a,is,?_,?_⟩
      · rw [hs,← perm_ (tentative.map _),a1,largest_of largest_size]
      · rw [ha,← perm_ (tentative.map _),a2,largest_of largest_align]

#print axioms system_exact

end bald_resolve_walk
