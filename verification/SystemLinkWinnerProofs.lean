import SystemLinkSelectProofs
import SystemLinkOfferProofs

/-! Which definition of a name wins. A script comes first, then a strong
definition, tentative storage, a weak definition and a library. Among equals the
first file wins. Tentative storage has the greatest size and the greatest
alignment that any object asks for. -/
namespace SystemLink
open Std
open CoreLink (Offer Demand Summary Choice winner contest offersOf bind_ok)

/-- Claims by strength. Only two that are tentative can be equal without
being the same. -/
def Claim.rank : Claim → Nat
  | .assigned => 4
  | .regular false => 3
  | .common .. => 2
  | .regular true => 1
  | .shared => 0

private theorem join_exact {m : Bool} {name : String} {old new claim : Claim} {r : Bool}
    (ok : Claim.join m name old new = .ok (r,claim)) :
    (r = true ↔ old.rank < new.rank) ∧
      (∀ n a k b, old = .common n a → new = .common k b → claim = .common (max n k) (max a b)) ∧
      (old.rank ≠ 2 ∨ new.rank ≠ 2 → claim = if r then new else old) ∧
      (m = false → ¬(old = .regular false ∧ new = .regular false)) := by
  cases old with
  | regular w =>
    cases new with
    | regular u => cases w <;> cases u <;> cases m <;> cases ok <;> simp [Claim.rank]
    | common | shared | assigned => cases w <;> cases ok <;> simp [Claim.rank]
  | common =>
    cases new with
    | regular u => cases u <;> cases ok <;> simp [Claim.rank]
    | common | shared | assigned => cases ok; simp +contextual [Claim.rank]
  | shared =>
    cases new with
    | regular u => cases u <;> cases ok <;> simp [Claim.rank]
    | common | shared | assigned => cases ok; simp +contextual [Claim.rank]
  | assigned =>
    cases new with
    | regular u => cases u <;> cases ok <;> simp [Claim.rank]
    | common | shared | assigned => cases ok; simp +contextual [Claim.rank]

/-- `n` is one of the numbers in the list and no other is greater. -/
def Greatest (ns : List Nat) (n : Nat) : Prop := n ∈ ns ∧ ∀ k ∈ ns, k ≤ n

private theorem Greatest.snoc {ns : List Nat} {n : Nat} (h : Greatest ns n) (k : Nat) : Greatest (ns++[k]) (max n k) := by
  refine ⟨?_,fun j hj => ?_⟩
  · rw [List.mem_append,List.mem_singleton]
    by_cases le : k ≤ n
    · exact .inl (by rw [Nat.max_eq_left le]; exact h.1)
    · exact .inr (Nat.max_eq_right (by omega))
  · rcases List.mem_append.mp hj with hj | hj
    · have := h.2 j hj; omega
    · cases List.mem_singleton.mp hj; omega

/-- The sizes of the tentative definitions. -/
def sizes (es : List (Nat × Offer Claim)) : List Nat := es.filterMap fun e => match e.2.claim with | .common n _ => some n | _ => none
/-- Their alignments. -/
def aligns (es : List (Nat × Offer Claim)) : List Nat := es.filterMap fun e => match e.2.claim with | .common _ a => some a | _ => none

/-- The choice `c` is the best of the definitions `es`. -/
structure Wins (multiple : Bool) (es : List (Nat × Offer Claim)) (c : Choice Claim) : Prop where
  /-- It is the first of the strongest. -/
  first : ∃ before e after, es = before++e::after ∧ c.file = e.1 ∧ c.symbol = e.2.symbol ∧ c.claim.rank = e.2.claim.rank ∧
    (∀ x ∈ before, x.2.claim.rank < e.2.claim.rank) ∧ ∀ x ∈ after, x.2.claim.rank ≤ e.2.claim.rank
  storage : ∀ n a, c.claim = .common n a → Greatest (sizes es) n ∧ Greatest (aligns es) a
  /-- A second strong definition is an error, unless an option allows it. -/
  single : multiple = false → c.claim = .regular false → (es.filter (·.2.claim == .regular false)).length = 1

private theorem wins_one (m : Bool) (e : Nat × Offer Claim) : Wins m [e] ⟨e.1,e.2.symbol,e.2.claim⟩ :=
  ⟨⟨[],e,[],rfl,rfl,rfl,rfl,by simp,by simp⟩,fun n a h => by simp only at h; simp [sizes,aligns,h,Greatest],
    fun _ h => by simp only at h; simp [h]⟩

private theorem common_of_rank {x : Claim} (h : x.rank = 2) : ∃ n a, x = .common n a := by
  cases x with
  | common n a => exact ⟨n,a,rfl⟩
  | regular w => cases w <;> simp [Claim.rank] at h
  | shared | assigned => simp [Claim.rank] at h

private theorem strong_of_rank {x : Claim} (h : x.rank = 3) : x = .regular false := by
  cases x with
  | regular w => cases w <;> simp_all [Claim.rank]
  | common | shared | assigned => simp [Claim.rank] at h

private theorem Wins.below {m : Bool} {es : List (Nat × Offer Claim)} {c : Choice Claim} (h : Wins m es c) :
    ∀ x ∈ es, x.2.claim.rank ≤ c.claim.rank := by
  obtain ⟨before,e,after,rfl,_,_,rank,lt,le⟩ := h.first
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · have := lt x hx; omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := le x hx; omega

private theorem no_commons {es : List (Nat × Offer Claim)} (h : ∀ x ∈ es, x.2.claim.rank < 2) : sizes es = [] ∧ aligns es = [] := by
  constructor <;> refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_ <;>
    (have := h x hx; cases c : x.2.claim <;> simp_all [Claim.rank])

private theorem wins_step {m : Bool} {name : String} {es : List (Nat × Offer Claim)} {e : Nat × Offer Claim} {c d : Choice Claim}
    (h : Wins m es c) (ok : contest (Claim.join m) name (some c) e = .ok (some d)) : Wins m (es++[e]) d := by
  unfold contest at ok
  simp only at ok
  split at ok
  · cases ok
  rename_i r claim joined
  obtain ⟨better,both,value,apart⟩ := join_exact joined
  cases ok
  have below := h.below
  by_cases rise : r = true
  · -- The new definition is stronger than all before it.
    have lt := better.mp rise
    have claim_ : claim = e.2.claim := by simpa [rise] using value (by omega)
    simp only [rise,ite_true]
    subst claim_
    refine ⟨⟨es,e,[],rfl,rfl,rfl,rfl,fun x hx => by have := below x hx; omega,by simp⟩,fun n a eq => ?_,fun _ eq => ?_⟩
    · simp only at eq
      rw [eq] at lt
      have : ∀ x ∈ es, x.2.claim.rank < 2 := fun x hx => by
        have := below x hx
        have : (Claim.common n a).rank = 2 := rfl
        omega
      obtain ⟨a1,a2⟩ := no_commons this
      unfold sizes at a1 ⊢
      unfold aligns at a2 ⊢
      rw [List.filterMap_append,List.filterMap_append,a1,a2]
      simp [eq,Greatest]
    · simp only at eq
      rw [eq] at lt
      have none_ : es.filter (·.2.claim == .regular false) = [] := List.filter_eq_nil_iff.mpr fun x hx s => by
        have := below x hx
        simp only [beq_iff_eq] at s
        rw [s] at this
        simp only [Claim.rank] at lt this
        omega
      simp [List.filter_append,none_,eq]
  · have fall : e.2.claim.rank ≤ c.claim.rank := by have := mt better.mpr rise; omega
    have rank : claim.rank = c.claim.rank := by
      by_cases two : c.claim.rank = 2 ∧ e.2.claim.rank = 2
      · obtain ⟨n,a,h1⟩ := common_of_rank two.1
        obtain ⟨k,b,h2⟩ := common_of_rank two.2
        rw [both n a k b h1 h2,two.1]; rfl
      · rw [value (by omega),ite_eq_right rise]
    simp only [show r = false by simpa using rise,Bool.false_eq_true,ite_false]
    refine ⟨?_,fun n a eq => ?_,fun one eq => ?_⟩
    · obtain ⟨before,f,after,rfl,file,row,same,lt,le⟩ := h.first
      refine ⟨before,f,after++[e],by simp,file,row,rank.trans same,lt,fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact le x hx
      · cases List.mem_singleton.mp hx; omega
    · simp only at eq
      by_cases two : c.claim.rank = 2 ∧ e.2.claim.rank = 2
      · obtain ⟨n1,a1,h1⟩ := common_of_rank two.1
        obtain ⟨n2,a2,h2⟩ := common_of_rank two.2
        rw [both n1 a1 n2 a2 h1 h2] at eq
        cases eq
        obtain ⟨g1,g2⟩ := h.storage n1 a1 h1
        have s1 := g1.snoc n2
        have s2 := g2.snoc a2
        unfold sizes at s1 ⊢
        unfold aligns at s2 ⊢
        rw [List.filterMap_append,List.filterMap_append]
        exact ⟨by simpa [h2] using s1,by simpa [h2] using s2⟩
      · rw [value (by omega),ite_eq_right rise] at eq
        obtain ⟨g1,g2⟩ := h.storage n a eq
        have : ∀ k b, e.2.claim ≠ .common k b := fun k b x => two ⟨by rw [eq]; rfl,by rw [x]; rfl⟩
        unfold sizes at g1 ⊢
        unfold aligns at g2 ⊢
        rw [List.filterMap_append,List.filterMap_append]
        cases he : e.2.claim with
        | common k b => exact absurd he (this k b)
        | regular | shared | assigned => simpa [he] using ⟨g1,g2⟩
    · simp only at eq
      have old : c.claim = .regular false := strong_of_rank (by rw [← rank,eq]; rfl)
      have new : e.2.claim ≠ .regular false := fun x => apart one ⟨old,x⟩
      rw [List.filter_append,List.length_append,h.single one old]
      simp [new]

/-- The choice for a name is the best of its definitions. -/
theorem wins_exact {m : Bool} {name : String} {es : List (Nat × Offer Claim)} {c : Choice Claim}
    (ok : winner (Claim.join m) name es = .ok (some c)) : Wins m es c := by
  have all : ∀ (rest before : List (Nat × Offer Claim)) (a : Choice Claim), Wins m before a →
      rest.foldlM (contest (Claim.join m) name) (some a) = .ok (some c) → Wins m (before++rest) c := by
    intro rest
    induction rest with
    | nil => intro before a h ok; cases ok; simpa using h
    | cons e rest ih =>
      intro before a h ok
      rw [List.foldlM_cons] at ok
      obtain ⟨b,one,ok⟩ := bind_ok.mp ok
      cases b with
      | none =>
        unfold contest at one
        simp only at one
        split at one <;> cases one
      | some b => simpa using ih (before++[e]) b (wins_step h one) ok
  cases es with
  | nil => cases ok
  | cons e es =>
    unfold winner at ok
    rw [List.foldlM_cons] at ok
    obtain ⟨b,one,ok⟩ := bind_ok.mp ok
    cases one
    exact all es [e] _ (wins_one m e) ok

/-! ## The owner of a name -/

/-- The definitions of a name, with 0 for the script and the files from 1. -/
def definitions (base : Summary Claim) (es : List Entered) (n : String) : List (Nat × Offer Claim) :=
  offersOf (base :: es.map Entered.summary) n

/-- Where the winner is, in terms of the files that entered the link. -/
def Choosing.Owns (c : Choosing) (es : List Entered) (n : String) (x : Choice Claim) : Prop :=
  match x.claim with
  | .assigned => x.file = 0 ∧ c.owner n = (.layout true,false)
  | .common size align => c.owner n = (.common size align,false)
  | .regular weak => ∃ p a b lost f, x.file = p+1 ∧ es[p]? = some (Entered.object a b lost) ∧ c.files[f]? = some b ∧
      c.dropped[f]? = some lost ∧ c.owner n = (.regular f x.symbol,weak)
  | .shared => ∃ p l s k, x.file = p+1 ∧ es[p]? = some (Entered.shared l s) ∧ c.libraries[k]? = some l ∧
      c.owner n = (.shared k x.symbol,false)

/-- Scripts assign names, objects define them, and libraries share theirs. -/
structure Sorted (base : Summary Claim) (es : List Entered) : Prop where
  script : ∀ o ∈ base.offers, o.claim = .assigned
  library : ∀ l s, Entered.shared l s ∈ es → ∀ o ∈ s.offers, o.claim = .shared

private theorem object_claim {file : ObjectFile} {lost : HashSet Nat} {o : Offer Claim} (h : o ∈ (file.summary lost).offers) :
    0 < o.claim.rank ∧ o.claim.rank < 4 := by
  obtain ⟨i,_,_,_,_,_,_,claim⟩ := ((file.summary_exact lost).1 o).mp h
  rw [claim]
  unfold InputSymbol.claim
  split
  · simp [Claim.rank]
  · cases (file.symbols[i]!).binding == 2 <;> simp [Claim.rank]

/-- A name without a definition has no owner. Otherwise the best of its
definitions owns it. -/
theorem Choosing.History.owner_wins {base : Summary Claim} {needs : List Demand} {c : Choosing} {es : List Entered}
    (h : c.History base needs es) (sorted : Sorted base es) (n : String) :
    (definitions base es n = [] ∧ c.owner n = (.undefined,false)) ∨
      ∃ x, Wins c.multiple (definitions base es n) x ∧ c.Owns es n x := by
  obtain ⟨ds,table,_⟩ := h.table
  have won := table.chosen n
  have some_ := CoreLink.winner_some won
  cases hx : (c.table.find? n).bind (·.chosen) with
  | none =>
    rw [hx] at some_
    refine .inl ⟨?_,by simp [Choosing.owner,hx]⟩
    simpa [definitions] using some_
  | some x =>
    rw [hx] at won
    have wins := wins_exact won
    refine .inr ⟨x,wins,?_⟩
    obtain ⟨before,e,after,split,file,_,rank,_⟩ := wins.first
    have mem : (e.1,e.2) ∈ offersOf (base :: es.map Entered.summary) n := by rw [split]; simp
    obtain ⟨s,hs,ho,_⟩ := CoreLink.mem_offersOf.mp mem
    unfold Choosing.Owns
    cases p : e.1 with
    | zero =>
      rw [p] at hs file
      cases hs
      have := sorted.script _ ho
      rw [this] at rank
      have claim : x.claim = .assigned := by
        cases hc : x.claim with
        | assigned => rfl
        | regular w => cases w <;> simp [hc,Claim.rank] at rank
        | common | shared => simp [hc,Claim.rank] at rank
      simp only [claim]
      refine ⟨file,?_⟩
      have start : c.order[0]! = .script := by
        have := h.start
        simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,this]
      simp [Choosing.owner,hx,claim,file,start]
    | succ p' =>
      rw [p] at hs file
      simp only [List.getElem?_cons_succ,List.getElem?_map,Option.map_eq_some_iff] at hs
      obtain ⟨entry,at_,rfl⟩ := hs
      have place := h.order p' entry at_
      cases entry with
      | object a b lost =>
        obtain ⟨f,order,files,dropped⟩ := place
        have order : c.order[p'+1]! = .object f := by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,order]
        have bound := object_claim ho
        rw [← rank] at bound
        cases hc : x.claim with
        | assigned | shared => simp [hc,Claim.rank] at bound
        | common size align => simp [Choosing.owner,hx,hc]
        | regular w =>
          refine ⟨p',a,b,lost,f,file,at_,files,dropped,?_⟩
          simp only [Choosing.owner,hx,file,order,hc]
          cases w <;> rfl
      | shared l s =>
        obtain ⟨k,order,libs⟩ := place
        have order : c.order[p'+1]! = .shared k := by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,order]
        have := sorted.library l s (List.mem_of_getElem? at_) _ ho
        rw [this] at rank
        have claim : x.claim = .shared := by
          cases hc : x.claim with
          | shared => rfl
          | regular w => cases w <;> simp [hc,Claim.rank] at rank
          | common | assigned => simp [hc,Claim.rank] at rank
        simp only [claim]
        exact ⟨p',l,s,k,file,at_,libs,by simp [Choosing.owner,hx,claim,file,order]⟩

theorem Request.Chooses.sorted {q : Request} {inputs : List Input} {c : Choosing} {es : List Entered} (h : q.Chooses inputs c es) :
    Sorted q.base es := by
  refine ⟨fun o ho => ?_,fun l s mem o ho => ?_⟩
  · simp only [Request.base,List.mem_toArray,List.mem_map] at ho
    obtain ⟨_,_,rfl⟩ := ho; rfl
  · obtain ⟨before,after,eq⟩ := List.append_of_mem mem
    obtain ⟨_,_,x,has,enters,_⟩ := h.why before _ after eq
    cases x with
    | object => cases enters
    | shared k always t =>
      obtain ⟨rfl,rfl⟩ := enters
      have : t = k.summary q.supplied := has.honest
      rw [this] at ho
      obtain ⟨_,_,_,_,claim,_⟩ := ((k.summary_exact q.supplied).1 o).mp ho
      exact claim

/-- Storage is made for a name that no object defines, neither strongly nor in
a way that comes before it, and has the greatest size and alignment asked for. -/
theorem Choosing.History.common_exact {base : Summary Claim} {needs : List Demand} {c : Choosing} {es : List Entered}
    (h : c.History base needs es) (sorted : Sorted base es) {n : String} {size align : Nat} {weak : Bool}
    (own : c.owner n = (.common size align,weak)) :
    (∀ e ∈ definitions base es n, e.2.claim ≠ .regular false ∧ e.2.claim ≠ .assigned) ∧
      Greatest (sizes (definitions base es n)) size ∧ Greatest (aligns (definitions base es n)) align := by
  rcases h.owner_wins sorted n with ⟨_,none_⟩ | ⟨x,wins,owns⟩
  · rw [own] at none_; cases none_
  have claim : x.claim = .common size align := by
    unfold Choosing.Owns at owns
    split at owns
    · rw [own] at owns; cases owns.2
    · rename_i e; rw [own] at owns; cases owns; exact e
    · obtain ⟨_,_,_,_,_,_,_,_,_,owns⟩ := owns; rw [own] at owns; cases owns
    · obtain ⟨_,_,_,_,_,_,_,owns⟩ := owns; rw [own] at owns; cases owns
  refine ⟨fun e he => ?_,wins.storage _ _ claim⟩
  have := wins.below e he
  rw [claim] at this
  constructor <;> intro eq <;> rw [eq] at this <;> simp [Claim.rank] at this

/-- A strong definition wins over all others, and is the only one unless an
option allows more. -/
theorem Choosing.History.strong_exact {base : Summary Claim} {needs : List Demand} {c : Choosing} {es : List Entered}
    (h : c.History base needs es) (sorted : Sorted base es) {n : String} {e : Nat × Offer Claim}
    (mem : e ∈ definitions base es n) (strong : e.2.claim = .regular false) (free : ∀ o ∈ base.offers, o.name ≠ n) :
    ∃ x, Wins c.multiple (definitions base es n) x ∧ x.claim = .regular false ∧ c.Owns es n x := by
  rcases h.owner_wins sorted n with ⟨none_,_⟩ | ⟨x,wins,owns⟩
  · rw [none_] at mem; cases mem
  refine ⟨x,wins,?_,owns⟩
  have low := wins.below e mem
  rw [strong] at low
  cases hc : x.claim with
  | regular w => cases w <;> simp_all [Claim.rank]
  | common | shared => simp [hc,Claim.rank] at low
  | assigned =>
    exfalso
    unfold Choosing.Owns at owns
    simp only [hc] at owns
    obtain ⟨before,f,after,split,file,_⟩ := wins.first
    have mem : (f.1,f.2) ∈ definitions base es n := by rw [split]; simp
    obtain ⟨s,hs,ho,name⟩ := CoreLink.mem_offersOf.mp mem
    rw [← file,owns.1] at hs
    cases hs
    exact free _ ho name

end SystemLink
