import ShortDefinedProofs

/-! COMMON storage gets the largest size and alignment that any file asks for, in both descriptions. -/
namespace Short
open SystemLink (InputSymbol Owner Choosing Claim letters)

variable [Tag]
variable {x : Inputs} {es : List SystemLink.Entered} {ch : Choosing}

/-- This symbol asks for storage under the name. -/
def Asks (name : Name) (s : Symbol) : Prop := (s.name == name && s.bind != 0 && s.common) = true

/-- `r` is the largest of `n` and what these symbols ask for. -/
structure Largest (name : Name) (all : Symbol → Prop) (n r : Nat × Nat) : Prop where
  low : n.1 ≤ r.1 ∧ n.2 ≤ r.2
  high : ∀ s, all s → Asks name s → s.size ≤ r.1 ∧ s.value ≤ r.2
  size : r.1 = n.1 ∨ ∃ s, all s ∧ Asks name s ∧ s.size = r.1
  align : r.2 = n.2 ∨ ∃ s, all s ∧ Asks name s ∧ s.value = r.2

omit [Tag] in
theorem Largest.trans {name : Name} {a b d : Symbol → Prop} {n m r : Nat × Nat} (h : Largest name a n m) (k : Largest name b m r) (both : ∀ s, d s ↔ a s ∨ b s) :
    Largest name d n r := by
  refine ⟨⟨by have := h.low.1; have := k.low.1; omega,by have := h.low.2; have := k.low.2; omega⟩,fun s is asks => ?_,?_,?_⟩
  · rcases (both s).mp is with is | is
    · have := h.high s is asks; have := k.low; omega
    · exact k.high s is asks
  · rcases k.size with e | ⟨s,is,asks,e⟩
    · rcases h.size with e' | ⟨s,is,asks,e'⟩
      · exact .inl (e.trans e')
      · exact .inr ⟨s,(both s).mpr (.inl is),asks,e'.trans e.symm⟩
    · exact .inr ⟨s,(both s).mpr (.inr is),asks,e⟩
  · rcases k.align with e | ⟨s,is,asks,e⟩
    · rcases h.align with e' | ⟨s,is,asks,e'⟩
      · exact .inl (e.trans e')
      · exact .inr ⟨s,(both s).mpr (.inl is),asks,e'.trans e.symm⟩
    · exact .inr ⟨s,(both s).mpr (.inr is),asks,e⟩

omit [Tag] in
theorem Largest.refl {name : Name} {all : Symbol → Prop} (none_ : ∀ s, ¬all s) (n : Nat × Nat) : Largest name all n n :=
  ⟨⟨Nat.le_refl _,Nat.le_refl _⟩,fun s is => absurd is (none_ s),.inl rfl,.inl rfl⟩

omit [Tag] in
theorem largest_symbols (name : Name) : ∀ (l : List Symbol) (n : Nat × Nat),
    Largest name (· ∈ l) n (l.foldl (fun n s => if s.name == name && s.bind != 0 && s.common then (max n.1 s.size,max n.2 s.value) else n) n)
  | [], n => .refl (by simp) n
  | s :: l, n => by
    rw [List.foldl_cons]
    refine Largest.trans (a := (· = s)) ?_ (largest_symbols name l _) fun t => by simp
    split
    · rename_i asks
      refine ⟨⟨by simp; omega,by simp; omega⟩,?_,?_,?_⟩
      · rintro _ rfl _; exact ⟨by simp; omega,by simp; omega⟩
      · dsimp only
        rcases Nat.le_total n.1 s.size with le | le
        · exact .inr ⟨s,rfl,asks,(Nat.max_eq_right le).symm⟩
        · exact .inl (Nat.max_eq_left le)
      · dsimp only
        rcases Nat.le_total n.2 s.value with le | le
        · exact .inr ⟨s,rfl,asks,(Nat.max_eq_right le).symm⟩
        · exact .inl (Nat.max_eq_left le)
    · rename_i no
      refine ⟨⟨Nat.le_refl _,Nat.le_refl _⟩,?_,.inl rfl,.inl rfl⟩
      rintro _ rfl asks; exact absurd asks no

omit [Tag] in
theorem largest_objects (name : Name) : ∀ (l : List Object) (n : Nat × Nat),
    Largest name (fun s => ∃ o ∈ l, s ∈ o.symbols) n (l.foldl (fun n o => o.symbols.foldl (fun n s => if s.name == name && s.bind != 0 && s.common then (max n.1 s.size,max n.2 s.value) else n) n) n)
  | [], n => .refl (by simp) n
  | o :: l, n => by
    rw [List.foldl_cons,← Array.foldl_toList]
    exact Largest.trans (largest_symbols name o.symbols.toList n) (largest_objects name l _) fun t => by simp

omit [Tag] in
theorem common_largest (name : Name) : Largest name (fun s => ∃ o ∈ x, s ∈ o.symbols) (0,1) (commonSize x name) := by
  unfold commonSize
  rw [← Array.foldl_toList]
  have := largest_objects name x.toList (0,1)
  simpa using this

/-- **COMMON storage has the same size and alignment for both.** -/
theorem sized_storage (like : Like x es) {base : CoreLink.Summary Claim} {needs : List CoreLink.Demand} (h : ch.History base needs es) (script : base.offers = #[])
    (aligned : ∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.bind ≠ 0 → x[p]!.symbols[j]!.common = true → x[p]!.symbols[j]!.value ≠ 0) : SizedStorage x ch := by
  intro n size align weak own
  have sorted : SystemLink.Sorted base es := ⟨by simp [script],fun l s mem => by
    obtain ⟨i,lt,e⟩ := List.getElem_of_mem mem
    obtain ⟨f,lost,at_,_⟩ := like.each i (by have := like.size; omega)
    rw [List.getElem?_eq_getElem lt,e] at at_
    cases at_⟩
  -- What one of them says about its symbol.
  have each : ∀ e ∈ SystemLink.definitions base es n, ∀ a b k, e.2.claim = .common a b k → ∃ p < x.size, ∃ i < x[p]!.symbols.size, Asks (letters n) x[p]!.symbols[i]! ∧
      x[p]!.symbols[i]!.size = a ∧ x[p]!.symbols[i]!.value = b := by
    intro e mem a b k claim
    obtain ⟨p,f,lost,_,lt,_,same,hi,name,rank,eq,ne⟩ := like.definition script mem
    have at_ : x[p]!.symbols[e.2.symbol]? = some x[p]!.symbols[e.2.symbol]! := by rw [getElem!_pos x[p]!.symbols _ hi]; exact Array.getElem?_eq_getElem hi
    obtain ⟨value,size_⟩ := same.values _ _ at_ ne
    rw [claim] at rank eq
    have two := common_strength (x := x) (p := p) (s := x[p]!.symbols[e.2.symbol]!) rank
    have bind : x[p]!.symbols[e.2.symbol]!.bind ≠ 0 := by
      intro z
      unfold strength at rank
      rw [two.2,z] at rank
      simp [Claim.rank] at rank
    unfold SystemLink.InputSymbol.claim at eq
    split at eq
    · cases eq
      exact ⟨p,lt,_,hi,by unfold Asks; rw [name,two.1]; simp [bind],size_.symm,value.symm⟩
    · cases eq
  obtain ⟨_,greatest⟩ := h.common_exact sorted own
  obtain ⟨⟨ms,upper⟩,⟨ma,tall⟩⟩ := greatest (by
    intro e mem
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq,_⟩ := like.definition script mem
    rw [eq]
    unfold SystemLink.InputSymbol.claim
    split <;> rfl)
  -- Each symbol that asks is one of them.
  have all : ∀ p < x.size, ∀ i < x[p]!.symbols.size, Asks (letters n) x[p]!.symbols[i]! → x[p]!.symbols[i]!.size ≤ size ∧ x[p]!.symbols[i]!.value ≤ align := by
    intro p lt i hi asks
    unfold Asks at asks
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at asks
    obtain ⟨⟨name,bind⟩,common_⟩ := asks
    obtain ⟨f,lost,_,same,_⟩ := like.each p lt
    have at_ : x[p]!.symbols[i]? = some x[p]!.symbols[i]! := by rw [getElem!_pos x[p]!.symbols _ hi]; exact Array.getElem?_eq_getElem hi
    have ne : i ≠ 0 := by rintro rfl; exact bind (same.first _ at_).1
    obtain ⟨_,_,_,same_,place⟩ := same.symbols _ _ at_ ne
    have loc : f.symbols[i]!.location = .common ∧ x[p]!.symbols[i]!.place ≠ 0 := by
      rcases place with ⟨_,_,no,_⟩ | ⟨l,a,_⟩ | ⟨_,_,no,_⟩ | ⟨_,_,no,_⟩
      · rw [common_] at no; cases no
      · exact ⟨l,a⟩
      · rw [common_] at no; cases no
      · rw [common_] at no; cases no
    have strong_ : strength x p x[p]!.symbols[i]! = 2 := by
      unfold strength
      rw [same_,common_]
      simp [bind,loc.2]
    obtain ⟨e,mem,file,symbol,rank⟩ := like.defines (base := base) lt hi name (by rw [strong_]; decide)
    obtain ⟨p',f',_,file',_,at2,_,_,_,_,eq,_⟩ := like.definition script mem
    obtain rfl : p' = p := by omega
    obtain ⟨f2,_,at3,same2,_⟩ := like.each p' lt
    rw [at2] at at3
    cases at3
    have loc2 : f'.symbols[i]!.location = .common := by
      obtain ⟨_,_,_,_,place⟩ := same2.symbols _ _ at_ ne
      rcases place with ⟨_,_,no,_⟩ | ⟨l,_⟩ | ⟨_,_,no,_⟩ | ⟨_,_,no,_⟩
      · rw [common_] at no; cases no
      · exact l
      · rw [common_] at no; cases no
      · rw [common_] at no; cases no
    obtain ⟨value,size_⟩ := same2.values _ _ at_ ne
    rw [symbol] at eq
    unfold SystemLink.InputSymbol.claim at eq
    rw [loc2] at eq
    simp only [beq_self_eq_true,ite_true] at eq
    constructor
    · rw [← size_]
      exact upper _ (List.mem_filterMap.mpr ⟨e,mem,by rw [eq]⟩)
    · rw [← value]
      exact tall _ (List.mem_filterMap.mpr ⟨e,mem,by rw [eq]⟩)
  have big := common_largest (x := x) (letters n)
  have listed : ∀ s, (∃ o ∈ x, s ∈ o.symbols) → ∃ p < x.size, ∃ i < x[p]!.symbols.size, x[p]!.symbols[i]! = s := by
    rintro s ⟨o,ho,hs⟩
    obtain ⟨p,lt,rfl⟩ := Array.getElem_of_mem ho
    obtain ⟨i,li,rfl⟩ := Array.getElem_of_mem hs
    exact ⟨p,lt,i,by rw [getElem!_pos x p lt]; exact li,by rw [getElem!_pos x p lt,getElem!_pos _ i li]⟩
  have inside : ∀ {p i : Nat}, p < x.size → i < x[p]!.symbols.size → ∃ o ∈ x, x[p]!.symbols[i]! ∈ o.symbols := fun {p i} lt hi =>
    ⟨x[p]!,by rw [getElem!_pos x p lt]; exact Array.getElem_mem lt,by rw [getElem!_pos x[p]!.symbols i hi]; exact Array.getElem_mem hi⟩
  constructor
  · obtain ⟨e,mem,some_⟩ := List.mem_filterMap.mp ms
    split at some_
    · rename_i a b k claim
      cases some_
      obtain ⟨p,lt,i,hi,asks,size_,_⟩ := each e mem _ _ _ claim
      have := (big.high _ (inside lt hi) asks).1
      rcases big.size with z | ⟨s,is,asks',eq⟩
      · dsimp only at z; omega
      · obtain ⟨p',lt',i',hi',rfl⟩ := listed s is
        have := (all p' lt' i' hi' asks').1
        omega
    · cases some_
  · obtain ⟨e,mem,some_⟩ := List.mem_filterMap.mp ma
    split at some_
    · rename_i a b k claim
      cases some_
      obtain ⟨p,lt,i,hi,asks,_,value⟩ := each e mem _ _ _ claim
      have := (big.high _ (inside lt hi) asks).2
      have low := big.low.2
      have pos : x[p]!.symbols[i]!.value ≠ 0 := by
        unfold Asks at asks
        simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at asks
        exact aligned p lt i hi asks.1.2 asks.2
      rcases big.align with z | ⟨s,is,asks',eq⟩
      · dsimp only at z low; omega
      · obtain ⟨p',lt',i',hi',rfl⟩ := listed s is
        have := (all p' lt' i' hi' asks').2
        dsimp only at low
        omega
    · cases some_

end Short
