import ShortSelectProofs

/-! The Lean linker and the short description choose the same definition for each name. -/
namespace Short
open SystemLink (ObjectFile InputSymbol Location Claim Entered Choosing Owner)
open CoreLink (letters bind_ok Offer Demand Summary offersOf)
open Std

/-- A loop over numbers that never leaves early, with what holds before each step. -/
theorem numbers_loop {β : Type} {f : Nat → β → Id (ForInStep β)} {I : Nat → β → Prop} (step : ∀ i b, I i b → ∃ c, f i b = ForInStep.yield c ∧ I (i+1) c) :
    ∀ {k s : Nat} {b : β}, I s b → I (s+k) (forIn (m := Id) (List.range' s k) b f)
  | 0, _, _, h => h
  | k+1, s, b, h => by
    rw [List.range'_succ,List.forIn_cons]
    obtain ⟨c,e,next⟩ := step s b h
    rw [e]
    have := numbers_loop step (k := k) next
    rwa [show s+1+k = s+(k+1) by omega] at this

/-- The definitions of a file come in the order of its symbol table. -/
theorem offers_sorted (f : ObjectFile) (lost : HashSet Nat) : (f.summary lost).offers.toList.Pairwise fun a b => a.symbol ≤ b.symbol := by
  unfold ObjectFile.summary
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Id.run_bind,Id.run_pure]
  refine (numbers_loop (b := (#[],#[])) (I := fun i (r : Array (Offer Claim) × Array Demand) => (r.1.toList.Pairwise fun a b => a.symbol ≤ b.symbol) ∧ ∀ a ∈ r.1, a.symbol < i)
    ?_ ⟨.nil,nofun⟩).1
  · intro i r ⟨order,low⟩
    have low' : ∀ a ∈ r.1, a.symbol < i+1 := fun a m => Nat.lt_succ_of_lt (low a m)
    split
    · exact ⟨_,rfl,order,low'⟩
    split
    · exact ⟨_,rfl,order,low'⟩
    split
    · refine ⟨_,rfl,?_⟩
      have := SystemLink.pure_loop (I := fun out : Array (Offer Claim) => (out.toList.Pairwise fun a b => a.symbol ≤ b.symbol) ∧ ∀ a ∈ out, a.symbol ≤ i)
        (xs := SystemLink.definedNames f.symbols[i]!.name) (b := r.1) (f := fun name out => pure (.yield (out.push ⟨name,i,f.symbols[i]!.claim⟩)))
        (fun name _ out h => ?_) ⟨order,fun a m => Nat.le_of_lt (low a m)⟩
      · exact ⟨this.1,fun a m => Nat.lt_succ_of_le (this.2 a m)⟩
      · refine ⟨?_,fun a m => ?_⟩
        · change (out.push _).toList.Pairwise _
          rw [Array.toList_push,List.pairwise_append]
          refine ⟨h.1,List.pairwise_singleton _ _,fun a m b mb => ?_⟩
          rw [List.mem_singleton.mp mb]
          exact h.2 a (Array.mem_toList_iff.mp m)
        · rcases Array.mem_push.mp m with m | rfl
          · exact h.2 a m
          · exact Nat.le_refl _
    · exact ⟨_,rfl,order,low'⟩

variable [Tag]
variable {o : Object} {f : ObjectFile} {x : Inputs} {es : List Entered}

omit [Tag] in
theorem SameObject.offer_at (h : SameObject o f) {lost : HashSet Nat} {gone : Nat → Bool} (same : ∀ n, lost.contains n = gone n) {a : Offer Claim}
    (mem : a ∈ (f.summary lost).offers) : a.symbol < o.symbols.size ∧ o.symbols[a.symbol]!.name = letters a.name ∧ strong gone o.symbols[a.symbol]! = a.claim.rank ∧
      a.claim = f.symbols[a.symbol]!.claim ∧ a.symbol ≠ 0 := by
  obtain ⟨i,hi,bound,placed,kept,name,rfl,claim⟩ := ((f.summary_exact lost).1 a).mp mem
  simp only [List.mem_range'_1] at hi
  have lt : a.symbol < o.symbols.size := by have := h.count; omega
  have at_ : o.symbols[a.symbol]? = some o.symbols[a.symbol]! := by rw [getElem!_pos o.symbols _ lt]; exact Array.getElem?_eq_getElem lt
  obtain ⟨spelt,_⟩ := h.symbols a.symbol _ at_ (by omega)
  obtain ⟨iff_,rank⟩ := h.row same at_ (by omega)
  refine ⟨lt,?_,?_,claim,by omega⟩
  · rw [SystemLink.definedNames,h.plain a.symbol (by omega)] at name
    simp only [List.mem_singleton] at name
    rw [name,spelt]
  · rw [claim]
    exact (rank (iff_.mpr ⟨bound,placed,kept⟩)).symm

omit [Tag] in
theorem SameObject.offer_of (h : SameObject o f) {lost : HashSet Nat} {gone : Nat → Bool} (same : ∀ n, lost.contains n = gone n) {i : Nat} (lt : i < o.symbols.size)
    {n : String} (name : o.symbols[i]!.name = letters n) (some_ : strong gone o.symbols[i]! ≠ 0) :
    ∃ a ∈ (f.summary lost).offers, a.symbol = i ∧ a.name = n ∧ a.claim.rank = strong gone o.symbols[i]! := by
  have at_ : o.symbols[i]? = some o.symbols[i]! := by rw [getElem!_pos o.symbols _ lt]; exact Array.getElem?_eq_getElem lt
  have ne : i ≠ 0 := by
    rintro rfl
    have := h.first _ at_
    simp [strong,this.1,this.2] at some_
  obtain ⟨spelt,_⟩ := h.symbols i _ at_ ne
  obtain ⟨iff_,rank⟩ := h.row same at_ ne
  obtain ⟨bound,placed,kept⟩ := iff_.mp some_
  have lt' : i < f.symbols.size := by have := h.count; omega
  refine ⟨⟨n,i,f.symbols[i]!.claim⟩,((f.summary_exact lost).1 _).mpr ⟨i,by simp only [List.mem_range'_1]; omega,bound,placed,kept,?_,rfl,rfl⟩,rfl,rfl,rank some_⟩
  rw [SystemLink.definedNames,h.plain i lt']
  simp only [List.mem_singleton]
  exact letters_eq.mp (name.symm.trans spelt.symm)

/-- The definitions of a name, by the files of the short description. The first entry of the Lean linker's list belongs to a script, and there is none. -/
theorem Like.definition (like : Like x es) {base : Summary Claim} (script : base.offers = #[]) {n : String} {e : Nat × Offer Claim}
    (mem : e ∈ SystemLink.definitions base es n) : ∃ p f lost, e.1 = p+1 ∧ p < x.size ∧ es[p]? = some (.object f f lost) ∧ SameObject x[p]! f ∧
      e.2.symbol < x[p]!.symbols.size ∧ x[p]!.symbols[e.2.symbol]!.name = letters n ∧ strength x p x[p]!.symbols[e.2.symbol]! = e.2.claim.rank ∧
      e.2.claim = f.symbols[e.2.symbol]!.claim ∧ e.2.symbol ≠ 0 := by
  obtain ⟨i,a⟩ := e
  obtain ⟨s,hs,ha,rfl⟩ := CoreLink.mem_offersOf.mp mem
  cases i with
  | zero =>
    cases hs
    rw [script] at ha
    simp at ha
  | succ p =>
    simp only [List.getElem?_cons_succ,List.getElem?_map,Option.map_eq_some_iff] at hs
    obtain ⟨entry,at_,rfl⟩ := hs
    have lt : p < x.size := by have := (List.getElem?_eq_some_iff.mp at_).1; have := like.size; omega
    obtain ⟨f,lost,at',same,gone⟩ := like.each p lt
    rw [at_] at at'
    cases at'
    obtain ⟨a1,a2,a3,a4,a5⟩ := same.offer_at gone ha
    exact ⟨p,f,lost,rfl,lt,at_,same.toSameObject,a1,a2,a3,a4,a5⟩

theorem Like.defines (like : Like x es) {base : Summary Claim} {n : String} {p i : Nat} (lt : p < x.size) (li : i < x[p]!.symbols.size)
    (name : x[p]!.symbols[i]!.name = letters n) (some_ : strength x p x[p]!.symbols[i]! ≠ 0) :
    ∃ e ∈ SystemLink.definitions base es n, e.1 = p+1 ∧ e.2.symbol = i ∧ e.2.claim.rank = strength x p x[p]!.symbols[i]! := by
  obtain ⟨f,lost,at_,same,gone⟩ := like.each p lt
  obtain ⟨a,ha,h1,h2,h3⟩ := same.offer_of gone li name some_
  exact ⟨(p+1,a),CoreLink.mem_offersOf.mpr ⟨_,by simp only [List.getElem?_cons_succ,List.getElem?_map,at_,Option.map_some]; rfl,ha,h2⟩,rfl,h1,h3⟩

/-- They come in the order of the files, and of the symbols in each. -/
theorem definitions_sorted (like : Like x es) {base : Summary Claim} (script : base.offers = #[]) (n : String) :
    (SystemLink.definitions base es n).Pairwise fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.symbol ≤ b.2.symbol := by
  unfold SystemLink.definitions offersOf
  rw [List.pairwise_flatMap]
  constructor
  · rintro ⟨s,i⟩ mem
    dsimp only
    rw [List.pairwise_map]
    have sorted : s.offers.toList.Pairwise fun a b => a.symbol ≤ b.symbol := by
      have at_ := List.mk_mem_zipIdx_iff_getElem?.mp mem
      cases i with
      | zero => cases at_; rw [script]; exact .nil
      | succ p =>
        simp only [List.getElem?_cons_succ,List.getElem?_map,Option.map_eq_some_iff] at at_
        obtain ⟨entry,at_,rfl⟩ := at_
        obtain ⟨f,lost,at',_⟩ := like.each p (by have := (List.getElem?_eq_some_iff.mp at_).1; have := like.size; omega)
        rw [at_] at at'
        cases at'
        exact offers_sorted f lost
    exact (sorted.filter _).imp fun h => .inr ⟨rfl,h⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt a ma b mb
    simp only [List.getElem_zipIdx,List.mem_map] at ma mb
    obtain ⟨_,_,rfl⟩ := ma
    obtain ⟨_,_,rfl⟩ := mb
    exact .inl (by dsimp only; omega)

/-- The first of the strongest definitions is the one that the short rules choose. -/
theorem first_wins (like : Like x es) {base : Summary Claim} (script : base.offers = #[]) {n : String} {m : Bool} {w : CoreLink.Choice Claim}
    (wins : SystemLink.Wins m (SystemLink.definitions base es n) w) :
    ∃ p f lost, w.file = p+1 ∧ es[p]? = some (.object f f lost) ∧ SameObject x[p]! f ∧ Wins x p w.symbol ∧ x[p]!.symbols[w.symbol]!.name = letters n ∧
      strength x p x[p]!.symbols[w.symbol]! = w.claim.rank ∧ w.symbol ≠ 0 := by
  obtain ⟨before,e,after,split_,file,symbol,rank,order⟩ := wins.first
  have quiet : SystemLink.Quiet (SystemLink.definitions base es n) := fun e he => by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,claim,_⟩ := like.definition script he
    rw [claim]
    unfold InputSymbol.claim
    split <;> rfl
  obtain ⟨lt,le⟩ := order (.inl quiet)
  have he : e ∈ SystemLink.definitions base es n := by rw [split_]; simp
  obtain ⟨p,f,lost,e1,hp,at_,same,hi,name,strength_,claim,ne⟩ := like.definition script he
  have some_ : strength x p x[p]!.symbols[e.2.symbol]! ≠ 0 := by
    rw [strength_,claim]
    unfold InputSymbol.claim
    split
    · simp [Claim.rank]
    · cases (f.symbols[e.2.symbol]!.binding == 2) <;> simp [Claim.rank]
  rw [symbol,rank,file]
  refine ⟨p,f,lost,e1,at_,same,⟨hp,hi,some_,fun q hq j hj same_ => ?_⟩,name,strength_,ne⟩
  by_cases zero : strength x q x[q]!.symbols[j]! = 0
  · exact ⟨by omega,fun e => by omega⟩
  obtain ⟨g,hg,g1,g2,g3⟩ := like.defines (base := base) hq hj (same_.trans name) zero
  have sorted := definitions_sorted like script n
  rw [split_] at hg sorted
  rw [← g3,strength_]
  rcases List.mem_append.mp hg with hg | hg
  · have := lt g hg
    exact ⟨by omega,fun e => by omega⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨Nat.le_refl _,fun _ => .inr ⟨by omega,by omega⟩⟩
    · refine ⟨le g hg,fun _ => ?_⟩
      have := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 g hg
      omega

/-- **Both choose the same definition for a name**, if no library takes part. COMMON storage gets its size and alignment elsewhere. -/
theorem owner_same (like : Like x es) {base : Summary Claim} {needs : List Demand} {c : Choosing} (h : c.History base needs es) (script : base.offers = #[])
    (numbered : Numbered c) (n : String) : match c.owner n with
      | (.undefined,_) => ∀ p < x.size, ∀ i < x[p]!.symbols.size, x[p]!.symbols[i]!.name = letters n → strength x p x[p]!.symbols[i]! = 0
      | (.common ..,_) => ∃ p i, Wins x p i ∧ x[p]!.symbols[i]!.name = letters n ∧ strength x p x[p]!.symbols[i]! = 2
      | (.regular f i,weak) => Wins x f i ∧ x[f]!.symbols[i]!.name = letters n ∧ strength x f x[f]!.symbols[i]! = if weak then 1 else 3
      | _ => False := by
  have sorted : SystemLink.Sorted base es := ⟨by simp [script],fun l s mem => by
    obtain ⟨i,lt,e⟩ := List.getElem_of_mem mem
    obtain ⟨f,lost,at_,_⟩ := like.each i (by have := like.size; omega)
    rw [List.getElem?_eq_getElem lt,e] at at_
    cases at_⟩
  rcases h.owner_wins sorted n with ⟨none_,own⟩ | ⟨w,wins,owns⟩
  · rw [own]
    intro p hp i hi name
    apply Classical.byContradiction
    intro some_
    obtain ⟨e,he,_⟩ := like.defines (base := base) hp hi name some_
    rw [none_] at he
    cases he
  · obtain ⟨p,f,lost,file,at_,same,wins',name,rank,ne⟩ := first_wins like script wins
    unfold Choosing.Owns at owns
    split at owns
    · rename_i e
      have := owns.1
      omega
    · rename_i e
      rw [owns]
      exact ⟨p,_,wins',name,by rw [rank,e]; rfl⟩
    · rename_i weak e
      -- The file has the number in which it came.
      obtain ⟨q,a,b,lost',g,file',at',files,_,own⟩ := owns
      obtain rfl : p = q := by omega
      have g_ : g = p := by
        obtain ⟨ds,table,_⟩ := h.table
        have won := table.chosen n
        unfold Choosing.owner at own
        cases found : (c.table.find? n).bind (·.chosen) with
        | none => rw [found] at own; cases own
        | some d =>
          rw [found] at own won
          obtain ⟨p',f',lost'',file'',at'',_,wins'',name',_⟩ := first_wins like script (SystemLink.wins_exact won)
          have one := wins'.2.2.2 p' wins''.1 _ wins''.2.1 (name'.trans name.symm)
          have two := wins''.2.2.2 p wins'.1 _ wins'.2.1 (name.trans name'.symm)
          have same_ : p' = p := by
            have := one.2 (by omega)
            have := two.2 (by omega)
            omega
          subst same_
          obtain ⟨k,order,_⟩ := h.order p' _ at'
          have here : c.order[d.file]! = .object k := by rw [file'',getElem!_def,order]
          have k_ := numbered p' k order
          dsimp only at own
          rw [here] at own
          cases claim : d.claim with
          | common => rw [claim] at own; cases own
          | _ =>
            rw [claim] at own
            exact (Owner.regular.inj (Prod.mk.inj own).1).1.symm.trans k_
      subst g_
      rw [own]
      refine ⟨wins',name,?_⟩
      rw [rank,e]
      cases weak <;> rfl
    · rename_i e
      obtain ⟨q,l,s,k,file',at',_⟩ := owns
      obtain rfl : p = q := by omega
      rw [at_] at at'
      cases at'

/-- **No name has two strong definitions**, since the Lean linker refuses that. -/
theorem single_of (like : Like x es) {base : Summary Claim} {needs : List Demand} {c : Choosing} (h : c.History base needs es) (script : base.offers = #[])
    (one : c.multiple = false) (objects : ∀ p < x.size, ∃ f, SameObject x[p]! f) : Single x := by
  intro o ho i hi p hp j hj
  dsimp only
  intro name three three'
  -- The name as a string.
  obtain ⟨n,spelt⟩ : ∃ n : String, x[o]!.symbols[i]!.name = letters n := by
    obtain ⟨f,same⟩ := objects o ho
    have there : x[o]!.symbols[i]? = some x[o]!.symbols[i]! := by rw [getElem!_pos x[o]!.symbols i hi]; exact Array.getElem?_eq_getElem hi
    by_cases zero : i = 0
    · subst zero
      obtain ⟨bind,none_,_⟩ := same.first _ there
      unfold strength at three
      rw [none_,bind] at three
      simp at three
    · exact ⟨_,(same.symbols i _ there zero).1.symm⟩
  have sorted : SystemLink.Sorted base es := ⟨by simp [script],fun l s mem => by
    obtain ⟨i,lt,e⟩ := List.getElem_of_mem mem
    obtain ⟨f,lost,at_,_⟩ := like.each i (by have := like.size; omega)
    rw [List.getElem?_eq_getElem lt,e] at at_
    cases at_⟩
  obtain ⟨a,ma,fa,sa,ra⟩ := like.defines (base := base) ho hi spelt (by omega)
  obtain ⟨b,mb,fb,sb,rb⟩ := like.defines (base := base) hp hj (name.symm.trans spelt) (by omega)
  rw [three] at ra
  rw [three'] at rb
  -- A definition of an object with this strength is a strong one.
  have strong : ∀ e ∈ SystemLink.definitions base es n, e.2.claim.rank = 3 → e.2.claim = .regular false := by
    intro e me rank
    obtain ⟨_,f,_,_,_,_,_,_,_,_,claim,_⟩ := like.definition script me
    rw [claim] at rank ⊢
    unfold SystemLink.InputSymbol.claim at rank ⊢
    split at rank
    · simp [Claim.rank] at rank
    · rename_i plain
      rw [ite_eq_right plain]
      revert rank
      cases f.symbols[e.2.symbol]!.binding == 2 <;> simp [Claim.rank]
  rcases h.owner_wins sorted n with ⟨none_,_⟩ | ⟨w,wins,_⟩
  · rw [none_] at ma; cases ma
  · have top := wins.top a ma (by omega)
    obtain ⟨before,e,after,eq,_,_,rank,_⟩ := wins.first
    have me : e ∈ SystemLink.definitions base es n := by rw [eq]; simp
    have won : w.claim = .regular false := by
      have low : e.2.claim.rank ≤ 3 := by
        obtain ⟨_,f,_,_,_,_,_,_,_,_,claim,_⟩ := like.definition script me
        rw [claim]
        unfold SystemLink.InputSymbol.claim
        split
        · simp [Claim.rank]
        · cases f.symbols[e.2.symbol]!.binding == 2 <;> simp [Claim.rank]
      have at_ : w.claim.rank = 3 := by omega
      revert at_
      cases w.claim with
      | regular weak => cases weak <;> simp [Claim.rank]
      | _ => simp [Claim.rank]
    have length := wins.single one won
    have fa' : a ∈ (SystemLink.definitions base es n).filter (·.2.claim == .regular false) := List.mem_filter.mpr ⟨ma,by simp [strong a ma ra]⟩
    have fb' : b ∈ (SystemLink.definitions base es n).filter (·.2.claim == .regular false) := List.mem_filter.mpr ⟨mb,by simp [strong b mb rb]⟩
    obtain ⟨z,only⟩ := List.length_eq_one_iff.mp length
    rw [only,List.mem_singleton] at fa' fb'
    subst fa' fb'
    omega

end Short
