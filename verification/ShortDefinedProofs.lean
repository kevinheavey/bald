import ShortFileProofs

/-! Both descriptions find the same definitions in the inputs. -/
namespace Short
open SystemLink (InputSymbol Owner Choosing Place Key letters)
open SystemLink.Meaning
open Relr

variable [Tag]
variable {c : Case} {x : Inputs} {common : Nat × Nat → Option Name} {es : List SystemLink.Entered} {ch : Choosing}

/-- COMMON storage of the finished link is as large as the largest that any file asks for. -/
def SizedStorage (x : Inputs) (ch : Choosing) : Prop :=
  ∀ (n : String) size align weak, ch.owner n = (.common size align,weak) → size = (commonSize x (letters n)).1 ∧ align = max 1 (commonSize x (letters n)).2

/-- What the search says about a global symbol. -/
theorem owner_undefined (like : Like x es) {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} (h : ch.History base needs es) (script : base.offers = #[])
    (numbered : Numbered ch) {n : String} (none_ : ∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.name = letters n → strength x p x[p]!.symbols[j]! = 0) :
    ∃ weak, ch.owner n = (.undefined,weak) := by
  have won := owner_same like h script numbered n
  cases own : ch.owner n with
  | mk o weak =>
    rw [own] at won
    cases o with
    | undefined => exact ⟨weak,rfl⟩
    | shared | layout => exact won.elim
    | regular p j => exact absurd (none_ p won.1.1 j won.1.2.1 won.2.1) won.1.2.2.1
    | common s a =>
      obtain ⟨p,j,wins,called,_⟩ := won
      exact absurd (none_ p wins.1 j wins.2.1 called) wins.2.2.1

/-- **Both find the same definitions**, except that COMMON storage has a section of its own in the detailed description. -/
theorem defined (like : Like x es) {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} (h : ch.History base needs es) (script : base.offers = #[])
    (numbered : Numbered ch) (joined : Joined x c ch common) (sizes : SizedStorage x ch) (src : Sources x c common)
    (data : ∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.bind ≠ 0 → x[p]!.symbols[j]!.common = true → x[p]!.symbols[j]!.kind = 1)
    (stored : ∀ q : Nat × Nat, x.size ≤ q.1 → common q = none → (origin_ c q).alloc = false) : Defined x c common := by
  -- The row of a global symbol whose name nothing defines.
  have open_ : ∀ f i, f < x.size → i < x[f]!.symbols.size → i ≠ 0 → x[f]!.symbols[i]!.bind ≠ 0 →
      (∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.name = x[f]!.symbols[i]!.name → strength x p x[p]!.symbols[j]! = 0) →
      c.link.isGlobal (c.link.key f i) = true ∧ letters c.link.source.globals[c.link.key f i]!.name = x[f]!.symbols[i]!.name ∧
        if allotted x c.plan.options.kind.pic c.link.source.globals[c.link.key f i]!.name then ∃ moves, c.link.source.globals[c.link.key f i]!.owner = .layout moves else
        c.link.source.globals[c.link.key f i]!.owner = .undefined := by
    intro f i hf hi ne global none_
    obtain ⟨is,name,owner⟩ := joined.global f hf i hi ne global
    obtain ⟨weak,own⟩ := owner_undefined like h script numbered (n := c.link.source.globals[c.link.key f i]!.name) (fun p hp j hj e => none_ p hp j hj (e.trans name))
    rw [own] at owner
    dsimp only at owner
    exact ⟨is,name,owner⟩
  have used : ∀ {f i o s v : Nat} {kind : Nat}, f < x.size → Refers x f i (.inside o s v) kind → Usable x f i := by
    intro f i o s v kind hf refers
    have hi : i < x[f]!.symbols.size := by
      apply Classical.byContradiction
      intro no
      unfold Refers at refers
      rw [getElem!_neg x[f]!.symbols i no] at refers
      exact refers.1 rfl
    have ne : i ≠ 0 := by
      rintro rfl
      have first := (src.objects f hf).first x[f]!.symbols[0]! (by rw [getElem!_pos x[f]!.symbols 0 hi]; exact Array.getElem?_eq_getElem hi)
      unfold Refers at refers
      dsimp only at refers
      rw [ite_eq_left first.1] at refers
      exact refers.1 first.2.2
    refine ⟨⟨hf,hi,ne⟩,fun local_ => ?_,fun global none_ _ => ?_,data⟩
    · unfold Refers at refers
      dsimp only at refers
      rw [ite_eq_left local_] at refers
      refine ⟨refers.1,?_⟩
      rw [Bool.eq_false_iff]
      intro common_
      have e := refers.2.1
      unfold Symbol.target at e
      split at e
      · cases e
      · split at e
        · cases e
        · cases e
    · unfold Refers at refers
      dsimp only at refers
      rw [ite_eq_right global] at refers
      rcases refers with ⟨p,j,wins,called,_⟩ | ⟨_,e,_⟩
      · exact absurd (none_ p wins.1 j wins.2.1 called) wins.2.2.1
      · cases e
  refine ⟨joined.alone,fun f i use => meets like h script numbered joined use,?_,?_,?_,?_,?_,stored⟩
  · intro f i hf hi ne
    have plain : extentOf c (c.link.key f i) = ((c.link.definition (c.link.key f i)).elim 0 (·.2.size) : Nat) := by
      unfold extentOf
      rw [joined.alone]
      cases c.link.definition (c.link.key f i) <;> rfl
    rw [plain]
    refine ⟨_,?_,rfl⟩
    unfold Sized
    dsimp only
    have size_ : ∀ {p j : Nat}, p < x.size → j < x[p]!.symbols.size → j ≠ 0 → c.link.source.files[p]!.symbols[j]!.size = x[p]!.symbols[j]!.size := fun {p j} hp hj nj =>
      ((src.objects p hp).values j _ (by rw [getElem!_pos x[p]!.symbols j hj]; exact Array.getElem?_eq_getElem hj) nj).2
    split
    · rename_i local_
      rw [(joined.local_ f hf i hi ne local_).2]
      exact size_ hf hi ne
    · rename_i global
      obtain ⟨is,name,owner⟩ := joined.global f hf i hi ne global
      intro p j wins called
      have won := owner_same like h script numbered c.link.source.globals[c.link.key f i]!.name
      generalize gk : c.link.source.globals[c.link.key f i]! = g at name owner won
      have def_ : ∀ {q m : Nat}, g.owner = .regular q m → c.link.definition (c.link.key f i) = some (q,c.link.source.files[q]!.symbols[m]!) := by
        intro q m e
        unfold SystemLink.Linkage.definition
        rw [is,gk,e]
        rfl
      cases own : ch.owner g.name with
      | mk o weak =>
        rw [own] at owner won
        cases o with
        | shared | layout => exact owner.elim
        | undefined => exact absurd (won p wins.1 j wins.2.1 (called.trans name.symm)) wins.2.2.1
        | regular q m =>
          dsimp only at owner won
          obtain ⟨rfl,rfl⟩ := wins_one won.1 wins (won.2.1.trans (name.trans called.symm))
          rw [def_ owner]
          have nz : q < x.size ∧ m < x[q]!.symbols.size ∧ m ≠ 0 := by
            refine ⟨wins.1,wins.2.1,?_⟩
            rintro rfl
            have := (src.objects q wins.1).first x[q]!.symbols[0]! (by rw [getElem!_pos x[q]!.symbols 0 wins.2.1]; exact Array.getElem?_eq_getElem wins.2.1)
            apply wins.2.2.1
            unfold strength
            simp [this.1,this.2]
          rw [Option.elim_some,size_ nz.1 nz.2.1 nz.2.2,ite_eq_right]
          intro common_
          have strong_ := won.2.2
          have same_ := (joined.symbols q nz.1 m nz.2.1 nz.2.2).same
          unfold strength at strong_
          rw [same_,common_] at strong_
          simp only [Option.isSome_none,Bool.false_eq_true,ite_false,ite_true] at strong_
          split at strong_ <;> cases weak <;> simp at strong_
        | common size align =>
          dsimp only at owner won
          obtain ⟨q,m,wins',called',two⟩ := won
          obtain ⟨rfl,rfl⟩ := wins_one wins' wins (called'.trans (name.trans called.symm))
          obtain ⟨a,b,at_,row,_⟩ := owner
          rw [def_ at_,Option.elim_some,row,ite_eq_left (common_strength two).1,(sizes _ _ _ _ own).1]
          rw [called,← name]
  · intro f i hf hi ne global none_ unknown
    obtain ⟨is,name,owner⟩ := open_ f i hf hi ne global none_
    unfold allotted at owner
    rw [name,unknown] at owner
    replace owner : c.link.source.globals[c.link.key f i]!.owner = .undefined := owner
    unfold Case.place SystemLink.Linkage.place SystemLink.Linkage.definition
    rw [is,owner]
    rfl
  · intro f i hf hi ne global none_ some_
    obtain ⟨is,name,owner⟩ := open_ f i hf hi ne global none_
    unfold allotted at owner
    rw [name,some_,Bool.true_and] at owner
    cases yes : vain c.plan.options.kind.pic c.link.source.globals[c.link.key f i]!.name with
    | false =>
      rw [yes] at owner
      obtain ⟨moves,owner⟩ := owner
      refine .inl ⟨moves,?_⟩
      unfold Case.place SystemLink.Linkage.place
      rw [is,owner]
      rfl
    | true =>
      rw [yes] at owner
      replace owner : c.link.source.globals[c.link.key f i]!.owner = .undefined := owner
      refine .inr ⟨?_,vain_iff.mp ⟨_,name,yes⟩⟩
      unfold Case.place SystemLink.Linkage.place SystemLink.Linkage.definition
      rw [is,owner]
      rfl
  · intro f i o s v kind hf refers
    have use := used hf refers
    obtain ⟨t,kind',refers',meets,_⟩ := meets like h script numbered joined use
    obtain ⟨rfl,rfl⟩ := refers_one refers refers'
    refine ⟨?_,?_⟩
    · generalize c.place (c.link.key f i) = p at meets
      cases meets
      rfl
    · have from_target : ∀ {p : Nat} {s' : Symbol}, .inside o s v = s'.target p → o = p := by
        intro p s' e
        unfold Symbol.target at e
        split at e
        · cases e
        · split at e
          · cases e
          · split at e <;> cases e
            rfl
      unfold Refers at refers
      dsimp only at refers
      split at refers
      · rw [from_target refers.2.1]; exact hf
      · rcases refers with ⟨p,j,wins,_,e,_⟩ | ⟨_,e,_⟩
        · rw [from_target e]; exact wins.1
        · cases e
  · intro f i hf hi ne moves place
    by_cases local_ : x[f]!.symbols[i]!.bind = 0
    · exfalso
      obtain ⟨not_,def_⟩ := joined.local_ f hf i hi ne local_
      unfold Case.place SystemLink.Linkage.place at place
      rw [not_,def_] at place
      simp only [Bool.false_eq_true,ite_false,Option.map_some,Option.getD_some] at place
      split at place <;> cases place
    · obtain ⟨is,name,_⟩ := joined.global f hf i hi ne local_
      unfold Case.label SystemLink.Linkage.name
      rw [is]
      exact name

end Short
