import ShortConditionProofs
import ShortWinProofs

/-! Each reference leads to the same definition for the Lean linker and for the short description. -/
namespace Short
open SystemLink (ObjectFile InputSymbol Location Choosing Owner Place Key)
open SystemLink.Meaning
open CoreLink (letters)

/-- A symbol of the Lean linker and one of the short description are the same. -/
structure SameSymbol (s : Symbol) (y : InputSymbol) : Prop where
  bind : y.binding = s.bind
  kind : y.kind = s.kind
  value : y.value = s.value
  same : s.same = none
  place : y.location = .undefined ∧ s.place = 0 ∧ s.common = false ∧ s.absolute = false ∨
    y.location = .common ∧ s.place ≠ 0 ∧ s.common = true ∧ s.absolute = false ∨
    y.location = .absolute ∧ s.place ≠ 0 ∧ s.common = false ∧ s.absolute = true ∨
    y.location = .inside s.place ∧ s.place ≠ 0 ∧ s.common = false ∧ s.absolute = false

/-- The Lean linker gives a program that can move no list of resolvers, so nothing defines the names of its ends. -/
def vain (pie : Bool) (n : String) : Bool := pie && ["__rela_iplt_start","__rela_iplt_end"].contains n

/-- The layout gives an address to a name that nothing defines. -/
def allotted (x : Inputs) (pie : Bool) (n : String) : Bool := (purpose x (letters n)).isSome && !vain pie n

theorem vain_iff {c : Case} {name : Name} : (∃ n : String, letters n = name ∧ vain c.plan.options.kind.pic n = true) ↔ Vain c name := by
  unfold vain Vain
  simp only [Bool.and_eq_true,List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨n,rfl,pic,rfl | rfl⟩
    · exact ⟨pic,.inl rfl⟩
    · exact ⟨pic,.inr rfl⟩
  · rintro ⟨pic,rfl | rfl⟩
    · exact ⟨_,rfl,pic,.inl rfl⟩
    · exact ⟨_,rfl,pic,.inr rfl⟩

/-- What the finished link knows of the names of its objects. `ch` is the search that chose them, and `common` has the names of COMMON storage. -/
structure Joined (x : Inputs) (c : Case) (ch : Choosing) (common : Nat × Nat → Option Name) : Prop where
  symbols : ∀ f < x.size, ∀ i < x[f]!.symbols.size, i ≠ 0 → SameSymbol x[f]!.symbols[i]! c.link.source.files[f]!.symbols[i]!
  plain : ∀ f < x.size, ∀ n, common (f,n) = none
  /-- A local symbol has a number of its own. -/
  local_ : ∀ f < x.size, ∀ i < x[f]!.symbols.size, i ≠ 0 → x[f]!.symbols[i]!.bind = 0 →
    c.link.isGlobal (c.link.key f i) = false ∧ c.link.definition (c.link.key f i) = some (f,c.link.source.files[f]!.symbols[i]!)
  /-- A global one has the number of its name. -/
  global : ∀ f < x.size, ∀ i < x[f]!.symbols.size, i ≠ 0 → x[f]!.symbols[i]!.bind ≠ 0 →
    c.link.isGlobal (c.link.key f i) = true ∧ let g := c.link.source.globals[c.link.key f i]!
      letters g.name = x[f]!.symbols[i]!.name ∧ match ch.owner g.name with
        | (.regular p j,_) => g.owner = .regular p j
        | (.common size _,_) => ∃ p n, g.owner = .regular p n ∧ c.link.source.files[p]!.symbols[n]! = ⟨g.name,1,1,0,.inside n,0,size,0⟩ ∧
            common (p,n) = some (letters g.name)
        | (.undefined,_) => if allotted x c.plan.options.kind.pic g.name then ∃ moves, g.owner = .layout moves else g.owner = .undefined
        | _ => False
  /-- There are no libraries. -/
  alone : ∀ k, c.plan.libraryRow k = none

/-- What makes a reference one that a compiler writes, in a link that a linker accepts. -/
structure Usable (x : Inputs) (f i : Nat) : Prop where
  inside : f < x.size ∧ i < x[f]!.symbols.size ∧ i ≠ 0
  /-- A local symbol has a place. -/
  placed : x[f]!.symbols[i]!.bind = 0 → x[f]!.symbols[i]!.place ≠ 0 ∧ x[f]!.symbols[i]!.common = false
  /-- Nothing defines the name, so the reference has to be weak, unless the linker knows the name. -/
  optional : x[f]!.symbols[i]!.bind ≠ 0 → (∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.name = x[f]!.symbols[i]!.name → strength x p x[p]!.symbols[j]! = 0) →
    purpose x x[f]!.symbols[i]!.name = none → x[f]!.symbols[i]!.bind = 2
  /-- COMMON storage is for data. -/
  data : ∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.bind ≠ 0 → x[p]!.symbols[j]!.common = true → x[p]!.symbols[j]!.kind = 1

variable [Tag]
variable {x : Inputs} {es : List SystemLink.Entered} {c : Case}

omit [Tag] in
theorem common_strength {s : Symbol} {p : Nat} (two : strength x p s = 2) : s.common = true ∧ s.same = none := by
  unfold strength at two
  repeat' split at two
  all_goals first | contradiction | (rename_i a _ d; exact ⟨d,by simpa using a⟩)

/-- **A reference leads to the same definition for both.** -/
theorem meets (like : Like x es) {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} {ch : Choosing} (h : ch.History base needs es) (script : base.offers = #[])
    (numbered : Numbered ch) {common : Nat × Nat → Option Name} (joined : Joined x c ch common) {f i : Nat} (use : Usable x f i) :
    ∃ t kind, Refers x f i t kind ∧ Meets x c common (c.link.key f i) (c.place (c.link.key f i)) t ∧ c.plan.kind (c.link.key f i) = kind := by
  obtain ⟨hf,hi,ne⟩ := use.inside
  have same := joined.symbols f hf i hi ne
  have kind_ : ∀ {p : Nat} {y : InputSymbol}, c.link.definition (c.link.key f i) = some (p,y) → c.plan.kind (c.link.key f i) = y.kind := by
    intro p y e
    unfold SystemLink.Plan.kind
    rw [joined.alone,show c.plan.link = c.link from rfl,e]
  by_cases local_ : x[f]!.symbols[i]!.bind = 0
  · obtain ⟨not_,def_⟩ := joined.local_ f hf i hi ne local_
    obtain ⟨some_,data⟩ := use.placed local_
    refine ⟨x[f]!.symbols[i]!.target f,x[f]!.symbols[i]!.kind,?_,?_,(kind_ def_).trans same.kind⟩
    · unfold Refers
      dsimp only
      rw [ite_eq_left local_]
      exact ⟨some_,rfl,rfl⟩
    · unfold Case.place SystemLink.Linkage.place Symbol.target
      rw [not_,def_,same.same]
      simp only [Bool.false_eq_true,ite_false,Option.map_some,Option.getD_some]
      rcases same.place with ⟨_,z,_⟩ | ⟨_,_,e,_⟩ | ⟨l,_,_,a⟩ | ⟨l,_,b,a⟩
      · exact absurd z some_
      · rw [data] at e; cases e
      · rw [l,a,same.value]; exact .number
      · rw [l,a,b,same.value]; exact .inside (joined.plain f hf _)
  · obtain ⟨is,name,owner⟩ := joined.global f hf i hi ne local_
    have won := owner_same like h script numbered c.link.source.globals[c.link.key f i]!.name
    generalize gk : c.link.source.globals[c.link.key f i]! = g at name owner won
    -- What the finished link says about a definition in an object.
    have place_ : ∀ {p j : Nat}, g.owner = .regular p j → c.link.definition (c.link.key f i) = some (p,c.link.source.files[p]!.symbols[j]!) ∧
        c.place (c.link.key f i) = match c.link.source.files[p]!.symbols[j]!.location with
          | .absolute => .absolute c.link.source.files[p]!.symbols[j]!.value
          | .inside n => .inside p n c.link.source.files[p]!.symbols[j]!.value
          | _ => .missing := by
      intro p j e
      have def_ : c.link.definition (c.link.key f i) = some (p,c.link.source.files[p]!.symbols[j]!) := by
        unfold SystemLink.Linkage.definition
        rw [is,gk,e]
        rfl
      refine ⟨def_,?_⟩
      unfold Case.place SystemLink.Linkage.place
      rw [is,gk,e,def_]
      rfl
    have refer : ∀ {p j : Nat}, Wins x p j → x[p]!.symbols[j]!.name = letters g.name →
        Refers x f i (x[p]!.symbols[j]!.target p) x[p]!.symbols[j]!.kind := by
      intro p j wins called
      unfold Refers
      dsimp only
      rw [ite_eq_right local_]
      exact .inl ⟨p,j,wins,called.trans name,rfl,rfl⟩
    cases own : ch.owner g.name with
    | mk o weak =>
      rw [own] at owner won
      cases o with
      | shared | layout => exact owner.elim
      | regular p j =>
        dsimp only at owner won
        obtain ⟨wins,called,strong_⟩ := won
        obtain ⟨def_,place⟩ := place_ owner
        have nz : j ≠ 0 := by
          rintro rfl
          obtain ⟨f',lost,_,same',_⟩ := like.each p wins.1
          have := same'.first x[p]!.symbols[0]! (by rw [getElem!_pos x[p]!.symbols _ wins.2.1]; exact Array.getElem?_eq_getElem wins.2.1)
          apply wins.2.2.1
          unfold strength
          simp [this.1,this.2]
        have same' := joined.symbols p wins.1 j wins.2.1 nz
        refine ⟨_,_,refer wins called,?_,(kind_ def_).trans same'.kind⟩
        rw [place]
        unfold Symbol.target
        rw [same'.same]
        have solid : x[p]!.symbols[j]!.place ≠ 0 ∧ x[p]!.symbols[j]!.common = false := by
          unfold strength at strong_
          rw [same'.same] at strong_
          constructor
          · intro z
            simp only [Option.isSome_none,Bool.false_eq_true,ite_false,z,or_true,ite_true] at strong_
            cases weak <;> simp at strong_
          · cases e : x[p]!.symbols[j]!.common with
            | false => rfl
            | true =>
              rw [e] at strong_
              simp only [Option.isSome_none,Bool.false_eq_true,ite_false,ite_true] at strong_
              split at strong_ <;> cases weak <;> simp at strong_
        rcases same'.place with ⟨_,z,_⟩ | ⟨_,_,e,_⟩ | ⟨l,_,_,a⟩ | ⟨l,_,b,a⟩
        · exact absurd z solid.1
        · rw [solid.2] at e; cases e
        · rw [l,a,same'.value]; exact .number
        · rw [l,a,b,same'.value]; exact .inside (joined.plain p wins.1 _)
      | common size align =>
        dsimp only at owner won
        obtain ⟨p,j,wins,called,two⟩ := won
        obtain ⟨q,n,at_,row,storage⟩ := owner
        obtain ⟨def_,place⟩ := place_ at_
        obtain ⟨is_,same_⟩ := common_strength two
        refine ⟨_,_,refer wins called,?_,?_⟩
        · rw [place,row]
          unfold Symbol.target
          have : x[p]!.symbols[j]!.absolute = false := by
            simp only [Symbol.common, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at is_
            unfold Symbol.absolute
            rcases is_.2 with e | e <;> rw [e, is_.1] <;> rfl
          rw [same_,this,is_,called]
          exact .common storage
        · rw [kind_ def_,row,use.data p wins.1 j wins.2.1 (fun e => wins.2.2.1 (by unfold strength; rw [same_,e]; simp)) is_]
      | undefined =>
        dsimp only at owner won
        have none_ : ∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.name = x[f]!.symbols[i]!.name → strength x p x[p]!.symbols[j]! = 0 :=
          fun p hp j hj e => won p hp j hj (e.trans name.symm)
        have def_ : ∀ {o : Owner}, g.owner = o → (∀ p j, o ≠ .regular p j) → c.link.definition (c.link.key f i) = none := by
          intro o e other
          unfold SystemLink.Linkage.definition
          rw [is,gk,e]
          cases o <;> first | rfl | exact absurd rfl (other _ _)
        have zero : c.link.definition (c.link.key f i) = none → c.plan.kind (c.link.key f i) = 0 := by
          intro e
          unfold SystemLink.Plan.kind
          rw [joined.alone,show c.plan.link = c.link from rfl,e]
        refine ⟨.open_ x[f]!.symbols[i]!.name (x[f]!.symbols[i]!.bind == 2),0,?_,?_⟩
        · unfold Refers
          dsimp only
          rw [ite_eq_right local_]
          exact .inr ⟨none_,rfl,rfl⟩
        split at owner
        · rename_i known
          obtain ⟨moves,e⟩ := owner
          refine ⟨?_,zero (def_ e (by simp))⟩
          have : c.place (c.link.key f i) = .layout moves := by
            unfold Case.place SystemLink.Linkage.place
            rw [is,gk,e]
            rfl
          rw [this]
          refine .edge ?_ (by rw [← name]; exact (Bool.and_eq_true_iff.mp known).1)
          unfold Case.label SystemLink.Linkage.name
          rw [is,gk]
          exact name.symm
        · rename_i unknown
          refine ⟨?_,zero (def_ owner (by simp))⟩
          have : c.place (c.link.key f i) = .missing := by
            unfold Case.place SystemLink.Linkage.place
            rw [is,gk,owner,def_ owner (by simp)]
            rfl
          rw [this]
          unfold allotted at unknown
          cases found : purpose x (letters g.name) with
          | none =>
            rw [name] at found
            rw [use.optional local_ none_ found]
            exact .missing found
          | some p =>
            simp only [found,Option.isSome_some,Bool.true_and,Bool.not_eq_true,Bool.not_eq_false'] at unknown
            refine .vain ?_ (vain_iff.mp (by rw [← name]; exact ⟨g.name,rfl,unknown⟩))
            unfold Case.label SystemLink.Linkage.name
            rw [is,gk]
            exact name.symm

end Short
