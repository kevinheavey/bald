import ShortWholeProofs

/-! The detailed description of a static program implies the short one. This part is about names: a reference that the detailed
description accepts leads to the definition that the short one finds, at the same address. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr
open LinkReference.TlsLower (Form gdForm)

variable {c : Case} {β : Nat} {x : Inputs} {l : Layout}

/-- One of the two names around the list of resolvers, in a program that can move. It has no such list. -/
def Vain (c : Case) (name : Name) : Prop := c.plan.options.kind.pic = true ∧ (name = ascii "__rela_iplt_start" ∨ name = ascii "__rela_iplt_end")

/-- The definition that the Lean linker chose for a name is the target of the short description. This is about the inputs only. -/
inductive Meets (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) (k : Key) : Place → Target → Prop where
  | inside {g n off : Nat} : common (g,n) = none → Meets x c common k (.inside g n off) (.inside g n off)
  | common {g n : Nat} {name : Name} : common (g,n) = some name → Meets x c common k (.inside g n 0) (.common name)
  | number {v : Nat} : Meets x c common k (.absolute v) (.number v)
  | edge {moves weak : Bool} {name : Name} : name = ascii (c.label k) → (purpose x name).isSome = true → Meets x c common k (.layout moves) (.open_ name weak)
  | missing {name : Name} : purpose x name = none → Meets x c common k .missing (.open_ name true)
  | vain {name : Name} {weak : Bool} : name = ascii (c.label k) → Vain c name → Meets x c common k .missing (.open_ name weak)

/-- The section of a mergeable place, as the inputs have it. -/
abbrev origin_ (c : Case) (q : Nat × Nat) : SystemLink.Contribution := c.link.source.files[q.1]!.sections[q.2]!

/-- Where the detailed description has the string or constant that starts at an offset. -/
def entryAt (c : Case) (q : Nat × Nat) (start : Nat) : Option Nat := (c.places.spot[(q,start)]?).or (c.home q start)

/-- The addresses in the file leave room for a program that moves, and one that can move has no list of resolvers. -/
structure Bounded (c : Case) : Prop where
  base : ∀ (q : Nat × Nat) (b : Nat), c.places.base[q]? = some b → b ≤ 2^46
  edge : ∀ (n : String) (a : Nat), c.places.edge[n]? = some a → a ≤ 2^46
  vain : c.plan.options.kind.pic = true → c.view.kind ≠ 2 ∧ ∀ n ∈ ["__rela_iplt_start","__rela_iplt_end"], c.places.edge[n]? = none

/-- The layout has the addresses of the detailed description. -/
structure Addressed (x : Inputs) (l : Layout) (c : Case) (common : Nat × Nat → Option Name) : Prop where
  /-- Whole sections. -/
  whole : ∀ q, common q = none → Case.mergeable (origin_ c q) = false → ∀ base, c.places.base[q]? = some base → ∀ i, l.place q.1 q.2 i = base+i
  /-- Strings and constants, one by one. The end of the section belongs to the last. -/
  entry : ∀ q, common q = none → Case.mergeable (origin_ c q) = true → ∀ i < (origin_ c q).size, ∀ a, entryAt c q (Case.entryStart (origin_ c q) i) = some a →
    l.place q.1 q.2 i = a+(i-Case.entryStart (origin_ c q) i) ∧
    (i+1 = (origin_ c q).size → l.place q.1 q.2 (i+1) = l.place q.1 q.2 i+1)
  storage : ∀ q name, common q = some name → Case.mergeable (origin_ c q) = false ∧ ∀ base, c.places.base[q]? = some base → l.common name = base
  /-- Everything with an address is in the program. -/
  here : ∀ q base, c.places.base[q]? = some base → match common q with
    | none => q ∈ l.kept ∧ (Case.mergeable (origin_ c q) = false → ∀ i, l.omits q.1 q.2 i = false)
    | some name => name ∈ l.commons
  there : ∀ q, common q = none → Case.mergeable (origin_ c q) = true → ∀ i < (origin_ c q).size, ∀ a, c.equal q (origin_ c q) i a = true →
    q ∈ l.kept ∧ l.omits q.1 q.2 i = false ∧ (i+1 = (origin_ c q).size → l.omits q.1 q.2 (i+1) = false)
  /-- Some names have no address here and zero there. -/
  names : ∀ n, l.names (ascii n) = (c.places.edge[n]?).filter fun a => !c.nowhere n a
  bounds : Bounded c
  merges : ∀ q, common q = none → (∃ s a, entryAt c q s = some a) → (x.at_ q).merges = Case.mergeable (origin_ c q)
  /-- The address of an indirect function is that of a PLT entry, if the detailed description has one. -/
  stub : ∀ file i g n off f, file < c.link.source.files.size → i < c.link.source.files[file]!.symbols.size → let k := c.link.key file i; c.plan.kind k = 10 → c.place k = .inside g n off → c.home (g,n) off = some f → StubAt l c f c.places.spot[((g,n),off)]?

/-- The names around a list that isn't there have no address. -/
theorem Addressed.gone {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {name : Name} (h : Vain c name) : l.names name = none := by
  obtain ⟨pic,rfl | rfl⟩ := h <;> rw [ad.names,(ad.bounds.vain pic).2 _ (by simp)] <;> rfl

theorem Vain.purpose {name : Name} (h : Vain c name) : (Short.purpose x name).isSome = true := by
  obtain ⟨_,rfl | rfl⟩ := h <;> rfl

theorem Addressed.address {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {n : String} {a : Nat} (at_ : c.places.edge[n]? = some a) :
    (l.names (ascii n)).getD 0 = a := by
  rw [ad.names,at_,Option.filter_some]
  split
  · rfl
  · rename_i no
    simp only [Bool.not_eq_true',Bool.not_eq_false,Case.nowhere,Bool.and_eq_true,beq_iff_eq] at no
    exact no.1.symm

/-- The names that have an address move with the program. -/
theorem Addressed.moved {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {n : String} {a : Nat} (at_ : c.places.edge[n]? = some a)
    (some_ : c.nowhere n a = false) : ((l.shift β).names (ascii n)).getD 0 = β+a := by
  show ((l.names (ascii n)).map (β+·)).getD 0 = _
  rw [ad.names,at_,Option.filter_some,some_]
  rfl

theorem home_entry {q : Nat × Nat} {b : Nat} (at_ : c.places.base[q]? = some b) : ∃ s a, entryAt c q s = some a := by
  refine ⟨0,?_⟩
  unfold entryAt Case.home
  rw [at_]
  cases c.places.spot[(q,0)]? with
  | none => exact ⟨_,rfl⟩
  | some a => exact ⟨a,rfl⟩

theorem equal_entry {q : Nat × Nat} {d : SystemLink.Contribution} {i a j b : Nat} {z : Bool} (ok : (c.equal q d i a || z && c.equal q d j b) = true) :
    ∃ s a, entryAt c q s = some a := by
  have one : ∀ {i a}, c.equal q d i a = true → ∃ s a, entryAt c q s = some a := by
    intro i a ok
    unfold Case.equal at ok
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨_,_,ok.1.2⟩
  rcases Bool.or_eq_true_iff.mp ok with ok | ok
  · exact one ok
  · exact one (Bool.and_eq_true_iff.mp ok).2

theorem entryStart_le (d : SystemLink.Contribution) (i : Nat) : Case.entryStart d i ≤ i := by
  unfold Case.entryStart
  dsimp only
  have strings : ∀ data step n, Case.stringStart data step n ≤ n := by
    intro data step n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih => unfold Case.stringStart; split <;> omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.div_mul_le_self i (max d.stride 1))
  split
  · exact Nat.le_refl _
  · exact strings _ _ _

/-- An accepted address inside an entry is the address of that place. -/
theorem equal_place {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {q : Nat × Nat} (own : common q = none) (merges : Case.mergeable (origin_ c q) = true)
    {i a : Nat} (ok : c.equal q (origin_ c q) i a = true) : i < (origin_ c q).size ∧ l.place q.1 q.2 i = a ∧ (i+1 = (origin_ c q).size → l.place q.1 q.2 (i+1) = a+1) := by
  unfold Case.equal at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨lt,low⟩,at_⟩,_⟩ := ok
  obtain ⟨here,next⟩ := ad.entry q own merges i lt _ at_
  have := entryStart_le (origin_ c q) i
  have : l.place q.1 q.2 i = a := by omega
  exact ⟨lt,this,fun e => by rw [next e,this]⟩

/-- Where the detailed description accepts an address for a name, the short one has the same. -/
theorem stands_address (h : Alone c β) {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {k : Key} {t : Target} {kind : Nat}
    (meets : Meets x c common k (c.place k) t) (sort_ : c.plan.kind k = kind) (ten : kind ≠ 10) {a : Nat} (lt : a < 2^64) {addend : Int} {seen : Bool}
    (way : (∀ n, spot x t kind n = (t,n)) ∨ 0 ≤ addend)
    (ok : c.stands k a addend seen = true) : l.address x (spot x t kind addend).1 < 2^64 ∧ ((l.address x (spot x t kind addend).1 : Int)+(spot x t kind addend).2-addend-a) % 2^64 = 0 := by
  unfold Case.stands at ok
  have direct : c.indirect k = false := by unfold Case.indirect; rw [sort_]; simp [ten]
  generalize c.place k = p at meets ok
  cases meets with
  | @inside g n off own =>
    dsimp only at ok
    simp only [h.free,direct,Bool.false_eq_true,ite_false] at ok
    split at ok
    · rename_i merges
      have parted : (x.at_ (g,n)).merges = true := by rw [ad.merges _ own (equal_entry ok)]; exact merges
      -- The end of the section counts for its last entry.
      have both : ∀ i b, (c.equal (g,n) (origin_ c (g,n)) i b || i == (origin_ c (g,n)).size && decide (0 < i) && decide (0 < b) &&
          c.equal (g,n) (origin_ c (g,n)) (i-1) (b-1)) = true → l.place g n i = b := by
        intro i b ok
        rcases Bool.or_eq_true_iff.mp ok with ok | ok
        · exact (equal_place ad own merges ok).2.1
        · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
          obtain ⟨⟨⟨size,pos⟩,first_⟩,ok⟩ := ok
          have := (equal_place ad own merges ok).2.2 (by omega)
          rw [show i-1+1 = i by omega] at this
          dsimp only at this
          omega
      rw [sort_] at ok
      by_cases three : kind = 3
      · subst three
        have pos : 0 ≤ addend := by
          refine way.elim (fun all => ?_) id
          have := congrArg Prod.snd (all 1)
          unfold spot at this
          dsimp only at this
          rw [ite_eq_left ⟨rfl,parted⟩] at this
          simp at this
        have there := both _ _ ok
        simp only [beq_self_eq_true,ite_true,Int.max_eq_right pos] at there
        unfold spot
        dsimp only
        rw [ite_eq_left ⟨rfl,parted⟩]
        unfold Layout.address
        dsimp only
        rw [there]
        exact ⟨by omega,by omega⟩
      · have there := both _ _ ok
        have no : (kind == 3) = false := by simpa using three
        simp only [no,Bool.false_eq_true,ite_false,Int.add_zero,Int.toNat_natCast] at there
        unfold spot
        dsimp only
        rw [ite_eq_right (fun e => three e.1)]
        unfold Layout.address
        dsimp only
        rw [there]
        exact ⟨by omega,by omega⟩
    · rename_i merges
      obtain ⟨base,at_,e⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
      have flat : (x.at_ (g,n)).merges = false := by rw [ad.merges _ own (home_entry at_)]; simpa using merges
      have : spot x (.inside g n off) kind addend = (.inside g n off,addend) := by
        unfold spot
        dsimp only
        rw [ite_eq_right (by rw [flat]; simp)]
      rw [this]
      unfold Layout.address
      dsimp only
      rw [ad.whole (g,n) own (by simpa using merges) _ at_]
      exact ⟨by omega,by omega⟩
  | @common g n name own =>
    dsimp only at ok
    simp only [h.free,direct,Bool.false_eq_true,ite_false,(ad.storage _ _ own).1] at ok
    obtain ⟨base,at_,e⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
    unfold spot Layout.address
    dsimp only
    rw [(ad.storage _ _ own).2 _ at_]
    exact ⟨by omega,by omega⟩
  | @number v =>
    have := beq_iff_eq.mp ok
    unfold spot Layout.address
    dsimp only
    exact ⟨by omega,by omega⟩
  | @edge moves weak name is some_ =>
    unfold spot Layout.address
    dsimp only
    rw [is] at some_ ⊢
    rw [show ((purpose x (ascii (c.label k))).isNone && weak) = false by cases e : purpose x (ascii (c.label k)) <;> simp_all,ad.address (beq_iff_eq.mp ok)]
    simp only [Bool.false_eq_true,ite_false]
    exact ⟨lt,by omega⟩
  | @missing name none_ =>
    simp only [h.free,Bool.false_and,Bool.or_false,beq_iff_eq] at ok
    unfold spot Layout.address
    dsimp only
    rw [none_,ok]
    simp
  | @vain name weak _ no =>
    simp only [h.free,Bool.false_and,Bool.or_false,beq_iff_eq] at ok
    unfold spot Layout.address
    dsimp only
    rw [ad.gone no,ok]
    simp

/-- The size of the sections and the values of the symbols, compared to the addresses of a program. -/
def Small (c : Case) (k : Key) : Prop := (∀ g n off, c.place k = .inside g n off → off < 2^62 ∧ (origin_ c (g,n)).size < 2^62) ∧ ∀ m, c.place k = .layout m → m = true

/-- What moves with the program has an address in its lower half. -/
theorem stands_small (h : Alone c β) {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {k : Key} {t : Target} {kind : Nat}
    (meets : Meets x c common k (c.place k) t) (sort_ : c.plan.kind k = kind) (ten : kind ≠ 10) (small : Small c k) {a : Nat} {addend : Int} {seen : Bool}
    (way : (∀ n, spot x t kind n = (t,n)) ∨ 0 ≤ addend)
    (ok : c.stands k a addend seen = true) :
    (l.shift β).address x (spot x t kind addend).1 = drift c k β+l.address x (spot x t kind addend).1 ∧
      (drift c k β = 0 ∨ l.address x (spot x t kind addend).1 < 2^63) := by
  by_cases two : c.view.kind = 2
  · have zero := h.fixed two
    have : drift c k β = 0 := drift_fixed h (by simp [two])
    rw [this,zero,shift_zero,Nat.zero_add]
    exact ⟨rfl,.inl rfl⟩
  unfold Case.stands at ok
  have direct : c.indirect k = false := by unfold Case.indirect; rw [sort_]; simp [ten]
  obtain ⟨small,moves_⟩ := small
  cases place : c.place k with
  | inside g n off =>
    rw [drift_inside place]
    rw [place] at meets ok
    obtain ⟨low,size_⟩ := small g n off place
    dsimp only at ok
    simp only [h.free,direct,Bool.false_eq_true,ite_false] at ok
    cases meets with
    | inside own =>
      have at_ : ∃ i, (spot x (.inside g n off) kind addend).1 = .inside g n i ∧ l.place g n i < 2^63 := by
        split at ok
        · rename_i merges
          have parted : (x.at_ (g,n)).merges = true := by rw [ad.merges _ own (equal_entry ok)]; exact merges
          -- The entry is in memory.
          have there : ∀ i b, c.equal (g,n) (origin_ c (g,n)) i b = true → i < (origin_ c (g,n)).size ∧ b < 2^47+2^62 := by
            intro i b ok
            unfold Case.equal at ok
            simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
            obtain ⟨⟨⟨lt,le⟩,_⟩,keeps⟩ := ok
            unfold Case.keeps at keeps
            have near : ∃ s p, c.near (b-(i-Case.entryStart (origin_ c (g,n)) i)) s = some p := by
              apply Classical.byContradiction
              intro no
              have none_ : ∀ s, c.near (b-(i-Case.entryStart (origin_ c (g,n)) i)) s = none := fun s => by
                cases e : c.near (b-(i-Case.entryStart (origin_ c (g,n)) i)) s with
                | none => rfl
                | some p => exact absurd ⟨s,p,e⟩ no
              simp [none_] at keeps
            obtain ⟨s,p,near⟩ := near
            obtain ⟨f,mem,_,high,_⟩ := offset_header h.reads near
            have := (h.loads.fits f mem).2.2.2.2
            have := (h.loads.fits f mem).2.1
            refine ⟨lt,?_⟩
            omega
          have both : ∀ i b, (c.equal (g,n) (origin_ c (g,n)) i b || i == (origin_ c (g,n)).size && decide (0 < i) && decide (0 < b) &&
              c.equal (g,n) (origin_ c (g,n)) (i-1) (b-1)) = true → l.place g n i < 2^63 := by
            intro i b ok
            rcases Bool.or_eq_true_iff.mp ok with ok | ok
            · have := (equal_place ad own merges ok).2.1
              have := (there _ _ ok).2
              dsimp only at *
              omega
            · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
              obtain ⟨⟨⟨size,pos⟩,first_⟩,ok⟩ := ok
              have := (equal_place ad own merges ok).2.2 (by omega)
              have low := (there _ _ ok).2
              rw [show i-1+1 = i by omega] at this
              dsimp only at this low
              omega
          rw [sort_] at ok
          by_cases three : kind = 3
          · subst three
            have pos : 0 ≤ addend := by
              refine way.elim (fun all => ?_) id
              have := congrArg Prod.snd (all 1)
              unfold spot at this
              dsimp only at this
              rw [ite_eq_left ⟨rfl,parted⟩] at this
              simp at this
            have there := both _ _ ok
            simp only [beq_self_eq_true,ite_true,Int.max_eq_right pos] at there
            refine ⟨_,?_,there⟩
            unfold spot
            dsimp only
            rw [ite_eq_left ⟨rfl,parted⟩]
          · have there := both _ _ ok
            have no : (kind == 3) = false := by simpa using three
            simp only [no,Bool.false_eq_true,ite_false,Int.add_zero,Int.toNat_natCast] at there
            refine ⟨_,?_,there⟩
            unfold spot
            dsimp only
            rw [ite_eq_right (fun e => three e.1)]
        · rename_i merges
          obtain ⟨base,at_,e⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
          have flat : (x.at_ (g,n)).merges = false := by rw [ad.merges _ own (home_entry at_)]; simpa using merges
          refine ⟨off,?_,?_⟩
          · unfold spot
            dsimp only
            rw [ite_eq_right (by rw [flat]; simp)]
          · rw [ad.whole (g,n) own (by simpa using merges) _ at_]
            have := ad.bounds.base _ _ at_
            omega
      obtain ⟨i,same,lt⟩ := at_
      rw [same]
      exact ⟨rfl,.inr lt⟩
    | @common _ _ name own =>
      simp only [(ad.storage _ _ own).1,Bool.false_eq_true,ite_false] at ok
      obtain ⟨base,at_,e⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
      refine ⟨rfl,.inr ?_⟩
      show l.common name < _
      rw [(ad.storage _ _ own).2 _ at_]
      have := ad.bounds.base _ _ at_
      omega
  | absolute v =>
    have : drift c k β = 0 := drift_fixed h (by simp [Case.immobile,two,place])
    rw [place] at meets
    cases meets
    rw [this,Nat.zero_add]
    exact ⟨rfl,.inl rfl⟩
  | missing =>
    have : drift c k β = 0 := drift_fixed h (by simp [Case.immobile,two,place])
    rw [place] at meets
    cases meets with
    | missing none_ =>
      rw [this,Nat.zero_add]
      refine ⟨?_,.inl rfl⟩
      unfold spot Layout.address
      dsimp only
      rw [none_]
      rfl
    | vain _ no =>
      rw [this,Nat.zero_add]
      refine ⟨?_,.inl rfl⟩
      unfold spot Layout.address
      dsimp only
      rw [show (l.shift β).names _ = (l.names _).map (β+·) from rfl,ad.gone no]
      rfl
  | shared g n => rw [place] at meets; cases meets
  | layout m =>
    obtain rfl := moves_ m place
    rw [place] at meets ok
    dsimp only at ok
    have edge := beq_iff_eq.mp ok
    cases meets with
    | @edge _ weak name is some_ =>
      have value : ∀ l : Layout, l.address x (spot x (.open_ name weak) kind addend).1 = (l.names name).getD 0 := by
        intro l
        unfold spot Layout.address
        dsimp only
        rw [show ((purpose x name).isNone && weak) = false by cases e : purpose x name <;> simp_all]
        rfl
      have named := ad.names (c.label k)
      rw [edge,← is] at named
      rw [value,value]
      show ((l.names name).map (β+·)).getD 0 = _ ∧ _
      have moves : drift c k β = β := drift_moves (by simp [Case.immobile,place])
      have := ad.bounds.edge _ _ edge
      rw [moves,named,Option.filter_some,show c.nowhere (c.label k) a = false by simp [Case.nowhere,two]]
      exact ⟨rfl,.inr (by show a < _; omega)⟩

/-- What a name leads to is in the program. The linker's own names come later. -/
theorem stands_has (h : Alone c β) {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {k : Key} {t : Target} {kind : Nat}
    (meets : Meets x c common k (c.place k) t) (sort_ : c.plan.kind k = kind) {a : Nat} {addend : Int} {seen : Bool}
    (way : (∀ n, spot x t kind n = (t,n)) ∨ 0 ≤ addend) (flat : kind = 10 → ∀ g n off, c.place k = .inside g n off → Case.mergeable (origin_ c (g,n)) = false)
    (serves : ∀ n weak, t = .open_ n weak → (purpose x n).isSome = true → l.Has x (image c β) t)
    (ok : c.stands k a addend seen = true) : l.Has x (image c β) (spot x t kind addend).1 := by
  -- A whole section or COMMON storage with an address.
  have home : ∀ {g n off f}, c.home (g,n) off = some f → Case.mergeable (origin_ c (g,n)) = false →
      Meets x c common k (.inside g n off) t → l.Has x (image c β) (spot x t kind addend).1 := by
    intro g n off f home flat meets
    obtain ⟨base,at_,_⟩ := Option.map_eq_some_iff.mp home
    have := ad.here _ _ at_
    cases meets with
    | inside own =>
      rw [own] at this
      have whole : (x.at_ (g,n)).merges = false := by rw [ad.merges _ own (home_entry at_)]; exact flat
      unfold spot
      dsimp only
      rw [ite_eq_right (by rw [whole]; simp)]
      exact ⟨this.1,this.2 flat off⟩
    | common own => rw [own] at this; exact this
  unfold Case.stands at ok
  cases place : c.place k with
  | inside g n off =>
    rw [place] at ok meets
    dsimp only at ok
    simp only [h.free,Bool.false_eq_true,ite_false] at ok
    split at ok
    · rename_i indirect
      have ten : kind = 10 := by
        unfold Case.indirect at indirect
        rw [sort_] at indirect
        simp only [Bool.and_eq_true,beq_iff_eq] at indirect
        exact indirect.1
      obtain ⟨f,at_⟩ := h.calls_home (Bool.and_eq_true_iff.mp ok).1 place
      exact home at_ (flat ten g n off place) meets
    · split at ok
      · rename_i merges
        cases meets with
        | common own => rw [(ad.storage _ _ own).1] at merges; cases merges
        | inside own =>
          have parted : (x.at_ (g,n)).merges = true := by rw [ad.merges _ own (equal_entry ok)]; exact merges
          have both : ∀ i b, (c.equal (g,n) (origin_ c (g,n)) i b || i == (origin_ c (g,n)).size && decide (0 < i) && decide (0 < b) &&
              c.equal (g,n) (origin_ c (g,n)) (i-1) (b-1)) = true → (g,n) ∈ l.kept ∧ l.omits g n i = false := by
            intro i b ok
            rcases Bool.or_eq_true_iff.mp ok with ok | ok
            · have := ad.there _ own merges i (equal_place ad own merges ok).1 b ok
              exact ⟨this.1,this.2.1⟩
            · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
              obtain ⟨⟨⟨size,pos⟩,_⟩,ok⟩ := ok
              have := ad.there _ own merges (i-1) (equal_place ad own merges ok).1 _ ok
              refine ⟨this.1,?_⟩
              have := this.2.2 (by omega)
              rwa [show i-1+1 = i by omega] at this
          rw [sort_] at ok
          by_cases three : kind = 3
          · subst three
            have pos : 0 ≤ addend := by
              refine way.elim (fun all => ?_) id
              have := congrArg Prod.snd (all 1)
              unfold spot at this
              dsimp only at this
              rw [ite_eq_left ⟨rfl,parted⟩] at this
              simp at this
            have there := both _ _ ok
            simp only [beq_self_eq_true,ite_true,Int.max_eq_right pos] at there
            unfold spot
            dsimp only
            rw [ite_eq_left ⟨rfl,parted⟩]
            exact there
          · have there := both _ _ ok
            have no : (kind == 3) = false := by simpa using three
            simp only [no,Bool.false_eq_true,ite_false,Int.add_zero,Int.toNat_natCast] at there
            unfold spot
            dsimp only
            rw [ite_eq_right (fun e => three e.1)]
            exact there
      · rename_i merges
        exact home (beq_iff_eq.mp ok) (by simpa using merges) meets
  | absolute v => rw [place] at meets; cases meets; trivial
  | layout moves =>
    rw [place] at meets
    cases meets with
    | edge _ some_ => exact serves _ _ rfl some_
  | missing =>
    rw [place] at meets
    cases meets with
    | missing none_ =>
      unfold spot Layout.Has
      dsimp only
      rw [none_]
    | vain _ no => exact serves _ _ rfl no.purpose
  | shared g n => rw [place] at meets; cases meets

/-! ## The words of the GOT -/

set_option maxHeartbeats 1000000 in
/-- Things of two sorts by their place, size and sort. If the fold succeeds, no two of different sorts share memory. -/
theorem fold_apart : ∀ {xs : List (Nat × Nat × Bool)} {v w : Nat},
    (xs.foldl (init := some (v,w)) fun (ends : Option (Nat × Nat)) (a,n,mine) => do
      let (variables,words) ← ends
      guard ((if mine then words else variables) ≤ a)
      return if mine then (max variables (a+n),words) else (variables,max words (a+n))).isSome = true →
    (∀ q ∈ xs, (if q.2.2 then w else v) ≤ q.1) ∧ xs.Pairwise fun p q => p.2.2 ≠ q.2.2 → p.1+p.2.1 ≤ q.1 := by
  intro xs
  induction xs with
  | nil => intro v w _; exact ⟨nofun,.nil⟩
  | cons p xs ih =>
    intro v w ok
    obtain ⟨a,n,mine⟩ := p
    rw [List.foldl_cons] at ok
    have stuck : ∀ {ys : List (Nat × Nat × Bool)}, (ys.foldl (init := none) fun (ends : Option (Nat × Nat)) (a,n,mine) => do
        let (variables,words) ← ends
        guard ((if mine then words else variables) ≤ a)
        return if mine then (max variables (a+n),words) else (variables,max words (a+n))) = none := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih => rw [List.foldl_cons]; exact ih
    by_cases low : (if mine then w else v) ≤ a
    · simp only [bind,Option.bind,guard_some (u := ()).mpr low] at ok
      cases mine with
      | true =>
        obtain ⟨all,rest⟩ := ih ok
        simp only [ite_true] at low all
        refine ⟨?_,List.pairwise_cons.mpr ⟨?_,rest⟩⟩
        · intro q mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact low
          · have := all q mem
            split at this <;> rename_i sort_ <;> simp only [sort_,ite_true,ite_false,Bool.false_eq_true] at this ⊢ <;> omega
        · intro q mem ne
          have := all q mem
          have : q.2.2 = false := by cases e : q.2.2 <;> simp_all
          simp only [this,Bool.false_eq_true,ite_false] at *
          omega
      | false =>
        obtain ⟨all,rest⟩ := ih ok
        simp only [Bool.false_eq_true,ite_false] at low all
        refine ⟨?_,List.pairwise_cons.mpr ⟨?_,rest⟩⟩
        · intro q mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact low
          · have := all q mem
            split at this <;> rename_i sort_ <;> simp only [sort_,ite_true,ite_false,Bool.false_eq_true] at this ⊢ <;> omega
        · intro q mem ne
          have := all q mem
          have : q.2.2 = true := by cases e : q.2.2 <;> simp_all
          simp only [this,ite_true] at *
          omega
    · have : (guard ((if mine then w else v) ≤ a) : Option Unit) = none := by unfold guard; rw [ite_eq_right low]; rfl
      simp only [bind,Option.bind,this] at ok
      have none_ := stuck (ys := xs)
      simp only [bind,Option.bind] at none_
      rw [none_] at ok
      cases ok

/-- No section that the program writes has a word that the code takes an address from. -/
theorem slots_quiet (ok : c.slots = true) {i a : Nat} (mi : (i,a) ∈ c.present) {r : SystemLink.Reloc} (mr : r ∈ (c.data i).relocs) {s : Nat}
    (at_ : slotAt c a c.program.atoms[i]!.file (c.data i) r = some s) {j b : Nat} (mj : (j,b) ∈ c.present) (writes : (c.data j).writes = true)
    (solid : ((c.data j).zero && (c.data j).tls) = false) (some_ : (c.data j).size ≠ 0) : s+8 ≤ b ∨ b+(c.data j).size ≤ s := by
  unfold Case.slots at ok
  dsimp only at ok
  have pairs := (fold_apart ok).2
  have sym : ∀ {p q : Nat × Nat × Bool}, (p.2.2 ≠ q.2.2 → p.1+p.2.1 ≤ q.1 ∨ q.1+q.2.1 ≤ p.1) → (q.2.2 ≠ p.2.2 → q.1+q.2.1 ≤ p.1 ∨ p.1+p.2.1 ≤ q.1) :=
    fun h ne => (h ne.symm).symm
  have all := (List.Perm.pairwise_iff sym (List.mergeSort_perm _ _)).mp (pairs.imp fun h ne => Or.inl (h ne))
  refine (List.pairwise_append.mp all).2.2 (s,8,false) ?_ (b,(c.data j).size,true) ?_ (by simp)
  · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(i,a),mi,List.mem_filterMap.mpr ⟨r,by simpa using mr,?_⟩⟩)
    have : ∀ o : Option Nat, o = some s → o.map (fun s => (s,8,false)) = some (s,8,false) := by rintro _ rfl; rfl
    refine Eq.trans ?_ (this _ at_)
    unfold slotAt
    dsimp only
    cases SystemLink.X86.rule r.code with
    | none => rfl
    | some rule =>
      have step : ∀ (o : Option Unit) (e : Option Int) (from_ : Nat),
          (o.bind fun _ => e.bind fun n => some ((((from_ : Int)+n-r.addend) % 2^64).toNat,8,false)) =
          Option.map (fun s => (s,8,false)) (o.bind fun _ => e.bind fun n => some (less ((from_ : Int)+n) r.addend)) := by
        intro o e from_
        cases o with
        | none => rfl
        | some _ => cases e <;> rfl
      simp only [bind,Option.bind_some]
      cases rule.value with
      | slotRelative s => cases s <;> first | exact step _ _ _ | exact rfl
      | slotOffset s =>
        cases c.table with
        | none => exact rfl
        | some got => exact step _ _ got
      | _ => exact rfl
  · refine List.mem_filterMap.mpr ⟨(j,b),mj,?_⟩
    simp [writes,solid,some_]

/-! ## A relocation of the inputs -/

/-- What the two descriptions have to agree on for one relocation. This is about the inputs only: `t`, `kind` and `size` are what the short description finds. -/
structure Refer (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) (file : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc) (width : Nat)
    (t : Target) (kind size : Nat) : Prop where
  inside : file < c.link.source.files.size ∧ r.symbol < c.link.source.files[file]!.symbols.size
  meets : Meets x c common (c.link.key file r.symbol) (c.place (c.link.key file r.symbol)) t
  sort_ : c.plan.kind (c.link.key file r.symbol) = kind
  function : kind = 10 → ∃ g n off, c.place (c.link.key file r.symbol) = .inside g n off ∧ Case.mergeable (origin_ c (g,n)) = false
  extent : r.code ∈ [32,33] → (size : Int) = extentOf c (c.link.key file r.symbol) ∧ 0 ≤ (size : Int)+r.addend ∧ (size : Int)+r.addend < 256^width
  /-- Compilers call functions that can be missing or indirect with the relocation for calls. -/
  called : r.code ∈ [2,13,15,24] → kind = 10 ∨ c.place (c.link.key file r.symbol) = .missing → calling d r = false
  /-- Only an address or a distance can use the symbol of a mergeable section to choose an entry, and in code such a reference uses a name. -/
  vain : c.place (c.link.key file r.symbol) = .missing → Vain c (ascii (c.label (c.link.key file r.symbol))) → r.code ∈ [9,41,42,43] ∧ Elf.bytes d.data (r.offset-2) ≠ 0xff
  slot : r.code ∉ [1,2,10,11,12,13,14,15,24,25] → ∀ n, spot x t kind n = (t,n)
  named : r.code ∈ [2,13,15,24] → d.code = true → ∀ n, spot x t kind n = (t,n)
  positive : (∀ n, spot x t kind n = (t,n)) ∨ 0 ≤ r.addend
  small : Small c (c.link.key file r.symbol)

theorem table_nowhere (a : Nat) : c.nowhere "_GLOBAL_OFFSET_TABLE_" a = false := by
  unfold Case.nowhere
  rw [show ("_GLOBAL_OFFSET_TABLE_" == "_DYNAMIC") = false by decide,Bool.and_false,Bool.and_false]

theorem table_edge (h : Alone c β) (ok : c.movable = true) {i base : Nat} (mi : (i,base) ∈ c.present) {r : SystemLink.Reloc} (mr : r ∈ (c.data i).relocs)
    (which : r.code ∈ [3,25,27,30,31]) {a : Nat} (at_ : c.table = some a) : c.places.edge["_GLOBAL_OFFSET_TABLE_"]? = some a := by
  unfold Case.table at at_
  cases edge : c.places.edge["_GLOBAL_OFFSET_TABLE_"]? with
  | some b => rw [edge] at at_; exact at_
  | none =>
    exfalso
    rw [edge] at at_
    by_cases two : c.view.kind = 2
    · obtain ⟨_,_,_,started,_⟩ := h.begins two
      rw [started.tags] at at_
      cases at_
    · unfold Case.movable at ok
      simp only [Bool.or_eq_true,beq_iff_eq,two,false_or,Bool.and_eq_true] at ok
      rcases ok.2 with there | none_
      · rw [← Std.HashMap.isSome_getElem?_eq_contains,edge] at there
        cases there
      · have := Array.all_eq_true_iff_forall_mem.mp (List.all_eq_true.mp none_ _ mi) r mr
        rw [List.contains_iff_mem.mpr which] at this
        cases this

theorem agrees (h : Alone c β) {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {base file : Nat} {d : SystemLink.Contribution} {r : SystemLink.Reloc}
    {width : Nat} {t : Target} {kind size : Nat} (f : Refer x c common file d r width t kind size)
    (got : r.code ∈ [3,25,27,30,31] → ∀ a, c.table = some a → c.places.edge["_GLOBAL_OFFSET_TABLE_"]? = some a)
    (quiet : ∀ s, slotAt c base file d r = some s → l.Quiet x s) (alone : ∀ s, c.foreign s = true → l.Quiet x s) : Agrees x l β c base file d r width t kind size where
  sort_ := f.sort_
  missing := fun gone => ⟨by
    have := f.meets
    rw [gone] at this
    cases this with
    | missing none_ => simp [absent,none_]
    | vain is no => exact .inr (f.vain gone (is ▸ no)),fun code => f.called code (.inr gone)⟩
  plain := fun ten a n lt way seen ok => by
    obtain ⟨near,moved,small⟩ : (l.address x (spot x t kind r.addend).1 < 2^64 ∧
        ((l.address x (spot x t kind r.addend).1 : Int)+(spot x t kind r.addend).2-r.addend-a) % 2^64 = 0) ∧
        (l.shift β).address x (spot x t kind r.addend).1 = drift c (c.link.key file r.symbol) β+l.address x (spot x t kind r.addend).1 ∧
        (drift c (c.link.key file r.symbol) β = 0 ∨ l.address x (spot x t kind r.addend).1 < 2^63) := by
      rcases way with same | all
      · subst same
        exact ⟨stands_address h ad f.meets f.sort_ ten lt f.positive ok,stands_small h ad f.meets f.sort_ ten f.small f.positive ok⟩
      · have one := stands_address h ad f.meets f.sort_ ten lt (.inl all) ok
        have two := stands_small h ad f.meets f.sort_ ten f.small (.inl all) ok
        rw [all] at one two ⊢
        dsimp only at one two ⊢
        exact ⟨⟨one.1,by have := one.2; omega⟩,two⟩
    have le : drift c (c.link.key file r.symbol) β ≤ β := by unfold drift; split <;> omega
    have := h.small
    rw [moved]
    exact ⟨by omega,by omega⟩
  indirect := fun ten => by
    obtain ⟨g,n,off,place,flat⟩ := f.function ten
    refine ⟨g,n,off,place,fun a home => ⟨?_,ad.stub _ _ g n off a f.inside.1 f.inside.2 (f.sort_.trans ten) place home⟩,fun code => f.called code (.inl ten)⟩
    have := f.meets
    rw [place] at this
    obtain ⟨b,at_,rfl⟩ := Option.map_eq_some_iff.mp home
    cases this with
    | inside own => exact congrArg (β+·) (ad.whole (g,n) own flat _ at_ off)
    | common own => exact congrArg (β+·) (((ad.storage _ _ own).2 _ at_).trans (Nat.add_zero _).symm)
  quiet := quiet
  foreign := alone
  table := fun a at_ => ad.moved at_ (table_nowhere a)
  same := fun which a at_ => ad.moved (got which a at_) (table_nowhere a)
  extent := f.extent
  slot := f.slot
  named := f.named

/-- The end of the thread's block is at the same place for both. -/
theorem block_pointer (h : Alone c β) (pages : c.pages = true) (heads : c.headers = true) : c.block.2 = threadPointer (image c β).headers := by
  rw [image_headers]
  unfold Case.block View.template threadPointer
  rw [h.reads.access]
  cases found : ((headers c.bytes).map fun h => (h.segment,h.flags,h.align)).find? (·.1.kind == 7) with
  | none =>
    have none_ : (headers c.bytes).filter (·.kind == 7) = [] := by
      refine List.filter_eq_nil_iff.mpr fun g mem => ?_
      have := List.find?_eq_none.mp found _ (List.mem_map_of_mem mem)
      exact this
    unfold template
    rw [none_]
    rfl
  | some q =>
    obtain ⟨g,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have is : g.kind = 7 := by simpa [Header.segment] using List.find?_some found
    have one := Placed.only h pages (k := 7) (by simp) mem is
    unfold template
    rw [one]
    unfold Case.headers at heads
    simp only [Bool.and_eq_true] at heads
    have mine := List.all_eq_true.mp heads.2 (g.segment,g.flags,g.align) (by rw [h.reads.access]; exact List.mem_map_of_mem mem)
    simp only [Header.segment,is] at mine ⊢
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at mine
    obtain ⟨⟨_,low⟩,start⟩ := mine.1.1.2.resolve_left (by simp)
    simp only [Option.map_some,Option.getD_some,Option.elim_some,SystemLink.Machine.threadPointer,up]
    rw [Nat.max_eq_right (by omega : 1 ≤ g.align)]
    try congr 2; try omega

theorem template_some (h : Alone c β) (pages : c.pages = true) (ok : c.view.template.isSome = true) : (template (image c β).headers).isSome = true := by
  rw [image_headers]
  unfold View.template at ok
  rw [Option.isSome_map,h.reads.access] at ok
  obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨g,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  have is : g.kind = 7 := by simpa [Header.segment] using List.find?_some found
  unfold template
  rw [Placed.only h pages (k := 7) (by simp) mem is]
  rfl

/-- A program that moves goes on by a multiple of its alignments. -/
theorem movable_fits (h : Alone c β) (ok : c.movable = true) : Aligns (image c β) β := by
  intro g mem
  by_cases two : c.view.kind = 2
  · rw [h.fixed two]; exact Nat.dvd_zero _
  · unfold Case.movable at ok
    simp only [Bool.or_eq_true,beq_iff_eq,two,false_or,Bool.and_eq_true] at ok
    rw [image_headers] at mem
    have there : g ∈ headers c.bytes ∧ g.kind = 7 := by
      unfold template at mem
      split at mem
      · rename_i a one
        cases mem
        have := List.mem_filter.mp (show g ∈ (headers c.bytes).filter (·.kind == 7) by rw [one]; exact List.mem_singleton.mpr rfl)
        simpa using this
      · cases mem
    have := List.all_eq_true.mp ok.1.2 (g.segment,g.flags,g.align) (by rw [h.reads.access]; exact List.mem_map_of_mem there.1)
    simp only [Header.segment,there.2,bne_self_eq_false,Bool.false_or,beq_iff_eq] at this
    exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero this) h.round

theorem thread_agrees (h : Alone c β) {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {base file : Nat} {d : SystemLink.Contribution} {r : SystemLink.Reloc}
    {width : Nat} {t : Target} {kind size : Nat} (f : Refer x c common file d r width t kind size) (pages : c.pages = true) (heads : c.headers = true)
    (movable : c.movable = true) (quiet : ∀ s, slotAt c base file d r = some s → l.Quiet x s)
    (spots : ∀ n, spot x t kind n = (t,n)) (ten : kind ≠ 10) (operand : r.code ∈ [19,22,34,44,45,50] → r.addend = -4) (thread : Case.threadCode r.code = true) : ThreadAgrees x l β c base file d r t kind where
  missing := fun gone => by
    have := f.meets
    rw [gone] at this
    cases this with
    | missing none_ => simp [absent,none_]
    | vain is no =>
      have := (f.vain gone (is ▸ no)).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with e | e | e | e <;> rw [e] at thread <;> cases thread
  plain := fun ⟨_,_,_,place⟩ a n lt ok => by
    have one := (stands_address h ad f.meets f.sort_ ten lt (.inl spots) ok).2
    have two := (stands_small h ad f.meets f.sort_ ten f.small (.inl spots) ok).1
    rw [drift_inside place] at two
    rw [spots] at one two
    dsimp only at one two
    omega
  spot := spots
  function := ten
  pointer := block_pointer h pages heads
  fits := movable_fits h movable
  some_ := template_some h pages
  operand := operand
  quiet := quiet

/-! ## All relocations of a section -/

/-- The program doesn't write the words from which its code takes addresses. -/
theorem Placed.quiet {origin : Nat → (Nat × Nat) ⊕ Name} (p : Placed x l c origin) (slots : c.slots = true)
    (plain : ∀ q ∈ l.kept, (x.at_ q).writes = true → (x.at_ q).merges = false ∧ (x.at_ q).frames = false)
    {i a : Nat} (mi : (i,a) ∈ c.present) {r : SystemLink.Reloc} (mr : r ∈ (c.data i).relocs) {s : Nat}
    (at_ : slotAt c a c.program.atoms[i]!.file (c.data i) r = some s) : l.Quiet x s := by
  intro d mem writes
  unfold Layout.data at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨q,mq,e⟩ := List.mem_filterMap.mp mem
    dsimp only at e
    split at e
    · cases e
    · rename_i no
      cases e
      simp only [Bool.not_eq_true,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at no
      obtain ⟨j,mj,_,w,_⟩ := p.section_ q mq (plain q mq writes).1 (plain q mq writes).2
      have := slots_quiet slots mi mr at_ mj (w.writes.trans writes) (by rw [w.zero,w.tls,Bool.and_comm]; exact no.2) (by rw [w.size]; exact no.1.1.1)
      rwa [w.size] at this
  · obtain ⟨n,mn,rfl⟩ := List.mem_map.mp mem
    obtain ⟨mn,sn⟩ := List.mem_filter.mp mn
    simp only [bne_iff_ne] at sn
    obtain ⟨j,mj,_,s⟩ := p.common n mn
    have := slots_quiet slots mi mr at_ mj s.writes (by rw [s.tls,Bool.and_false]) (by rw [s.size]; exact sn)
    rwa [s.size] at this

/-- A word that belongs to no variable is not written. -/
theorem Placed.foreign {origin : Nat → (Nat × Nat) ⊕ Name} (p : Placed x l c origin)
    (plain : ∀ q ∈ l.kept, (x.at_ q).writes = true → (x.at_ q).merges = false ∧ (x.at_ q).frames = false) (s : Nat) (ok : c.foreign s = true) : l.Quiet x s := by
  have all := List.all_eq_true.mp ok
  have use : ∀ {i base}, (i,base) ∈ c.present → (c.data i).writes = true → ((c.data i).zero && (c.data i).tls) = false → (c.data i).size ≠ 0 →
      s+8 ≤ base ∨ base+(c.data i).size ≤ s := by
    intro i base mem writes solid some_
    have := all _ mem
    simpa [writes,solid,some_] using this
  intro d mem writes
  unfold Layout.data at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨q,mq,e⟩ := List.mem_filterMap.mp mem
    dsimp only at e
    split at e
    · cases e
    · rename_i no
      cases e
      simp only [Bool.not_eq_true,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at no
      obtain ⟨j,mj,_,w,_⟩ := p.section_ q mq (plain q mq writes).1 (plain q mq writes).2
      have := use mj (w.writes.trans writes) (by rw [w.zero,w.tls,Bool.and_comm]; exact no.2) (by rw [w.size]; exact no.1.1.1)
      rwa [w.size] at this
  · obtain ⟨n,mn,rfl⟩ := List.mem_map.mp mem
    obtain ⟨mn,sn⟩ := List.mem_filter.mp mn
    simp only [bne_iff_ne] at sn
    obtain ⟨j,mj,_,s⟩ := p.common n mn
    have := use mj s.writes (by rw [s.tls,Bool.and_false]) (by rw [s.size]; exact sn)
    rwa [s.size] at this

/-- No resolver fills a word in a section that nothing can write. -/
theorem Alone.closed (h : Alone c β) {a n : Nat} (ok : c.writable a n = false) : Still c.view a n := by
  intro e mem
  apply Classical.byContradiction
  intro hit
  obtain ⟨g,gm,flags,g1,g2⟩ := allows_header h.reads (h.writes e mem)
  rw [c.writable_plain h.plain] at ok
  rw [h.reads.access,List.any_map,List.any_eq_false] at ok
  refine ok g (mem_loads.mp gm).1 ?_
  simp only [Function.comp_apply,Header.segment,(mem_loads.mp gm).2,flags]
  simp
  omega

/-- What has to hold for one relocation in the inputs. -/
structure Written (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) (file : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc)
    (t : Target) (kind size : Nat) : Prop where
  refers : Refers x file r.symbol t kind
  sized : Sized x file r.symbol size
  refer : ∃ width, (∀ rule, SystemLink.X86.rule r.code = some rule → rule.width = width) ∧ Refer x c common file d r width t kind size
  thread : Case.threadCode r.code = true → (∀ n, spot x t kind n = (t,n)) ∧ kind ≠ 10 ∧ (r.code ∈ [19,22,34,44,45,50] → r.addend = -4) ∧ (r.code = 20 → d.code = true)
  /-- Instructions that a linker may replace are in the section, and the section is not writable. -/
  code : r.code ∈ [9,35,41,42,43] → d.writes = false ∧ (r.code ≠ 35 → r.offset+4 ≤ d.size)

/-- A static program has no call and no word in the GOT for what the linker can compute. Linkers replace the code that asks for it. -/
structure Lowered (x : Inputs) (l : Layout) (β : Nat) (c : Case) (base file : Nat) (d : SystemLink.Contribution) (from_ : Option Nat) (r : SystemLink.Reloc) (t : Target) : Prop where
  general : r.code = 19 → (3 ≤ r.offset && c.has (base+r.offset-3) (beforeOf d r 3) && c.file.still (base+r.offset) 4) = false ∧
    ∀ f callee, (gdForm (beforeOf d r 4) (afterOf d r)).or (gdForm (beforeOf d r 3) (afterOf d r)) = some (f,callee) → (valueOf c base r f).isSome = true
  module : r.code = 20 → (3 ≤ r.offset && c.has (base+r.offset-3) (beforeOf d r 3) && c.file.still (base+r.offset) 4) = false
  descriptor : r.code ∈ [34,45] → (∀ n, r.code = 34 ∧ n = 3 ∨ r.code = 45 ∧ n = 4 → n ≤ r.offset →
      c.has (base+r.offset-n) (beforeOf d r n) = false ∧ c.has (base+r.offset-n) ((beforeOf d r n).set (n-2) 0x8b) = false) ∧
    (c.label (c.link.key file r.symbol) = Case.moduleBase → ∀ n, from_ = some n → (l.shift β).address x t = β+n ∧ c.view.template.isSome = true)
  marker : r.code = 35 → c.has (base+r.offset) [0xff,0x10] = false

/-- So the two descriptions agree on every relocation of a section. -/
theorem known_all (h : Alone c β) {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {origin : Nat → (Nat × Nat) ⊕ Name}
    (p : Placed x l c origin) (pages : c.pages = true) (heads : c.headers = true) (slots : c.slots = true) (movable : c.movable = true)
    (plain : ∀ q ∈ l.kept, (x.at_ q).writes = true → (x.at_ q).merges = false ∧ (x.at_ q).frames = false)
    {i base : Nat} (mi : (i,base) ∈ c.present) (closed : ∀ r ∈ (c.data i).relocs, r.code ∈ [9,35,41,42,43] → c.writable base (c.data i).size = false) {from_ : Option Nat} {gap : Nat}
    (inputs : ∀ n < (c.data i).relocs.size, Case.follows (c.data i) n = false → ∃ t kind size, let r := (c.data i).relocs[n]!
      Written x c common c.program.atoms[i]!.file (c.data i) r t kind size ∧ Lowered x l β c base c.program.atoms[i]!.file (c.data i) from_ r t) :
    KnownAll x l β c base c.program.atoms[i]!.file (c.data i) from_ gap := by
  intro n lt free
  obtain ⟨t,kind,size,w,low⟩ := inputs n lt free
  have mr : (c.data i).relocs[n]! ∈ (c.data i).relocs := by rw [getElem!_pos _ n lt]; exact Array.getElem_mem lt
  have quiet : ∀ s, slotAt c base c.program.atoms[i]!.file (c.data i) (c.data i).relocs[n]! = some s → l.Quiet x s := fun s => p.quiet slots plain mi mr
  obtain ⟨width,widths,refer⟩ := w.refer
  refine ⟨t,kind,size,w.refers,w.sized,?_,?_,?_,?_,low.general,?_,low.descriptor,low.marker⟩
  · intro _ rule known
    rw [widths rule known]
    exact agrees h ad refer (fun which a at_ => table_edge h movable mi mr which at_) quiet (p.foreign plain)
  · by_cases which : (c.data i).relocs[n]!.code ∈ [9,41,42,43]
    · refine .inl ((w.code ?_).2 ?_) <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at which ⊢ <;> omega
    · exact .inr which
  · intro which
    exact h.closed (closed _ mr which)
  · intro thread
    obtain ⟨spots,ten,operand,_⟩ := w.thread thread
    exact thread_agrees h ad refer pages heads movable quiet spots ten operand thread
  · intro code
    exact ⟨low.module code,(w.thread (by rw [code]; rfl)).2.2.2 code⟩

end Short
