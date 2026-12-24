import ResolveNames
import LoopRounds
import Straight

/-! Bald numbers the names of a shard in the order of their first symbols. Two symbols get one number exactly if their names
have the same hash and length, and the numbers have no gaps. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_names
variable {S N : Type}

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- What Bald compares of a name: the confirming hash and the length. -/
abbrev Name := Std.U64 × Std.U32
/-- A file and a place in its list of symbols. -/
abbrev Spot := Nat × Nat

/-- The symbols: `span` gives the places of a file, `named` the names to number, and `got` the numbers so far. -/
structure Listed (inst : number.Symbols S) (span : Nat → Nat × Nat) (named : Spot → Option Name) (got : S → Spot → Option Nat)
    (inside : S → Nat → Prop) : Prop where
  enter : ∀ {s f r s'}, inst.enter s f = ok (r,s') → (r.1.val,r.2.val) = span f.val ∧ got s' = got s ∧ inside s' f.val
  identity : ∀ {s f a o}, inside s f → inst.identity s a = ok o → o = named (f,a.val)
  number : ∀ {s f a l s'}, inside s f → inst.number s a l = ok s' →
    inside s' f ∧ got s' = Function.update (got s) (f,a.val) (some l.val)

/-- The table: it finds a name, or adds it with the next number and counts it. -/
def Finds (inst : number.Numbers N) (table : N → Name → Option Nat) : Prop :=
  ∀ {n c l keyed added r n' added'}, inst.find_or_add n c l keyed added = ok (r,n',added') →
    (∃ k, table n (c,l) = some k ∧ r.val = k ∧ added' = added ∧ table n' = table n) ∨
    (table n (c,l) = none ∧ (keyed.val + added.val + 1 < 2^32 → r.val = keyed.val + added.val ∧ added'.val = added.val + 1 ∧
      table n' = Function.update (table n) (c,l) (some (keyed.val + added.val))))

/-- After the symbols `spots`, the table holds exactly their names, in this order, with consecutive numbers. -/
structure Counted (named : Spot → Option Name) (first next : Nat) (spots : List Spot) (table : Name → Option Nat) (got : Spot → Option Nat)
    (names : List Name) : Prop where
  once : names.Nodup
  numbers : ∀ x k, table x = some k ↔ ∃ i, names[i]? = some x ∧ k = first + i
  next : next = first + names.length
  seen : ∀ x ∈ names, ∃ p ∈ spots, named p = some x
  every : ∀ p ∈ spots, ∀ x, named p = some x → ∃ k, table x = some k ∧ got p = some k

variable {sym : number.Symbols S} {num : number.Numbers N} {span : Nat → Nat × Nat} {named : Spot → Option Name} {got : S → Spot → Option Nat}
  {inside : S → Nat → Prop} {table : N → Name → Option Nat} {keyed : Std.U32} {all : List Spot}

private theorem one (listed : Listed sym span named got inside) (finds : Finds num table)
    (few : ∀ names : List Name, names.Nodup → (∀ x ∈ names, ∃ p ∈ all, named p = some x) → keyed.val + names.length < 2^32)
    {s s' : S} {n n' : N} {f : Nat} {a : Std.Usize} {added added' : Std.U32} {spots names} (here : (f,a.val) ∈ all) (part : ∀ p ∈ spots, p ∈ all)
    (at_ : inside s f) (inv : Counted named keyed.val (keyed.val + added.val) spots (table n) (got s) names) (ran : number.number_name sym num s n a keyed added = ok (s',n',added')) :
    inside s' f ∧ ∃ names', Counted named keyed.val (keyed.val + added'.val) (spots ++ [(f,a.val)]) (table n') (got s') names' := by
  obtain ⟨o,ident,ran⟩ := bound ran
  have ident := listed.identity at_ ident
  cases o with
  | none =>
    cases same ran
    refine ⟨at_,names,inv.once,inv.numbers,inv.next,fun x m => ?_,fun p m x e => ?_⟩
    · obtain ⟨p,pm,e⟩ := inv.seen x m; exact ⟨p,by simp [pm],e⟩
    · rcases List.mem_append.mp m with m | m
      · exact inv.every p m x e
      · rw [List.mem_singleton.mp m,← ident] at e; cases e
  | some x =>
    obtain ⟨c,l⟩ := x
    obtain ⟨⟨r,n1,d⟩,found,ran⟩ := bound ran
    simp only [uncurry] at ran
    obtain ⟨s1,store,ran⟩ := bound ran
    obtain ⟨at1,wrote⟩ := listed.number at_ store
    -- A place that is numbered again gets the number of the same name.
    have every (t : Name → Option Nat) (own : t (c,l) = some r.val) (grows : ∀ x k, table n x = some k → t x = some k) :
        ∀ p ∈ spots ++ [(f,a.val)], ∀ x, named p = some x → ∃ k, t x = some k ∧ got s1 p = some k := by
      intro p m x e
      by_cases q : p = (f,a.val)
      · subst q; rw [← ident] at e; cases e
        exact ⟨_,own,by rw [wrote]; simp⟩
      · have m : p ∈ spots := by simpa [q] using m
        obtain ⟨k,has,g⟩ := inv.every p m x e
        exact ⟨k,grows _ _ has,by rw [wrote,Function.update_of_ne q]; exact g⟩
    cases same ran
    rcases finds found with ⟨k,has,is,count_,keeps⟩ | ⟨free,adding⟩
    · subst count_
      refine ⟨at1,names,inv.once,by rw [keeps]; exact inv.numbers,inv.next,fun x m => ?_,every _ (by rw [keeps,has,is]) (by rw [keeps]; exact fun _ _ h => h)⟩
      obtain ⟨p,pm,e⟩ := inv.seen x m; exact ⟨p,by simp [pm],e⟩
    · have new : (c,l) ∉ names := by
        intro m
        obtain ⟨i,lt,e⟩ := List.getElem_of_mem m
        have := (inv.numbers (c,l) (keyed.val+i)).mpr ⟨i,by rw [List.getElem?_eq_getElem lt,e],rfl⟩
        rw [free] at this; cases this
      have once : (names ++ [(c,l)]).Nodup := by
        rw [List.nodup_append]; exact ⟨inv.once,by simp,fun x m y m' => by rw [List.mem_singleton.mp m']; exact fun e => new (e ▸ m)⟩
      have seen : ∀ x ∈ names ++ [(c,l)], ∃ p ∈ spots ++ [(f,a.val)], named p = some x := by
        intro x m
        rcases List.mem_append.mp m with m | m
        · obtain ⟨p,pm,e⟩ := inv.seen x m; exact ⟨p,by simp [pm],e⟩
        · exact ⟨(f,a.val),by simp,by rw [List.mem_singleton.mp m,← ident]⟩
      have room := few _ once fun x m => by
        obtain ⟨p,pm,e⟩ := seen x m
        rcases List.mem_append.mp pm with pm | pm
        · exact ⟨p,part p pm,e⟩
        · exact ⟨p,by rw [List.mem_singleton.mp pm]; exact here,e⟩
      simp only [List.length_append,List.length_singleton] at room
      have count := inv.next
      obtain ⟨is,sum,adds⟩ := adding (by omega)
      refine ⟨at1,names ++ [(c,l)],once,fun x k => ?_,by rw [sum]; simp; omega,seen,every _ (by rw [adds]; simp [is]) fun x k h => ?_⟩
      · rw [adds]
        by_cases e : x = (c,l)
        · subst e
          simp only [Function.update_self,Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨names.length,by simp,count⟩
          · rintro ⟨i,at_i,rfl⟩
            rcases Nat.lt_trichotomy i names.length with lt | rfl | gt
            · rw [List.getElem?_append_left lt] at at_i
              exact absurd (List.mem_of_getElem? at_i) new
            · exact count
            · rw [List.getElem?_eq_none (by simp; omega)] at at_i; cases at_i
        · rw [Function.update_of_ne e,inv.numbers]
          constructor
          · rintro ⟨i,at_i,rfl⟩
            exact ⟨i,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_i).1]; exact at_i,rfl⟩
          · rintro ⟨i,at_i,rfl⟩
            rcases Nat.lt_trichotomy i names.length with lt | rfl | gt
            · exact ⟨i,by rwa [List.getElem?_append_left lt] at at_i,rfl⟩
            · simp at at_i; exact absurd at_i.symm e
            · rw [List.getElem?_eq_none (by simp; omega)] at at_i; cases at_i
      · rw [adds]
        by_cases e : x = (c,l)
        · subst e; rw [free] at h; cases h
        · rw [Function.update_of_ne e]; exact h

/-- The symbols of one file, and of the first files. -/
def row (span : Nat → Nat × Nat) (f : Nat) : List Spot := (List.range' (span f).1 ((span f).2 - (span f).1)).map fun a => (f,a)
def spots (span : Nat → Nat × Nat) (files : Nat) : List Spot := (List.range files).flatMap (row span)

private theorem inner (listed : Listed sym span named got inside) (finds : Finds num table)
    (few : ∀ names : List Name, names.Nodup → (∀ x ∈ names, ∃ p ∈ all, named p = some x) → keyed.val + names.length < 2^32) {f : Nat} (n : Nat) :
    ∀ {a b : Std.Usize} {s s' : S} {t t' : N} {added added' : Std.U32} {spots names}, b.val - a.val = n →
    (∀ i, a.val ≤ i → i < b.val → (f,i) ∈ all) → (∀ p ∈ spots, p ∈ all) → inside s f → Counted named keyed.val (keyed.val + added.val) spots (table t) (got s) names →
    number.number_names_loop0_loop0 sym num ⟨a,b⟩ s t keyed added = ok (s',t',added') →
    ∃ names', Counted named keyed.val (keyed.val + added'.val) (spots ++ (List.range' a.val n).map fun i => (f,i)) (table t') (got s') names' := by
  induction n with
  | zero =>
    intro a b s s' t t' added added' spots names left _ _ _ inv ran
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [number.number_names_loop0_loop0,LoopRounds.last (y := (s,t,added)) (by simp [number.number_names_loop0_loop0.body,done_])] at ran
    cases same ran; exact ⟨names,by simpa using inv⟩
  | succ n hyp =>
    intro a b s s' t t' added added' spots names left here part at_ inv ran
    obtain ⟨j,val,step⟩ := LoopRounds.number a b (by omega)
    rw [number.number_names_loop0_loop0,loop.eq_1] at ran
    simp only [number.number_names_loop0_loop0.body,step,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨⟨s1,t1,added1⟩,run,body⟩ := bound body
    simp only [uncurry] at body
    rw [← same body] at ran
    have spot := here a.val (Nat.le_refl _) (by omega)
    obtain ⟨at1,names1,inv1⟩ := one listed finds few spot part at_ inv run
    obtain ⟨names2,inv2⟩ := hyp (by omega) (fun i low high => here i (by omega) high) (fun p m => by
      rcases List.mem_append.mp m with m | m
      · exact part p m
      · rw [List.mem_singleton.mp m]; exact spot) at1 inv1 ran
    refine ⟨names2,?_⟩
    rw [List.range'_succ,← val,List.map_cons]
    simpa using inv2

private theorem outer (listed : Listed sym span named got inside) (finds : Finds num table)
    (few : ∀ names : List Name, names.Nodup → (∀ x ∈ names, ∃ p ∈ all, named p = some x) → keyed.val + names.length < 2^32) (n : Nat) :
    ∀ {a b : Std.Usize} {s s' : S} {t t' : N} {added added' : Std.U32} {spots names}, b.val - a.val = n →
    (∀ f, a.val ≤ f → f < b.val → ∀ p ∈ row span f, p ∈ all) → (∀ p ∈ spots, p ∈ all) → Counted named keyed.val (keyed.val + added.val) spots (table t) (got s) names →
    number.number_names_loop0 sym num ⟨a,b⟩ s t keyed added = ok (added',s',t') →
    ∃ names', Counted named keyed.val (keyed.val + added'.val) (spots ++ (List.range' a.val n).flatMap (row span)) (table t') (got s') names' := by
  induction n with
  | zero =>
    intro a b s s' t t' added added' spots names left _ _ inv ran
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [number.number_names_loop0,LoopRounds.last (y := (added,s,t)) (by simp [number.number_names_loop0.body,done_])] at ran
    cases same ran; exact ⟨names,by simpa using inv⟩
  | succ n hyp =>
    intro a b s s' t t' added added' spots names left here part inv ran
    obtain ⟨j,val,step⟩ := LoopRounds.number a b (by omega)
    rw [number.number_names_loop0,loop.eq_1] at ran
    simp only [number.number_names_loop0.body,step,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨⟨⟨x,y⟩,s1⟩,enter,body⟩ := bound body
    simp only [uncurry] at body
    obtain ⟨⟨s2,t2,added2⟩,run,body⟩ := bound body
    simp only [uncurry] at body
    rw [← same body] at ran
    obtain ⟨places,keeps,at1⟩ := listed.enter enter
    simp only at places
    have mine : ∀ p ∈ row span a.val, p ∈ all := here a.val (Nat.le_refl _) (by omega)
    have row_ : row span a.val = (List.range' x.val (y.val - x.val)).map fun i => (a.val,i) := by rw [row,← places]
    obtain ⟨names1,inv1⟩ := inner listed finds few _ rfl (fun i low high => mine _ (by
      rw [row_]; exact List.mem_map.mpr ⟨i,by simp [List.mem_range'_1]; omega,rfl⟩)) part at1 (by rw [keeps]; exact inv) run
    rw [← row_] at inv1
    obtain ⟨names2,inv2⟩ := hyp (by omega) (fun f low high => here f (by omega) high) (fun p m => by
      rcases List.mem_append.mp m with m | m
      · exact part p m
      · exact mine p m) inv1 ran
    refine ⟨names2,?_⟩
    rw [List.range'_succ,← val,List.flatMap_cons]
    simpa using inv2

/-- Every name of the shard without a key has one number. They follow the `keyed` ones without gaps, in the order of the first
symbols. Each symbol has the number of its name. `few` says that the numbers fit in 32 bits, which Bald checks. -/
theorem numbered (listed : Listed sym span named got inside) (finds : Finds num table) {files : Std.Usize} {added : Std.U32}
    (few : ∀ names : List Name, names.Nodup → (∀ x ∈ names, ∃ p ∈ spots span files.val, named p = some x) → keyed.val + names.length < 2^32)
    {s s' : S} {t t' : N} (empty : ∀ x, table t x = none) (ran : number.number_names sym num s t files keyed = ok (added,s',t')) :
    ∃ names, Counted named keyed.val (keyed.val + added.val) (spots span files.val) (table t') (got s') names := by
  have zero : Counted named keyed.val (keyed.val + (0#u32 : Std.U32).val) [] (table t) (got s) [] :=
    ⟨List.nodup_nil,fun x k => by simp [empty x],by simp,by simp,by simp⟩
  have inside_ : ∀ f, (0#usize : Std.Usize).val ≤ f → f < files.val → ∀ p ∈ row span f, p ∈ spots span files.val := fun f _ high p m =>
    List.mem_flatMap.mpr ⟨f,List.mem_range.mpr high,m⟩
  obtain ⟨names,inv⟩ := outer listed finds few files.val (by simp) inside_ (by simp) zero ran
  exact ⟨names,by simpa [spots,List.range_eq_range'] using inv⟩

#print axioms numbered

/-- So two symbols have one number exactly if their names have the same hash and length. -/
theorem Counted.same_number {first next : Nat} {ps : List Spot} {t : Name → Option Nat} {g : Spot → Option Nat} {names}
    (h : Counted named first next ps t g names) {p q : Spot} {x y : Name} (hp : p ∈ ps) (hq : q ∈ ps) (nx : named p = some x) (ny : named q = some y) :
    g p = g q ↔ x = y := by
  obtain ⟨j,tx,gx⟩ := h.every p hp x nx
  obtain ⟨k,ty,gy⟩ := h.every q hq y ny
  rw [gx,gy,Option.some.injEq]
  constructor
  · rintro rfl
    obtain ⟨a,ax,ka⟩ := (h.numbers _ _).mp tx
    obtain ⟨b,bx,kb⟩ := (h.numbers _ _).mp ty
    have : a = b := by omega
    subst this; rw [ax] at bx; exact Option.some.inj bx
  · rintro rfl; rw [tx] at ty; exact Option.some.inj ty

#print axioms Counted.same_number


/-! ## All shards -/

/-- The numbers that the symbols of one shard have. `keyed` names have a key, and their numbers come first. The rest are `Counted`. -/
structure Split {α : Type} (called : Spot → Option α) (keyed : α → Prop) (first size : Nat) (got : Spot → Option Nat) : Prop where
  low : ∀ {p x n}, called p = some x → got p = some n → (n < first ↔ keyed x)
  within : ∀ {p n}, got p = some n → n < size
  keys : ∀ {p q x y n m}, called p = some x → called q = some y → keyed x → keyed y → got p = some n → got q = some m → (n = m ↔ x = y)
  rest : ∀ {p q x y n m}, called p = some x → called q = some y → ¬ keyed x → ¬ keyed y → got p = some n → got q = some m → (n = m ↔ x = y)

theorem Split.same_number {α : Type} {called : Spot → Option α} {keyed : α → Prop} {first size : Nat} {got : Spot → Option Nat}
    (h : Split called keyed first size got) {p q x y n m} (px : called p = some x) (qy : called q = some y) (pn : got p = some n) (qm : got q = some m) :
    n = m ↔ x = y := by
  have a := h.low px pn
  have b := h.low qy qm
  by_cases kx : keyed x <;> by_cases ky : keyed y
  · exact h.keys px qy kx ky pn qm
  · constructor
    · intro e; subst e; exact absurd (b.mp (a.mpr kx)) ky
    · intro e; subst e; exact absurd kx ky
  · constructor
    · intro e; subst e; exact absurd (a.mp (b.mpr ky)) kx
    · intro e; subst e; exact absurd ky kx
  · exact h.rest px qy kx ky pn qm

/-- What `numbered` proves and the numbers of the names with a key ([a model](LinkKeyRebase.lean)) together. -/
theorem Counted.split {called : Spot → Option Name} {keyed : Name → Prop} [DecidablePred keyed] {first next : Nat} {ps : List Spot}
    {t : Name → Option Nat} {g : Spot → Option Nat} {names}
    (h : Counted (fun p => (called p).filter fun x => !decide (keyed x)) first next ps t g names) (filled : ∀ p n, g p = some n → p ∈ ps ∧ (called p).isSome)
    (keys : ∀ {p x n}, called p = some x → keyed x → g p = some n → n < first)
    (alike : ∀ {p q x y n m}, called p = some x → called q = some y → keyed x → keyed y → g p = some n → g q = some m → (n = m ↔ x = y)) :
    Split called keyed first next g := by
  have high : ∀ {p x n}, called p = some x → ¬ keyed x → g p = some n → first ≤ n ∧ n < next := by
    intro p x n e no got
    obtain ⟨k,at_,is⟩ := h.every p (filled p n got).1 x (by simp [e,no])
    obtain ⟨i,mem,eq⟩ := (h.numbers x k).mp at_
    have := (List.getElem?_eq_some_iff.mp mem).1
    have := h.next
    rw [got] at is; cases is; omega
  have low : ∀ {p x n}, called p = some x → g p = some n → (n < first ↔ keyed x) := by
    intro p x n e got
    refine ⟨fun lt => ?_,fun k => keys e k got⟩
    by_contra no
    have := (high e no got).1; omega
  refine ⟨low,fun {p n} got => ?_,alike,fun {p q x y n m} e f kx ky gp gq => ?_⟩
  · obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp (filled p n got).2
    by_cases k : keyed x
    · have := keys e k got; have := h.next; omega
    · exact (high e k got).2
  · have one := h.same_number (x := x) (y := y) (filled p n gp).1 (filled q m gq).1 (by simp [e,kx]) (by simp [f,ky])
    rwa [gp,gq,Option.some.injEq] at one

#print axioms Counted.split

/-- Every shard has numbers of its own behind its base (`separate` in LinkKeyBases.lean), and a name has one shard. So two
symbols anywhere in the link have one global exactly if they have one name. -/
theorem one_global {α : Type} {called : Spot → Option α} {keyed : α → Prop} {shard : α → Nat} {base first size : Nat → Nat}
    {got : Nat → Spot → Option Nat} (apart : ∀ s t, s < t → base s + size s ≤ base t)
    (split : ∀ s, Split (fun p => (called p).filter fun x => shard x == s) keyed (first s) (size s) (got s))
    {p q x y n m} (px : called p = some x) (qy : called q = some y) (pn : got (shard x) p = some n) (qm : got (shard y) q = some m) :
    base (shard x) + n = base (shard y) + m ↔ x = y := by
  have wn := (split _).within pn
  have wm := (split _).within qm
  constructor
  · intro e
    rcases Nat.lt_trichotomy (shard x) (shard y) with lt | eq | gt
    · have := apart _ _ lt; omega
    · rw [← eq] at e qm
      exact ((split (shard x)).same_number (by simp [px]) (by simp [qy,eq]) pn qm).mp (by omega)
    · have := apart _ _ gt; omega
  · rintro rfl
    rw [((split (shard x)).same_number (x := x) (y := x) (by simp [px]) (by simp [qy]) pn qm).mpr rfl]

#print axioms one_global

end bald_resolve_names
