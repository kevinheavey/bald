import SymbolWanted

/-! The loop over all symbols of a shard. Each name's global takes exactly the
steps of the symbols with that name, in the order of the walk. The loop is
generic, so this holds for every table that keeps the laws below. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_walk
open bald_input_types (ObjectFile InputSymbolId)
open bald_resolve_types (Global)
set_option maxRecDepth 4096
variable {σ : Type} [Foreign σ] {T R : Type}

/-- What a table holds: where the symbols of each file are, the symbol at each
place, and which files have sections that the linker leaves out. -/
structure Contents where
  span : Nat → Nat × Nat
  at_ : Nat → Nat → Occurrence
  leaves : Nat → Bool

/-- A place in the list of symbols: file and position. -/
abbrev Place := Nat × Nat

/-- The laws of a table. `shows` gives the global of each name that had a
visit. `Inv` relates the table to the file that the walk is in and to the places
that it has taken, since a symbol can be numbered only once. `Does p g g'` is what else the visit of place `p` does to the global,
from `g` to `g'`, if a theorem about `resolve_symbol` says it (`Steady`). -/
structure LawfulFor (Does : Place → Global (σ := σ) → Global (σ := σ) → Prop) (inst : Table (σ := σ) T) (on : Contents)
    (shows : T → Nat → Option (Global (σ := σ))) (Inv : T → Option Nat → List Place → Prop) : Prop where
  enter : ∀ t cur done f r t', Inv t cur done → inst.enter t f = ok (r,t') →
    (r.1.val,r.2.val) = on.span f.val ∧ shows t' = shows t ∧ Inv t' (some f.val) done
  excludes : ∀ t done f b, Inv t (some f.val) done → inst.excludes t f = ok b → b = on.leaves f.val
  number : ∀ t done f a o t', Inv t (some f.val) done → (f.val,a.val) ∉ done → inst.number t f a = ok (o,t') →
    o = on.at_ f.val a.val ∧ o.symbol.val < 2^32 ∧ shows t' = shows t ∧ Inv t' (some f.val) (done ++ [(f.val,a.val)])
  /-- The first visit of a name makes a global that nothing defines. A visit leaves the name of the global alone. -/
  global : ∀ t done f a g back, Inv t (some f.val) done → (f.val,a.val) ∈ done → inst.global t f a (on.at_ f.val a.val).id = ok (g,back) →
    let n := (show Std.U32 from (on.at_ f.val a.val).id).val
    (shows t n = some g ∨ shows t n = none ∧ Holds g start) ∧
    ∀ g' : Global (σ := σ), g'.name = g.name → Does (f.val,a.val) g g' → Inv (back g') (some f.val) done ∧ shows (back g') = Function.update (shows t) n (some g')

/-- The laws of a table that needs to know only that the name stays. -/
abbrev Lawful (inst : Table (σ := σ) T) (on : Contents) (shows : T → Nat → Option (Global (σ := σ)))
    (Inv : T → Option Nat → List Place → Prop) : Prop := LawfulFor (fun _ _ _ => True) inst on shows Inv

/-- The reports of a walk: the number of the name for each second definition. -/
inductive Heard (inst : Report (σ := σ) R) : R → List Nat → R → Prop
  | nil {r} : Heard inst r [] r
  | snoc {r r' r'' ids g f s c} (id : Nat) : Heard inst r ids r' → inst.report r' g f s c = ok r'' → Heard inst r (ids ++ [id]) r''

/-- The sections that a file lost to other COMDAT groups. -/
def maskOf (inputs : Inputs (σ := σ)) (f : Nat) : Option (Slice Bool) :=
  match inputs.discarded.val[f]? with
  | some (some v) => some (alloc.vec.Vec.deref v)
  | _ => none

/-- The symbol at a place, as the steps see it. -/
def row (inputs : Inputs (σ := σ)) (on : Contents) (p : Place) : Option (Visit σ) := do
  let f ← inputs.files.val[p.1]?
  let i := (on.at_ p.1 p.2).symbol.val
  let x ← f.symbols.val[i]?
  some ⟨⟨(⟨BitVec.ofNat 32 p.1⟩ : Std.U32),(⟨BitVec.ofNat 32 i⟩ : Std.U32)⟩,f,x,lost f (maskOf inputs p.1) (on.leaves p.1) i⟩

/-- `resolve_symbol` does this to the global of each symbol. -/
def Steady (Does : Place → Global (σ := σ) → Global (σ := σ) → Prop) (inputs : Inputs (σ := σ)) (on : Contents) : Prop :=
  ∀ (f a : Std.Usize) (file : ObjectFile (σ := σ)) (g : Global (σ := σ)) (s : Slice Std.U32) (notes : ShardNotes) out,
    inputs.files.val[f.val]? = some file → (∃ c, Holds g c) →
      resolve_symbol inputs.files inputs.policy (f,file) (on.at_ f.val a.val).symbol (maskOf inputs f.val) (on.leaves f.val)
        (on.at_ f.val a.val).wrapped g (on.at_ f.val a.val).id s notes = ok out → Does (f.val,a.val) g out.2.1

/-- The number of the name at a place. -/
def nameAt (on : Contents) (p : Place) : Nat := (show Std.U32 from (on.at_ p.1 p.2).id).val

/-- The symbols of one name among these places. -/
def symbolsOf (inputs : Inputs (σ := σ)) (on : Contents) (done : List Place) (n : Nat) : List (Visit σ) :=
  (done.filter fun p => nameAt on p == n).filterMap (row inputs on)

/-- The places of a file from `lo` on. -/
def spots (f lo hi : Nat) : List Place := (List.range' lo (hi-lo)).map (f,·)

/-- All places of the first files, in the order of a walk. -/
def places (on : Contents) (files : Nat) : List Place :=
  (List.range files).flatMap fun f => spots f (on.span f).1 (on.span f).2

/-- A GNU unique definition. -/
def Visit.unique (o : Visit σ) : Bool := o.strong && o.sym.st_info.val / 16 == 10

/-- The file needs the name from another one. -/
def Visit.wants (o : Visit σ) : Prop := o.sym.st_shndx.val = 0 ∧ o.sym.st_info.val / 16 ≠ 2

/-- LLD picks the first of the weak and the GNU unique definitions of a name. Here a unique definition counts as a strong one, so
no weak definition can have its name, and --allow-multiple-definition is left out for it. -/
def Plain (inputs : Inputs (σ := σ)) (on : Contents) : Prop :=
  inputs.policy.lld_duplicates = true → ∀ n, ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) n, o.unique = true →
    inputs.policy.allow_multiple_def = false ∧ ∀ p ∈ symbolsOf inputs on (places on inputs.files.val.length) n, p.weak = false

/-- After these places every global is what the steps of its symbols make of it.
A second strong definition is reported unless --allow-multiple-definition was given. A name that a file needs has a strong reference. -/
def Settles (inputs : Inputs (σ := σ)) (on : Contents) (shown : Nat → Option (Global (σ := σ))) (done : List Place)
    (ids : List Nat) (n : Nat) : Prop :=
  ((∀ p ∈ done, nameAt on p ≠ n) ∧ shown n = none ∧ n ∉ ids) ∨
    ∃ g c clash, shown n = some g ∧ Holds g c ∧ Steps inputs.files inputs.policy.allow_multiple_def (symbolsOf inputs on done n) c clash ∧
      ((clash && !inputs.policy.allow_multiple_def) = true ↔ n ∈ ids) ∧
      (g.unique = 1#u8 → inputs.policy.lld_duplicates = true ∧ ∃ o ∈ symbolsOf inputs on done n, o.unique = true) ∧
      ∀ o ∈ symbolsOf inputs on done n, o.wants → g.strong ≠ 0#u32

/-- A table makes this global for the name at a place that it has not met before. -/
def Made (inst : Table (σ := σ) T) (on : Contents) (shows : T → Nat → Option (Global (σ := σ))) (Inv : T → Option Nat → List Place → Prop)
    (p : Place) (g : Global (σ := σ)) : Prop :=
  ∃ t f a back done, Inv t (some f.val) done ∧ p = (f.val,a.val) ∧ inst.global t f a (on.at_ f.val a.val).id = ok (g,back) ∧ shows t (nameAt on p) = none

/-- How the global of one name came about: at each symbol with the name, `Does` relates what it was before to what it became. For what
the visits do to a field that `Settles` does not mention, `Does` says it for one visit, and an induction for all. -/
inductive Trail (inst : Table (σ := σ) T) (inputs : Inputs (σ := σ)) (on : Contents) (shows : T → Nat → Option (Global (σ := σ)))
    (Inv : T → Option Nat → List Place → Prop) (Does : Place → Global (σ := σ) → Global (σ := σ) → Prop) (n : Nat) : List Place → Option (Global (σ := σ)) → Prop
  | nil : Trail inst inputs on shows Inv Does n [] none
  | other {done p g} : Trail inst inputs on shows Inv Does n done g → nameAt on p ≠ n → Trail inst inputs on shows Inv Does n (done ++ [p]) g
  | visit {done p old g g' c clash} : Trail inst inputs on shows Inv Does n done old → nameAt on p = n →
      (old = some g ∨ old = none ∧ Made inst on shows Inv p g) → Holds g c →
      Steps inputs.files inputs.policy.allow_multiple_def (symbolsOf inputs on done n) c clash →
      (g.unique = 1#u8 → inputs.policy.lld_duplicates = true) → (row inputs on p).isSome → Does p g g' →
      Trail inst inputs on shows Inv Does n (done ++ [p]) (some g')

/-- What the induction over the walk keeps true of one name. -/
private def Good (inst : Table (σ := σ) T) (inputs : Inputs (σ := σ)) (on : Contents) (shows : T → Nat → Option (Global (σ := σ)))
    (Inv : T → Option Nat → List Place → Prop) (Does : Place → Global (σ := σ) → Global (σ := σ) → Prop) (shown : Nat → Option (Global (σ := σ))) (done : List Place)
    (ids : List Nat) (n : Nat) : Prop :=
  Settles inputs on shown done ids n ∧ Trail inst inputs on shows Inv Does n done (shown n)

private theorem walk_bound {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem walk_same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem walk_indexed {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  by_cases inside : i.val < s.val.length
  · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec s i inside)
    rw [walk_same (h.symm.trans run),is]
    exact List.getElem?_eq_getElem inside
  · simp [Slice.index_usize,inside] at h

private theorem allot_valid {c : Choice} (v : Valid c) (s a : Std.U64) : Valid (allot c s a) := by
  unfold allot
  split
  · exact v
  · exact ⟨by simp,fun _ => ⟨_,_,rfl⟩⟩
  · exact v
  · exact ⟨by simp,fun _ => ⟨_,_,rfl⟩⟩

private theorem define_valid {c : Choice} (v : Valid c) (s : InputSymbolId) (w e m : Bool) : Valid (define c s w e m).1 := by
  unfold define
  split
  · cases w <;> exact ⟨by simp,by simp⟩
  · cases w <;> cases e <;> first | exact v | exact ⟨by simp,by simp⟩
  · cases w <;> first | exact v | exact ⟨by simp,by simp⟩
  · cases w <;> cases e <;> cases m <;> first | exact v | exact ⟨by simp,by simp⟩

private theorem steps_valid {files : Slice (ObjectFile (σ := σ))} {os : List (Visit σ)} {c : Choice} {many clash : Bool}
    (h : Steps files many os c clash) : Valid c := by
  induction h with
  | nil => exact ⟨by simp [start],by simp [start]⟩
  | snoc _ step ih =>
    cases step with
    | keep => exact ih
    | tentative => exact allot_valid ih _ _
    | definition => exact define_valid ih _ _ _ _

private theorem steps_weak {files : Slice (ObjectFile (σ := σ))} {os : List (Visit σ)} {c : Choice} {many clash : Bool}
    (h : Steps files many os c clash) (r : c.rank = 1) : ∃ o ∈ os, o.weak = true := by
  induction h with
  | nil => simp [start] at r
  | @snoc os o c next hit clash _ step ih =>
    have older (r : c.rank = 1) : ∃ x ∈ os ++ [o], x.weak = true := by
      obtain ⟨x,m,w⟩ := ih r
      exact ⟨x,List.mem_append_left _ m,w⟩
    cases step with
    | keep => exact older r
    | tentative =>
      unfold allot at r
      split at r <;> first | exact older r | simp at r
    | definition present plain live =>
      by_cases w : o.sym.st_info.val / 16 = 2
      · exact ⟨o,by simp,by simp [Visit.weak,Visit.live,present,plain,live,w]⟩
      · have flag : (o.sym.st_info.val / 16 == 2) = false := by simp [w]
        rw [flag] at r
        unfold define at r
        split at r
        · simp at r
        · simp at r
        · simp at r
        · split at r
          · simp at r
          · exact older r

/-- Places that belong to the walk. -/
private def Among (inputs : Inputs (σ := σ)) (on : Contents) (done : List Place) : Prop :=
  ∀ p ∈ done, p ∈ places on inputs.files.val.length

private theorem Among.symbols {inputs : Inputs (σ := σ)} {on : Contents} {done : List Place} (h : Among inputs on done) {n : Nat} {o : Visit σ}
    (m : o ∈ symbolsOf inputs on done n) : o ∈ symbolsOf inputs on (places on inputs.files.val.length) n := by
  obtain ⟨p,m,made⟩ := List.mem_filterMap.mp m
  obtain ⟨m,named⟩ := List.mem_filter.mp m
  exact List.mem_filterMap.mpr ⟨p,List.mem_filter.mpr ⟨h p m,named⟩,made⟩

private theorem small (n : Nat) (h : n < 2^32) : (⟨BitVec.ofNat 32 n⟩ : Std.U32).val = n := by
  change (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- One symbol. -/
private theorem visit_exact {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {on : Contents}
    {shows : T → Nat → Option (Global (σ := σ))} {Inv : T → Option Nat → List Place → Prop} {Does : Place → Global (σ := σ) → Global (σ := σ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) {inputs : Inputs (σ := σ)} (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    {f a : Std.Usize} {file : ObjectFile (σ := σ)} (readf : inputs.files.val[f.val]? = some file)
    {excludes : Bool} (leaves : excludes = on.leaves f.val) {t : T} {done : List Place}
    (inv : Inv t (some f.val) done) (new : (f.val,a.val) ∉ done) (among : Among inputs on (done ++ [(f.val,a.val)])) {ids : List Nat} (good : ∀ n, Good inst inputs on shows Inv Does (shows t) done ids n)
    {s : Slice Std.U32} {notes : ShardNotes} {r0 r : R} (heard : Heard hears r0 ids r)
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : visit inst hears inputs (f,file) a (maskOf inputs f.val,excludes) t s notes r = ok out) :
    ∃ ids', Inv out.1 (some f.val) (done ++ [(f.val,a.val)]) ∧ (∀ n, Good inst inputs on shows Inv Does (shows out.1) (done ++ [(f.val,a.val)]) ids' n) ∧
      Heard hears r0 ids' out.2.2.2 := by
  obtain ⟨⟨o,t1⟩,num,ran⟩ := walk_bound ran
  obtain ⟨⟨g,back⟩,glob,ran⟩ := walk_bound ran
  obtain ⟨⟨hit,g1,s1,notes1⟩,step,ran⟩ := walk_bound ran
  obtain ⟨is,narrow,shown,inv1⟩ := laws.number _ _ _ _ _ _ inv new num
  rw [is] at glob
  obtain ⟨start_,after⟩ := laws.global _ _ _ _ _ _ inv1 (by simp) glob
  rw [← is] at start_ after
  rw [shown] at start_ after
  have here : f.val < 2^32 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp readf).1 few
  obtain ⟨id,idv⟩ : ∃ id, id = (show Std.U32 from o.id).val := ⟨_,rfl⟩
  rw [← idv] at start_ after
  have named : nameAt on (f.val,a.val) = id := by rw [nameAt,← is,idv]
  -- What the global was before this symbol.
  have before : ∃ c clash, Holds g c ∧ Steps inputs.files inputs.policy.allow_multiple_def (symbolsOf inputs on done id) c clash ∧ 
      ((clash && !inputs.policy.allow_multiple_def) = true ↔ id ∈ ids) ∧
      (g.unique = 1#u8 → inputs.policy.lld_duplicates = true ∧ ∃ o ∈ symbolsOf inputs on done id, o.unique = true) ∧
      ∀ o ∈ symbolsOf inputs on done id, o.wants → g.strong ≠ 0#u32 := by
    rcases (good id).1 with ⟨none_,empty,quiet⟩ | ⟨g',c,clash,has,h,walk,report,marks,wants⟩
    · have nobody : symbolsOf inputs on done id = [] := by
        rw [symbolsOf,List.filter_eq_nil_iff.mpr (fun p m => by simpa using none_ p m)]; rfl
      refine ⟨start,false,?_,?_,by simp [quiet],?_,by rw [nobody]; simp⟩
      · rcases start_ with some_ | ⟨_,fresh⟩
        · rw [empty] at some_; cases some_
        · exact fresh
      · rw [nobody]; exact .nil
      · rcases start_ with some_ | ⟨_,fresh⟩
        · rw [empty] at some_; cases some_
        · intro u
          rcases fresh.2 with ⟨_,none_⟩ | ⟨r,_⟩
          · rw [none_] at u; cases u
          · simp [start] at r
    · rcases start_ with some_ | ⟨none_,_⟩
      · rw [has] at some_; cases some_; exact ⟨c,clash,h,walk,report,marks,wants⟩
      · rw [has] at none_; cases none_
  obtain ⟨c,clash,holds,walk,report,marks,wants⟩ := before
  have seen {x : bald_elf_abi.Sym} (readx : file.symbols.val[o.symbol.val]? = some x) :
      row inputs on (f.val,a.val) = some ⟨⟨(⟨BitVec.ofNat 32 f.val⟩ : Std.U32),(⟨BitVec.ofNat 32 o.symbol.val⟩ : Std.U32)⟩,
        file,x,lost file (maskOf inputs f.val) excludes o.symbol.val⟩ := by
    simp only [row,readf,← is,readx,Option.bind_eq_bind,Option.bind_some,leaves]
  have grown {x : bald_elf_abi.Sym} (readx : file.symbols.val[o.symbol.val]? = some x) :
      symbolsOf inputs on (done ++ [(f.val,a.val)]) id = symbolsOf inputs on done id ++ [⟨⟨(⟨BitVec.ofNat 32 f.val⟩ : Std.U32),
        (⟨BitVec.ofNat 32 o.symbol.val⟩ : Std.U32)⟩,file,x,lost file (maskOf inputs f.val) excludes o.symbol.val⟩] := by
    simp [symbolsOf,List.filter_append,named,seen readx]
  -- A unique definition and a weak one do not meet.
  have alone : ∀ x, file.symbols.val[o.symbol.val]? = some x → Counts x (lost file (maskOf inputs f.val) excludes o.symbol.val) →
      Alone inputs.policy g c (x.st_info.val / 16) := by
    intro x readx ⟨present,ordinary,live⟩
    have all := grown readx
    have old {y} (m : y ∈ symbolsOf inputs on done id) : y ∈ symbolsOf inputs on (done ++ [(f.val,a.val)]) id := by
      rw [all]; exact List.mem_append_left _ m
    have last := among.symbols (by rw [all]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
    refine ⟨fun l ten => ?_,fun u => ?_⟩
    · obtain ⟨one,soft⟩ := plain l _ _ last (by simp [Visit.unique,Visit.strong,Visit.live,present,ordinary,live,ten])
      refine ⟨one,fun r => ?_⟩
      obtain ⟨y,m,w⟩ := steps_weak walk r
      rw [soft y (among.symbols (old m))] at w; cases w
    · obtain ⟨l,y,m,u⟩ := marks u
      obtain ⟨one,soft⟩ := plain l _ _ (among.symbols (old m)) u
      refine ⟨l,one,fun two => ?_⟩
      have := soft _ last
      simp [Visit.weak,Visit.live,present,ordinary,live,two] at this
  obtain ⟨x,next,second,readx,⟨holds',keeps,since⟩,taken,told_⟩ := step_exact inputs.files f o.symbol file (maskOf inputs f.val) excludes o.wrapped g c holds
    (steps_valid walk) inputs.policy
    alone ⟨here,narrow⟩ o.id s notes _ step
  have grown := grown readx
  have more : Steps inputs.files inputs.policy.allow_multiple_def (symbolsOf inputs on (done ++ [(f.val,a.val)]) id) next (clash || second) := by
    rw [grown]
    refine .snoc walk ?_
    change Step inputs.files _ (⟨BitVec.ofNat 32 f.val⟩ : Std.U32).val file x _ (⟨BitVec.ofNat 32 o.symbol.val⟩ : Std.U32).val c next _
    rw [small _ here,small _ narrow]
    exact taken
  have related : Does (f.val,a.val) g g1 := by
    rw [is] at step
    exact steady f a file g s notes _ readf ⟨c,holds⟩ (leaves ▸ step)
  have marks' : g1.unique = 1#u8 → inputs.policy.lld_duplicates = true ∧ ∃ o ∈ symbolsOf inputs on (done ++ [(f.val,a.val)]) id, o.unique = true := by
    intro u
    rw [grown]
    rcases since u with u | ⟨l,ten,present,ordinary,live⟩
    · obtain ⟨l,y,m,u⟩ := marks u
      exact ⟨l,y,List.mem_append_left _ m,u⟩
    · exact ⟨l,_,List.mem_append_right _ (List.mem_singleton.mpr rfl),by simp [Visit.unique,Visit.strong,Visit.live,present,ordinary,live,ten]⟩
  have wants' : ∀ o ∈ symbolsOf inputs on (done ++ [(f.val,a.val)]) id, o.wants → g1.strong ≠ 0#u32 := by
    obtain ⟨y,at_,on_,new_⟩ := symbol_needs step
    obtain rfl := Option.some.inj (readx.symm.trans at_)
    intro v m need
    rw [grown] at m
    rcases List.mem_append.mp m with m | m
    · exact on_ (wants v m need)
    · obtain rfl := List.mem_singleton.mp m; exact new_ need.1 need.2
  have finish (ids' : List Nat) (mine : ((clash || second) && !inputs.policy.allow_multiple_def) = true ↔ id ∈ ids') (others : ∀ n, n ≠ id → (n ∈ ids' ↔ n ∈ ids)) :
      ∀ n, Settles inputs on (shows (back g1)) (done ++ [(f.val,a.val)]) ids' n := by
    intro n
    rw [(after g1 keeps related).2]
    by_cases e : n = id
    · subst e
      exact .inr ⟨g1,next,_,by simp,holds',more,mine,marks',wants'⟩
    · have still : symbolsOf inputs on (done ++ [(f.val,a.val)]) n = symbolsOf inputs on done n := by
        have : ¬ id = n := fun h => e h.symm
        simp [symbolsOf,List.filter_append,named,this]
      rcases (good n).1 with ⟨none_,empty,quiet⟩ | ⟨g',c',clash',has,h,walk',report',old⟩
      · refine .inl ⟨?_,by simpa [Function.update_of_ne e] using empty,by rwa [others n e]⟩
        intro p m
        rcases List.mem_append.mp m with m | m
        · exact none_ p m
        · rw [List.mem_singleton.mp m,named]; exact fun h => e h.symm
      · exact .inr ⟨g',c',clash',by simpa [Function.update_of_ne e] using has,h,by rw [still]; exact walk',
          by rw [others n e]; exact report',by rw [still]; exact old⟩
  have finish (ids' : List Nat) (mine : ((clash || second) && !inputs.policy.allow_multiple_def) = true ↔ id ∈ ids') (others : ∀ n, n ≠ id → (n ∈ ids' ↔ n ∈ ids)) :
      ∀ n, Good inst inputs on shows Inv Does (shows (back g1)) (done ++ [(f.val,a.val)]) ids' n := by
    intro n
    refine ⟨finish ids' mine others n,?_⟩
    rw [(after g1 keeps related).2]
    by_cases e : n = id
    · subst e
      rw [Function.update_self]
      refine .visit (good n).2 named (start_.imp id fun h => ⟨h.1,t1,f,a,back,_,inv1,rfl,glob,?_⟩) holds walk
        (fun u => (marks u).1) (by rw [seen readx]; rfl) related
      rw [shown,named]; exact h.1
    · rw [Function.update_of_ne e]
      exact .other (good n).2 (by rw [named]; exact fun h => e h.symm)
  cases hit with
  | none =>
    have ran := walk_same ran
    subst ran
    exact ⟨ids,(after g1 keeps related).1,finish ids (by
      rw [Bool.and_or_distrib_right,← told_]; simpa using report) (fun _ _ => Iff.rfl),heard⟩
  | some collision =>
    obtain ⟨r',told,ran⟩ := walk_bound ran
    have ran := walk_same ran
    subst ran
    exact ⟨ids ++ [id],(after g1 keeps related).1,finish _ (by
      rw [Bool.and_or_distrib_right,← told_]; simp) (fun n e => by simp [e]),.snoc id heard told⟩

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private abbrev symbols_loop (inst : Table (σ := σ) T) (hears : Report (σ := σ) R) (inputs : Inputs (σ := σ)) (f : Std.Usize)
    (file : ObjectFile (σ := σ)) (iter : core.ops.range.Range Std.Usize) (t : T) (s : Slice Std.U32) (notes : ShardNotes)
    (r : R) (mask : Option (Slice Bool)) (excludes : Bool) :=
  walk_file_loop inst hears inputs iter inputs.policy f t s notes r
    file.name file.cache_record file.data file.e_machine file.elf32 file.big_endian file.e_flags file.origin
    file.name_flags file.section_features file.common_storage file.has_deplibs file.attributes_section
    file.sections file.shstrtab file.symbols file.strtab file.shndx_ext file.first_global file.local_frames file.relas
    file.lazy_relas file.storage file.alloc_rela_count file.comdat_groups file.comdat_order
    file.comdat_offsets file.comdat_bytes file.gsym_meta file.sec_name_lens file.sec_class file.copied_bytes
    file.section_sizes file.merge_bytes file.versioned_globals file.symbol_features file.has_merge_symbol
    file.may_have_link_order file.unknown_alloc_type file.nonalloc_relocations file.link_order_sections
    file.version_codes file.place_hints file.decompressed
    mask excludes

private theorem spots_step {f lo hi : Nat} (h : lo < hi) : spots f lo hi = (f,lo) :: spots f (lo+1) hi := by
  unfold spots
  rw [show hi - lo = (hi - (lo+1)) + 1 by omega,List.range'_succ]
  rfl

private theorem spots_none {f lo hi : Nat} (h : ¬ lo < hi) : spots f lo hi = [] := by
  unfold spots
  rw [show hi - lo = 0 by omega]; rfl

variable {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {on : Contents}
  {shows : T → Nat → Option (Global (σ := σ))} {Inv : T → Option Nat → List Place → Prop} {inputs : Inputs (σ := σ)}
  {Does : Place → Global (σ := σ) → Global (σ := σ) → Prop}

private theorem file_loop (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    {f : Std.Usize} {file : ObjectFile (σ := σ)} (readf : inputs.files.val[f.val]? = some file)
    {excludes : Bool} (leaves : excludes = on.leaves f.val) (n : Nat) {lo hi : Std.Usize}
    (left : hi.val - lo.val = n) {t : T} {done : List Place} (inv : Inv t (some f.val) done)
    (new : ∀ p ∈ done, p.1 < f.val ∨ p.1 = f.val ∧ p.2 < lo.val)
    (among : Among inputs on (done ++ spots f.val lo.val hi.val)) {ids : List Nat}
    (good : ∀ n, Good inst inputs on shows Inv Does (shows t) done ids n) {s : Slice Std.U32} {notes : ShardNotes} {r0 r : R}
    (heard : Heard hears r0 ids r) {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : symbols_loop inst hears inputs f file ⟨lo,hi⟩ t s notes r (maskOf inputs f.val) excludes = ok out) :
    ∃ ids', Inv out.1 (some f.val) (done ++ spots f.val lo.val hi.val) ∧
      (∀ n, Good inst inputs on shows Inv Does (shows out.1) (done ++ spots f.val lo.val hi.val) ids' n) ∧ Heard hears r0 ids' out.2.2.2 := by
  induction n generalizing lo t done ids s notes r with
  | zero =>
    have none_ : ¬ lo.val < hi.val := by omega
    rw [symbols_loop,walk_file_loop,loop.eq_def] at ran
    simp only [walk_file_loop.body,stop lo hi none_,bind_ok] at ran
    obtain ⟨r1,body,ran⟩ := walk_bound ran
    have body := walk_same body
    subst body
    have ran := walk_same ran
    subst ran
    rw [spots_none none_,List.append_nil]
    exact ⟨ids,inv,good,heard⟩
  | succ n ih =>
    have some_ : lo.val < hi.val := by omega
    obtain ⟨j,val,next⟩ := advance lo hi some_
    rw [symbols_loop,walk_file_loop,loop.eq_def] at ran
    simp only [walk_file_loop.body,next,bind_ok] at ran
    obtain ⟨r1,body,ran⟩ := walk_bound ran
    obtain ⟨⟨t1,s1,notes1,c1⟩,one,body⟩ := walk_bound body
    have body := walk_same body
    subst body
    obtain ⟨ids1,inv1,good1,heard1⟩ := visit_exact laws steady plain few readf leaves inv
      (fun m => by rcases new _ m with h | ⟨_,h⟩ <;> simp at h) (fun p m => among p (by
        rw [spots_step some_]
        rcases List.mem_append.mp m with m | m
        · exact List.mem_append_left _ m
        · rw [List.mem_singleton.mp m]; exact List.mem_append_right _ List.mem_cons_self)) good heard one
    obtain ⟨ids2,rest⟩ := ih (lo := j) (by omega) inv1 (by
      intro p m
      rcases List.mem_append.mp m with m | m
      · rcases new p m with h | ⟨e,h⟩
        · exact .inl h
        · exact .inr ⟨e,by omega⟩
      · rw [List.mem_singleton.mp m]; exact .inr ⟨rfl,by simp [val]⟩)
      (by rw [spots_step some_,← val] at among; simpa using among) good1 heard1 ran
    refine ⟨ids2,?_⟩
    rw [spots_step some_,← val]
    simpa using rest

private theorem file_exact (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    {f : Std.Usize} {t : T} {cur : Option Nat} {done : List Place} (inv : Inv t cur done) (new : ∀ p ∈ done, p.1 < f.val)
    (among : Among inputs on (done ++ spots f.val (on.span f.val).1 (on.span f.val).2)) {ids : List Nat}
    (good : ∀ n, Good inst inputs on shows Inv Does (shows t) done ids n) {s : Slice Std.U32} {notes : ShardNotes} {r0 r : R}
    (heard : Heard hears r0 ids r) {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : walk_file inst hears inputs f t s notes r = ok out) :
    ∃ ids', Inv out.1 (some f.val) (done ++ spots f.val (on.span f.val).1 (on.span f.val).2) ∧
      (∀ n, Good inst inputs on shows Inv Does (shows out.1) (done ++ spots f.val (on.span f.val).1 (on.span f.val).2) ids' n) ∧
      Heard hears r0 ids' out.2.2.2 := by
  obtain ⟨⟨⟨lo,hi⟩,t1⟩,went,ran⟩ := walk_bound ran
  obtain ⟨span,shown,inv⟩ := laws.enter _ _ _ _ _ _ inv went
  rw [← span] at among ⊢
  rw [← shown] at good
  change (if lo = hi then _ else _) = _ at ran
  split at ran
  · next e =>
    have ran := walk_same ran
    subst ran
    rw [e,spots_none (Nat.lt_irrefl _),List.append_nil]
    exact ⟨ids,inv,good,heard⟩
  · obtain ⟨file,readf,ran⟩ := walk_bound ran
    obtain ⟨m,readm,ran⟩ := walk_bound ran
    obtain ⟨mask,deref,ran⟩ := walk_bound ran
    obtain ⟨b,leaves,ran⟩ := walk_bound ran
    have readm := walk_indexed readm
    have masks : mask = maskOf inputs f.val := by
      rw [maskOf,readm]
      cases m with
      | none => exact (walk_same deref).symm
      | some v =>
        obtain ⟨_,x,deref⟩ := walk_bound deref
        rw [← walk_same deref,← walk_same x]
    subst masks
    exact file_loop laws steady plain few (walk_indexed readf) (laws.excludes _ _ _ _ inv leaves) _ rfl inv (fun p m => .inl (new p m)) among good heard ran

private theorem shard_loop (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    (n : Nat) {lo hi : Std.Usize} (left : hi.val - lo.val = n) (order : lo.val ≤ hi.val) (last : hi.val = inputs.files.val.length) {t : T} {cur : Option Nat} (inv : Inv t cur (places on lo.val))
    {ids : List Nat} (good : ∀ n, Good inst inputs on shows Inv Does (shows t) (places on lo.val) ids n) {s : Slice Std.U32} {notes : ShardNotes}
    {r0 r : R} (heard : Heard hears r0 ids r) {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : walk_shard_loop inst hears inputs ⟨lo,hi⟩ inputs.policy t s notes r = ok out) :
    ∃ ids', (∀ n, Good inst inputs on shows Inv Does (shows out.1) (places on hi.val) ids' n) ∧ Heard hears r0 ids' out.2.2.2 ∧
      ∃ cur', Inv out.1 cur' (places on hi.val) := by
  induction n generalizing lo t cur ids s notes r with
  | zero =>
    have none_ : ¬ lo.val < hi.val := by omega
    rw [walk_shard_loop,loop.eq_def] at ran
    simp only [walk_shard_loop.body,stop lo hi none_,bind_ok] at ran
    obtain ⟨r1,body,ran⟩ := walk_bound ran
    have body := walk_same body
    subst body
    have ran := walk_same ran
    subst ran
    rw [show hi.val = lo.val by omega]
    exact ⟨ids,good,heard,cur,inv⟩
  | succ n ih =>
    have some_ : lo.val < hi.val := by omega
    obtain ⟨j,val,next⟩ := advance lo hi some_
    rw [walk_shard_loop,loop.eq_def] at ran
    simp only [walk_shard_loop.body,next,bind_ok] at ran
    obtain ⟨r1,body,ran⟩ := walk_bound ran
    obtain ⟨⟨t1,s1,notes1,c1⟩,one,body⟩ := walk_bound body
    have body := walk_same body
    subst body
    have grown : places on j.val = places on lo.val ++ spots lo.val (on.span lo.val).1 (on.span lo.val).2 := by
      rw [val,places,List.range_succ,List.flatMap_append]; simp [places]
    obtain ⟨ids1,inv1,good1,heard1⟩ := file_exact laws steady plain few inv (by
      intro p m
      obtain ⟨g,mg,m⟩ := List.mem_flatMap.mp m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact List.mem_range.mp mg) (by
        rw [← grown]
        intro p m
        obtain ⟨g,mg,m⟩ := List.mem_flatMap.mp m
        exact List.mem_flatMap.mpr ⟨g,List.mem_range.mpr (by have := List.mem_range.mp mg; omega),m⟩) good heard one
    rw [← grown] at inv1 good1
    exact ih (lo := j) (by omega) (by omega) inv1 good1 heard1 ran

private theorem walk_good (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out) :
    ∃ ids, (∀ n, Good inst inputs on shows Inv Does (shows out.1) (places on inputs.files.val.length) ids n) ∧ Heard hears r ids out.2.2.2 ∧
      ∃ cur, Inv out.1 cur (places on inputs.files.val.length) :=
  shard_loop laws steady plain few _ rfl (Nat.zero_le _) (by simp) inv
    (fun n => ⟨.inl ⟨by simp [places],empty n,by simp⟩,by rw [empty]; exact .nil⟩) .nil ran

/-- After the walk over a shard, each global is the result of the steps of
exactly the symbols with its name, in order. A name without a symbol has no
global. Without --allow-multiple-definition the reports
name exactly the globals with a second strong definition. What the table keeps
true (`Inv`) still holds. -/
theorem walk_exact (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out) :
    ∃ ids, (∀ n, Settles inputs on (shows out.1) (places on inputs.files.val.length) ids n) ∧ Heard hears r ids out.2.2.2 ∧
      ∃ cur, Inv out.1 cur (places on inputs.files.val.length) := by
  obtain ⟨ids,good,rest⟩ := walk_good laws steady plain few inv empty ran
  exact ⟨ids,fun n => (good n).1,rest⟩

#print axioms walk_exact

/-- The visits that led to each global, in order. -/
theorem walk_trail (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out) (n : Nat) :
    Trail inst inputs on shows Inv Does n (places on inputs.files.val.length) (shows out.1 n) := by
  obtain ⟨_,good,_⟩ := walk_good laws steady plain few inv empty ran
  exact (good n).2

/-! ## The names of the globals -/

/-- Every global has the name of its symbols. `called` says that a stored name is the one at a place. -/
def Called (on : Contents) (called : Place → bald_global_name.ShortBytes (σ := σ) → Prop) (shown : Nat → Option (Global (σ := σ)))
    (done : List Place) : Prop :=
  ∀ n g, shown n = some g → ∃ p ∈ done, nameAt on p = n ∧ called p g.name

/-- A table that takes the name of a new global from the symbol at hand keeps this true. -/
theorem LawfulFor.named (laws : LawfulFor Does inst on shows Inv) {called : Place → bald_global_name.ShortBytes (σ := σ) → Prop}
    (fresh : ∀ t f a g back, inst.global t f a (on.at_ f.val a.val).id = ok (g,back) →
      shows t (show Std.U32 from (on.at_ f.val a.val).id).val = none → called (f.val,a.val) g.name) :
    LawfulFor Does inst on shows fun t cur done => Inv t cur done ∧ Called on called (shows t) done where
  enter t cur done f r t' inv ran := by
    obtain ⟨a,b,c⟩ := laws.enter _ _ _ _ _ _ inv.1 ran
    exact ⟨a,b,c,by rw [b]; exact inv.2⟩
  excludes t done f b inv ran := laws.excludes _ _ _ _ inv.1 ran
  number t done f a o t' inv new ran := by
    obtain ⟨a,b,c,d⟩ := laws.number _ _ _ _ _ _ inv.1 new ran
    refine ⟨a,b,c,d,fun n g some_ => ?_⟩
    rw [c] at some_
    obtain ⟨p,m,rest⟩ := inv.2 n g some_
    exact ⟨p,List.mem_append_left _ m,rest⟩
  global t done f a g back inv here ran := by
    obtain ⟨old,after⟩ := laws.global _ _ _ _ _ _ inv.1 here ran
    refine ⟨old,fun g' same more => ?_⟩
    obtain ⟨keeps,now⟩ := after g' same more
    refine ⟨⟨keeps,fun n h some_ => ?_⟩,now⟩
    rw [now] at some_
    by_cases e : n = (show Std.U32 from (on.at_ f.val a.val).id).val
    · subst e
      obtain rfl : g' = h := by simpa using some_
      rw [same]
      rcases old with some_ | ⟨none_,_⟩
      · exact inv.2 _ _ some_
      · exact ⟨_,here,rfl,fresh _ _ _ _ _ ran none_⟩
    · rw [Function.update_of_ne e] at some_
      exact inv.2 _ _ some_

/-- After the walk, every global has the name of its symbols. -/
theorem walk_named (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    {called : Place → bald_global_name.ShortBytes (σ := σ) → Prop}
    (fresh : ∀ t f a g back, inst.global t f a (on.at_ f.val a.val).id = ok (g,back) →
      shows t (show Std.U32 from (on.at_ f.val a.val).id).val = none → called (f.val,a.val) g.name)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out) :
    Called on called (shows out.1) (places on inputs.files.val.length) := by
  obtain ⟨_,_,_,_,named⟩ := walk_exact (laws.named fresh) steady plain few ⟨inv,fun n g h => by rw [empty n] at h; cases h⟩ empty ran
  exact named.2

#print axioms walk_named
end bald_resolve_walk
