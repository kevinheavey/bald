import PeLinkResolve

/-! The order in which `lld-link` reads files, as Bald finds it (`bald_pe_extract_queue`), as plain steps on lists, and that it
is the order of the Lean linker (`Choosing.walk`). Names, library members and libraries go by numbers here. -/
open CoreLink PeLink
namespace PeQueue

/-- A library and a place in it. -/
abbrev Member := Nat × Nat

/-- What reading a file does. -/
structure Reads where
  defines : List Nat
  needs : List Nat
  /-- The libraries that it asks for. -/
  libraries : List Nat

inductive Job where
  | file (i : Nat)
  | library (l : Nat)
  | member (m : Member)

structure World where
  file : Nat → Reads
  member : Member → Reads
  /-- The names of a library with the member that each one loads, in the order in which reading the library asks for them. -/
  index : Nat → List (Nat × Member)

structure State where
  defined : Nat → Bool := fun _ => false
  needed : Nat → Bool := fun _ => false
  /-- The member that a library offers for a name. -/
  provider : Nat → Option Member := fun _ => none
  /-- Whether that has been asked for, or the name has a fallback. -/
  settled : Nat → Bool := fun _ => false
  /-- The names that have a fallback. -/
  aliased : Nat → Bool := fun _ => false
  read : Nat → Bool := fun _ => false
  pulled : Member → Bool := fun _ => false
  order : List Member := []
  queue : List Job := []

def mark {α : Type} [DecidableEq α] (f : α → Bool) (a : α) : α → Bool := fun b => decide (b = a) || f b

@[simp] theorem mark_iff {α : Type} [DecidableEq α] {f : α → Bool} {a b : α} : mark f a b = true ↔ b = a ∨ f b = true := by
  simp [mark]

namespace State

def define (s : State) (id : Nat) : State := {s with defined := mark s.defined id}

def fetch (s : State) (id : Nat) (m : Member) : State := {s with settled := mark s.settled id, queue := s.queue ++ [.member m]}

def refer (s : State) (id : Nat) : State :=
  if s.defined id then s else
  let s := {s with needed := mark s.needed id}
  if s.settled id then s else
  match s.provider id with
  | some m => s.fetch id m
  | none => s

def ask (s : State) (l : Nat) : State := if s.read l then s else {s with read := mark s.read l, queue := s.queue ++ [.library l]}

def take (s : State) (r : Reads) : State := r.libraries.foldl ask (r.needs.foldl refer (r.defines.foldl define s))

def offer (s : State) (x : Nat × Member) : State :=
  if s.defined x.1 || (s.provider x.1).isSome then s else
  let s := {s with provider := fun id => if id = x.1 then some x.2 else s.provider id}
  if s.needed x.1 && !s.settled x.1 then s.fetch x.1 x.2 else s

def step (w : World) (s : State) : Job → State
  | .file i => s.take (w.file i)
  | .library l => (w.index l).foldl offer s
  | .member m => if s.pulled m then s else ({s with pulled := mark s.pulled m, order := s.order ++ [m]}).take (w.member m)

/-- The queue is worked off from the front. -/
inductive Drains (w : World) : State → State → Prop
  | done {s : State} (empty : s.queue = []) : Drains w s s
  | next {s t : State} {j : Job} {js : List Job} (front : s.queue = j::js) (rest : Drains w (({s with queue := js}).step w j) t) :
      Drains w s t

end State

/-! ## The Lean linker's queue -/

/-- The first piece of work can be brought to the front. -/
theorem go_front {σ ε : Type} (x : Walk σ ε) (s : σ) (pool : Pool ε) {front back rest : List ε} {e : ε}
    (h : e::rest = front ++ back.reverse) : ∃ front' back', x.go s pool front back = x.go s pool (e::front') back' ∧
      rest = front' ++ back'.reverse := by
  cases front with
  | cons a front => cases h; exact ⟨front,back,rfl,rfl⟩
  | nil =>
    cases back with
    | nil => simp at h
    | cons b back =>
      refine ⟨rest,[],?_,by simp⟩
      rw [Walk.go,h]; rfl

/-- How the work is divided makes no difference. -/
theorem go_same {σ ε : Type} (x : Walk σ ε) (deep : x.deep = false) (s : σ) (pool : Pool ε) (front back : List ε) :
    ∀ front' back', front ++ back.reverse = front' ++ back'.reverse → x.go s pool front back = x.go s pool front' back' := by
  fun_induction Walk.go x s pool front back with
  | case1 s pool =>
    intro front' back' h
    have := h.symm
    simp only [List.reverse_nil,List.append_nil,List.append_eq_nil_iff,List.reverse_eq_nil_iff] at this
    rw [this.1,this.2,Walk.go]
  | case2 s pool e es ih => exact fun front' back' h => ih _ _ (by simpa using h)
  | case3 s pool back e front e' eq =>
    intro front' back' h
    obtain ⟨f,b,same,_⟩ := go_front x s pool h
    rw [same,Walk.go,eq]
  | case4 s pool back e front t asked eq r on => simp [deep] at on
  | case5 s pool back e front t asked eq r off ih =>
    intro front' back' h
    obtain ⟨f,b,same,rest⟩ := go_front x s pool h
    rw [same,Walk.go,eq]
    simp only [deep,Bool.false_eq_true,ite_false]
    exact ih _ _ (by simp only [List.reverse_append,List.reverse_reverse,← List.append_assoc]; exact congrArg (· ++ r.2) rest.symm.symm)

/-- The walk goes on from here to the result `r`, with the first work first. -/
def Runs (c : Choosing) (pool : Pool Task) (work : List Task) (r : Choosing × Pool Task) : Prop := Choosing.walk.run c pool work = .ok r

theorem Runs.step {c pool e work r} (h : Runs c pool (e::work) r) :
    ∃ d asked, c.step e = .ok (d,asked) ∧ Runs d (pool.take asked).1 (work ++ (pool.take asked).2) r := by
  unfold Runs Walk.run at h
  rw [Walk.go] at h
  simp only [Choosing.walk] at h
  split at h
  · cases h
  · rename_i d asked eq
    refine ⟨d,asked,eq,?_⟩
    simp only [Bool.false_eq_true,ite_false] at h
    exact (go_same Choosing.walk rfl _ _ _ _ _ _ (by simp)).trans h

theorem Runs.done {c pool r} (h : Runs c pool [] r) : r = (c,pool) := by
  unfold Runs Walk.run at h
  rw [Walk.go] at h
  cases h; rfl

/-! ## What the table knows of a name -/

section Names
variable {δ : Type}

def Has (t : Table δ) (n : String) : Bool := (t.find? n).any (·.chosen.isSome)
def Asks (t : Table δ) (n : String) : Bool := (t.find? n).any (·.pulls)

theorem missing_eq (t : Table δ) (n : String) : t.missing n = (Asks t n && !Has t n) := by
  unfold Table.missing Asks Has Global.missing
  cases t.find? n with
  | none => rfl
  | some g => simp only [Option.any_some]; cases g.chosen <;> simp

/-- Changes of some names: `H` is what each says of definitions and `A` of references. -/
theorem puts {α : Type} {name : α → String} {f : α → Global δ → Result (Global δ)} {define_ : Bool}
    (each : ∀ a g g', f a g = .ok g' → g'.name = g.name ∧ g'.chosen.isSome = (g.chosen.isSome || define_) ∧ g'.pulls = (g.pulls || !define_))
    {xs : List α} {t u : Table δ} (exact : t.Exact) (ok : xs.foldlM (fun t a => t.put (name a) (f a)) t = .ok u) :
    u.Exact ∧ u.files = t.files ∧ (∀ n, Has u n = (Has t n || (define_ && decide (n ∈ xs.map name)))) ∧
      ∀ n, Asks u n = (Asks t n || (!define_ && decide (n ∈ xs.map name))) := by
  induction xs generalizing t with
  | nil => cases ok; exact ⟨exact,rfl,by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨v,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    obtain ⟨ev,fv,g',hf,look⟩ := Table.put_exact exact (fun g g' h => (each a g g' h).1) one
    obtain ⟨eu,fu,hu,au⟩ := ih ev ok
    obtain ⟨_,h1,h2⟩ := each a _ _ hf
    refine ⟨eu,fu.trans fv,fun n => ?_,fun n => ?_⟩
    · rw [hu n]
      unfold Has
      rw [look n]
      by_cases e : n = name a
      · subst e
        simp only [ite_true,Option.any_some,h1]
        cases t.find? (name a) <;> cases define_ <;> simp
      · simp [e]
    · rw [au n]
      unfold Asks
      rw [look n]
      by_cases e : n = name a
      · subst e
        simp only [ite_true,Option.any_some,h2]
        cases t.find? (name a) <;> cases define_ <;> simp
      · simp [e]

theorem need_names {t u : Table δ} {ds : List Demand} (pull : ∀ d ∈ ds, d.pulls = true) (exact : t.Exact) (ok : t.need ds = .ok u) :
    u.Exact ∧ u.files = t.files ∧ (∀ n, Has u n = Has t n) ∧ ∀ n, Asks u n = (Asks t n || decide (n ∈ ds.map (·.name))) := by
  -- All of them ask for a member, so each can be written as one that does.
  have same : ds.foldlM (fun t d => t.put d.name (Table.demand d)) t =
      ds.foldlM (fun t d => t.put d.name (Table.demand {d with pulls := true})) t := by
    clear ok exact
    induction ds generalizing t with
    | nil => rfl
    | cons d ds ih =>
      have : {d with pulls := true} = d := by have := pull d List.mem_cons_self; cases d; simp_all
      simp only [List.foldlM_cons,this]
      exact congrArg _ (funext fun t => ih fun d m => pull d (List.mem_cons_of_mem _ m))
  unfold Table.need at ok
  rw [same] at ok
  obtain ⟨a,b,c,d⟩ := puts (define_ := false) (fun a g g' h => by cases h; simp) exact ok
  exact ⟨a,b,by simpa using c,by simpa using d⟩

theorem add_names {join : Join δ} {t u : Table δ} {s : Summary δ} (pull : ∀ d ∈ s.demands, d.pulls = true) (exact : t.Exact)
    (ok : t.add join s = .ok u) : u.Exact ∧ (∀ n, Has u n = (Has t n || decide (n ∈ s.offers.toList.map (·.name)))) ∧
      ∀ n, Asks u n = (Asks t n || decide (n ∈ s.demands.toList.map (·.name))) := by
  obtain ⟨v,one,two⟩ := bind_ok.mp ok
  have exact' : Table.Exact {t with files := t.files.push s.path} := exact
  obtain ⟨ev,_,hv,av⟩ := puts (define_ := true) (fun o g g' h => by
    unfold Table.define at h
    split at h
    · cases h; simp
    · split at h
      · cases h
      · cases h; simp_all) exact' one
  obtain ⟨eu,_,hu,au⟩ := need_names (by simpa using pull) ev two
  refine ⟨eu,fun n => ?_,fun n => ?_⟩
  · rw [hu n,hv n]; simp [Has,Table.find?]
  · rw [au n,av n]; simp [Asks,Table.find?]

end Names

/-! ## What the two have in common at each point -/

/-- What the numbers mean. -/
structure Setting where
  w : World
  /-- Names have the numbers below `names`. -/
  names : Nat
  spell : Nat → String
  file : Nat → Input
  member : Member → Input
  /-- The place of a member, or of a library that files ask for, in the Lean linker's pool. -/
  place : Member → Nat
  shelf : Nat → Nat
  /-- What the Lean linker does to read a library. -/
  rows : Nat → List (String × Nat)

/-- The Lean linker's work for a queue in which `pulled` were loaded. It has each member once. -/
inductive Matches (g : Setting) : (Member → Bool) → List Job → List Task → Prop
  | nil {pulled} : Matches g pulled [] []
  | file {pulled i js es} (rest : Matches g pulled js es) : Matches g pulled (.file i::js) (.load (g.file i)::es)
  | library {pulled l js es} (rest : Matches g pulled js es) : Matches g pulled (.library l::js) (.offer (g.rows l)::es)
  | fresh {pulled m js es} (new : pulled m = false) (rest : Matches g (mark pulled m) js es) :
      Matches g pulled (.member m::js) (.load (g.member m)::es)
  | again {pulled m js es} (old : pulled m = true) (rest : Matches g pulled js es) : Matches g pulled (.member m::js) es

/-- The members that were loaded or will be. -/
def State.takes (s : State) (m : Member) : Prop := s.pulled m = true ∨ .member m ∈ s.queue

theorem Matches.append {g : Setting} {pulled : Member → Bool} {js : List Job} {es : List Task} (h : Matches g pulled js es)
    {j : Job} {e : List Task} (last : ∀ p : Member → Bool, (∀ m, p m = true ↔ pulled m = true ∨ .member m ∈ js) → Matches g p [j] e) :
    Matches g pulled (js ++ [j]) (es ++ e) := by
  induction h with
  | nil => exact last _ (by simp)
  | file _ ih => exact .file (ih fun p hp => last p fun m => by simp [hp])
  | library _ ih => exact .library (ih fun p hp => last p fun m => by simp [hp])
  | fresh new _ ih => exact .fresh new (ih fun p hp => last p fun m => by
      simp only [hp,mark_iff,List.mem_cons,Job.member.injEq]; grind)
  | again old _ ih => exact .again old (ih fun p hp => last p fun m => by
      simp only [hp,List.mem_cons,Job.member.injEq]
      grind)

/-- A member that a name asks for goes to the end, unless it is waiting or was loaded. -/
theorem Matches.push {g : Setting} {pulled : Member → Bool} {js : List Job} {es : List Task} (h : Matches g pulled js es) (m : Member) :
    (pulled m = true ∨ .member m ∈ js) ∧ Matches g pulled (js ++ [.member m]) es ∨
    ¬(pulled m = true ∨ .member m ∈ js) ∧ Matches g pulled (js ++ [.member m]) (es ++ [.load (g.member m)]) := by
  by_cases there : pulled m = true ∨ .member m ∈ js
  · refine .inl ⟨there,?_⟩
    have := h.append (j := .member m) (e := []) fun p hp => .again ((hp m).mpr there) .nil
    simpa using this
  · refine .inr ⟨there,h.append fun p hp => .fresh ?_ .nil⟩
    simpa using (not_congr (hp m)).mpr there

/-- What the numbers of members and libraries are good for. -/
structure Setting.Placed (g : Setting) : Prop where
  members : ∀ m m', g.place m = g.place m' → m = m'
  shelves : ∀ l l', g.shelf l = g.shelf l' → l = l'
  apart : ∀ m l, g.place m ≠ g.shelf l

/-- The pool has what was not asked for, and the rest waits in the same order. `M` and `L` are the members and libraries there are. -/
structure Pooled (g : Setting) (M : Member → Prop) (L : Nat → Prop) (s : State) (pool : Pool Task) (work : List Task) : Prop where
  aliased : ∀ id, s.aliased id = true → s.settled id = true
  settled : ∀ id, s.settled id = true → s.aliased id = false → ∃ m, s.provider id = some m ∧ s.takes m
  offered : ∀ id m, s.provider id = some m → M m
  members : ∀ m, M m → (s.takes m → pool.work? (g.place m) = none) ∧ (¬s.takes m → pool.work? (g.place m) = some [.load (g.member m)])
  shelves : ∀ l, L l → pool.work? (g.shelf l) = if s.read l then none else some [.offer (g.rows l)]
  work : Matches g s.pulled s.queue work

theorem take_append {ε : Type} (p : Pool ε) (is js : List Nat) :
    p.take (is ++ js) = (((p.take is).1.take js).1,(p.take is).2 ++ ((p.take is).1.take js).2) := by
  induction is generalizing p with
  | nil => simp [Pool.take]
  | cons i is ih =>
    simp only [List.cons_append,Pool.take]
    cases p.work? i with
    | none => exact ih p
    | some new => simp only [ih,List.append_assoc]

theorem take_one {ε : Type} (p : Pool ε) (i : Nat) :
    p.take [i] = match p.work? i with | some new => (p.setIfInBounds i none,new) | none => (p,[]) := by
  unfold Pool.take
  cases p.work? i <;> simp [Pool.take]

variable {g : Setting} {M : Member → Prop} {L : Nat → Prop}

/-- A member is asked for. -/
theorem Pooled.fetch (placed : g.Placed) {s : State} {pool : Pool Task} {work : List Task} (h : Pooled g M L s pool work) {id : Nat} {m : Member}
    (there : s.provider id = some m) : Pooled g M L (s.fetch id m) (pool.take [g.place m]).1 (work ++ (pool.take [g.place m]).2) := by
  have real := h.offered id m there
  have takes : ∀ m', (s.fetch id m).takes m' ↔ s.takes m' ∨ m' = m := by
    intro m'; simp [State.takes,State.fetch,or_assoc]
  have aliased : ∀ id', (s.fetch id m).aliased id' = true → (s.fetch id m).settled id' = true := fun id' is => by
    simp only [State.fetch,mark_iff]; exact .inr (h.aliased id' is)
  have settled : ∀ id', (s.fetch id m).settled id' = true → (s.fetch id m).aliased id' = false →
      ∃ m', (s.fetch id m).provider id' = some m' ∧ (s.fetch id m).takes m' := by
    intro id' on none_
    simp only [takes]
    simp only [State.fetch,mark_iff] at on none_ ⊢
    rcases on with rfl | on
    · exact ⟨m,there,.inr rfl⟩
    · obtain ⟨m',is,taken⟩ := h.settled id' on none_
      exact ⟨m',is,.inl taken⟩
  rcases h.work.push m with ⟨old,queue⟩ | ⟨new,queue⟩
  · have gone := (h.members m real).1 old
    rw [take_one,gone]
    refine ⟨aliased,settled,h.offered,fun m' real' => ?_,h.shelves,by simpa [State.fetch] using queue⟩
    have : (s.fetch id m).takes m' ↔ s.takes m' := by
      rw [takes]; exact ⟨fun h => h.elim (·) fun e => e ▸ old,.inl⟩
    rw [this]
    exact h.members m' real'
  · have here := (h.members m real).2 new
    rw [take_one,here]
    refine ⟨aliased,settled,h.offered,fun m' real' => ?_,fun l real' => ?_,queue⟩
    · rw [takes,Pool.work?_taken]
      by_cases e : m' = m
      · subst e; simp
      · have ne : g.place m' ≠ g.place m := fun h => e (placed.members _ _ h)
        simp only [ne,ite_false,e,or_false]
        exact h.members m' real'
    · rw [Pool.work?_taken,ite_eq_right (fun e => placed.apart m l e.symm)]
      exact h.shelves l real'

/-- Whether the Lean linker has a meaning for the name. -/
def State.closed (s : State) (id : Nat) : Bool := s.defined id || s.aliased id

/-- What a reference to a name asks for. -/
def State.wants (s : State) (id : Nat) : List Member := if s.closed id then [] else (s.provider id).toList

theorem Pooled.refer (placed : g.Placed) {s : State} {pool : Pool Task} {work : List Task} (h : Pooled g M L s pool work) (id : Nat) :
    Pooled g M L (s.refer id) (pool.take ((s.wants id).map g.place)).1 (work ++ (pool.take ((s.wants id).map g.place)).2) := by
  have same : Pooled g M L {s with needed := mark s.needed id} pool work :=
    ⟨h.aliased,h.settled,h.offered,h.members,h.shelves,h.work⟩
  unfold State.refer State.wants State.closed
  cases d : s.defined id with
  | true => simpa [Pool.take] using h
  | false =>
  cases a : s.aliased id with
  | true => simpa [Pool.take,h.aliased id a] using same
  | false =>
  simp only [Bool.or_self,Bool.false_eq_true,ite_false]
  cases there : s.provider id with
  | none => simpa [Pool.take] using same
  | some m =>
    simp only [Option.toList_some,List.map_cons,List.map_nil]
    split
    · rename_i on
      obtain ⟨m',is,taken⟩ := h.settled id on a
      rw [there] at is; cases is
      rw [take_one,(h.members m (h.offered id m there)).1 taken]
      simpa using same
    · exact same.fetch placed there

/-- A file asks for a library. -/
theorem Pooled.ask (placed : g.Placed) {s : State} {pool : Pool Task} {work : List Task} (h : Pooled g M L s pool work) {l : Nat} (real : L l) :
    Pooled g M L (s.ask l) (pool.take [g.shelf l]).1 (work ++ (pool.take [g.shelf l]).2) := by
  have here := h.shelves l real
  rw [take_one,here]
  unfold State.ask
  split
  · simpa using h
  · refine ⟨h.aliased,fun id on none_ => ?_,h.offered,fun m real' => ?_,fun l' real' => ?_,?_⟩
    · have := h.settled id on none_; simpa [State.takes] using this
    · have : ({s with read := mark s.read l, queue := s.queue ++ [.library l]} : State).takes m ↔ s.takes m := by simp [State.takes]
      rw [this,Pool.work?_taken,ite_eq_right (placed.apart m l)]
      exact h.members m real'
    · rw [Pool.work?_taken]
      by_cases e : l' = l
      · subst e; simp [mark]
      · rw [ite_eq_right (fun h => e (placed.shelves _ _ h)),h.shelves l' real']
        simp [mark,e]
    · exact h.work.append fun p _ => .library .nil

theorem Pooled.refers (placed : g.Placed) (ids : List Nat) : ∀ {s : State} {pool : Pool Task} {work : List Task}, Pooled g M L s pool work →
    ∀ {asked}, asked = ids.flatMap (fun id => (s.wants id).map g.place) →
      Pooled g M L (ids.foldl State.refer s) (pool.take asked).1 (work ++ (pool.take asked).2) := by
  induction ids with
  | nil => rintro s pool work h _ rfl; simpa [Pool.take] using h
  | cons id ids ih =>
    rintro s pool work h _ rfl
    have := ih (h.refer placed id) rfl
    have same : ∀ id', (s.refer id).wants id' = s.wants id' := by
      intro id'
      unfold State.refer State.wants State.closed
      split
      · rfl
      · dsimp only
        split
        · rfl
        · split <;> rfl
    simp only [same] at this
    simpa only [List.foldl_cons,List.flatMap_cons,take_append,List.append_assoc] using this

theorem Pooled.asks (placed : g.Placed) (ls : List Nat) (real : ∀ l ∈ ls, L l) : ∀ {s : State} {pool : Pool Task} {work : List Task},
    Pooled g M L s pool work → Pooled g M L (ls.foldl State.ask s) (pool.take (ls.map g.shelf)).1 (work ++ (pool.take (ls.map g.shelf)).2) := by
  induction ls with
  | nil => intro s pool work h; simpa [Pool.take] using h
  | cons l ls ih =>
    intro s pool work h
    have := ih (fun l m => real l (List.mem_cons_of_mem _ m)) (h.ask placed (real l List.mem_cons_self))
    rw [List.map_cons,show g.shelf l :: ls.map g.shelf = [g.shelf l] ++ ls.map g.shelf from rfl,take_append]
    simpa only [List.foldl_cons,List.append_assoc] using this

/-! ## Names -/

/-- What both know of the names. -/
structure Named (g : Setting) (s : State) (t : Table Claim) (by_ : Suppliers) : Prop where
  exact_ : t.Exact
  has : ∀ id < g.names, Has t (g.spell id) = s.closed id
  /-- What becomes of a reference to a name with a meaning does not matter. -/
  asks : ∀ id < g.names, s.closed id = false → Asks t (g.spell id) = s.needed id
  offered : ∀ id < g.names, ∀ m, s.provider id = some m → by_[g.spell id]? = some (g.place m)
  /-- Bald leaves out the names that have a definition when a library is read. -/
  open_ : ∀ id < g.names, s.provider id = none → s.defined id = true ∨ by_[g.spell id]? = none

theorem Named.supplier {s : State} {t : Table Claim} {by_ : Suppliers} (h : Named g s t by_) {id : Nat} (small : id < g.names)
    (needed : s.closed id = false → s.needed id = true) : t.supplier by_ (g.spell id) = (s.wants id).map g.place := by
  unfold Table.supplier State.wants
  rw [missing_eq,h.has id small]
  cases d : s.closed id with
  | true => simp
  | false =>
    simp only [h.asks id small d,needed d,Bool.not_false,Bool.and_self,ite_true,Bool.false_eq_true,ite_false]
    cases p : s.provider id with
    | none =>
      rcases h.open_ id small p with yes | none_
      · simp [State.closed,yes] at d
      · rw [none_]; rfl
    | some m => rw [h.offered id small m p]; rfl

/-- What a library asks for with one of its names. -/
def State.gives (s : State) (id : Nat) : Bool := !s.closed id && (s.provider id).isNone && s.needed id

/-- The Lean linker's step for one name of an index. -/
def offerRow (t : Table Claim) (x : Suppliers × List Nat) (row : String × Nat) : Suppliers × List Nat :=
  if x.1.contains row.1 then x else (x.1.insert row.1 row.2,if t.missing row.1 then row.2::x.2 else x.2)

theorem offer_eq (t : Table Claim) (by_ : Suppliers) (rows : List (String × Nat)) :
    t.offer by_ rows = ((rows.foldl (offerRow t) (by_,[])).1,(rows.foldl (offerRow t) (by_,[])).2.reverse) := rfl

/-- One name of a library's index. The Lean linker goes through all names first and then loads the members. -/
theorem offer_one {s : State} {t : Table Claim} {by_ : Suppliers} (h : Named g s t by_) {id : Nat} {m : Member} (small : id < g.names)
    (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b)
    (settled : ∀ id, s.settled id = true → s.aliased id = false → (s.provider id).isSome)
    (aliased : ∀ id, s.aliased id = true → s.settled id = true) (done : List Nat) :
    let next := offerRow t (by_,done) (g.spell id,g.place m)
    Named g (s.offer (id,m)) t next.1 ∧ next.2 = (if s.gives id then [g.place m] else []) ++ done ∧
      s.offer (id,m) = if s.defined id || (s.provider id).isSome then s else
        let s' := {s with provider := fun a => if a = id then some m else s.provider a}
        if s.gives id then s'.fetch id m else s' := by
  simp only [offerRow]
  have shape : s.offer (id,m) = if s.defined id || (s.provider id).isSome then s else
      let s := {s with provider := fun a => if a = id then some m else s.provider a}
      if s.needed id && !s.settled id then s.fetch id m else s := rfl
  -- A name that no library has offered is settled only if it has a fallback.
  have fallback : (s.provider id).isSome = false → s.settled id = s.aliased id := by
    intro none_
    cases a : s.aliased id with
    | true => exact aliased id a
    | false =>
      cases b : s.settled id with
      | false => rfl
      | true => have := settled id b a; rw [none_] at this; cases this
  cases d : s.defined id with
  | true =>
    have gives : s.gives id = false := by simp [State.gives,State.closed,d]
    have still : s.offer (id,m) = s := by rw [shape]; simp [d]
    rw [still,gives]
    have closed : t.missing (g.spell id) = false := by rw [missing_eq,h.has id small]; simp [State.closed,d]
    refine ⟨?_,?_,by simp⟩
    · split
      · exact h
      · rename_i new
        refine ⟨h.exact_,h.has,h.asks,fun a sm m' is => ?_,fun a sm none_ => ?_⟩
        · have old := h.offered a sm m' is
          rw [Std.HashMap.getElem?_insert]
          split
          · rename_i e
            rw [beq_iff_eq] at e
            exact absurd (Std.HashMap.contains_iff_mem.mpr (e ▸ Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [old]; rfl))) new
          · exact old
        · rw [Std.HashMap.getElem?_insert]
          by_cases e : g.spell id = g.spell a
          · exact .inl (spells _ small _ sm e ▸ d)
          · simpa [e] using h.open_ a sm none_
    · split <;> simp [closed]
  | false =>
    cases p : s.provider id with
    | some m' =>
      have there : by_.contains (g.spell id) = true :=
        Std.HashMap.contains_iff_mem.mpr (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [h.offered id small m' p]; rfl))
      have still : s.offer (id,m) = s := by rw [shape]; simp [p]
      rw [still]
      simp only [there,ite_true]
      exact ⟨h,by simp [State.gives,p],by simp⟩
    | none =>
      have new : by_.contains (g.spell id) = false := by
        rcases h.open_ id small p with yes | none_
        · rw [d] at yes; cases yes
        · rw [Std.HashMap.contains_eq_isSome_getElem?,none_]; rfl
      have settles := fallback (by rw [p]; rfl)
      have missing : t.missing (g.spell id) = s.gives id := by
        rw [missing_eq,h.has id small]
        unfold State.gives
        cases c : s.closed id with
        | true => simp
        | false => rw [h.asks id small c,p]; simp
      have cond : (s.needed id && !s.settled id) = s.gives id := by
        rw [settles]; unfold State.gives State.closed; rw [d,p]; cases s.aliased id <;> cases s.needed id <;> rfl
      have named : Named g {s with provider := fun a => if a = id then some m else s.provider a} t (by_.insert (g.spell id) (g.place m)) := by
        refine ⟨h.exact_,h.has,h.asks,fun a sm m' is => ?_,fun a sm none_ => ?_⟩
        · simp only at is
          rw [Std.HashMap.getElem?_insert]
          split at is
          · rename_i e; subst e; cases is; simp
          · rename_i e
            rw [ite_eq_right (by simpa using fun h => e (spells _ small _ sm h).symm)]
            exact h.offered a sm m' is
        · simp only at none_
          split at none_
          · cases none_
          · rename_i e
            rw [Std.HashMap.getElem?_insert,ite_eq_right (by simpa using fun h => e (spells _ small _ sm h).symm)]
            exact h.open_ a sm none_
      rw [shape]
      simp only [d,p,Option.isSome_none,Bool.or_self,Bool.false_eq_true,ite_false,cond,new]
      refine ⟨?_,?_,?_⟩
      · split
        · exact ⟨named.exact_,named.has,named.asks,named.offered,named.open_⟩
        · exact named
      · rw [missing]; split <;> simp
      · trivial

/-- One name of an index in the pool. -/
theorem Pooled.offer (placed : g.Placed) {s : State} {pool : Pool Task} {work : List Task} (h : Pooled g M L s pool work) {id : Nat} {m : Member}
    (real : M m) (is : s.offer (id,m) = if s.defined id || (s.provider id).isSome then s else
        let s' := {s with provider := fun a => if a = id then some m else s.provider a}
        if s.gives id then s'.fetch id m else s') :
    let asked := if s.gives id then [g.place m] else []
    Pooled g M L (s.offer (id,m)) (pool.take asked).1 (work ++ (pool.take asked).2) := by
  rw [is]
  cases d : s.defined id || (s.provider id).isSome with
  | true =>
    have : s.gives id = false := by
      unfold State.gives State.closed
      rcases (Bool.or_eq_true _ _).mp d with d | d
      · simp [d]
      · cases p : s.provider id with
        | none => rw [p] at d; cases d
        | some => simp
    simpa [this,Pool.take] using h
  | false =>
    obtain ⟨d,p⟩ := (Bool.or_eq_false_iff).mp d
    have provided : Pooled g M L {s with provider := fun a => if a = id then some m else s.provider a} pool work := by
      refine ⟨h.aliased,fun a on none_ => ?_,fun a m' is => ?_,h.members,h.shelves,h.work⟩
      · obtain ⟨m',there,taken⟩ := h.settled a on none_
        have : a ≠ id := by rintro rfl; rw [there] at p; cases p
        exact ⟨m',by simpa [this] using there,taken⟩
      · simp only at is
        split at is
        · cases is; exact real
        · exact h.offered a m' is
    simp only [Bool.false_eq_true,ite_false]
    cases gives : s.gives id with
    | false => simpa [Pool.take] using provided
    | true => exact provided.fetch placed (by simp)

theorem Pooled.known {s : State} {pool : Pool Task} {work : List Task} (h : Pooled g M L s pool work) (id : Nat)
    (on : s.settled id = true) (none_ : s.aliased id = false) : (s.provider id).isSome = true := by
  obtain ⟨m,is,_⟩ := h.settled id on none_
  rw [is]; rfl

/-- A library is read. -/
theorem offers {t : Table Claim} (placed : g.Placed) (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b)
    (rows : List (Nat × Member)) (real : ∀ x ∈ rows, x.1 < g.names ∧ M x.2) :
    ∀ {s : State} {pool : Pool Task} {work : List Task} {by_ : Suppliers} (done : List Nat), Named g s t by_ → Pooled g M L s pool work →
      ∃ asked, ((rows.map fun x => (g.spell x.1,g.place x.2)).foldl (offerRow t) (by_,done)).2 = asked.reverse ++ done ∧
        Named g (rows.foldl State.offer s) t ((rows.map fun x => (g.spell x.1,g.place x.2)).foldl (offerRow t) (by_,done)).1 ∧
        Pooled g M L (rows.foldl State.offer s) (pool.take asked).1 (work ++ (pool.take asked).2) := by
  induction rows with
  | nil => intro s pool work by_ done named pooled; exact ⟨[],by simp,named,by simpa [Pool.take] using pooled⟩
  | cons x rows ih =>
    intro s pool work by_ done named pooled
    obtain ⟨small,member⟩ := real x List.mem_cons_self
    obtain ⟨named',next,is⟩ := offer_one named (m := x.2) small spells pooled.known pooled.aliased done
    have pooled' := pooled.offer placed member is
    obtain ⟨asked,eq,n,p⟩ := ih (fun y m => real y (List.mem_cons_of_mem _ m)) (offerRow t (by_,done) (g.spell x.1,g.place x.2)).2 named' pooled'
    refine ⟨(if s.gives x.1 then [g.place x.2] else []) ++ asked,?_,?_,?_⟩
    · simp only [List.map_cons,List.foldl_cons]
      refine Eq.trans eq ?_
      rw [next]
      split <;> simp
    · exact n
    · rw [take_append]
      simpa only [List.foldl_cons,List.append_assoc] using p

end PeQueue
