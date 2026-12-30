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
  /-- The libraries that it asks for, but not those that it bans before. -/
  libraries : List Nat
  /-- The libraries that no later file can ask for. -/
  bans : List Nat
  /-- Names with their fallbacks. -/
  fallbacks : List (Nat × Nat)

inductive Job where
  | file (i : Nat)
  | library (l : Nat)
  /-- Fetched for a name. -/
  | member (m : Member) (name : Nat)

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
  barred : Nat → Bool := fun _ => false
  pulled : Member → Bool := fun _ => false
  /-- The first fallback of each name that a file declares. -/
  declared : List (Nat × Nat) := []
  /-- What was loaded, in this order. -/
  loaded : List Job := []
  queue : List Job := []

def mark {α : Type} [DecidableEq α] (f : α → Bool) (a : α) : α → Bool := fun b => decide (b = a) || f b

@[simp] theorem mark_iff {α : Type} [DecidableEq α] {f : α → Bool} {a b : α} : mark f a b = true ↔ b = a ∨ f b = true := by
  simp [mark]

namespace State

def define (s : State) (id : Nat) : State := {s with defined := mark s.defined id}

def fetch (s : State) (id : Nat) (m : Member) : State := {s with settled := mark s.settled id, queue := s.queue ++ [.member m id]}

def refer (s : State) (id : Nat) : State :=
  if s.defined id then s else
  let s := {s with needed := mark s.needed id}
  if s.settled id then s else
  match s.provider id with
  | some m => s.fetch id m
  | none => s

def ask (s : State) (l : Nat) : State :=
  if s.read l || s.barred l then s else {s with read := mark s.read l, queue := s.queue ++ [.library l]}

def ban (s : State) (l : Nat) : State := {s with barred := mark s.barred l}

def declare (s : State) (p : Nat × Nat) : State := if s.declared.any (·.1 = p.1) then s else {s with declared := s.declared ++ [p]}

def take (s : State) (r : Reads) : State := r.fallbacks.foldl declare <| r.bans.foldl ban (r.libraries.foldl ask (r.needs.foldl refer (r.defines.foldl define s)))

def offer (s : State) (x : Nat × Member) : State :=
  if s.defined x.1 || (s.provider x.1).isSome then s else
  let s := {s with provider := fun id => if id = x.1 then some x.2 else s.provider id}
  if s.needed x.1 && !s.settled x.1 then s.fetch x.1 x.2 else s

def step (w : World) (s : State) : Job → State
  | .file i => ({s with loaded := s.loaded ++ [Job.file i]}).take (w.file i)
  | .library l => (w.index l).foldl offer s
  | .member m a => if s.pulled m then s else ({s with pulled := mark s.pulled m, loaded := s.loaded ++ [Job.member m a]}).take (w.member m)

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

theorem add_files {join : Join δ} {t u : Table δ} {s : Summary δ} (pull : ∀ d ∈ s.demands, d.pulls = true) (exact : t.Exact)
    (ok : t.add join s = .ok u) : u.files.size = t.files.size + 1 := by
  obtain ⟨v,one,two⟩ := bind_ok.mp ok
  have exact' : Table.Exact {t with files := t.files.push s.path} := exact
  obtain ⟨ev,fv,_,_⟩ := puts (define_ := true) (fun o g g' h => by
    unfold Table.define at h
    split at h
    · cases h; simp
    · split at h
      · cases h
      · cases h; simp_all) exact' one
  rw [(need_names (by simpa using pull) ev two).2.1,fv]
  simp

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
  | fresh {pulled m a js es} (new : pulled m = false) (rest : Matches g (mark pulled m) js es) :
      Matches g pulled (.member m a::js) (.load (g.member m)::es)
  | again {pulled m a js es} (old : pulled m = true) (rest : Matches g pulled js es) : Matches g pulled (.member m a::js) es

/-- The members that were loaded or will be. -/
def State.takes (s : State) (m : Member) : Prop := s.pulled m = true ∨ ∃ a, .member m a ∈ s.queue

theorem Matches.append {g : Setting} {pulled : Member → Bool} {js : List Job} {es : List Task} (h : Matches g pulled js es)
    {j : Job} {e : List Task} (last : ∀ p : Member → Bool, (∀ m, p m = true ↔ pulled m = true ∨ ∃ a, .member m a ∈ js) → Matches g p [j] e) :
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
theorem Matches.push {g : Setting} {pulled : Member → Bool} {js : List Job} {es : List Task} (h : Matches g pulled js es) (m : Member) (a : Nat) :
    (pulled m = true ∨ ∃ a, .member m a ∈ js) ∧ Matches g pulled (js ++ [.member m a]) es ∨
    ¬(pulled m = true ∨ ∃ a, .member m a ∈ js) ∧ Matches g pulled (js ++ [.member m a]) (es ++ [.load (g.member m)]) := by
  by_cases there : pulled m = true ∨ ∃ a, .member m a ∈ js
  · refine .inl ⟨there,?_⟩
    have := h.append (j := .member m a) (e := []) fun p hp => .again ((hp m).mpr there) .nil
    simpa using this
  · refine .inr ⟨there,h.append fun p hp => .fresh ?_ .nil⟩
    simpa using (not_congr (hp m)).mpr there

/-- What the numbers of members and libraries are good for. -/
structure Setting.Placed (g : Setting) : Prop where
  members : ∀ m m', g.place m = g.place m' → m = m'
  shelves : ∀ l l', g.shelf l = g.shelf l' → l = l'
  apart : ∀ m l, g.place m ≠ g.shelf l

/-- The work is about members and libraries that there are. -/
def Real (M : Member → Prop) (L : Nat → Prop) : Job → Prop
  | .member m _ => M m
  | .library l => L l
  | .file _ => True

/-- The pool has what was not asked for, and the rest waits in the same order. `M` and `L` are the members and libraries there are. -/
structure Pooled (g : Setting) (M : Member → Prop) (L : Nat → Prop) (s : State) (pool : Pool Task) (work : List Task) : Prop where
  aliased : ∀ id, s.aliased id = true → s.settled id = true
  settled : ∀ id, s.settled id = true → s.aliased id = false → ∃ m, s.provider id = some m ∧ s.takes m
  offered : ∀ id m, s.provider id = some m → M m
  members : ∀ m, M m → (s.takes m → pool.work? (g.place m) = none) ∧ (¬s.takes m → pool.work? (g.place m) = some [.load (g.member m)])
  shelves : ∀ l, L l → pool.work? (g.shelf l) = if s.read l then none else some [.offer (g.rows l)]
  work : Matches g s.pulled s.queue work
  real : ∀ j ∈ s.queue, Real M L j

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
    intro m'; simp [State.takes,State.fetch,or_assoc]; grind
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
  have ahead : ∀ j ∈ (s.fetch id m).queue, Real M L j := fun j mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.real j mem
    · cases List.mem_singleton.mp mem; exact real
  rcases h.work.push m id with ⟨old,queue⟩ | ⟨new,queue⟩
  · have gone := (h.members m real).1 old
    rw [take_one,gone]
    refine ⟨aliased,settled,h.offered,fun m' real' => ?_,h.shelves,by simpa [State.fetch] using queue,ahead⟩
    have : (s.fetch id m).takes m' ↔ s.takes m' := by
      rw [takes]; exact ⟨fun h => h.elim (·) fun e => e ▸ old,.inl⟩
    rw [this]
    exact h.members m' real'
  · have here := (h.members m real).2 new
    rw [take_one,here]
    refine ⟨aliased,settled,h.offered,fun m' real' => ?_,fun l real' => ?_,queue,ahead⟩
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
    ⟨h.aliased,h.settled,h.offered,h.members,h.shelves,h.work,h.real⟩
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
theorem Pooled.ask (placed : g.Placed) {s : State} {pool : Pool Task} {work : List Task} (h : Pooled g M L s pool work) {l : Nat} (real : L l)
    (free : s.barred l = false) : Pooled g M L (s.ask l) (pool.take [g.shelf l]).1 (work ++ (pool.take [g.shelf l]).2) := by
  have here := h.shelves l real
  rw [take_one,here]
  unfold State.ask
  rw [free,Bool.or_false]
  split
  · simpa using h
  · refine ⟨h.aliased,fun id on none_ => ?_,h.offered,fun m real' => ?_,fun l' real' => ?_,?_,?_⟩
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
    · intro j mem
      rcases List.mem_append.mp mem with mem | mem
      · exact h.real j mem
      · cases List.mem_singleton.mp mem; exact real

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

/-- What each step keeps is the same in the end. -/
theorem fold_same {α β : Type} (what : State → β) {f : State → α → State} (one : ∀ s a, what (f s a) = what s) (l : List α) (s : State) :
    what (l.foldl f s) = what s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (one s a)

theorem ask_barred (s : State) (l : Nat) : (s.ask l).barred = s.barred := by unfold State.ask; split <;> rfl

theorem Pooled.asks (placed : g.Placed) (ls : List Nat) (real : ∀ l ∈ ls, L l) : ∀ {s : State} {pool : Pool Task} {work : List Task},
    (∀ l ∈ ls, s.barred l = false) → Pooled g M L s pool work → Pooled g M L (ls.foldl State.ask s) (pool.take (ls.map g.shelf)).1 (work ++ (pool.take (ls.map g.shelf)).2) := by
  induction ls with
  | nil => intro s pool work _ h; simpa [Pool.take] using h
  | cons l ls ih =>
    intro s pool work free h
    have := ih (fun l m => real l (List.mem_cons_of_mem _ m)) (fun l' m => by rw [ask_barred]; exact free l' (List.mem_cons_of_mem _ m))
      (h.ask placed (real l List.mem_cons_self) (free l List.mem_cons_self))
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
      refine ⟨h.aliased,fun a on none_ => ?_,fun a m' is => ?_,h.members,h.shelves,h.work,h.real⟩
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

/-! ## Whole steps -/

theorem defines_eq (ids : List Nat) (s : State) :
    ids.foldl State.define s = {s with defined := fun id => decide (id ∈ ids) || s.defined id} := by
  induction ids generalizing s with
  | nil => simp
  | cons a ids ih =>
    rw [List.foldl_cons,ih]
    simp only [State.define,mark,List.mem_cons]
    congr 1
    funext b
    by_cases e : b = a <;> simp [e]

/-- What references change apart from the queue. -/
theorem refers_same (ids : List Nat) (s : State) : (ids.foldl State.refer s).defined = s.defined ∧ (ids.foldl State.refer s).aliased = s.aliased ∧
    (ids.foldl State.refer s).provider = s.provider ∧
    ∀ id, s.defined id = false → (ids.foldl State.refer s).needed id = (decide (id ∈ ids) || s.needed id) := by
  induction ids generalizing s with
  | nil => simp
  | cons a ids ih =>
    have one : (s.refer a).defined = s.defined ∧ (s.refer a).aliased = s.aliased ∧ (s.refer a).provider = s.provider ∧
        ∀ id, s.defined id = false → (s.refer a).needed id = (decide (id = a) || s.needed id) := by
      unfold State.refer
      split
      · rename_i d
        refine ⟨rfl,rfl,rfl,fun id no => ?_⟩
        have : id ≠ a := by rintro rfl; rw [d] at no; cases no
        simp [this]
      · dsimp only
        split
        · exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
        · split <;> exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
    obtain ⟨a1,a2,a3,a4⟩ := ih (s.refer a)
    obtain ⟨b1,b2,b3,b4⟩ := one
    refine ⟨a1.trans b1,a2.trans b2,a3.trans b3,fun id no => ?_⟩
    rw [List.foldl_cons,a4 id (by rw [b1]; exact no),b4 id no]
    by_cases e : id = a <;> simp [e]

theorem asks_same (ls : List Nat) (s : State) : (ls.foldl State.ask s).defined = s.defined ∧ (ls.foldl State.ask s).aliased = s.aliased ∧
    (ls.foldl State.ask s).provider = s.provider ∧ (ls.foldl State.ask s).needed = s.needed := by
  induction ls generalizing s with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨a,b,c,d⟩ := ih (s.ask l)
    have : (s.ask l).defined = s.defined ∧ (s.ask l).aliased = s.aliased ∧ (s.ask l).provider = s.provider ∧ (s.ask l).needed = s.needed := by
      unfold State.ask; split <;> simp
    exact ⟨a.trans this.1,b.trans this.2.1,c.trans this.2.2.1,d.trans this.2.2.2⟩

/-- Requests for banned libraries do nothing. -/
theorem asks_free (ls : List Nat) (s : State) : ls.foldl State.ask s = (ls.filter (!s.barred ·)).foldl State.ask s := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldl_cons,ih,ask_barred]
    cases b : s.barred l with
    | true => simp [b,State.ask]
    | false => simp [b]

theorem bans_eq (ls : List Nat) (s : State) : ls.foldl State.ban s = {s with barred := fun l => decide (l ∈ ls) || s.barred l} := by
  induction ls generalizing s with
  | nil => simp
  | cons a ls ih =>
    rw [List.foldl_cons,ih]
    simp only [State.ban,mark,List.mem_cons]
    congr 1
    funext b
    by_cases e : b = a <;> simp [e]

theorem declare_eq (s : State) (p : Nat × Nat) : s.declare p = {s with declared := (s.declare p).declared} := by unfold State.declare; split <;> rfl

theorem declares_eq (ps : List (Nat × Nat)) (s : State) : ps.foldl State.declare s = {s with declared := (ps.foldl State.declare s).declared} := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ih,declare_eq s p]

/-- What a list of fallbacks declares: the first of each name. -/
def declares (ps : List (Nat × Nat)) : List (Nat × Nat) := (ps.foldl State.declare {}).declared

theorem declares_same (b : List (Nat × Nat)) : ∀ {s t : State}, s.declared = t.declared →
    (b.foldl State.declare s).declared = (b.foldl State.declare t).declared := by
  induction b with
  | nil => exact fun h => h
  | cons p b ih =>
    intro s t h
    refine ih ?_
    unfold State.declare
    rw [h]
    split
    · exact h
    · rfl

theorem declares_append (a b : List (Nat × Nat)) {s : State} (h : s.declared = declares a) : (b.foldl State.declare s).declared = declares (a ++ b) := by
  unfold declares
  rw [List.foldl_append]
  exact declares_same b h

/-- `/alternatename:` options of an object. -/
def alternatesOf (o : ObjectFile) : List (String × String) := (o.values "alternatename").filterMap fun v =>
  match v.splitOn "=" with | [a,b] => some (a,b) | _ => none

theorem leavesOut_append (a b : List (Option String)) (n : String) : leavesOut (a ++ b) n = (leavesOut a n || leavesOut b n) := List.any_append

/-- What was banned before a file only takes away from what it asks for, and stays banned. -/
theorem libraries_banned (o : ObjectFile) (banned : List (Option String)) :
    (o.libraries banned).1 = (o.libraries []).1.filter (!leavesOut banned ·) ∧
      ∀ n, leavesOut (o.libraries banned).2 n = (leavesOut banned n || leavesOut (o.libraries []).2 n) := by
  unfold ObjectFile.libraries
  suffices ∀ (words : List String) (a b : List String × List (Option String)),
      a.1 = b.1.filter (!leavesOut banned ·) → (∀ n, leavesOut a.2 n = (leavesOut banned n || leavesOut b.2 n)) →
        (words.foldl askLibrary a).1 = (words.foldl askLibrary b).1.filter (!leavesOut banned ·) ∧
          ∀ n, leavesOut (words.foldl askLibrary a).2 n = (leavesOut banned n || leavesOut (words.foldl askLibrary b).2 n) from
    this _ _ _ rfl fun n => by simp [leavesOut]
  intro words
  induction words with
  | nil => exact fun a b one two => ⟨one,two⟩
  | cons w words ih =>
    intro a b one two
    refine ih _ _ ?_ ?_
    · unfold askLibrary
      split
      · rename_i v _
        rw [two v]
        cases x : leavesOut banned v <;> cases y : leavesOut b.2 v <;> simp [one,x]
      · exact one
    · intro n
      unfold askLibrary
      split
      · split <;> split <;> exact two n
      · simp only [leavesOut_append,two n,Bool.or_assoc]

/-- The names that an object needs. -/
def needsOf (o : ObjectFile) : List String := (o.symbols.filter Symbol.needs).toList.map (·.name)

/-- What Bald knows of a file is what the Lean linker does with it. `libs` has the places of the libraries that files ask for. -/
inductive Setting.Describes (g : Setting) (L : Nat → Prop) (libs : Std.HashMap String Nat) : Input → Reads → Prop
  | object {o : ObjectFile} {r : Reads} (small : ∀ id, id ∈ r.defines ∨ id ∈ r.needs → id < g.names)
      (defines : ∀ n, n ∈ (o.summary {}).offers.toList.map (·.name) ↔ n ∈ r.defines.map g.spell)
      (needs : needsOf o ++ o.values "include" = r.needs.map g.spell)
      (libraries : (o.libraries []).1.filterMap (libs[·]?) = r.libraries.map g.shelf) (real : ∀ l ∈ r.libraries, L l)
      (bans : ∀ n l, L l → libs[n]? = some (g.shelf l) → leavesOut (o.libraries []).2 n = decide (l ∈ r.bans))
      (fallbacks : alternatesOf o = r.fallbacks.map fun p => (g.spell p.1,g.spell p.2)) (few : ∀ p ∈ r.fallbacks, p.1 < g.names ∧ p.2 < g.names) :
      g.Describes L libs (.object o) r
  | «import» {i : ImportFile} {r : Reads} (small : ∀ id ∈ r.defines, id < g.names)
      (defines : ∀ n, n ∈ i.summary.offers.toList.map (·.name) ↔ n ∈ r.defines.map g.spell)
      (needs : r.needs = []) (libraries : r.libraries = []) (bans : r.bans = []) (fallbacks : r.fallbacks = []) : g.Describes L libs (.import i) r

/-- The names of COMDAT groups that lost are defined already. -/
def Kept (join : Join Claim) (t : Table Claim) : Input → Prop
  | .object o => ∀ n ∈ (o.summary {}).offers.toList.map (·.name), n ∈ (o.summary (o.losers join t)).offers.toList.map (·.name) ∨ Has t n = true
  | _ => True

theorem summary_offers (o : ObjectFile) (lost : Std.HashSet Nat) :
    ∀ n ∈ (o.summary lost).offers.toList.map (·.name), n ∈ (o.summary {}).offers.toList.map (·.name) := by
  intro n mem
  simp only [ObjectFile.summary,List.mem_map,List.mem_filterMap] at mem ⊢
  obtain ⟨x,⟨k,small,is⟩,rfl⟩ := mem
  suffices ∃ y, o.offer {} k = some y ∧ y.name = x.name from by
    obtain ⟨y,is',e⟩ := this
    exact ⟨y,⟨k,small,is'⟩,e⟩
  unfold ObjectFile.offer at is ⊢
  cases hs : o.symbols[k]? with
  | none => simp [hs] at is
  | some s =>
    simp only [hs,Option.bind_eq_bind,Option.bind_some] at is ⊢
    split at is
    · cases is
    · rename_i isGlobal
      rw [ite_eq_right isGlobal]
      split at is <;> rename_i loc <;> (try simp only [loc])
      · split at is <;> rename_i w <;> (try simp only [w])
        · cases is; exact ⟨_,rfl,rfl⟩
        · cases is
      · cases is; exact ⟨_,rfl,rfl⟩
      · cases is; exact ⟨_,rfl,rfl⟩
      · cases is
      · split at is <;> rename_i led <;> (try simp only [led])
        · cases is; exact ⟨_,rfl,rfl⟩
        · split at is
          · cases is
          · cases is; exact ⟨_,by simp,rfl⟩

theorem summary_demands (o : ObjectFile) (lost : Std.HashSet Nat) :
    (o.summary lost).demands.toList.map (·.name) = needsOf o ∧ ∀ d ∈ (o.summary lost).demands, d.pulls = true := by
  have rows : ∀ {α β : Type} (f : α → Option β) (l : List α), (List.range l.length).filterMap (fun k => l[k]?.bind f) = l.filterMap f := by
    intro α β f l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
      simp only [List.getElem?_cons_zero,Option.bind_some,List.filterMap_cons,Function.comp_def,List.getElem?_cons_succ,ih]
  constructor
  · have := rows (fun s : Symbol => if s.needs then some s.name else none) o.symbols.toList
    simp only [ObjectFile.summary,needsOf,Array.toList_filter,List.map_filterMap]
    refine Eq.trans ?_ (this.trans ?_)
    · rw [Array.length_toList]
      refine congrArg (List.filterMap · _) (funext fun k => ?_)
      rw [Array.getElem?_toList]
      cases o.symbols[k]? with
      | none => rfl
      | some s => cases h : s.needs <;> simp [h,Option.filter]
    · induction o.symbols.toList with
      | nil => rfl
      | cons s l ih => cases h : s.needs <;> simp [h,ih]
  · intro d mem
    simp only [ObjectFile.summary,List.mem_toArray,List.mem_filterMap,Option.map_eq_some_iff] at mem
    obtain ⟨_,_,_,_,rfl⟩ := mem
    rfl

/-- Both at one point: the names, the pool and the files so far. -/
structure Sim (g : Setting) (M : Member → Prop) (L : Nat → Prop) (libs : Std.HashMap String Nat) (s : State) (c : Choosing) (pool : Pool Task)
    (work : List Task) : Prop where
  named : Named g s c.resolved.table c.suppliers
  pooled : Pooled g M L s pool work
  libraries : c.libraries = libs
  bars : ∀ n l, L l → libs[n]? = some (g.shelf l) → leavesOut c.banned n = s.barred l
  alts : ∃ all : List (Nat × Nat), c.alternates = (all.map fun p => (g.spell p.1,g.spell p.2)) ∧ s.declared = declares all ∧
    ∀ p ∈ all, p.1 < g.names ∧ p.2 < g.names

variable {libs : Std.HashMap String Nat}

/-- What the names are after a file. -/
theorem Named.taken {s : State} {t u : Table Claim} {by_ : Suppliers} (h : Named g s t by_)
    (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b) {r : Reads} (small : ∀ id, id ∈ r.defines ∨ id ∈ r.needs → id < g.names)
    (exact_ : u.Exact) (has : ∀ n, Has u n = (Has t n || decide (n ∈ r.defines.map g.spell)))
    (asks : ∀ n, Asks u n = (Asks t n || decide (n ∈ r.needs.map g.spell))) :
    Named g (r.needs.foldl State.refer (r.defines.foldl State.define s)) u by_ := by
  obtain ⟨a,b,c,d⟩ := refers_same r.needs (r.defines.foldl State.define s)
  have among : ∀ (ids : List Nat), (∀ id ∈ ids, id < g.names) → ∀ id < g.names, (g.spell id ∈ ids.map g.spell ↔ id ∈ ids) := by
    intro ids all id sm
    rw [List.mem_map]
    exact ⟨fun ⟨x,m,e⟩ => spells _ (all x m) _ sm e ▸ m,fun m => ⟨id,m,rfl⟩⟩
  have defs := among r.defines fun id m => small id (.inl m)
  have needs := among r.needs fun id m => small id (.inr m)
  rw [defines_eq] at a b c d ⊢
  dsimp only at a b c d
  refine ⟨exact_,fun id sm => ?_,fun id sm no => ?_,fun id sm m is => ?_,fun id sm none_ => ?_⟩
  · rw [has,h.has id sm]
    simp only [State.closed,a,b,defs id sm]
    cases s.defined id <;> cases s.aliased id <;> simp
  · simp only [State.closed,a,b,Bool.or_eq_false_iff] at no
    rw [asks,d id (by simpa using no.1),h.asks id sm (by simp [State.closed,no.1.2,no.2])]
    simp only [needs id sm]
    exact Bool.or_comm ..
  · rw [c] at is; exact h.offered id sm m is
  · rw [c] at none_
    rcases h.open_ id sm none_ with yes | no
    · exact .inl (by rw [a]; simp [yes])
    · exact .inr no

theorem refer_barred (s : State) (id : Nat) : (s.refer id).barred = s.barred := by
  unfold State.refer
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split <;> rfl

theorem refer_declared (s : State) (id : Nat) : (s.refer id).declared = s.declared := by
  unfold State.refer
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split <;> rfl

/-- Both ask for the same libraries, though Bald may know more of them. -/
theorem wanted_same {banned : Nat → Bool} {known : List (Option String)} (names : List String) : ∀ {ls : List Nat},
    (∀ n l, L l → libs[n]? = some (g.shelf l) → leavesOut known n = banned l) → (∀ l ∈ ls, L l) → names.filterMap (libs[·]?) = ls.map g.shelf →
      (names.filter (!leavesOut known ·)).filterMap (libs[·]?) = (ls.filter (!banned ·)).map g.shelf := by
  induction names with
  | nil => intro ls _ _ same; cases ls <;> simp_all
  | cons n names ih =>
    intro ls bars real same
    cases there : libs[n]? with
    | none =>
      rw [List.filterMap_cons_none there] at same
      rw [List.filter_cons]
      split
      · rw [List.filterMap_cons_none there]; exact ih bars real same
      · exact ih bars real same
    | some i =>
      rw [List.filterMap_cons_some there] at same
      cases ls with
      | nil => cases same
      | cons l ls =>
        rw [List.map_cons] at same
        obtain ⟨here,others⟩ := List.cons.inj same
        subst here
        have rest := ih bars (fun l m => real l (List.mem_cons_of_mem _ m)) others
        rw [List.filter_cons,List.filter_cons,bars n l (real l List.mem_cons_self) there]
        cases banned l with
        | true => simpa using rest
        | false => simp [there,rest]

/-- **A file is loaded.** -/
theorem Sim.load (placed : g.Placed) (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b) {s : State} {c d : Choosing}
    {pool : Pool Task} {work : List Task} (h : Sim g M L libs s c pool work) {x : Input} {r : Reads} (is : g.Describes L libs x r)
    (kept : Kept c.resolved.join c.resolved.table x) {asked : List Nat} (ok : c.load x = .ok (d,asked)) :
    Sim g M L libs (s.take r) d (pool.take asked).1 (work ++ (pool.take asked).2) := by
  obtain ⟨res,loads,ok⟩ := bind_ok.mp ok
  have defined : Pooled g M L (r.defines.foldl State.define s) pool work := by
    rw [defines_eq]; exact ⟨h.pooled.aliased,h.pooled.settled,h.pooled.offered,h.pooled.members,h.pooled.shelves,h.pooled.work,h.pooled.real⟩
  -- What the names ask for, once the table has the file.
  have finish : ∀ {u : Table Claim}, (Named g (r.needs.foldl State.refer (r.defines.foldl State.define s)) u c.suppliers) →
      (∀ id ∈ r.needs, id < g.names) → (∀ l ∈ r.libraries, L l) →
      let free := (r.libraries.filter (!s.barred ·)).map g.shelf
      Named g (s.take r) u c.suppliers ∧ Pooled g M L (s.take r)
        (pool.take ((r.needs.map g.spell).flatMap (u.supplier c.suppliers) ++ free)).1
        (work ++ (pool.take ((r.needs.map g.spell).flatMap (u.supplier c.suppliers) ++ free)).2) := by
    intro u named small real free
    obtain ⟨a,b,p,n⟩ := refers_same r.needs (r.defines.foldl State.define s)
    have wants : (r.needs.map g.spell).flatMap (u.supplier c.suppliers) =
        r.needs.flatMap fun id => ((r.defines.foldl State.define s).wants id).map g.place := by
      rw [List.flatMap_map]
      rw [List.flatMap_def,List.flatMap_def]
      refine congrArg _ (List.map_congr_left fun id m => ?_)
      rw [named.supplier (small id m) fun no => by
        rw [n id (by simp only [State.closed,Bool.or_eq_false_iff] at no; rw [← a]; exact no.1)]; simp [m]]
      simp only [State.wants,State.closed,a,b,p]
      congr
    have one := defined.refers placed r.needs wants
    have kept : (r.needs.foldl State.refer (r.defines.foldl State.define s)).barred = s.barred :=
      (fold_same State.barred refer_barred _ _).trans (fold_same State.barred (f := State.define) (fun _ _ => rfl) _ _)
    have two := one.asks placed (r.libraries.filter (!s.barred ·)) (fun l m => real l (List.mem_filter.mp m).1)
      fun l m => by rw [kept]; simpa using (List.mem_filter.mp m).2
    have whole : s.take r = {(r.libraries.filter (!s.barred ·)).foldl State.ask (r.needs.foldl State.refer (r.defines.foldl State.define s)) with
        barred := fun l => decide (l ∈ r.bans) || s.barred l, declared := (s.take r).declared} := by
      unfold State.take
      rw [declares_eq,bans_eq,asks_free,kept,fold_same State.barred ask_barred,kept]
    rw [whole]
    refine ⟨?_,?_⟩
    · obtain ⟨a',b',p',n'⟩ := asks_same (r.libraries.filter (!s.barred ·)) (r.needs.foldl State.refer (r.defines.foldl State.define s))
      exact ⟨named.exact_,fun id sm => by simp only [State.closed,a',b']; exact named.has id sm,
        fun id sm no => by rw [n']; exact named.asks id sm (by simpa only [State.closed,a',b'] using no),
        fun id sm m is => named.offered id sm m (by rw [← p']; exact is),
        fun id sm none_ => by rw [a']; exact named.open_ id sm (by rw [← p']; exact none_)⟩
    · rw [take_append]
      rw [List.append_assoc] at two
      exact ⟨two.aliased,two.settled,two.offered,two.members,two.shelves,two.work,two.real⟩
  have bars : ∀ {b : List (Option String)}, (∀ n l, L l → libs[n]? = some (g.shelf l) → leavesOut b n = (leavesOut c.banned n || decide (l ∈ r.bans))) →
      ∀ n l, L l → libs[n]? = some (g.shelf l) → leavesOut b n = (s.take r).barred l := by
    intro b is n l real there
    rw [is n l real there,h.bars n l real there,State.take,declares_eq,bans_eq,fold_same State.barred ask_barred,fold_same State.barred refer_barred,
      fold_same State.barred (f := State.define) (fun _ _ => rfl)]
    exact Bool.or_comm ..
  -- The fallbacks so far.
  have alts : ∀ more {l : List (String × String)}, l = c.alternates ++ (more.map fun p => (g.spell p.1,g.spell p.2)) → r.fallbacks = more →
      (∀ p ∈ more, p.1 < g.names ∧ p.2 < g.names) → ∃ all : List (Nat × Nat), l = (all.map fun p => (g.spell p.1,g.spell p.2)) ∧
        (s.take r).declared = declares all ∧ ∀ p ∈ all, p.1 < g.names ∧ p.2 < g.names := by
    rintro more l rfl same few
    obtain ⟨all,is,dec,small⟩ := h.alts
    refine ⟨all ++ more,by rw [is,List.map_append],?_,fun p m => (List.mem_append.mp m).elim (small p) (few p)⟩
    unfold State.take
    rw [same]
    refine declares_append all more ?_
    rw [bans_eq]
    show (_ : State).declared = _
    rw [fold_same State.declared (f := State.ask) (fun s l => by unfold State.ask; split <;> rfl),fold_same State.declared (f := State.refer) refer_declared,
      fold_same State.declared (f := State.define) (fun _ _ => rfl)]
    exact dec
  cases is with
  | @«import» i _ small defines needs libraries bans fallbacks =>
    obtain ⟨u,add,loads⟩ := bind_ok.mp loads
    cases loads
    cases ok
    obtain ⟨e,has,asks⟩ := add_names (fun d m => by simp [ImportFile.summary] at m) h.named.exact_ add
    have named := h.named.taken spells (r := r) (u := u) (fun id m => m.elim (small id) (by simp [needs])) e
      (fun n => by rw [has]; simp only [defines n]) (fun n => by rw [asks]; simp [needs,ImportFile.summary])
    have := finish named (by simp [needs]) (by simp [libraries])
    exact ⟨this.1,by simpa [needs,libraries] using this.2,h.libraries,bars fun n l _ _ => by simp [bans],alts [] (by simp) (by simp [fallbacks]) (by simp)⟩
  | @object o _ small defines needs libraries real bans fallbacks few =>
    obtain ⟨u,add,asks⟩ := bind_ok.mp loads
    obtain ⟨v,need,asks⟩ := bind_ok.mp asks
    cases asks
    cases ok
    obtain ⟨names,pull⟩ := summary_demands o (o.losers c.resolved.join c.resolved.table)
    obtain ⟨e,has,asks⟩ := add_names pull h.named.exact_ add
    obtain ⟨e',_,has',asks'⟩ := need_names (by simp) e need
    have named := h.named.taken spells (r := r) (u := v) small e' (fun n => by
        rw [has',has]
        have : n ∈ (o.summary (o.losers c.resolved.join c.resolved.table)).offers.toList.map (·.name) → n ∈ r.defines.map g.spell :=
          fun m => (defines n).mp (summary_offers o _ n m)
        have back := fun m => kept n ((defines n).mpr m)
        cases t : Has c.resolved.table n with
        | true => simp
        | false =>
          simp only [Bool.false_or,decide_eq_decide]
          exact ⟨this,fun m => (back m).resolve_right (by simp [t])⟩)
      (fun n => by
        rw [asks',asks,names,← needs]
        simp only [List.map_map,Function.comp_def,List.map_id',List.mem_append,Bool.or_assoc,← Bool.decide_or])
    have := finish named (fun id m => small id (.inr m)) real
    obtain ⟨fewer,banned⟩ := libraries_banned o c.banned
    refine ⟨this.1,?_,h.libraries,bars fun n l real there => by rw [← bans n l real there]; exact banned n,
      alts r.fallbacks (by show c.alternates ++ alternatesOf o = _; rw [fallbacks]) rfl few⟩
    rw [← needs,← wanted_same _ h.bars real libraries,← fewer,List.flatMap_append] at this
    rw [h.libraries]
    exact this.2

/-- **A library is read.** -/
theorem Sim.offer (placed : g.Placed) (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b) {s : State} {c d : Choosing}
    {pool : Pool Task} {work : List Task} (h : Sim g M L libs s c pool work) {rows : List (Nat × Member)} (real : ∀ x ∈ rows, x.1 < g.names ∧ M x.2)
    {asked : List Nat} (ok : c.step (.offer (rows.map fun x => (g.spell x.1,g.place x.2))) = .ok (d,asked)) :
    Sim g M L libs (rows.foldl State.offer s) d (pool.take asked).1 (work ++ (pool.take asked).2) := by
  simp only [Choosing.step,offer_eq] at ok
  cases ok
  obtain ⟨asked,eq,named,pooled⟩ := offers placed spells rows real [] h.named h.pooled
  rw [eq,List.append_nil,List.reverse_reverse]
  exact ⟨named,pooled,h.libraries,fun n l real there => by
    rw [fold_same State.barred (fun s x => by unfold State.offer; split; rfl; dsimp only; split <;> rfl)]; exact h.bars n l real there,by
    rw [fold_same State.declared (fun s x => by unfold State.offer; split; rfl; dsimp only; split <;> rfl)]; exact h.alts⟩

/-! ## COMDAT groups that lost -/

/-- What each round of a loop keeps holds at the end. -/
theorem loop_keeps {β : Type} {P : β → Prop} {f : Nat → β → Id (ForInStep β)} : ∀ {ns : List Nat} {b : β},
    (∀ n ∈ ns, ∀ b, P b → ∃ b', f n b = pure (.yield b') ∧ P b') → P b → P (forIn ns b f : Id β).run := by
  intro ns
  induction ns with
  | nil => intro b _ good; exact good
  | cons a ns ih =>
    intro b each good
    obtain ⟨b',is,good'⟩ := each a List.mem_cons_self b good
    rw [List.forIn_cons,is]
    exact ih (fun n m => each n (List.mem_cons_of_mem _ m)) good'

/-- What `losers` says of a section. -/
theorem losers_mem {o : ObjectFile} {join : Join Claim} {t : Table Claim} {n : Nat} (h : (o.losers join t).contains n = true) :
    n < o.sections.size ∧ ∃ c k, o.sections[n]!.comdat = some c ∧ c.leader = some k ∧ (o.symbols[k]!).isGlobal = true ∧
      ((t.find? (o.symbols[k]!).name).bind (·.chosen)).any (fun d => d.claim matches .comdat ..) = true := by
  let P : Std.HashSet Nat → Prop := fun out => ∀ n, out.contains n = true → n < o.sections.size ∧ ∃ c k, o.sections[n]!.comdat = some c ∧
    c.leader = some k ∧ (o.symbols[k]!).isGlobal = true ∧
      ((t.find? (o.symbols[k]!).name).bind (·.chosen)).any (fun d => d.claim matches .comdat ..) = true
  suffices P (o.losers join t) from this n h
  unfold ObjectFile.losers
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  refine loop_keeps (P := P) (fun a mem out good => ?_) (fun n m => by simp at m)
  have small : a < o.sections.size := by simpa using mem
  cases hc : o.sections[a]!.comdat with
  | none => exact ⟨out,rfl,good⟩
  | some c =>
    cases hk : c.leader with
    | none => exact ⟨out,by simp [hk],good⟩
    | some k =>
      simp only [hk]
      split
      · rename_i yes
        simp only [Bool.and_eq_true] at yes
        refine ⟨_,rfl,fun n m => ?_⟩
        rw [Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq] at m
        rcases m with rfl | m
        · refine ⟨small,c,k,hc,hk,yes.1,?_⟩
          obtain ⟨d,hd,is⟩ := (Option.any_eq_true ..).mp yes.2
          simp only [Bool.and_eq_true] at is
          exact (Option.any_eq_true ..).mpr ⟨d,hd,is.1⟩
        · exact good n m
      · exact ⟨out,rfl,good⟩

/-- What joining two claims gives: the old one if that stays, and else what the new one is, but for the rule of its group. -/
def Either (old new : Claim) (b : Bool) (c : Claim) : Prop := if b then c = new ∨ (new matches .comdat ..) = true else c = old

theorem join_either (rule : WeakRule) (n : String) (old new : Claim) {b : Bool} {c : Claim} (h : Claim.join rule n old new = .ok (b,c)) :
    Either old new b c := by
  unfold Claim.join at h
  dsimp only at h
  split at h
  · obtain ⟨r,_,h⟩ := bind_ok.mp h
    cases h; cases b <;> simp [Either]
  all_goals
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; simp [Either]; done)
      | (cases h; unfold Either; split <;> simp_all <;> (exfalso; omega))

theorem lax_either (rule : WeakRule) (n : String) (old new : Claim) {b : Bool} {c : Claim} (h : Claim.lax rule n old new = .ok (b,c)) :
    Either old new b c := by
  unfold Claim.lax at h
  split at h
  · rename_i eq; cases h; exact join_either rule n old new eq
  · cases h; rfl

/-- The symbol leads a COMDAT group and has this name. -/
def Leads (o : ObjectFile) (k : Nat) (n : String) : Prop := ∃ s, o.symbols[k]? = some s ∧ s.name = n ∧ (o.leads k).isSome = true

/-- A name that a group defines comes from the leader of one, in the file that the table says. -/
def Led (files : Array Loaded) (n : String) (g : Global Claim) : Prop := ∀ ch, g.chosen = some ch → (ch.claim matches .comdat ..) = true →
  ∃ o, files[ch.file]? = some (.object o) ∧ Leads o ch.symbol n

theorem puts_keep {δ α : Type} {name : α → String} {f : α → Global δ → Result (Global δ)} {Good : String → Global δ → Prop}
    (named : ∀ a g g', f a g = .ok g' → g'.name = g.name) (new : ∀ n, Good n {name := n}) {xs : List α}
    (each : ∀ a ∈ xs, ∀ g g', Good (name a) g → f a g = .ok g' → Good (name a) g') {t u : Table δ} (exact : t.Exact)
    (good : ∀ n g, t.find? n = some g → Good n g) (ok : xs.foldlM (fun t a => t.put (name a) (f a)) t = .ok u) :
    u.Exact ∧ ∀ n g, u.find? n = some g → Good n g := by
  induction xs generalizing t with
  | nil => cases ok; exact ⟨exact,good⟩
  | cons a xs ih =>
    obtain ⟨v,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    obtain ⟨ev,_,g',hf,look⟩ := Table.put_exact exact (named a) one
    refine ih (fun b m => each b (List.mem_cons_of_mem _ m)) ev (fun n g is => ?_) ok
    rw [look] at is
    split at is
    · rename_i e
      cases is; subst e
      refine each a List.mem_cons_self _ _ ?_ hf
      cases h : t.find? (name a) with
      | none => exact new _
      | some g => exact good _ _ h
    · exact good n g is

/-- The claim of a group's leader is all that says `comdat`. -/
theorem offer_leads {o : ObjectFile} {lost : Std.HashSet Nat} {k : Nat} {x : Offer Claim} (h : o.offer lost k = some x)
    (is : (x.claim matches .comdat ..) = true) : x.symbol = k ∧ Leads o k x.name := by
  unfold ObjectFile.offer at h
  cases hs : o.symbols[k]? with
  | none => simp [hs] at h
  | some s =>
    simp only [hs,Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · cases h
    split at h
    · split at h <;> cases h; cases is
    · cases h; cases is
    · cases h; cases is
    · cases h
    · split at h
      · rename_i led
        cases h
        exact ⟨rfl,s,hs,rfl,by rw [led]; rfl⟩
      · split at h <;> cases h; cases is

theorem offer_name {o : ObjectFile} {lost : Std.HashSet Nat} {k : Nat} {x : Offer Claim} (h : o.offer lost k = some x) :
    ∃ s, o.symbols[k]? = some s ∧ x.name = s.name ∧ s.isGlobal = true := by
  unfold ObjectFile.offer at h
  cases hs : o.symbols[k]? with
  | none => simp [hs] at h
  | some s =>
    simp only [hs,Option.bind_eq_bind,Option.bind_some] at h
    refine ⟨s,rfl,?_⟩
    split at h
    · cases h
    · rename_i isGlobal
      refine ⟨?_,by simpa using isGlobal⟩
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; rfl)

/-- Only a symbol in a group that lost offers less. -/
theorem offer_lost {o : ObjectFile} {lost : Std.HashSet Nat} {k : Nat} {x : Offer Claim} (h : o.offer {} k = some x)
    (none_ : o.offer lost k = none) : ∃ s n, o.symbols[k]? = some s ∧ s.location = .inside n ∧ lost.contains n = true := by
  unfold ObjectFile.offer at h none_
  cases hs : o.symbols[k]? with
  | none => simp [hs] at h
  | some s =>
    simp only [hs,Option.bind_eq_bind,Option.bind_some] at h none_
    split at h
    · cases h
    · rename_i isGlobal
      rw [ite_eq_right isGlobal] at none_
      cases loc : s.location with
      | undefined => simp only [loc] at h none_; rw [none_] at h; cases h
      | absolute => simp only [loc] at none_; cases none_
      | common => simp only [loc] at none_; cases none_
      | debug => simp only [loc] at h; cases h
      | inside n =>
        refine ⟨s,n,rfl,loc,?_⟩
        simp only [loc] at none_
        split at none_
        · cases none_
        · split at none_
          · assumption
          · cases none_

/-- **Files agree about the COMDAT groups that they share:** a name in a group of one file is defined in each file that has a group with the
same leader. -/
def Agree (a b : ObjectFile) : Prop := ∀ (n : Nat) (c : Comdat) (k k' : Nat), a.sections[n]? = some (a.sections[n]!) → a.sections[n]!.comdat = some c →
  c.leader = some k → Leads b k' (a.symbols[k]!).name →
    ∀ (j : Nat) (s : Symbol), a.symbols[j]? = some s → s.isGlobal = true → s.location = .inside n → s.name ∈ (b.summary {}).offers.toList.map (·.name)

/-- Names of groups that lost have a definition, if the files agree and what they define is in the table. -/
theorem kept_of {files : Array Loaded} {join : Join Claim} {t : Table Claim} {o : ObjectFile} (led : ∀ n g, t.find? n = some g → Led files n g)
    (agree : ∀ b, .object b ∈ files → Agree o b)
    (has : ∀ b, .object b ∈ files → ∀ n ∈ (b.summary {}).offers.toList.map (·.name), Has t n = true) : Kept join t (.object o) := by
  intro n mem
  simp only [ObjectFile.summary,List.mem_map,List.mem_filterMap] at mem ⊢
  obtain ⟨x,⟨k,small,is⟩,rfl⟩ := mem
  obtain ⟨s,hs,name,isGlobal⟩ := offer_name is
  cases there : o.offer (o.losers join t) k with
  | some y =>
    obtain ⟨s',hs',name',_⟩ := offer_name there
    cases hs.symm.trans hs'
    exact .inl ⟨y,⟨k,small,there⟩,name'.trans name.symm⟩
  | none =>
    obtain ⟨s',a,hs',loc,lost⟩ := offer_lost is there
    cases hs.symm.trans hs'
    obtain ⟨lt,c,k',hc,hk,_,chosen⟩ := losers_mem lost
    obtain ⟨ch,hch,claims⟩ := (Option.any_eq_true ..).mp chosen
    obtain ⟨g,hg,hch⟩ := Option.bind_eq_some_iff.mp hch
    obtain ⟨b,file,leads⟩ := led _ g hg ch hch claims
    have mem := Array.mem_of_getElem? file
    exact .inr (has b mem _ (name ▸ agree b mem a c k' ch.symbol (by rw [getElem!_pos o.sections a lt]; exact Array.getElem?_eq_getElem lt)
      hc hk leads k s hs isGlobal loc))

/-- A file that is let into the table keeps this. -/
theorem led_add {rule : Bool × WeakRule} {files : Array Loaded} {t u : Table Claim} {s : Summary Claim} {f : Loaded}
    (led : ∀ n g, t.find? n = some g → Led files n g) (size : t.files.size = files.size) (exact : t.Exact)
    (own : ∀ x ∈ s.offers, (x.claim matches .comdat ..) = true → ∃ o, f = .object o ∧ Leads o x.symbol x.name)
    (ok : t.add (if rule.1 then Claim.lax rule.2 else Claim.join rule.2) s = .ok u) :
    ∀ n g, u.find? n = some g → Led (files.push f) n g := by
  obtain ⟨v,one,two⟩ := bind_ok.mp ok
  have here : (files.push f)[t.files.size]? = some f := by rw [size]; exact Array.getElem?_push_size
  have before : ∀ n g, t.find? n = some g → Led (files.push f) n g := fun n g is ch hch claims => by
    obtain ⟨o,file,leads⟩ := led n g is ch hch claims
    exact ⟨o,by rw [Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp file).1]; simpa using (Array.getElem?_eq_some_iff.mp file).2,leads⟩
  have either : ∀ {n old new b c}, (if rule.1 then Claim.lax rule.2 else Claim.join rule.2) n old new = .ok (b,c) → Either old new b c := by
    intro n old new b c h
    split at h
    · exact lax_either _ _ _ _ h
    · exact join_either _ _ _ _ h
  obtain ⟨ev,good⟩ := puts_keep (Good := Led (files.push f)) (fun x g g' h => by
      unfold Table.define at h
      split at h
      · cases h; rfl
      · split at h <;> cases h; rfl) (fun n ch h => by cases h) (fun x mem g g' good h => by
      intro ch hch claims
      have mine : (x.claim matches .comdat ..) = true → ∃ o, (files.push f)[t.files.size]? = some (.object o) ∧ Leads o x.symbol x.name := fun is => by
        obtain ⟨o,rfl,leads⟩ := own x (by simpa using mem) is
        exact ⟨o,here,leads⟩
      unfold Table.define at h
      split at h
      · cases h; cases hch; exact mine claims
      · rename_i c hc
        split at h
        · cases h
        · rename_i replace claim joined
          cases h
          have either := either joined
          cases replace with
          | true => cases hch; exact mine (either.elim (fun e => e ▸ claims) id)
          | false => cases hch; cases (show claim = c.claim from either); exact good c hc claims) (t := {t with files := t.files.push s.path}) exact before one
  exact (puts_keep (Good := Led (files.push f)) (fun x g g' h => by cases h; rfl) (fun n ch h => by cases h)
    (fun x _ g g' good h => by cases h; exact good) ev good two).2

/-! ## The whole queue -/

/-- The file that a piece of work loads. -/
def Setting.input (g : Setting) : Job → Option Input
  | .file i => some (g.file i)
  | .member m _ => some (g.member m)
  | .library _ => none

def asLoaded : Input → Option Loaded
  | .object o => some (.object o)
  | .import i => some (.import i)
  | _ => none

/-- The files that `jobs` loaded. -/
def Setting.loads (g : Setting) (jobs : List Job) : List Loaded := jobs.filterMap fun j => (g.input j).bind asLoaded

/-- The files so far. -/
structure Filed (P : ObjectFile → Prop) (r : Resolved) : Prop where
  size : r.table.files.size = r.files.size
  led : ∀ n g, r.table.find? n = some g → Led r.files n g
  has : ∀ b, .object b ∈ r.files → ∀ n ∈ (b.summary {}).offers.toList.map (·.name), Has r.table n = true
  among : ∀ b, .object b ∈ r.files → P b

variable {P : ObjectFile → Prop}

theorem Filed.ask {r t : Resolved} {names : List String} (h : Filed P r) (exact : r.table.Exact) (ok : r.ask names = .ok t) :
    Filed P t ∧ t.files = r.files ∧ t.table.Exact := by
  obtain ⟨v,need,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨e,files,has,_⟩ := need_names (by simp) exact need
  refine ⟨⟨by simp only [files]; exact h.size,?_,fun b m n mem => by rw [has]; exact h.has b m n mem,h.among⟩,rfl,e⟩
  exact (puts_keep (Good := Led r.files) (fun x g g' h => by cases h; rfl) (fun n ch h => by cases h)
    (fun x _ g g' good h => by cases h; exact good) exact h.led need).2

theorem Filed.load {r t : Resolved} {x : Input} (h : Filed P r) (exact : r.table.Exact) (own : ∀ o, x = .object o → P o)
    (kept : Kept r.join r.table x) (ok : r.load x = .ok t) : ∃ f, asLoaded x = some f ∧ t.files = r.files.push f ∧ Filed P t := by
  have rule : r.join = if (r.lax,r.weaks).1 then Claim.lax (r.lax,r.weaks).2 else Claim.join (r.lax,r.weaks).2 := rfl
  cases x with
  | other | archive => cases ok
  | «import» i =>
    obtain ⟨u,add,ok⟩ := bind_ok.mp ok
    cases ok
    have led := led_add (f := .import i) h.led h.size exact (fun x mem is => by
      simp only [ImportFile.summary] at mem
      split at mem <;> simp at mem
      · subst mem; cases is
      · rcases mem with rfl | rfl <;> cases is) (rule ▸ add)
    obtain ⟨_,has,_⟩ := add_names (fun d m => by simp [ImportFile.summary] at m) exact add
    refine ⟨_,rfl,rfl,⟨?_,led,fun b m n mem => ?_,fun b m => ?_⟩⟩
    · rw [Array.size_push,← h.size]; exact add_files (fun d m => by simp [ImportFile.summary] at m) exact add
    · rw [has,h.has b (by simpa using m) n mem]; rfl
    · exact h.among b (by simpa using m)
  | object o =>
    obtain ⟨u,add,ok⟩ := bind_ok.mp ok
    have led := led_add (f := .object o) h.led h.size exact (fun x mem is => by
      simp only [ObjectFile.summary,List.mem_toArray,List.mem_filterMap] at mem
      obtain ⟨k,_,mem⟩ := mem
      obtain ⟨rfl,leads⟩ := offer_leads mem is
      exact ⟨o,rfl,leads⟩) (rule ▸ add)
    obtain ⟨e,has,_⟩ := add_names (summary_demands o _).2 exact add
    have filed : Filed P {r with table := u, files := r.files.push (.object o)} := by
      refine ⟨?_,led,fun b m n mem => ?_,fun b m => ?_⟩
      · simp only [Array.size_push,← h.size]; exact add_files (summary_demands o _).2 exact add
      · rw [has]
        rcases Array.mem_push.mp m with m | m
        · rw [h.has b m n mem]; rfl
        · cases m
          rcases kept n mem with m | m <;> simp [m]
      · rcases Array.mem_push.mp m with m | m
        · exact h.among b m
        · cases m; exact own _ rfl
    obtain ⟨f,same,_⟩ := filed.ask e ok
    exact ⟨_,rfl,same,f⟩

theorem fold_loaded {α : Type} {f : State → α → State} (one : ∀ s a, (f s a).loaded = s.loaded) (l : List α) (s : State) :
    (l.foldl f s).loaded = s.loaded := fold_same State.loaded one l s

theorem take_loaded (s : State) (r : Reads) : (s.take r).loaded = s.loaded := by
  unfold State.take
  rw [fold_loaded (fun s p => by unfold State.declare; split <;> rfl),fold_loaded (f := State.ban) (fun _ _ => rfl),fold_loaded (fun s l => by unfold State.ask; split <;> rfl),fold_loaded (fun s id => by
    unfold State.refer
    split
    · rfl
    · dsimp only
      split
      · rfl
      · split <;> rfl),fold_loaded (f := State.define) (fun _ _ => rfl)]

theorem offers_loaded (rows : List (Nat × Member)) (s : State) : (rows.foldl State.offer s).loaded = s.loaded :=
  fold_loaded (fun s x => by
    unfold State.offer
    split
    · rfl
    · dsimp only
      split <;> rfl) rows s

/-- **Bald and the Lean linker load the same files in the same order,** from any point at which they agree. -/
theorem drains_same (placed : g.Placed) (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b)
    (files : ∀ i, g.Describes L libs (g.file i) (g.w.file i)) (members : ∀ m, M m → g.Describes L libs (g.member m) (g.w.member m))
    (index : ∀ l, L l → g.rows l = (g.w.index l).map (fun x => (g.spell x.1,g.place x.2)) ∧ ∀ x ∈ g.w.index l, x.1 < g.names ∧ M x.2)
    (inputs : ∀ j o, g.input j = some (.object o) → P o) (agree : ∀ a b, P a → P b → Agree a b)
    {s t : State} (run : State.Drains g.w s t) :
    ∀ {c : Choosing} {pool : Pool Task} {work : List Task} {r : Choosing × Pool Task} {base : List Loaded}, Sim g M L libs s c pool work →
      Filed P c.resolved → c.resolved.files.toList = base ++ g.loads s.loaded →
      Runs c pool work r → Sim g M L libs t r.1 r.2 [] ∧ Filed P r.1.resolved ∧ r.1.resolved.files.toList = base ++ g.loads t.loaded := by
  -- One file, from either place.
  have file : ∀ {s : State} {js : List Job} {j : Job} {x : Input} {rd : Reads} {c d : Choosing} {pool : Pool Task} {work : List Task} {base : List Loaded}
      {asked : List Nat}, g.input j = some x → g.Describes L libs x rd → Sim g M L libs s c pool work → Filed P c.resolved →
      c.resolved.files.toList = base ++ g.loads js → c.load x = .ok (d,asked) →
      Sim g M L libs (s.take rd) d (pool.take asked).1 (work ++ (pool.take asked).2) ∧ Filed P d.resolved ∧
        d.resolved.files.toList = base ++ g.loads (js ++ [j]) := by
    intro s js j x rd c d pool work base asked is describes sim filed same ok
    have own : ∀ o, x = .object o → P o := fun o e => inputs j o (e ▸ is)
    have kept : Kept c.resolved.join c.resolved.table x := by
      cases x with
      | object o => exact kept_of filed.led (fun b m => agree o b (own o rfl) (filed.among b m)) filed.has
      | _ => trivial
    have sim' := sim.load placed spells describes kept ok
    obtain ⟨r,loads,rest⟩ := bind_ok.mp ok
    obtain ⟨f,as_,files,filed'⟩ := filed.load sim.named.exact_ own kept loads
    obtain ⟨w,is_⟩ : ∃ w, d.resolved = {r with wanted := w} := by
      clear loads files filed' sim' kept own describes is
      cases x <;> cases rest <;> exact ⟨_,rfl⟩
    rw [is_]
    refine ⟨sim',⟨filed'.size,filed'.led,filed'.has,filed'.among⟩,?_⟩
    rw [files,Array.toList_push,same]
    simp [Setting.loads,is,as_]
  induction run with
  | done empty =>
    intro c pool work r base sim filed same run
    have work_ := sim.pooled.work
    rw [empty] at work_
    cases work_
    cases Runs.done run
    exact ⟨sim,filed,same⟩
  | @next s t j js front rest ih =>
    intro c pool work r base sim filed same run
    have work_ := sim.pooled.work
    have real := sim.pooled.real
    rw [front] at work_ real
    have ahead : ∀ j ∈ js, Real M L j := fun j m => real j (List.mem_cons_of_mem _ m)
    have named : ∀ (l : List Job) (p : Member → Bool), Named g {s with queue := js, loaded := l, pulled := p} c.resolved.table c.suppliers :=
      fun l p => ⟨sim.named.exact_,sim.named.has,sim.named.asks,sim.named.offered,sim.named.open_⟩
    -- The state without its first piece of work.
    have less : ∀ (l : List Job) (p : Member → Bool) (es : List Task), (∀ m, (p m = true ∨ ∃ a, .member m a ∈ js) ↔ s.takes m) → Matches g p js es →
        Sim g M L libs {s with queue := js, loaded := l, pulled := p} c pool es := by
      intro l p es takes matches_
      refine ⟨named l p,⟨sim.pooled.aliased,fun id on none_ => ?_,sim.pooled.offered,fun m real => ?_,sim.pooled.shelves,matches_,ahead⟩,sim.libraries,sim.bars,sim.alts⟩
      · obtain ⟨m,is,taken⟩ := sim.pooled.settled id on none_
        exact ⟨m,is,(takes m).mpr taken⟩
      · have := sim.pooled.members m real
        simpa only [State.takes,takes] using this
    cases work_ with
    | @file _ i _ es rest_ =>
      obtain ⟨d,asked,one,run⟩ := Runs.step run
      obtain ⟨sim',filed',same'⟩ := file (j := .file i) rfl (files i)
        (less (s.loaded ++ [.file i]) s.pulled es (fun m => by simp [State.takes,front]) rest_) filed same one
      exact ih sim' filed' (by rw [same']; simp only [State.step,take_loaded]) run
    | @library _ l _ es rest_ =>
      obtain ⟨d,asked,one,run⟩ := Runs.step run
      obtain ⟨rows,all⟩ := index l (real _ List.mem_cons_self)
      rw [rows] at one
      have sim' := (less s.loaded s.pulled es (fun m => by simp [State.takes,front]) rest_).offer placed spells all one
      cases one
      exact ih sim' filed (by simp only [State.step,offers_loaded]; exact same) run
    | @fresh _ m a _ es new rest_ =>
      obtain ⟨d,asked,one,run⟩ := Runs.step run
      obtain ⟨sim',filed',same'⟩ := file (j := .member m a) rfl (members m (real _ List.mem_cons_self))
        (less (s.loaded ++ [.member m a]) (mark s.pulled m) es (fun m' => by simp [State.takes,front]; grind) rest_) filed same one
      refine ih ?_ filed' (by rw [same']; simp [State.step,new,take_loaded]) run
      simpa [State.step,new] using sim'
    | @again _ m a _ _ old rest_ =>
      refine ih ?_ filed ?_ run
      · simpa [State.step,old] using less s.loaded s.pulled work (fun m' => by simp [State.takes,front]; grind) rest_
      · simpa [State.step,old] using same

/-! ## Fallbacks -/

namespace State

/-- The name gets a fallback, which is referred to. -/
def alias (s : State) (from_ to : Nat) : State := {s with aliased := mark s.aliased from_, settled := mark s.settled from_}.refer to

/-- Whether a name gets its fallback now: it has no meaning, no library that was read offers it, and the fallback is there. -/
def ready (s : State) (from_ to : Nat) : Bool :=
  s.needed from_ && !s.closed from_ && (s.provider from_).isNone && (s.closed to || (s.provider to).isSome)

/-- One round over the fallbacks, in the order of the names. -/
def fallbacks (s : State) (pairs : List (Nat × Nat)) : State := pairs.foldl (fun s p => if s.ready p.1 p.2 then s.alias p.1 p.2 else s) s
#print axioms drains_same

end State

theorem Named.contains {s : State} {t : Table Claim} {by_ : Suppliers} (h : Named g s t by_) {id : Nat} (small : id < g.names)
    (no : s.defined id = false) : by_.contains (g.spell id) = (s.provider id).isSome := by
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  cases p : s.provider id with
  | some m => rw [h.offered id small m p]; rfl
  | none =>
    rcases h.open_ id small p with yes | none_
    · rw [no] at yes; cases yes
    · rw [none_]; rfl

theorem Named.offers {s : State} {c : Choosing} (h : Named g s c.resolved.table c.suppliers) {id : Nat} (small : id < g.names) :
    c.offers (g.spell id) = (s.closed id || (s.provider id).isSome) := by
  have has : ((c.resolved.table.find? (g.spell id)).bind (·.chosen)).isSome = s.closed id := by
    rw [← h.has id small]; unfold Has; cases c.resolved.table.find? (g.spell id) <;> rfl
  unfold Choosing.offers
  rw [has]
  cases d : s.defined id with
  | true => simp [State.closed,d]
  | false => rw [h.contains small d,Bool.or_comm]

/-- The two decide alike when a name gets its fallback. -/
theorem Named.ready {s : State} {c : Choosing} (h : Named g s c.resolved.table c.suppliers) {a b : Nat} (sa : a < g.names) (sb : b < g.names) :
    (c.resolved.table.missing (g.spell a) && !c.suppliers.contains (g.spell a) && c.offers (g.spell b)) = s.ready a b := by
  unfold State.ready
  rw [missing_eq,h.has a sa,h.offers sb]
  cases k : s.closed a with
  | true => simp
  | false =>
    have : s.defined a = false := by simp only [State.closed,Bool.or_eq_false_iff] at k; exact k.1
    rw [h.asks a sa k,h.contains sa this]
    cases s.provider a <;> simp

/-- The file that stands for a fallback. -/
theorem alternate_describes {a b : Nat} (sa : a < g.names) (sb : b < g.names) :
    g.Describes L libs (.object (alternate (g.spell a,g.spell b))) ⟨[a],[b],[],[],[]⟩ := by
  refine .object (by simpa using ⟨sa,sb⟩) (fun n => ?_) ?_ ?_ (by simp) ?_ (by simp [alternatesOf,alternate,ObjectFile.values,ObjectFile.words]) (by simp)
  · simp [ObjectFile.summary,alternate,List.range_succ,ObjectFile.offer,Symbol.isGlobal]
  · simp [needsOf,alternate,Symbol.needs,Symbol.isGlobal,ObjectFile.values,ObjectFile.words]
  · simp [alternate,ObjectFile.libraries,ObjectFile.words]
  · simp [alternate,ObjectFile.libraries,ObjectFile.words,leavesOut]

/-- **A name gets its fallback.** For the Lean linker that is one more file, which has the name. -/
theorem Sim.alias (placed : g.Placed) (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b) {s : State} {c d : Choosing}
    {pool : Pool Task} {work : List Task} (h : Sim g M L libs s c pool work) {a b : Nat} (sa : a < g.names) (sb : b < g.names)
    (needed : s.needed a = true) (closed : s.closed a = false) (none_ : s.provider a = none) (ne : b ≠ a) {asked : List Nat}
    (ok : c.load (.object (alternate (g.spell a,g.spell b))) = .ok (d,asked)) :
    Sim g M L libs (s.alias a b) d (pool.take asked).1 (work ++ (pool.take asked).2) := by
  have kept : Kept c.resolved.join c.resolved.table (.object (alternate (g.spell a,g.spell b))) := by
    intro n mem
    refine .inl ?_
    simp [ObjectFile.summary,alternate,List.range_succ,ObjectFile.offer,Symbol.isGlobal] at mem ⊢
    exact mem
  have step := h.load placed spells (alternate_describes sa sb) kept ok
  obtain ⟨no,noalias⟩ : s.defined a = false ∧ s.aliased a = false := by simpa [State.closed] using closed
  have new : c.suppliers.contains (g.spell a) = false := by rw [h.named.contains sa no,none_]; rfl
  -- Bald's state differs from that after a file only in what it calls the name.
  let u := s.take ⟨[a],[b],[],[],[]⟩
  have same : (s.alias a b).needed = u.needed ∧ (s.alias a b).provider = u.provider ∧ (s.alias a b).read = u.read ∧ (s.alias a b).pulled = u.pulled ∧
      (s.alias a b).queue = u.queue ∧ (∀ id, (s.alias a b).closed id = u.closed id) ∧ (∀ id, u.defined id = (decide (id = a) || s.defined id)) ∧
      (s.alias a b).defined = s.defined ∧ (∀ id, (s.alias a b).settled id = (decide (id = a) || u.settled id)) ∧
      (∀ id, (s.alias a b).aliased id = (decide (id = a) || s.aliased id)) ∧ u.aliased = s.aliased := by
    simp only [u,State.take,State.alias,List.foldl_cons,List.foldl_nil,State.refer,State.define,mark,decide_eq_false ne,Bool.false_or,State.closed]
    split
    · refine ⟨rfl,rfl,rfl,rfl,rfl,fun id => ?_,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
      dsimp only [mark]; cases decide (id = a) <;> cases s.defined id <;> cases s.aliased id <;> rfl
    · split
      · refine ⟨rfl,rfl,rfl,rfl,rfl,fun id => ?_,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
        dsimp only [mark]; cases decide (id = a) <;> cases s.defined id <;> cases s.aliased id <;> rfl
      · cases s.provider b with
        | none =>
          refine ⟨rfl,rfl,rfl,rfl,rfl,fun id => ?_,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
          dsimp only [mark]; cases decide (id = a) <;> cases s.defined id <;> cases s.aliased id <;> rfl
        | some m =>
          refine ⟨rfl,rfl,rfl,rfl,rfl,fun id => ?_,fun _ => rfl,rfl,fun id => ?_,fun _ => rfl,rfl⟩
          · dsimp only [State.fetch,mark]; cases decide (id = a) <;> cases s.defined id <;> cases s.aliased id <;> rfl
          · dsimp only [State.fetch,mark]; cases decide (id = a) <;> cases decide (id = b) <;> cases s.settled id <;> rfl
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ := same
  have takes : ∀ m, (s.alias a b).takes m ↔ u.takes m := fun m => by simp only [State.takes,e4,e5]
  have suppliers : d.suppliers = c.suppliers := by
    obtain ⟨_,_,rest⟩ := bind_ok.mp ok
    cases rest; rfl
  have offers : u.provider = s.provider := by rw [← e2]; exact (refers_same [b] _).2.2.1
  refine ⟨⟨step.named.exact_,fun id sm => (step.named.has id sm).trans (e6 id).symm,fun id sm no => ?_,fun id sm m is => ?_,fun id sm none' => ?_⟩,
    ⟨fun id is => ?_,fun id on none' => ?_,fun id m is => step.pooled.offered id m (by rw [← e2]; exact is),fun m real => ?_,fun l real => ?_,?_,?_⟩,
    step.libraries,fun n l real there => ?_,by
      obtain ⟨all,is,dec,small⟩ := step.alts
      refine ⟨all,is,?_,small⟩
      rw [← dec]
      show (_ : State).declared = _
      rw [State.alias,refer_declared,State.take]
      simp only [List.foldl_nil,List.foldl_cons,refer_declared,State.define]⟩
  · rw [e1]; exact step.named.asks id sm ((e6 id).symm.trans no)
  · exact step.named.offered id sm m (by rw [← e2]; exact is)
  · rcases step.named.open_ id sm (by rw [← e2]; exact none') with yes | yes
    · have yes : u.defined id = true := yes
      rw [e7] at yes
      by_cases e : id = a
      · subst e
        refine .inr ?_
        rw [suppliers]
        rw [Std.HashMap.contains_eq_isSome_getElem?] at new
        exact Option.not_isSome_iff_eq_none.mp (by rw [new]; simp)
      · exact .inl (by rw [e8]; simpa [e] using yes)
    · exact .inr yes
  · rw [e10] at is; rw [e9]
    by_cases e : id = a
    · simp [e]
    · have : u.settled id = true := step.pooled.aliased id (by rw [show (s.take ⟨[a],[b],[],[],[]⟩).aliased = _ from e11]; simpa [e] using is)
      simp [this]
  · rw [e10,Bool.or_eq_false_iff] at none'
    rw [e9,none'.1,Bool.false_or] at on
    obtain ⟨m,is,taken⟩ := step.pooled.settled id on (by rw [show (s.take ⟨[a],[b],[],[],[]⟩).aliased = _ from e11]; exact none'.2)
    exact ⟨m,by rw [e2]; exact is,(takes m).mpr taken⟩
  · rw [takes]; exact step.pooled.members m real
  · rw [e3]; exact step.pooled.shelves l real
  · rw [e4,e5]; exact step.pooled.work
  · rw [e5]; exact step.pooled.real
  · rw [step.bars n l real there,State.take,declares_eq,bans_eq,fold_same State.barred ask_barred,fold_same State.barred refer_barred,
      fold_same State.barred (f := State.define) (fun _ _ => rfl),State.alias,refer_barred]
    simp

/-- A round that goes through the pairs and gives those names their fallbacks that `pick` says. -/
def State.pass (pick : State → Nat × Nat → Bool) (s : State) (pairs : List (Nat × Nat)) : State :=
  pairs.foldl (fun s p => if pick s p then s.alias p.1 p.2 else s) s

/-- Whether such a round gives any. -/
def State.passes (pick : State → Nat × Nat → Bool) : State → List (Nat × Nat) → Bool
  | _, [] => false
  | s, p::ps => pick s p || State.passes pick (if pick s p then s.alias p.1 p.2 else s) ps

/-- **A round over the fallbacks.** The Lean linker's `substituteReady` goes through the same names, if it decides like `pick`. `I` is what that needs. -/
theorem Sim.pass (placed : g.Placed) (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b)
    (stands : ∀ a < g.names, ∀ b < g.names, P (alternate (g.spell a,g.spell b))) {there : Choosing → String → Bool} {pick : State → Nat × Nat → Bool}
    {I : State → Choosing → Prop} (pairs : List (Nat × Nat)) (small : ∀ p ∈ pairs, p.1 < g.names ∧ p.2 < g.names)
    (decides : ∀ {s c}, I s c → Named g s c.resolved.table c.suppliers → ∀ p ∈ pairs,
      (c.resolved.table.missing (g.spell p.1) && !c.suppliers.contains (g.spell p.1) && there c (g.spell p.2)) = pick s p)
    (picks : ∀ {s c}, I s c → ∀ p ∈ pairs, pick s p = true → s.needed p.1 = true ∧ s.closed p.1 = false ∧ s.provider p.1 = none ∧ p.2 ≠ p.1)
    (keeps : ∀ {s c d}, I s c → ∀ p ∈ pairs, pick s p = true → d.alternates = c.alternates → I (s.alias p.1 p.2) d) :
    ∀ {s : State} {c d : Choosing} {pool : Pool Task} {work : List Task} {asked : List Nat}, I s c →
    Sim g M L libs s c pool work → Filed P c.resolved → c.substituteReady there (pairs.map fun p => (g.spell p.1,g.spell p.2)) = .ok (d,asked) →
      Sim g M L libs (s.pass pick pairs) d (pool.take asked).1 (work ++ (pool.take asked).2) ∧ Filed P d.resolved ∧ d.alternates = c.alternates ∧
        ∃ more, d.resolved.files.toList = c.resolved.files.toList ++ more ∧ (∀ f ∈ more, ∃ p ∈ pairs, f = .object (alternate (g.spell p.1,g.spell p.2))) ∧
          (more = [] ↔ State.passes pick s pairs = false) ∧ (more = [] → s.pass pick pairs = s ∧ asked = []) := by
  induction pairs with
  | nil =>
    intro s c d pool work asked _ sim filed ok
    cases ok
    exact ⟨by simpa [State.pass,Pool.take] using sim,filed,rfl,[],by simp,by simp,by simp [State.passes],fun _ => ⟨rfl,rfl⟩⟩
  | cons p pairs ih =>
    intro s c d pool work asked inv sim filed ok
    obtain ⟨sa,sb⟩ := small p List.mem_cons_self
    have rest := @ih (fun q m => small q (List.mem_cons_of_mem _ m)) (fun i n q m => decides i n q (List.mem_cons_of_mem _ m))
      (fun i q m => picks i q (List.mem_cons_of_mem _ m)) (fun i q m => keeps i q (List.mem_cons_of_mem _ m))
    have decide_ := decides inv sim.named p List.mem_cons_self
    simp only [List.map_cons,Choosing.substituteReady] at ok
    rw [decide_] at ok
    have next : s.pass pick (p::pairs) = (if pick s p then s.alias p.1 p.2 else s).pass pick pairs := rfl
    rw [next]
    cases ready : pick s p with
    | false =>
      rw [ready] at ok
      obtain ⟨a,b,e,more,same,which,any_,none_⟩ := rest inv sim filed ok
      exact ⟨a,b,e,more,same,fun f m => by obtain ⟨q,m,e⟩ := which f m; exact ⟨q,List.mem_cons_of_mem _ m,e⟩,by simpa [State.passes,ready] using any_,none_⟩
    | true =>
      rw [ready] at ok
      obtain ⟨⟨e,now⟩,one,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨f,later⟩,two,ok⟩ := bind_ok.mp ok
      cases ok
      obtain ⟨p1,p2,p3,p4⟩ := picks inv p List.mem_cons_self ready
      have sim' := sim.alias placed spells sa sb p1 p2 p3 p4 one
      obtain ⟨r,loads,rest'⟩ := bind_ok.mp one
      have kept : Kept c.resolved.join c.resolved.table (.object (alternate (g.spell p.1,g.spell p.2))) := by
        intro n mem
        refine .inl ?_
        simp [ObjectFile.summary,alternate,List.range_succ,ObjectFile.offer,Symbol.isGlobal] at mem ⊢
        exact mem
      obtain ⟨x,as_,files,filed'⟩ := filed.load sim.named.exact_ (fun o e => by cases e; exact stands _ sa _ sb) kept loads
      obtain ⟨⟨w,is⟩,alts⟩ : (∃ w, e.resolved = {r with wanted := w}) ∧ e.alternates = c.alternates := by
        cases rest'; exact ⟨⟨_,rfl⟩,by simp [alternate,ObjectFile.values,ObjectFile.words]⟩
      cases as_
      obtain ⟨a,b,e',more,same,which,_,_⟩ := rest (keeps inv p List.mem_cons_self ready alts) sim' (is ▸ ⟨filed'.size,filed'.led,filed'.has,filed'.among⟩) two
      refine ⟨?_,b,e'.trans alts,.object (alternate (g.spell p.1,g.spell p.2)) :: more,?_,?_,by simp [State.passes,ready],by simp⟩
      · rw [take_append]; simpa only [List.append_assoc,ite_true] using a
      · rw [same,is,files]; simp
      · intro f m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨p,List.mem_cons_self,rfl⟩
        · obtain ⟨q,m,e⟩ := which f m; exact ⟨q,List.mem_cons_of_mem _ m,e⟩

end PeQueue
