/-! What identical code folding may do to a program, on an abstract machine.

A folded link keeps one of several equal functions and redirects the others to
it. A program can tell the difference only through addresses. The rule here is
that at most one function in each class has its address taken. The theorem
says that the folded program then behaves exactly like the original program in
some layout with separate functions: every step, event, computed address and
address comparison is the same.

The machine is a parameter. It sees the bytes of the current function and the
values of its relocated address fields. It does not see where the function is,
nor the position of a return address. Code that computes its own address without
a relocation is outside the model, as are programs that inspect return addresses. -/
namespace LinkIdentical

/-- What a relocation refers to: a position in a function or data section `F`,
or something that folding does not touch. -/
inductive Place (F N : Type) where
  | code (f : F) (off : Nat)
  | other (n : N)
deriving DecidableEq

/-- `direct` marks the target of a call or a jump. All other fields give the
program an address. -/
structure Ref (F N : Type) where
  offset : Nat
  kind : Nat
  direct : Bool
  place : Place F N
deriving DecidableEq

structure Body (F N : Type) where
  data : List UInt8
  refs : List (Ref F N)
deriving DecidableEq

variable {F N : Type}

def Place.map (rep : F → F) : Place F N → Place F N
  | .code f off => .code (rep f) off
  | .other n => .other n

def Ref.map (rep : F → F) (r : Ref F N) : Ref F N := {r with place := r.place.map rep}
def Body.map (rep : F → F) (b : Body F N) : Body F N := {b with refs := b.refs.map (Ref.map rep)}

abbrev Program (F N : Type) := F → Option (Body F N)

/-- Every function has the contents of its representative, up to
representatives. Functions with a taken address stay apart. -/
structure Sound (code : Program F N) (taken : List F) (rep : F → F) : Prop where
  same : ∀ f, (code f).map (Body.map rep) = (code (rep f)).map (Body.map rep)
  fixed : ∀ f, rep (rep f) = rep f
  recorded : ∀ f b, code f = some b → ∀ r ∈ b.refs, r.direct = false → ∀ g off, r.place = .code g off → g ∈ taken
  apart : ∀ f ∈ taken, ∀ g ∈ taken, rep f = rep g → f = g

/-- The folded program. Only representatives are ever reached. -/
def folded (code : Program F N) (rep : F → F) : Program F N := fun f => (code (rep f)).map (Body.map rep)

/-! ## Machine -/

/-- The effect of one step. `k` is the number of a relocated field. -/
inductive Act (State Event : Type) where
  | next (off : Nat) (s : State) (e : Option Event)
  | jump (k : Nat) (s : State) (e : Option Event)
  | call (k back : Nat) (s : State) (e : Option Event)
  | jumpTo (address : Nat) (s : State) (e : Option Event)
  | callTo (address back : Nat) (s : State) (e : Option Event)
  | ret (s : State) (e : Option Event)
  | halt

/-- A relocated field as the machine sees it: position, type, and the address
for fields that hold one. -/
abbrev Field := Nat × Nat × Option Nat

abbrev Machine (State Event : Type) := List UInt8 → List Field → Nat → State → Act State Event

structure Layout (F N : Type) where
  base : F → Nat
  size : F → Nat
  other : N → Nat

def Layout.value (l : Layout F N) : Place F N → Nat
  | .code f off => l.base f+off
  | .other n => l.other n

def Layout.field (l : Layout F N) (r : Ref F N) : Field :=
  (r.offset,r.kind,if r.direct then none else some (l.value r.place))

/-- An indirect branch reaches the function whose address was taken. -/
def Layout.find (l : Layout F N) (taken : List F) (a : Nat) : Option (F × Nat) :=
  (taken.find? fun f => decide (l.base f ≤ a ∧ a < l.base f+l.size f)).map fun f => (f,a-l.base f)

structure Point (F State : Type) where
  at' : F
  off : Nat
  stack : List (F × Nat)
  state : State

variable {State Event : Type}

def target (b : Body F N) (k : Nat) : Option (F × Nat) :=
  match b.refs[k]? with
  | some ⟨_,_,true,.code f off⟩ => some (f,off)
  | _ => none

def step (m : Machine State Event) (code : Program F N) (l : Layout F N) (taken : List F) (p : Point F State) :
    Option (Point F State × Option Event) :=
  match code p.at' with
  | none => none
  | some b => match m b.data (b.refs.map l.field) p.off p.state with
    | .next off s e => some (⟨p.at',off,p.stack,s⟩,e)
    | .jump k s e => (target b k).map fun t => (⟨t.1,t.2,p.stack,s⟩,e)
    | .call k back s e => (target b k).map fun t => (⟨t.1,t.2,(p.at',back)::p.stack,s⟩,e)
    | .jumpTo a s e => (l.find taken a).map fun t => (⟨t.1,t.2,p.stack,s⟩,e)
    | .callTo a back s e => (l.find taken a).map fun t => (⟨t.1,t.2,(p.at',back)::p.stack,s⟩,e)
    | .ret s e => match p.stack with
      | [] => none
      | t::rest => some (⟨t.1,t.2,rest,s⟩,e)
    | .halt => none

/-- The events of the first `n` steps, and the final machine state. -/
def run (m : Machine State Event) (code : Program F N) (l : Layout F N) (taken : List F) :
    Nat → Point F State → List (Option Event) × State
  | 0, p => ([],p.state)
  | n+1, p => match step m code l taken p with
    | none => ([],p.state)
    | some (q,e) => let (es,s) := run m code l taken n q; (e::es,s)

/-! ## Equivalence -/

def Point.map (rep : F → F) (p : Point F State) : Point F State :=
  ⟨rep p.at',p.off,p.stack.map fun (f,off) => (rep f,off),p.state⟩

/-- Equal addresses for every function with a taken address. Its folded copy
is the representative. -/
structure Agrees (taken : List F) (rep : F → F) (l l' : Layout F N) : Prop where
  base : ∀ f ∈ taken, l.base f = l'.base (rep f)
  size : ∀ f ∈ taken, l.size f = l'.size (rep f)
  other : l.other = l'.other

theorem find_map {taken : List F} {rep : F → F} {l l' : Layout F N} (h : Agrees taken rep l l') (a : Nat) :
    l'.find (taken.map rep) a = (l.find taken a).map fun (f,off) => (rep f,off) := by
  have base := h.base
  have size := h.size
  clear h
  induction taken with
  | nil => rfl
  | cons f fs ih =>
    have b := base f List.mem_cons_self
    have s := size f List.mem_cons_self
    have rest := ih (fun g mem => base g (List.mem_cons_of_mem _ mem)) (fun g mem => size g (List.mem_cons_of_mem _ mem))
    unfold Layout.find at rest ⊢
    simp only [List.map_cons,List.find?_cons,← b,← s]
    by_cases hit : l.base f ≤ a ∧ a < l.base f+l.size f
    · simp [hit,← b]
    · simpa [hit] using rest

theorem target_map (rep : F → F) (b : Body F N) (k : Nat) :
    target (b.map rep) k = (target b k).map fun (f,off) => (rep f,off) := by
  unfold target Body.map
  simp only [List.getElem?_map]
  cases h : b.refs[k]? with
  | none => rfl
  | some r =>
    obtain ⟨o,kind,direct,place⟩ := r
    cases direct <;> cases place <;> rfl

theorem fields_map {taken : List F} {rep : F → F} {l l' : Layout F N}
    (h : Agrees taken rep l l') {b : Body F N}
    (rec : ∀ r ∈ b.refs, r.direct = false → ∀ g off, r.place = .code g off → g ∈ taken) :
    (b.map rep).refs.map l'.field = b.refs.map l.field := by
  unfold Body.map
  simp only [List.map_map]
  apply List.map_congr_left
  intro r mem
  obtain ⟨o,kind,direct,place⟩ := r
  cases direct with
  | true => rfl
  | false =>
    cases place with
    | other n => simp [Ref.map,Place.map,Layout.field,Layout.value,h.other]
    | code g off =>
      have := h.base g (rec _ mem rfl g off rfl)
      simp [Ref.map,Place.map,Layout.field,Layout.value,this]

theorem folded_at {code : Program F N} {taken : List F} {rep : F → F} (h : Sound code taken rep) (f : F) :
    folded code rep (rep f) = (code f).map (Body.map rep) := by
  unfold folded
  rw [h.fixed,← h.same]

theorem step_map (m : Machine State Event) {code : Program F N} {taken : List F} {rep : F → F}
    {l l' : Layout F N} (h : Sound code taken rep) (same : Agrees taken rep l l') (p : Point F State) :
    step m (folded code rep) l' (taken.map rep) (p.map rep) =
      (step m code l taken p).map fun (q,e) => (q.map rep,e) := by
  unfold step
  have here : (p.map rep).at' = rep p.at' := rfl
  rw [here,folded_at h]
  cases body : code p.at' with
  | none => rfl
  | some b =>
    have fields := fields_map same (h.recorded _ _ body)
    simp only [Option.map_some,fields]
    have data : (b.map rep).data = b.data := rfl
    have off : (p.map rep).off = p.off := rfl
    have state : (p.map rep).state = p.state := rfl
    rw [data,off,state]
    cases m b.data (b.refs.map l.field) p.off p.state with
    | next => rfl
    | jump k s e => simp only [target_map]; cases target b k <;> rfl
    | call k back s e => simp only [target_map]; cases target b k <;> rfl
    | jumpTo a s e => simp only [find_map same]; cases l.find taken a <;> rfl
    | callTo a back s e => simp only [find_map same]; cases l.find taken a <;> rfl
    | ret s e =>
      obtain ⟨f,o,stack,s'⟩ := p
      cases stack <;> rfl
    | halt => rfl

/-- The folded program has the same events and the same state, including every
address it computed or compared, as the original in the layout `l`. -/
theorem run_folded (m : Machine State Event) {code : Program F N} {taken : List F} {rep : F → F}
    {l l' : Layout F N} (h : Sound code taken rep) (same : Agrees taken rep l l') (n : Nat) (p : Point F State) :
    run m (folded code rep) l' (taken.map rep) n (p.map rep) = run m code l taken n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold run
    rw [step_map m h same]
    cases step m code l taken p with
    | none => rfl
    | some q => simp only [Option.map_some,ih]

/-- Such a layout of the original program exists for every layout of the folded
one, and it gives different functions with taken addresses different places. -/
theorem separate_layout {code : Program F N} {taken : List F} {rep : F → F} (h : Sound code taken rep)
    (l' : Layout F N) :
    ∃ l : Layout F N, Agrees taken rep l l' ∧
      ((∀ f g, rep f ≠ rep g → l'.base (rep f)+l'.size (rep f) ≤ l'.base (rep g) ∨
          l'.base (rep g)+l'.size (rep g) ≤ l'.base (rep f)) →
        ∀ f ∈ taken, ∀ g ∈ taken, f ≠ g →
          l.base f+l.size f ≤ l.base g ∨ l.base g+l.size g ≤ l.base f) :=
  ⟨⟨l'.base ∘ rep,l'.size ∘ rep,l'.other⟩,⟨fun _ _ => rfl,fun _ _ => rfl,rfl⟩,
    fun disjoint f mf g mg ne => disjoint f g fun eq => ne (h.apart f mf g mg eq)⟩

end LinkIdentical
