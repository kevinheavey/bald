import WasmLinkMeaningCheck

/-! What an engine does with start-up code, one instruction at a time, and proofs that `boot?`
and `SetsUp` describe that. Of the threads that share a memory, the first fills
it, those that come later change nothing, and those in between wait. -/
namespace WasmLink.Meaning
open CoreLink

/-- An instance of the module while one of its functions runs. -/
structure State where
  stack : List Nat := []
  memory : Nat → UInt8
  globals : Nat → Nat
  dropped : Nat → Bool

/-- `size` bytes at `start`: `bytes`, then zeros. -/
def put (memory : Nat → UInt8) (start size : Nat) (bytes : ByteArray) (x : Nat) : UInt8 :=
  ((Write.mk start size bytes).byte? x).getD (memory x)

/-- The aligned 32-bit number at an address. -/
def word (memory : Nat → UInt8) (a : Nat) : Nat :=
  (memory a).toNat + 2^8*(memory (a+1)).toNat + 2^16*(memory (a+2)).toNat + 2^24*(memory (a+3)).toNat

/-- Store a number below 256 as 32 bits. -/
def setWord (memory : Nat → UInt8) (a v : Nat) : Nat → UInt8 := put memory a 4 ⟨#[UInt8.ofNat v]⟩

/-- An instruction that neither branches nor waits. `size` is the number of bytes in
memory, and `arg` the function's argument. Without a result it traps, or never occurs in code of the linker's. -/
def step (m : Module) (size arg : Nat) (s : State) : Op → Option State
  | .const wide n => some {s with stack := n%2^(if wide then 64 else 32) :: s.stack}
  | .localGet 0 => some {s with stack := arg%2^addressBits m :: s.stack}
  | .globalGet g => some {s with stack := s.globals g :: s.stack}
  | .globalSet g => match s.stack with
    | v :: stack => some {s with stack, globals := fun x => if x = g then v else s.globals x}
    | _ => none
  | .add wide => match s.stack with
    | b :: a :: stack => some {s with stack := (a+b)%2^(if wide then 64 else 32) :: stack}
    | _ => none
  | .drop => match s.stack with
    | _ :: stack => some {s with stack}
    | _ => none
  | .copy d => match s.stack, m.data[d]? with
    | n :: 0 :: a :: stack, some segment =>
      if n ≤ (if s.dropped d then 0 else segment.bytes.size) ∧ a+n ≤ size then
        some {s with stack, memory := put s.memory a n segment.bytes} else none
    | _, _ => none
  | .fill => match s.stack with
    | n :: 0 :: a :: stack => if a+n ≤ size then some {s with stack, memory := put s.memory a n .empty} else none
    | _ => none
  | .dropData d => if d < m.data.size then some {s with dropped := fun x => x == d || s.dropped x} else none
  | .exchange => match s.stack with
    | new :: old :: a :: stack => if a%4 = 0 ∧ a+4 ≤ size ∧ new < 256 then
        let found := word s.memory a
        some {s with stack := found :: stack, memory := if found = old then setWord s.memory a new else s.memory} else none
    | _ => none
  | .mark => match s.stack with
    | v :: a :: stack => if a%4 = 0 ∧ a+4 ≤ size ∧ v < 256 then
        some {s with stack, memory := setWord s.memory a v} else none
    | _ => none
  -- The result is how many threads wake up. Nothing uses it.
  | .notify => match s.stack with
    | _ :: a :: stack => if a%4 = 0 ∧ a+4 ≤ size then some {s with stack := 0 :: stack} else none
    | _ => none
  | _ => none

inductive Outcome where
  | done (s : State)
  | trap
  /-- Until another thread notifies the address, which puts a 0 on the stack. -/
  | waits (address : Nat) (s : State) (rest : List Op)

/-- Run code. `skip` is how many `end`s a branch still has to pass before the one that it leaves by.
No block has a result, and `once` starts each with an empty stack. -/
def exec (m : Module) (size arg : Nat) : Option Nat → State → List Op → Outcome
  | _, s, [] => .done s
  | some k, s, .block :: code => exec m size arg (some (k+1)) s code
  | some 0, s, .«end» :: code => exec m size arg none s code
  | some (k+1), s, .«end» :: code => exec m size arg (some k) s code
  | some k, s, _ :: code => exec m size arg (some k) s code
  | none, s, .block :: code => exec m size arg none s code
  | none, s, .«end» :: code => exec m size arg none s code
  | none, s, .br n :: code => exec m size arg (some n) {s with stack := []} code
  | none, s, .brTable depths last :: code => match s.stack with
    | v :: _ => exec m size arg (some ((depths[v]?).getD last)) {s with stack := []} code
    | _ => .trap
  | none, s, .wait :: code => match s.stack with
    | _ :: v :: a :: stack =>
      if a%4 = 0 ∧ a+4 ≤ size then
        if word s.memory a = v then .waits a {s with stack} code
        else exec m size arg none {s with stack := 1 :: stack} code
      else .trap
    | _ => .trap
  | none, s, op :: code => match step m size arg s op with
    | some s => exec m size arg none s code
    | none => .trap

/-! ## `Work` tells what straight-line code does -/

theorem bits_cases (m : Module) : addressBits m = 64 ∧ wideMemory m = true ∨ addressBits m = 32 ∧ wideMemory m = false := by
  cases h : wideMemory m <;> simp [addressBits, h]

/-- The number that stands on the stack of an engine, whose addresses have `bits` bits. -/
def Num.at (bits arg : Nat) (v : Num) : Nat := ((if v.relative then arg else 0)+v.n)%2^bits

/-- Memory after some stores, the last of which comes first. -/
def stored (bits arg : Nat) (stores : List Store) (memory : Nat → UInt8) : Nat → UInt8 :=
  stores.foldr (fun s memory => put memory (s.start.at bits arg) s.size s.bytes) memory

/-- `s` is what `e` says after starting from the given memory and globals. -/
structure Agrees (bits : Nat) (room : Bool → Nat) (arg : Nat) (memory : Nat → UInt8) (globals : Nat → Nat) (e : Work) (s : State) : Prop where
  stack : s.stack = e.stack.map (·.at bits arg)
  memory : s.memory = stored bits arg e.stores memory
  globals : ∀ g, s.globals g = ((e.sets.lookup g).map (·.at bits arg)).getD (globals g)
  dropped : ∀ d, s.dropped d = e.drops.contains d
  small : (∀ v ∈ e.stack, v.n < 2^bits) ∧ ∀ p ∈ e.sets, p.2.n < 2^bits
  inside : ∀ w ∈ e.stores, w.start.n < 2^bits ∧ w.start.n+w.size ≤ room w.start.relative

theorem mem_of_lookup {l : List (Nat × Num)} (h : l.lookup g = some v) : (g, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · next he => simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem step_sound {m : Module} {room size arg memory globals e s op e'}
    (hr : ∀ r, (if r then arg else 0)+room r ≤ size)
    (ha : Agrees (addressBits m) room arg memory globals e s) (h : Work.step m room e op = some e') :
    ∃ s', step m size arg s op = some s' ∧ Agrees (addressBits m) room arg memory globals e' s' := by
  obtain ⟨h1, h2, h3, h4, ⟨h5, h5'⟩, h6⟩ := ha
  have big : 2^32 ≤ 2^addressBits m := by rcases bits_cases m with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  cases op <;> try (simp [Work.step] at h; done)
  case const wide n =>
    cases wide
    case false =>
      simp only [Work.step, Option.some.injEq] at h; subst h
      have hn : n%2^32 < 2^addressBits m := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) big
      refine ⟨_, rfl, by simp [h1, Num.at, Nat.mod_eq_of_lt hn], h2, h3, h4, ⟨?_, h5'⟩, h6⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hn, h5⟩
    case true =>
      simp only [Work.step] at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hw =>
        subst h
        have hb : addressBits m = 64 := by simp [addressBits, hw]
        rw [hb] at h1 h2 h3 h5 h5' h6 ⊢
        refine ⟨_, rfl, by simp [h1, Num.at], h2, h3, h4, ⟨?_, h5'⟩, h6⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨Nat.mod_lt _ (by decide), h5⟩
  case localGet i =>
    cases i with
    | succ => simp [Work.step] at h
    | zero =>
      simp only [Work.step, Option.some.injEq] at h; subst h
      refine ⟨_, rfl, by simp [h1, Num.at], h2, h3, h4, ⟨?_, h5'⟩, h6⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, h5⟩
  case globalGet g =>
    simp only [Work.step, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    refine ⟨_, rfl, by simp [h1, h3, hv], h2, h3, h4, ⟨?_, h5'⟩, h6⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨h5' _ (mem_of_lookup hv), h5⟩
  case globalSet g =>
    simp only [Work.step] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next v stack hs =>
      subst h
      rw [hs] at h1 h5
      simp only [List.mem_cons, forall_eq_or_imp] at h5
      refine ⟨{s with stack := stack.map (·.at (addressBits m) arg), globals := fun x => if x = g then v.at (addressBits m) arg else s.globals x},
        by simp only [step, h1, List.map_cons], rfl, h2, fun x => ?_, h4, ⟨h5.2, ?_⟩, h6⟩
      · by_cases hx : x = g
        · simp [List.lookup, hx]
        · have : (x == g) = false := by simp [hx]
          simp [List.lookup, hx, this, h3]
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨h5.1, h5'⟩
  case add wide =>
    cases wide
    case false =>
      simp only [Work.step] at h
      split at h <;> try (simp at h; done)
      next b r a stack hs =>
        split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
        next hw =>
          subst h
          have hb : addressBits m = 32 := by simp [addressBits, hw]
          rw [hb] at h1 h2 h3 h5 h5' h6 ⊢
          rw [hs] at h1 h5
          simp only [List.mem_cons, forall_eq_or_imp] at h5
          refine ⟨{s with stack := (Num.at 32 arg ⟨r, a⟩ + Num.at 32 arg ⟨false, b⟩)%2^32 :: stack.map (·.at 32 arg)},
            by rw [step, h1]; rfl, ?_, h2, h3, h4, ⟨?_, h5'⟩, h6⟩
          · simp only [List.map_cons, Num.at, List.cons.injEq, and_true]
            cases r <;> simp [Nat.add_assoc]
          · simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨Nat.mod_lt _ (by decide), h5.2.2⟩
    case true =>
      simp only [Work.step] at h
      split at h <;> try (simp at h; done)
      next b r a stack hs =>
        split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
        next hw =>
          subst h
          have hb : addressBits m = 64 := by simp [addressBits, hw]
          rw [hb] at h1 h2 h3 h5 h5' h6 ⊢
          rw [hs] at h1 h5
          simp only [List.mem_cons, forall_eq_or_imp] at h5
          refine ⟨{s with stack := (Num.at 64 arg ⟨r, a⟩ + Num.at 64 arg ⟨false, b⟩)%2^64 :: stack.map (·.at 64 arg)},
            by rw [step, h1]; rfl, ?_, h2, h3, h4, ⟨?_, h5'⟩, h6⟩
          · simp only [List.map_cons, Num.at, List.cons.injEq, and_true]
            cases r <;> simp [Nat.add_assoc]
          · simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨Nat.mod_lt _ (by decide), h5.2.2⟩
  case copy d =>
    simp only [Work.step] at h
    split at h <;> try (simp at h; done)
    next n a stack bytes hs hd =>
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hc =>
        subst h
        obtain ⟨c1, c2, c3⟩ := hc
        rw [hs] at h1 h5
        simp only [List.mem_cons, forall_eq_or_imp] at h5
        obtain ⟨b1, _, b2, b3⟩ := h5
        have hn : Num.at (addressBits m) arg ⟨false, n⟩ = n := by simp [Num.at, Nat.mod_eq_of_lt b1]
        have hz : Num.at (addressBits m) arg ⟨false, 0⟩ = 0 := by simp [Num.at]
        have hb := hr a.relative
        have hle : a.at (addressBits m) arg ≤ (if a.relative then arg else 0)+a.n := Nat.mod_le _ _
        have hdrop : s.dropped d = false := by rw [h4]; simpa using c3
        refine ⟨{s with stack := stack.map (·.at (addressBits m) arg), memory := put s.memory (a.at (addressBits m) arg) n bytes}, ?_, rfl, ?_, h3, h4, ⟨b3, h5'⟩, ?_⟩
        · simp only [step, h1, List.map_cons, hn, hz, hd, hdrop]
          rw [ite_eq_left ⟨by simpa using c1, by omega⟩]
        · simp [stored, h2]
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨⟨b2, c2⟩, h6⟩
  case fill =>
    simp only [Work.step] at h
    split at h <;> try (simp at h; done)
    next n a stack hs =>
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hc =>
        subst h
        rw [hs] at h1 h5
        simp only [List.mem_cons, forall_eq_or_imp] at h5
        obtain ⟨b1, _, b2, b3⟩ := h5
        have hn : Num.at (addressBits m) arg ⟨false, n⟩ = n := by simp [Num.at, Nat.mod_eq_of_lt b1]
        have hz : Num.at (addressBits m) arg ⟨false, 0⟩ = 0 := by simp [Num.at]
        have hb := hr a.relative
        have hle : a.at (addressBits m) arg ≤ (if a.relative then arg else 0)+a.n := Nat.mod_le _ _
        refine ⟨{s with stack := stack.map (·.at (addressBits m) arg), memory := put s.memory (a.at (addressBits m) arg) n .empty}, ?_, rfl, ?_, h3, h4, ⟨b3, h5'⟩, ?_⟩
        · simp only [step, h1, List.map_cons, hn, hz]
          rw [ite_eq_left (by omega)]
        · simp [stored, h2]
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨⟨b2, hc⟩, h6⟩
  case dropData d =>
    simp only [Work.step] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next hd =>
      subst h
      exact ⟨{s with dropped := fun x => x == d || s.dropped x}, by simp [step, hd], h1, h2, h3,
        fun x => by simp only [h4, List.contains_cons], ⟨h5, h5'⟩, h6⟩

/-- Code that a branch passes over, and that runs from start to end. -/
def Straight (code : List Op) : Prop := ∀ op ∈ code, op ≠ .block ∧ op ≠ .«end»

theorem exec_skip {m size arg k s rest} {code : List Op} (h : Straight code) :
    exec m size arg (some k) s (code ++ rest) = exec m size arg (some k) s rest := by
  induction code with
  | nil => rfl
  | cons op code ih =>
    have ho := h op (by simp)
    have := ih fun x hx => h x (by simp [hx])
    cases op <;> first | exact absurd rfl ho.1 | exact absurd rfl ho.2 | simpa [exec] using this

theorem exec_step {m size arg s s' op rest} (h : step m size arg s op = some s') :
    exec m size arg none s (op :: rest) = exec m size arg none s' rest := by
  cases op <;> first | (simp [step] at h; done) | simp only [exec, h]

theorem Num.at_zero {bits v} (h : v.n < 2^bits) : Num.at bits 0 v = v.n := by
  simp [Num.at, Nat.mod_eq_of_lt h]

theorem run_straight {m room e e'} {code : List Op} (h : Work.run m room code e = some e') : Straight code := by
  simp only [Work.run, Option.bind_eq_some_iff] at h
  obtain ⟨e1, h, -⟩ := h
  induction code generalizing e with
  | nil => simp [Straight]
  | cons op code ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e2, h2, h⟩ := h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · constructor <;> rintro rfl <;> simp [Work.step] at h2
    · exact ih h x hx

theorem run_sound {m : Module} {room size arg memory globals e s e' rest} {code : List Op}
    (hr : ∀ r, (if r then arg else 0)+room r ≤ size)
    (ha : Agrees (addressBits m) room arg memory globals e s) (h : Work.run m room code e = some e') :
    ∃ s', exec m size arg none s (code ++ rest) = exec m size arg none s' rest ∧
      Agrees (addressBits m) room arg memory globals e' s' ∧ s'.stack = [] := by
  simp only [Work.run, Option.bind_eq_some_iff] at h
  obtain ⟨e1, h, he⟩ := h
  induction code generalizing e s with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    split at he <;> simp only [Option.some.injEq, reduceCtorEq] at he
    next hs => subst he; exact ⟨s, rfl, ha, by rw [ha.stack]; simpa using hs⟩
  | cons op code ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e2, h2, h⟩ := h
    obtain ⟨s2, hs2, ha2⟩ := step_sound hr ha h2
    obtain ⟨s', h', r⟩ := ih ha2 h
    exact ⟨s', by rw [List.cons_append, exec_step hs2, h'], r⟩

theorem step_stores {m room e op e'} (h : Work.step m room e op = some e') : ∀ w ∈ e.stores, w ∈ e'.stores := by
  intro w hw
  cases op <;> simp only [Work.step] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at h <;>
    first | (subst h; first | exact hw | exact List.mem_cons_of_mem _ hw) | (obtain ⟨_, _, rfl⟩ := h; exact hw)

theorem run_stores {m room e e'} {code : List Op} (h : Work.run m room code e = some e') : ∀ w ∈ e.stores, w ∈ e'.stores := by
  simp only [Work.run, Option.bind_eq_some_iff] at h
  obtain ⟨e1, h, he⟩ := h
  split at he <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  induction code generalizing e with
  | nil => simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact fun _ h => h
  | cons op code ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e2, h2, h⟩ := h
    exact fun w hw => ih h w (step_stores h2 w hw)

/-! ## The bytes in memory -/

theorem put_outside {memory : Nat → UInt8} {start size bytes x} (h : ¬ (start ≤ x ∧ x-start < size)) :
    put memory start size bytes x = memory x := by simp [put, Write.byte?, h]

theorem word_setWord {memory a v} (h : v < 256) : word (setWord memory a v) a = v := by
  have (i : Nat) (hi : i < 4) : setWord memory a v (a+i) = if i = 0 then UInt8.ofNat v else 0 := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [setWord, put, Write.byte?]
  have h0 := this 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [word, h0, this 1 (by decide), this 2 (by decide), this 3 (by decide)]
  simp [Nat.mod_eq_of_lt h]

theorem setWord_setWord {memory a v w} : setWord (setWord memory a v) a w = setWord memory a w := by
  funext x
  simp only [setWord, put, Write.byte?]
  split <;> simp

theorem byte_moved {base start size bytes i} :
    (Write.mk (base+start) size bytes).byte? (base+i) = (Write.mk start size bytes).byte? i := by
  have h : base+i-(base+start) = i-start := by omega
  simp only [Write.byte?, h, Nat.add_le_add_iff_left]

/-- Stores that keep apart from a word can come before or after a change of it. -/
theorem stored_setWord {bits arg memory a v} {stores : List Store}
    (h : ∀ w ∈ stores, w.start.at bits arg+w.size ≤ a ∨ a+4 ≤ w.start.at bits arg) :
    setWord (stored bits arg stores memory) a v = stored bits arg stores (setWord memory a v) := by
  induction stores with
  | nil => rfl
  | cons w stores ih =>
    have hw := h w (by simp)
    have := ih fun x hx => h x (by simp [hx])
    simp only [stored, List.foldr_cons] at this ⊢
    rw [← this]
    funext x
    simp only [setWord, put, Write.byte?]
    by_cases h1 : a ≤ x ∧ x-a < 4
    · have h2 : ¬ (w.start.at bits arg ≤ x ∧ x-w.start.at bits arg < w.size) := by omega
      simp [h1, h2]
    · simp [h1]

/-- The last store that covers a byte decides it. -/
theorem stored_eq {bits arg memory} {stores : List Store} (f : Store → Option UInt8) (x : Nat)
    (h : ∀ w ∈ stores, (Write.mk (w.start.at bits arg) w.size w.bytes).byte? x = f w) :
    stored bits arg stores memory x = (stores.findSome? f).getD (memory x) := by
  induction stores with
  | nil => rfl
  | cons w stores ih =>
    have := ih fun x hx => h x (by simp [hx])
    simp only [stored, List.foldr_cons, List.findSome?_cons] at this ⊢
    rw [put, h w (by simp), this]
    cases f w <;> rfl

/-! ## The start function -/

/-- Memory and globals as an engine makes them, before the start function. -/
def loaded (m : Module) (x : Nat) : UInt8 := ((actives m).findSome? (·.byte? x)).getD 0

/-- The code of the start function. -/
def startCode? (m : Module) : Option (List Op) :=
  match m.start with
  | some n => (functionAt m n).bind (ops? ·.2)
  | none => some []

theorem parts_eq {wide code flag first always} (h : parts? wide code = some (flag, first, always)) : code = once wide flag first always := by
  simp only [parts?] at h
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  split at h <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at h
  next hc => obtain ⟨rfl, rfl, rfl⟩ := h; exact hc

/-- What `boot?` found in the start function. -/
theorem boot_code {m b} (h : boot? m = some b) : ∃ code, startCode? m = some code ∧
    ((b.flag = none ∧ (Work.run m (bootRoom m) code {} = some b.first)) ∨
      ∃ flag first always before, b.flag = some flag ∧ code = once (wideMemory m) flag first always ∧
        Work.run m (bootRoom m) first {} = some before ∧ Work.run m (bootRoom m) always before = some b.first ∧
        Work.run m (bootRoom m) always {} = some b.others ∧ b.others.stores = [] ∧ b.others.sets = [] ∧
        flag%4 = 0 ∧ flag < 2^addressBits m ∧ flag+4 ≤ memorySize m ∧ ∀ s ∈ b.first.stores, s.start.n+s.size ≤ flag ∨ flag+4 ≤ s.start.n) := by
  unfold boot? at h
  split at h
  next start hs =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨type, body⟩, hf, code, hc, h⟩ := h
    split at h
    · simp at h
    refine ⟨code, by simp [startCode?, hs, hf, hc], ?_⟩
    split at h
    next flag first always hp =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨others, ho, all, ⟨before, hb, ha⟩, h⟩ := h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hq =>
        subst h
        simp only [List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at hq
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
        exact .inr ⟨flag, first, always, before, rfl, parts_eq hp, hb, ha, ho, q1, q2, q3, q4, q5, q6⟩
    next =>
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨e, he, rfl⟩ := h
      exact .inl ⟨rfl, he⟩
  next hs =>
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    have : m.start = none := by cases hm : m.start with
      | none => rfl
      | some n => exact absurd hm (hs n)
    exact ⟨[], by simp [startCode?, this], .inl ⟨rfl, rfl⟩⟩

theorem byteAt_eq {m b} (h : boot? m = some b) (hs : sharedMemory m = true) {s memory globals}
    (ha : Agrees (addressBits m) (bootRoom m) 0 memory globals b.first s) (x : Nat) (hx : memory x = loaded m x) : s.memory x = byteAt m x := by
  rw [ha.memory, stored_eq (fun w => w.write.byte? x)]
  · rw [byteAt, writes, h, hx, loaded]
    simp only [hs, ite_true, Option.map_some, Option.getD_some, List.findSome?_append, List.findSome?_map,
      Function.comp_def]
    cases b.first.stores.findSome? fun w => w.write.byte? x <;> rfl
  · intro w hw
    have := (ha.inside w hw).1
    have : w.start.at (addressBits m) 0 = w.start.n := Num.at_zero (by assumption)
    rw [this]; rfl

/-- What the instance sees once start-up is over and nothing else has run. -/
structure Started (m : Module) (b : Boot) (flag : Nat → Prop) (globals : Nat → Nat) (s : State) : Prop where
  memory : ∀ x, ¬ flag x → s.memory x = byteAt m x
  globals : ∀ g, s.globals g = ((b.first.sets.lookup g).map (·.at (addressBits m) 0)).getD (globals g)
  dropped : ∀ d, s.dropped d = b.first.drops.contains d

/-- With a flag that is still 0, starting an instance fills memory as `byteAt` says, and leaves the flag at 2. -/
theorem start_first {m b flag size globals} (h : boot? m = some b) (hm : sharedMemory m = true) (hf : b.flag = some flag) (hr : memorySize m ≤ size)
    (hw : word (loaded m) flag = 0) :
    ∃ code s, startCode? m = some code ∧
      exec m size 0 none ⟨[], loaded m, globals, fun _ => false⟩ code = .done s ∧ word s.memory flag = 2 ∧
      Started m b (fun x => flag ≤ x ∧ x < flag+4) globals s := by
  obtain ⟨code, hc, ⟨h', -⟩ | ⟨flag', first, always, before, h', rfl, h1, h2, -, -, -, h3, h4, h5, h6⟩⟩ := boot_code h
  · simp [hf] at h'
  obtain rfl : flag = flag' := by simpa [hf] using h'
  have hfl : flag%2^(if wideMemory m = true then 64 else 32) = flag := Nat.mod_eq_of_lt h4
  have hroom : ∀ r, (if r then 0 else 0)+bootRoom m r ≤ size := fun r => by cases r <;> simp [bootRoom, hr]
  have h0 : Agrees (addressBits m) (bootRoom m) 0 (setWord (loaded m) flag 1) globals {} ⟨[], setWord (loaded m) flag 1, globals, fun _ => false⟩ :=
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, by simp, by simp⟩
  obtain ⟨s1, e1, a1, t1⟩ := run_sound (size := size) (rest := [.const (wideMemory m) flag, .const false 2, .mark, .const (wideMemory m) flag, .const false (2^32-1), .notify, .drop, .br 1, .«end»,
   .const (wideMemory m) flag, .const false 1, .const true (2^64-1), .wait, .drop, .«end»] ++ always) hroom h0 h1
  have apart : ∀ w ∈ b.first.stores, w ∈ b.first.stores → w.start.n < 2^addressBits m → w.start.at (addressBits m) 0+w.size ≤ flag ∨ flag+4 ≤ w.start.at (addressBits m) 0 := by
    intro w hw _ hn
    have : w.start.at (addressBits m) 0 = w.start.n := Num.at_zero (by assumption)
    rw [this]; exact h6 w hw
  have a2 : Agrees (addressBits m) (bootRoom m) 0 (setWord (loaded m) flag 2) globals before {s1 with memory := setWord s1.memory flag 2} := by
    refine ⟨a1.stack, ?_, a1.globals, a1.dropped, a1.small, a1.inside⟩
    show setWord s1.memory flag 2 = _
    rw [a1.memory, stored_setWord, setWord_setWord]
    exact fun w hw => apart w (run_stores h2 w hw) (run_stores h2 w hw) (a1.inside w hw).1
  obtain ⟨s, e2, a3, -⟩ := run_sound (rest := []) (size := size) hroom a2 h2
  have hsz : flag+4 ≤ size := by omega
  refine ⟨_, s, hc, ?_, ?_, fun x hx => byteAt_eq h hm a3 x ?_, a3.globals, a3.dropped⟩
  · have hst : ({s1 with stack := [], memory := setWord s1.memory flag 2} : State) = {s1 with memory := setWord s1.memory flag 2} := by
      rw [← t1]
    simp only [once, List.append_assoc, List.cons_append, List.nil_append, exec, hfl, step, h3, hsz, hw] at e1 e2 ⊢
    simp only [List.append_nil] at e2
    simpa [t1, exec, hfl, step, h3, hsz, hst] using e1.trans (by simpa [t1, exec, hfl, step, h3, hsz, hst] using e2)
  · rw [a3.memory, ← stored_setWord, word_setWord (by decide)]
    exact fun w hw => apart w hw hw (a3.inside w hw).1
  · exact put_outside (by omega)

/-- In a link with shared memory, the first instance fills memory as `byteAt` says. -/
theorem start_shared {l : Link} {out im b flag size globals} (h : Preserves l out im) (hl : l.options.shared = true)
    (hb : boot? out = some b) (hf : b.flag = some flag) (hr : memorySize out ≤ size) :
    im.at (.made flagName) = some flag ∧ ∃ code s, startCode? out = some code ∧
      exec out size 0 none ⟨[], fun _ => 0, globals, fun _ => false⟩ code = .done s ∧ word s.memory flag = 2 ∧
      Started out b (fun x => flag ≤ x ∧ x < flag+4) globals s := by
  obtain ⟨b', hb', passive, hq⟩ := h.begins.boot hl
  obtain rfl : b' = b := by simpa [hb] using hb'.symm
  have hm : sharedMemory out = true := by
    have := h.begins.shared
    rw [hl] at this
    simp only [Option.map_eq_some_iff] at this
    obtain ⟨x, hx, hs⟩ := this
    simp [sharedMemory, hx, hs]
  have none_active : actives out = [] := by
    simp only [actives, List.filterMap_eq_nil_iff, List.mem_reverse, Array.mem_toList_iff]
    intro d hd
    split
    · next e he => exact absurd he (passive d hd 0 e)
    · rfl
  have zero : loaded out = fun _ => 0 := by funext x; simp [loaded, none_active]
  have := start_first (globals := globals) hb hm hf hr (by simp [zero, word])
  rw [zero] at this
  exact ⟨by simpa [hf] using hq, this⟩

/-- What instances that come later leave as it was. -/
structure Follows (b : Boot) (s s' : State) : Prop where
  memory : s'.memory = s.memory
  globals : s'.globals = s.globals
  dropped : ∀ d, s'.dropped d = b.others.drops.contains d

theorem others_sound {m b size always s} (hr : memorySize m ≤ size) (h : Work.run m (bootRoom m) always {} = some b.others)
    (h1 : b.others.stores = []) (h2 : b.others.sets = []) (hs : s.stack = []) (hd : ∀ d, s.dropped d = false) :
    ∃ s', exec m size 0 none s always = .done s' ∧ Follows b s s' := by
  have h0 : Agrees (addressBits m) (bootRoom m) 0 s.memory s.globals {} s := ⟨hs, rfl, fun _ => rfl, by simpa using hd, by simp, by simp⟩
  obtain ⟨s', he, ha, -⟩ := run_sound (rest := []) (size := size) (fun r => by cases r <;> simp [bootRoom, hr]) h0 h
  exact ⟨s', by simpa [exec] using he, by rw [ha.memory, h1]; rfl, funext fun g => by rw [ha.globals, h2]; rfl, ha.dropped⟩

/-- Once the flag is 2, starting another instance changes neither memory nor its globals. -/
theorem start_later {m b flag size memory globals} (h : boot? m = some b) (hf : b.flag = some flag) (hr : memorySize m ≤ size)
    (hw : word memory flag = 2) :
    ∃ code s, startCode? m = some code ∧ exec m size 0 none ⟨[], memory, globals, fun _ => false⟩ code = .done s ∧
      Follows b ⟨[], memory, globals, fun _ => false⟩ s := by
  obtain ⟨code, hc, ⟨h', -⟩ | ⟨flag', first, always, before, h', rfl, h1, -, h2, o1, o2, h3, h4, h5, -⟩⟩ := boot_code h
  · simp [hf] at h'
  obtain rfl : flag = flag' := by simpa [hf] using h'
  have hfl : flag%2^(if wideMemory m = true then 64 else 32) = flag := Nat.mod_eq_of_lt h4
  obtain ⟨s, he, hs⟩ := others_sound (s := ⟨[], memory, globals, fun _ => false⟩) hr h2 o1 o2 rfl fun _ => rfl
  have hsz : flag+4 ≤ size := by omega
  refine ⟨_, s, hc, ?_, hs⟩
  simp [once, exec, hfl, step, h3, hsz, hw, exec_skip (run_straight h1), he]

/-- While the flag is 1, starting another instance waits for the first one to change it, and then changes nothing. The first
does so after everything else, as `once` stores 2 last. -/
theorem start_between {m b flag size memory globals} (h : boot? m = some b) (hf : b.flag = some flag) (hr : memorySize m ≤ size)
    (hw : word memory flag = 1) :
    ∃ code rest, startCode? m = some code ∧
      exec m size 0 none ⟨[], memory, globals, fun _ => false⟩ code = .waits flag ⟨[], memory, globals, fun _ => false⟩ rest ∧
      ∀ now, ∃ s, exec m size 0 none ⟨[0], now, globals, fun _ => false⟩ rest = .done s ∧
        Follows b ⟨[], now, globals, fun _ => false⟩ s := by
  obtain ⟨code, hc, ⟨h', -⟩ | ⟨flag', first, always, before, h', rfl, h1, -, h2, o1, o2, h3, h4, h5, -⟩⟩ := boot_code h
  · simp [hf] at h'
  obtain rfl : flag = flag' := by simpa [hf] using h'
  have hfl : flag%2^(if wideMemory m = true then 64 else 32) = flag := Nat.mod_eq_of_lt h4
  have hsz : flag+4 ≤ size := by omega
  refine ⟨_, .drop :: .«end» :: always, hc, ?_, fun now => ?_⟩
  · simp [once, exec, hfl, step, h3, hsz, hw, exec_skip (run_straight h1)]
  · obtain ⟨s, he, hs⟩ := others_sound (s := ⟨[], now, globals, fun _ => false⟩) hr h2 o1 o2 rfl fun _ => rfl
    exact ⟨s, by simpa [exec, step] using he, hs⟩

/-! ## A new thread -/

/-- `__wasm_init_tls` gives the block at its argument the bytes that the first thread's block starts with, and changes no
other byte. `__tls_base` then leads to it. -/
theorem thread_exact {l : Link} {out im n b size arg s} (h : Preserves l out im) (hn : im.at (.made threadName) = some n)
    (hb : boot? out = some b) (hd : ∀ d, s.dropped d = b.first.drops.contains d) (hk : s.stack = [])
    (hr : arg+im.threadSize ≤ size) (hs : size ≤ 2^addressBits out) :
    ∃ type body code s', functionAt out n = some (type, body) ∧ ops? body = some code ∧
      exec out size arg none s code = .done s' ∧
      (∀ i < im.threadSize, s'.memory (arg+i) = byteAt out (im.threadBase+i)) ∧
      (∀ x, ¬ (arg ≤ x ∧ x < arg+im.threadSize) → s'.memory x = s.memory x) ∧
      (0 < im.threadSize → ∃ g, im.at (.made "__tls_base") = some g ∧ s'.globals g = arg) := by
  obtain ⟨e, he, hg, hbytes⟩ : SetsUp out im n := h.placed _ _ hn
  simp only [setup?, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at he
  obtain ⟨⟨type, body⟩, hf, he⟩ := he
  split at he
  · simp at he
  simp only [Option.bind_eq_some_iff] at he
  obtain ⟨code, hc, he⟩ := he
  have h0 : Agrees (addressBits out) (fun relative => if relative then im.threadSize else 0) arg s.memory s.globals {drops := b.first.drops} s :=
    ⟨hk, rfl, fun _ => rfl, hd, by simp, by simp⟩
  obtain ⟨s', hx, ha, -⟩ := run_sound (rest := []) (size := size) (fun r => by cases r <;> simp [hr]) h0 he
  have inside : ∀ w ∈ e.stores, w.size = 0 ∨ w.start.relative = true ∧ w.start.at (addressBits out) arg = arg+w.start.n ∧ w.start.n+w.size ≤ im.threadSize := by
    intro w hw
    have hi := (ha.inside w hw).2
    rcases Nat.eq_zero_or_pos w.size with h0 | h0
    · exact .inl h0
    · split at hi
      next hrel =>
        refine .inr ⟨hrel, ?_, hi⟩
        simp only [Num.at, hrel, ite_true]
        exact Nat.mod_eq_of_lt (by omega)
      · omega
  refine ⟨type, body, code, s', hf, hc, by simpa [exec] using hx, fun i hi => ?_, fun x hx => ?_, fun hp => ?_⟩
  · rw [ha.memory, stored_eq fun w => if w.start.relative then w.write.byte? i else none]
    · have := hbytes i hi
      simp only [Work.byte?] at this
      rw [this]; rfl
    · intro w hw
      rcases inside w hw with h0 | ⟨h1, h2, h3⟩
      · simp [Write.byte?, Store.write, h0]
      · simp only [h1, h2, ite_true, Store.write, byte_moved]
  · rw [ha.memory, stored_eq fun _ => none]
    · rw [List.findSome?_eq_none_iff.2 fun _ _ => rfl]; rfl
    · intro w hw
      rcases inside w hw with h0 | ⟨h1, h2, h3⟩
      · simp [Write.byte?, h0]
      · rw [Write.byte?, ite_eq_right]
        dsimp only
        omega
  · obtain ⟨g, h1, h2⟩ := hg hp
    refine ⟨g, h1, ?_⟩
    rw [ha.globals, h2]
    simp only [Option.map_some, Option.getD_some, Num.at, ite_true, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)

end WasmLink.Meaning
