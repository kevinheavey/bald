import WasmLinkMeaningCheck

/-! What an engine does with start-up code, one instruction at a time, and proofs that `boot?`
and `SetsUp` describe that. Of the threads that share a memory, the first fills
it, those that come later change nothing in it, and those in between wait.

The code is that of `inlined?`, with what a function calls in the place of the call. -/
namespace WasmLink.Meaning
open CoreLink

/-- An instance of the module while one of its functions runs. -/
structure State where
  stack : List Nat := []
  locals : Nat → Nat
  memory : Nat → UInt8
  globals : Nat → Nat
  dropped : Nat → Bool

/-- `size` bytes at `start`: `bytes`, then zeros. -/
def put (memory : Nat → UInt8) (start size : Nat) (bytes : ByteArray) (x : Nat) : UInt8 :=
  ((Write.mk start size bytes).byte? x).getD (memory x)

/-- The number in `size` bytes at an address. -/
def numberAt (memory : Nat → UInt8) (a : Nat) : Nat → Nat
  | 0 => 0
  | size+1 => (memory a).toNat+256*numberAt memory (a+1) size

/-- Store a number in `size` bytes. -/
def putNumber (memory : Nat → UInt8) (a size v : Nat) (x : Nat) : UInt8 :=
  if a ≤ x ∧ x < a+size then UInt8.ofNat (v/256^(x-a)) else memory x

/-- An instruction that neither branches nor waits. `size` is the number of bytes in
memory. Without a result it traps, or never occurs in code of the linker's. -/
def step (m : Module) (size : Nat) (s : State) : Op → Option State
  | .const wide n => some {s with stack := n%2^(if wide then 64 else 32) :: s.stack}
  | .localGet i => some {s with stack := s.locals i :: s.stack}
  | .localSet i => match s.stack with
    | v :: stack => some {s with stack, locals := fun x => if x = i then v else s.locals x}
    | _ => none
  | .localTee i => match s.stack with
    | v :: stack => some {s with stack := v :: stack, locals := fun x => if x = i then v else s.locals x}
    | _ => none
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
  | .store wide offset => match s.stack with
    | v :: a :: stack =>
      let width := if wide then 8 else 4
      if a+offset+width ≤ size then some {s with stack, memory := putNumber s.memory (a+offset) width v} else none
    | _ => none
  | .dropData d => if d < m.data.size then some {s with dropped := fun x => x == d || s.dropped x} else none
  | .exchange => match s.stack with
    | new :: old :: a :: stack => if a%4 = 0 ∧ a+4 ≤ size then
        let found := numberAt s.memory a 4
        some {s with stack := found :: stack, memory := if found = old then putNumber s.memory a 4 new else s.memory} else none
    | _ => none
  | .mark => match s.stack with
    | v :: a :: stack => if a%4 = 0 ∧ a+4 ≤ size then
        some {s with stack, memory := putNumber s.memory a 4 v} else none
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
def exec (m : Module) (size : Nat) : Option Nat → State → List Op → Outcome
  | _, s, [] => .done s
  | some k, s, .block :: code => exec m size (some (k+1)) s code
  | some 0, s, .«end» :: code => exec m size none s code
  | some (k+1), s, .«end» :: code => exec m size (some k) s code
  | some k, s, _ :: code => exec m size (some k) s code
  | none, s, .block :: code => exec m size none s code
  | none, s, .«end» :: code => exec m size none s code
  | none, s, .br n :: code => exec m size (some n) {s with stack := []} code
  | none, s, .brTable depths last :: code => match s.stack with
    | v :: _ => exec m size (some ((depths[v]?).getD last)) {s with stack := []} code
    | _ => .trap
  | none, s, .wait :: code => match s.stack with
    | _ :: v :: a :: stack =>
      if a%4 = 0 ∧ a+4 ≤ size then
        if numberAt s.memory a 4 = v then .waits a {s with stack} code
        else exec m size none {s with stack := 1 :: stack} code
      else .trap
    | _ => .trap
  | none, s, op :: code => match step m size s op with
    | some s => exec m size none s code
    | none => .trap

/-! ## Numbers in memory -/

theorem number_congr {f g : Nat → UInt8} {a k} (h : ∀ i < k, f (a+i) = g (a+i)) : numberAt f a k = numberAt g a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [numberAt, numberAt, h0, ih fun i hi => ?_]
    have := h (i+1) (by omega)
    rwa [show a+(i+1) = a+1+i by omega] at this

theorem number_digits {f : Nat → UInt8} {a k v} (h : ∀ i < k, f (a+i) = UInt8.ofNat (v/256^i)) : numberAt f a k = v%256^k := by
  induction k generalizing a v with
  | zero => simp [numberAt, Nat.mod_one]
  | succ k ih =>
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [numberAt, h0, ih (v := v/256) fun i hi => ?_, Nat.pow_succ', Nat.mod_mul]
    · simp
    · have := h (i+1) (by omega)
      rw [show a+(i+1) = a+1+i by omega] at this
      rw [this, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem number_put {memory a k v} : numberAt (putNumber memory a k v) a k = v%256^k :=
  number_digits fun i hi => by simp [putNumber, hi]

theorem putNumber_outside {memory : Nat → UInt8} {a k v x} (h : ¬ (a ≤ x ∧ x < a+k)) : putNumber memory a k v x = memory x := by
  simp [putNumber, h]

theorem putNumber_twice {memory a k v w} : putNumber (putNumber memory a k v) a k w = putNumber memory a k w := by
  funext x
  simp only [putNumber]
  split <;> rfl

theorem putNumber_same {memory memory' : Nat → UInt8} {a k v x} (h : memory x = memory' x) : putNumber memory a k v x = putNumber memory' a k v x := by
  simp only [putNumber, h]

/-! ## `Work` tells what straight-line code does -/

theorem bits_cases (m : Module) : addressBits m = 64 ∧ wideMemory m = true ∨ addressBits m = 32 ∧ wideMemory m = false := by
  cases h : wideMemory m <;> simp [addressBits, h]

theorem size_bits (m : Module) : 256^addressSize m = 2^addressBits m := by
  cases h : wideMemory m <;> simp [addressBits, addressSize, h]

/-- The number that an engine has for an address of `bits` bits, given what each base is. -/
def Address.at (bits : Nat) (places : Base → Nat) (v : Address) : Nat := (places v.base+v.offset)%2^bits

/-- Memory after some stores, the last of which comes first. -/
def stored (bits : Nat) (places : Base → Nat) (stores : List Store) (memory : Nat → UInt8) : Nat → UInt8 :=
  stores.foldr (fun s memory => put memory (s.start.at bits places) s.size s.bytes) memory

/-- Memory after some addresses have been stored in it. -/
def fielded (bits : Nat) (places : Base → Nat) (width : Nat) (fields : List (Address × Address)) (memory : Nat → UInt8) : Nat → UInt8 :=
  fields.foldr (fun f memory => putNumber memory (f.1.at bits places) width (f.2.at bits places)) memory

/-- Memory has `size` bytes, and what code may write to is in it. -/
structure Fits (m : Module) (room : Base → Option Nat) (size : Nat) (places : Base → Nat) : Prop where
  fixed : places .fixed = 0
  room : ∀ b r, room b = some r → places b+r ≤ size
  small : size ≤ 2^addressBits m

/-- `s` is what `e` says after starting from the given memory and globals. -/
structure Agrees (m : Module) (frame : Frame) (places : Base → Nat) (memory : Nat → UInt8) (globals : Nat → Nat) (e : Work) (s : State) : Prop where
  stack : s.stack = e.stack.map (·.at (addressBits m) places)
  locals : ∀ i v, e.locals.lookup i = some v → s.locals i = v.at (addressBits m) places
  memory : s.memory = fielded (addressBits m) places (addressSize m) e.fields (stored (addressBits m) places e.stores memory)
  globals : ∀ g, s.globals g = ((e.sets.lookup g).map (·.at (addressBits m) places)).getD (globals g)
  dropped : ∀ d, s.dropped d = e.drops.contains d
  small : (∀ v ∈ e.stack, v.offset < 2^addressBits m) ∧ (∀ p ∈ e.sets, p.2.offset < 2^addressBits m) ∧ ∀ p ∈ e.locals, p.2.offset < 2^addressBits m
  inside : (∀ w ∈ e.stores, frame.fits w.start w.size = true) ∧ ∀ f ∈ e.fields, frame.fits f.1 (addressSize m) = true
  apart : e.fields.Pairwise fun f g => g.1.base = f.1.base ∧
    (g.1.offset+addressSize m ≤ f.1.offset ∨ f.1.offset+addressSize m ≤ g.1.offset)

/-- The globals that code relies on hold what `frame` says. -/
def Looks (m : Module) (frame : Frame) (places : Base → Nat) (globals : Nat → Nat) : Prop :=
  ∀ g v, frame.look g = some v → globals g = v.at (addressBits m) places

theorem mem_of_lookup {l : List (Nat × Address)} (h : l.lookup g = some v) : (g, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · next he => simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem fits_iff {frame : Frame} {a n} : frame.fits a n = true ↔ ∃ r, frame.room a.base = some r ∧ a.offset+n ≤ r := by
  simp [Frame.fits, Option.any_eq_true]

theorem Fits.inside {m} {frame : Frame} {size places} {a : Address} {n} (hf : Fits m frame.room size places) (h : frame.fits a n = true) :
    places a.base+a.offset+n ≤ size := by
  obtain ⟨r, hr, h⟩ := fits_iff.mp h
  have := hf.room _ _ hr
  omega

theorem Fits.at {m : Module} {frame : Frame} {size places} {a : Address} {n} (hf : Fits m frame.room size places) (h : frame.fits a n = true) (hn : 0 < n) :
    a.at (addressBits m) places = places a.base+a.offset :=
  Nat.mod_eq_of_lt (by have := hf.inside h; have := hf.small; omega)

theorem at_fixed {bits places n} (h : places .fixed = 0) (hn : n < 2^bits) : Address.at bits places ⟨.fixed, n⟩ = n := by
  simp [Address.at, h, Nat.mod_eq_of_lt hn]

theorem at_mod {bits places b n} : Address.at bits places ⟨b, n%2^bits⟩ = Address.at bits places ⟨b, n⟩ := by
  simp [Address.at]

theorem at_add {bits places a n} (h : places .fixed = 0) :
    (Address.at bits places a+Address.at bits places ⟨.fixed, n⟩)%2^bits = Address.at bits places ⟨a.base, a.offset+n⟩ := by
  simp [Address.at, h, Nat.add_assoc]

theorem wide_bits {m : Module} : (if wideMemory m = true then 64 else 32) = addressBits m := rfl
theorem wide_size {m : Module} : (if wideMemory m = true then 8 else 4) = addressSize m := rfl

theorem step_sound {m : Module} {frame size places memory globals e s op e'} (hf : Fits m frame.room size places)
    (hl : Looks m frame places globals) (ha : Agrees m frame places memory globals e s) (h : Work.step m frame e op = some e') :
    ∃ s', step m size s op = some s' ∧ Agrees m frame places memory globals e' s' := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨h6, h6', h6''⟩, h7, h8⟩ := ha
  have big : 2^32 ≤ 2^addressBits m := by rcases bits_cases m with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  have pos : 0 < 2^addressBits m := Nat.pow_pos (by decide)
  have push {v : Address} {x : List Address} (hv : v.offset < 2^addressBits m) (hx : ∀ v ∈ x, v.offset < 2^addressBits m) :
      ∀ w ∈ v :: x, w.offset < 2^addressBits m := by
    simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hv, hx⟩
  have local_ {i v stack} (hs : e.stack = v :: stack) : ∀ j w, List.lookup j ((i, v) :: e.locals) = some w →
      (if j = i then v.at (addressBits m) places else s.locals j) = w.at (addressBits m) places := by
    intro j w hw
    by_cases hj : j = i
    · subst hj; simp at hw; simp [hw]
    · have : (j == i) = false := by simp [hj]
      simp only [List.lookup, this] at hw
      simp [hj, h2 _ _ hw]
  cases op <;> try (simp [Work.step] at h; done)
  case const wide n =>
    cases wide
    case false =>
      simp only [Work.step, Option.some.injEq] at h; subst h
      have hn : n%2^32 < 2^addressBits m := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) big
      exact ⟨_, rfl, by simp [h1, at_fixed hf.fixed hn], h2, h3, h4, h5, ⟨push hn h6, h6', h6''⟩, h7, h8⟩
    case true =>
      simp only [Work.step] at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hw =>
        subst h
        have hn : n%2^64 < 2^addressBits m := by
          have hb : addressBits m = 64 := by simp [addressBits, hw]
          rw [hb]; exact Nat.mod_lt _ (by decide)
        exact ⟨_, rfl, by simp [h1, at_fixed hf.fixed hn], h2, h3, h4, h5, ⟨push hn h6, h6', h6''⟩, h7, h8⟩
  case localGet i =>
    simp only [Work.step, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨_, rfl, by simp [h1, h2 _ _ hv], h2, h3, h4, h5, ⟨push (h6'' _ (mem_of_lookup hv)) h6, h6', h6''⟩, h7, h8⟩
  case localSet i =>
    simp only [Work.step] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next v stack hs =>
      subst h
      have hl := local_ (i := i) hs
      rw [hs] at h1 h6
      simp only [List.mem_cons, forall_eq_or_imp] at h6
      refine ⟨{s with stack := stack.map (·.at (addressBits m) places), locals := fun x => if x = i then v.at (addressBits m) places else s.locals x},
        by simp only [step, h1, List.map_cons], rfl, hl, h3, h4, h5, ⟨h6.2, h6', ?_⟩, h7, h8⟩
      simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h6.1, h6''⟩
  case localTee i =>
    simp only [Work.step] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next v stack hs =>
      subst h
      have hl := local_ (i := i) hs
      rw [hs] at h1 h6
      refine ⟨{s with stack := (v :: stack).map (·.at (addressBits m) places), locals := fun x => if x = i then v.at (addressBits m) places else s.locals x},
        by simp only [step, h1, List.map_cons], rfl, hl, h3, h4, h5, ⟨h6, h6', ?_⟩, h7, h8⟩
      simp only [List.mem_cons, forall_eq_or_imp] at h6 ⊢; exact ⟨h6.1, h6''⟩
  case globalGet g =>
    simp only [Work.step] at h
    split at h
    next v hv =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨_, rfl, by simp [h1, h4, hv], h2, h3, h4, h5, ⟨push (h6' _ (mem_of_lookup hv)) h6, h6', h6''⟩, h7, h8⟩
    next hn =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      exact ⟨_, rfl, by simp [h1, h4, hn, hl _ _ hv, at_mod], h2, h3, h4, h5, ⟨push (Nat.mod_lt _ pos) h6, h6', h6''⟩, h7, h8⟩
  case globalSet g =>
    simp only [Work.step] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next v stack hs =>
      subst h
      rw [hs] at h1 h6
      simp only [List.mem_cons, forall_eq_or_imp] at h6
      refine ⟨{s with stack := stack.map (·.at (addressBits m) places), globals := fun x => if x = g then v.at (addressBits m) places else s.globals x},
        by simp only [step, h1, List.map_cons], rfl, h2, h3, fun x => ?_, h5, ⟨h6.2, ?_, h6''⟩, h7, h8⟩
      · by_cases hx : x = g
        · simp [List.lookup, hx]
        · have : (x == g) = false := by simp [hx]
          simp [List.lookup, hx, this, h4]
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨h6.1, h6'⟩
  case add wide =>
    simp only [Work.step] at h
    split at h <;> try (simp at h; done)
    next b a stack hs =>
      split at h
      · simp at h
      next hw =>
      have hw : wide = wideMemory m := by simpa using hw
      rw [hs] at h1 h6
      simp only [List.mem_cons, forall_eq_or_imp] at h6
      have hstep : step m size s (.add wide) =
          some {s with stack := (a.at (addressBits m) places+b.at (addressBits m) places)%2^addressBits m :: stack.map (·.at (addressBits m) places)} := by
        rw [step, h1, hw]; rfl
      refine ⟨_, hstep, ?_⟩
      split at h
      · next hb =>
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨bb, bo⟩ := b
        dsimp only at hb; subst hb
        exact ⟨by simp only [List.map_cons, at_mod, at_add hf.fixed], h2, h3, h4, h5, ⟨push (Nat.mod_lt _ pos) h6.2.2, h6', h6''⟩, h7, h8⟩
      · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
        next hb =>
        subst h
        obtain ⟨ab, ao⟩ := a
        dsimp only at hb; subst hb
        refine ⟨?_, h2, h3, h4, h5, ⟨push (Nat.mod_lt _ pos) h6.2.2, h6', h6''⟩, h7, h8⟩
        simp only [List.map_cons, at_mod]
        rw [Nat.add_comm, at_add hf.fixed, Nat.add_comm ao]
  case copy d =>
    simp only [Work.step] at h
    split at h <;> try (simp at h; done)
    next n a stack bytes hs hd =>
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hc =>
        subst h
        obtain ⟨c0, c1, c2, c3⟩ := hc
        rw [hs] at h1 h6
        simp only [List.mem_cons, forall_eq_or_imp] at h6
        obtain ⟨b1, _, b2, b3⟩ := h6
        have hb := hf.inside c2
        have hle : a.at (addressBits m) places ≤ places a.base+a.offset := Nat.mod_le _ _
        have hdrop : s.dropped d = false := by rw [h5]; simpa using c3
        refine ⟨{s with stack := stack.map (·.at (addressBits m) places), memory := put s.memory (a.at (addressBits m) places) n bytes},
          ?_, rfl, h2, ?_, h4, h5, ⟨b3, h6', h6''⟩, ⟨?_, h7.2⟩, h8⟩
        · simp only [step, h1, List.map_cons, at_fixed hf.fixed b1, at_fixed hf.fixed pos, hd, hdrop]
          rw [ite_eq_left ⟨by simpa using c1, by omega⟩]
        · simp [stored, fielded, c0, h3]
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨c2, h7.1⟩
  case fill =>
    simp only [Work.step] at h
    split at h <;> try (simp at h; done)
    next n a stack hs =>
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hc =>
        subst h
        obtain ⟨c0, c2⟩ := hc
        rw [hs] at h1 h6
        simp only [List.mem_cons, forall_eq_or_imp] at h6
        obtain ⟨b1, _, b2, b3⟩ := h6
        have hb := hf.inside c2
        have hle : a.at (addressBits m) places ≤ places a.base+a.offset := Nat.mod_le _ _
        refine ⟨{s with stack := stack.map (·.at (addressBits m) places), memory := put s.memory (a.at (addressBits m) places) n .empty},
          ?_, rfl, h2, ?_, h4, h5, ⟨b3, h6', h6''⟩, ⟨?_, h7.2⟩, h8⟩
        · simp only [step, h1, List.map_cons, at_fixed hf.fixed b1, at_fixed hf.fixed pos]
          rw [ite_eq_left (by omega)]
        · simp [stored, fielded, c0, h3]
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨c2, h7.1⟩
  case store wide offset =>
    simp only [Work.step] at h
    split at h <;> try (simp at h; done)
    next v a stack hs =>
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hc =>
        subst h
        obtain ⟨hw, c2, c3⟩ := hc
        rw [hs] at h1 h6
        simp only [List.mem_cons, forall_eq_or_imp] at h6
        obtain ⟨b1, b2, b3⟩ := h6
        have width : 0 < addressSize m := by simp only [addressSize]; split <;> decide
        have hb := hf.inside c2
        dsimp only at hb
        have hat := hf.at c2 width
        dsimp only at hat
        have hsm := hf.small
        have hata : a.at (addressBits m) places+offset = Address.at (addressBits m) places ⟨a.base, a.offset+offset⟩ := by
          rw [hat, Address.at, Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨{s with stack := stack.map (·.at (addressBits m) places), memory := putNumber s.memory (a.at (addressBits m) places+offset) (addressSize m) (v.at (addressBits m) places)},
          ?_, rfl, h2, ?_, h4, h5, ⟨b3, h6', h6''⟩, ⟨h7.1, ?_⟩, ?_⟩
        · simp only [step, h1, List.map_cons, hw, wide_size]
          rw [ite_eq_left (by rw [hata, hat]; omega)]
        · rw [hata, h3]; rfl
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨c2, h7.2⟩
        · refine List.pairwise_cons.mpr ⟨fun f hm => ?_, h8⟩
          have := List.all_eq_true.mp c3 f hm
          simpa using this
  case dropData d =>
    simp only [Work.step] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next hd =>
      subst h
      exact ⟨{s with dropped := fun x => x == d || s.dropped x}, by simp [step, hd], h1, h2, h3, h4,
        fun x => by simp only [h5, List.contains_cons], ⟨h6, h6', h6''⟩, h7, h8⟩

/-- Code that a branch passes over, and that runs from start to end. -/
def Straight (code : List Op) : Prop := ∀ op ∈ code, op ≠ .block ∧ op ≠ .«end»

theorem exec_skip {m size k s rest} {code : List Op} (h : Straight code) :
    exec m size (some k) s (code ++ rest) = exec m size (some k) s rest := by
  induction code with
  | nil => rfl
  | cons op code ih =>
    have ho := h op (by simp)
    have := ih fun x hx => h x (by simp [hx])
    cases op <;> first | exact absurd rfl ho.1 | exact absurd rfl ho.2 | simpa [exec] using this

theorem exec_step {m size s s' op rest} (h : step m size s op = some s') :
    exec m size none s (op :: rest) = exec m size none s' rest := by
  cases op <;> first | (simp [step] at h; done) | simp only [exec, h]

theorem run_straight {m frame e e'} {code : List Op} (h : Work.run m frame code e = some e') : Straight code := by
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

theorem run_sound {m : Module} {frame size places memory globals e s e' rest} {code : List Op} (hf : Fits m frame.room size places)
    (hl : Looks m frame places globals) (ha : Agrees m frame places memory globals e s) (h : Work.run m frame code e = some e') :
    ∃ s', exec m size none s (code ++ rest) = exec m size none s' rest ∧ Agrees m frame places memory globals e' s' ∧ s'.stack = [] := by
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
    obtain ⟨s2, hs2, ha2⟩ := step_sound hf hl ha h2
    obtain ⟨s', h', r⟩ := ih ha2 h
    exact ⟨s', by rw [List.cons_append, exec_step hs2, h'], r⟩

theorem step_keeps {m frame e op e'} (h : Work.step m frame e op = some e') : (∀ w ∈ e.stores, w ∈ e'.stores) ∧ ∀ f ∈ e.fields, f ∈ e'.fields := by
  cases op <;> simp only [Work.step] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at h <;>
    first
    | (subst h; exact ⟨fun _ hw => by first | exact hw | exact List.mem_cons_of_mem _ hw, fun _ hw => by first | exact hw | exact List.mem_cons_of_mem _ hw⟩)
    | (obtain ⟨_, _, rfl⟩ := h; exact ⟨fun _ hw => hw, fun _ hw => hw⟩)

theorem run_keeps {m frame e e'} {code : List Op} (h : Work.run m frame code e = some e') :
    (∀ w ∈ e.stores, w ∈ e'.stores) ∧ ∀ f ∈ e.fields, f ∈ e'.fields := by
  simp only [Work.run, Option.bind_eq_some_iff] at h
  obtain ⟨e1, h, he⟩ := h
  split at he <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  induction code generalizing e with
  | nil => simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact ⟨fun _ h => h, fun _ h => h⟩
  | cons op code ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e2, h2, h⟩ := h
    exact ⟨fun w hw => (ih h).1 w ((step_keeps h2).1 w hw), fun w hw => (ih h).2 w ((step_keeps h2).2 w hw)⟩

theorem nothing {l l' : List α} (h : ∀ x ∈ l, x ∈ l') (h' : l' = []) : l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun x hx => by have := h x hx; simp [h'] at this

/-! ## The bytes in memory -/

/-- Stores that keep apart from a number can come before or after a change of it. -/
theorem stored_putNumber {bits places memory a k v} {stores : List Store}
    (h : ∀ w ∈ stores, w.size = 0 ∨ w.start.at bits places+w.size ≤ a ∨ a+k ≤ w.start.at bits places) :
    putNumber (stored bits places stores memory) a k v = stored bits places stores (putNumber memory a k v) := by
  induction stores with
  | nil => rfl
  | cons w stores ih =>
    have hw := h w (by simp)
    have := ih fun x hx => h x (by simp [hx])
    simp only [stored, List.foldr_cons] at this ⊢
    rw [← this]
    funext x
    simp only [putNumber, put, Write.byte?]
    by_cases h1 : a ≤ x ∧ x < a+k
    · have h2 : ¬ (w.start.at bits places ≤ x ∧ x-w.start.at bits places < w.size) := by omega
      simp [h1, h2]
    · simp [h1]

/-- The last store that covers a byte decides it. -/
theorem stored_eq {bits places memory} {stores : List Store} (f : Store → Option UInt8) (x : Nat)
    (h : ∀ w ∈ stores, (Write.mk (w.start.at bits places) w.size w.bytes).byte? x = f w) :
    stored bits places stores memory x = (stores.findSome? f).getD (memory x) := by
  induction stores with
  | nil => rfl
  | cons w stores ih =>
    have := ih fun x hx => h x (by simp [hx])
    simp only [stored, List.foldr_cons, List.findSome?_cons] at this ⊢
    rw [put, h w (by simp), this]
    cases f w <;> rfl

theorem byte_moved {base start size bytes i} :
    (Write.mk (base+start) size bytes).byte? (base+i) = (Write.mk start size bytes).byte? i := by
  have h : base+i-(base+start) = i-start := by omega
  simp only [Write.byte?, h, Nat.add_le_add_iff_left]

theorem byte_none {start bytes i} : (Write.mk start 0 bytes).byte? i = none := by simp [Write.byte?]

/-- What a store does to a byte, counted from the base of all stores. -/
theorem store_byte {m : Module} {frame : Frame} {size places base} {w : Store} {x} (hf : Fits m frame.room size places)
    (h : frame.fits w.start w.size = true) (hb : w.start.base = base) :
    (Write.mk (w.start.at (addressBits m) places) w.size w.bytes).byte? (places base+x) = w.write.byte? x := by
  rcases Nat.eq_zero_or_pos w.size with h0 | h0
  · simp only [Store.write, h0, byte_none]
  · rw [hf.at h h0, hb, byte_moved]; rfl

theorem fielded_outside {bits places k memory x} {fields : List (Address × Address)}
    (h : ∀ f ∈ fields, ¬ (f.1.at bits places ≤ x ∧ x < f.1.at bits places+k)) : fielded bits places k fields memory x = memory x := by
  induction fields with
  | nil => rfl
  | cons f fields ih =>
    simp only [fielded, List.foldr_cons] at ih ⊢
    rw [putNumber_outside (h f (by simp)), ih fun g hg => h g (by simp [hg])]

/-- Each address that code stores is there in the end. -/
theorem fielded_eq {bits places k memory} {fields : List (Address × Address)} (hk : 256^k = 2^bits)
    (h : fields.Pairwise fun f g => f.1.at bits places+k ≤ g.1.at bits places ∨ g.1.at bits places+k ≤ f.1.at bits places) :
    ∀ f ∈ fields, numberAt (fielded bits places k fields memory) (f.1.at bits places) k = f.2.at bits places := by
  induction fields with
  | nil => simp
  | cons g fields ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    intro f hf
    simp only [fielded, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hf with rfl | hf
    · rw [number_put, hk, Address.at, Nat.mod_mod]
    · rw [← ih h2 f hf]
      refine number_congr fun i hi => putNumber_outside ?_
      have := h1 f hf
      omega

theorem Agrees.fields {m frame size places memory globals e s} (hf : Fits m frame.room size places) (ha : Agrees m frame places memory globals e s) :
    ∀ f ∈ e.fields, numberAt s.memory (places f.1.base+f.1.offset) (addressSize m) = f.2.at (addressBits m) places := by
  intro f hm
  have width : 0 < addressSize m := by simp only [addressSize]; split <;> decide
  have at_ : ∀ f ∈ e.fields, f.1.at (addressBits m) places = places f.1.base+f.1.offset := fun f hm => hf.at (ha.inside.2 f hm) width
  rw [← at_ f hm, ha.memory]
  refine fielded_eq (size_bits m) (ha.apart.imp_of_mem fun {f g} h1 h2 h => ?_) f hm
  rw [at_ f h1, at_ g h2, h.1]
  omega

/-! ## The start function -/

/-- The module's own part of memory as an engine and a loader make it, before the start function. -/
def loaded (m : Module) (x : Nat) : UInt8 := ((actives m).findSome? (·.byte? x)).getD 0

/-- The code of the start function. -/
def startCode? (m : Module) : Option (List Op) :=
  match m.start with
  | some n => (functionAt m n).bind (inlined? m ·.2)
  | none => some []

theorem parts_eq {code before flag first always} (h : parts? code = some (before, flag, first, always)) : code = before ++ once flag first always := by
  simp only [parts?] at h
  split at h <;> try (simp at h; done)
  split at h <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at h
  next hc => obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact hc

/-- What `boot?` found in code that works once only. -/
structure Once (m : Module) (b : Boot) (flag : Address) (before : List Op) (name : Op) (first always : List Op) (ready filled : Work) : Prop where
  before : Work.run m (bootFrame m) before {} = some ready
  names : ready.names? m name = some flag
  others : Work.run m (bootFrame m) always ready = some b.others
  first : Work.run m (bootFrame m) first ready = some filled
  finish : Work.run m (bootFrame m) always filled = some b.first
  still : filled.names? m name = some flag
  quiet : b.others.stores = [] ∧ b.others.fields = [] ∧ b.first.fields = []
  home : flag.base = homeBase m
  aligned : flag.offset%4 = 0
  loader : isMovable m = true → 2 ≤ memoryAlign m
  inside : flag.offset+4 ≤ memorySize m
  apart : ∀ s ∈ b.first.stores, s.start.offset+s.size ≤ flag.offset ∨ flag.offset+4 ≤ s.start.offset

theorem boot_code {m b} (h : boot? m = some b) : ∃ code, startCode? m = some code ∧
    ((b.flag = none ∧ Work.run m (bootFrame m) code {} = some b.first) ∨
      ∃ flag before name first always ready filled, b.flag = some flag ∧ code = before ++ once name first always ∧
        Once m b flag before name first always ready filled) := by
  unfold boot? at h
  split at h
  next start hs =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨type, body⟩, hf, code, hc, h⟩ := h
    split at h
    · simp at h
    refine ⟨code, by simp [startCode?, hs, hf, hc], ?_⟩
    split at h
    next before name first always hp =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨ready, h1, flag, h2, others, h3, filled, h4, all, h5, h⟩ := h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      next hq =>
        subst h
        simp only [List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at hq
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hq
        exact .inr ⟨flag, before, name, first, always, ready, filled, rfl, parts_eq hp, h1, h2, h3, h4, h5, q1, ⟨q2, q4, q3⟩, q5, q6, q7, q8, q9⟩
    next =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      subst h
      exact .inl ⟨rfl, he⟩
  next hs =>
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    have : m.start = none := by cases hm : m.start with
      | none => rfl
      | some n => exact absurd hm (hs n)
    exact ⟨[], by simp [startCode?, this], .inl ⟨rfl, rfl⟩⟩

/-- The instruction that names the flag does so whatever else has happened. -/
theorem names_sound {m : Module} {e : Work} {name flag places} (size : Nat) (h : e.names? m name = some flag) (h0 : places .fixed = 0) :
    (name ≠ .block ∧ name ≠ .«end») ∧ ∀ s : State, (∀ i v, e.locals.lookup i = some v → s.locals i = v.at (addressBits m) places) →
      step m size s name = some {s with stack := flag.at (addressBits m) places :: s.stack} := by
  have big : 2^32 ≤ 2^addressBits m := by rcases bits_cases m with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  unfold Work.names? at h
  split at h
  · rename_i wide n
    refine ⟨by simp, fun s _ => ?_⟩
    split at h <;> try (simp at h; done)
    next e' hs he =>
    cases wide
    · simp only [Work.step, Option.some.injEq] at he; subst he
      simp only [List.head?_cons, Option.some.injEq] at h; subst h
      rw [at_fixed h0 (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) big)]; rfl
    · simp only [Work.step] at he
      split at he <;> simp only [Option.some.injEq, reduceCtorEq] at he
      next hw =>
      subst he
      simp only [List.head?_cons, Option.some.injEq] at h; subst h
      have hb : addressBits m = 64 := by simp [addressBits, hw]
      rw [at_fixed h0 (by rw [hb]; exact Nat.mod_lt _ (by decide))]; rfl
  · rename_i i
    refine ⟨by simp, fun s hl => ?_⟩
    split at h <;> try (simp at h; done)
    next e' hs he =>
    simp only [Work.step, Option.map_eq_some_iff] at he
    obtain ⟨v, hv, rfl⟩ := he
    simp only [List.head?_cons, Option.some.injEq] at h; subst h
    simp [step, hl _ _ hv]
  · simp at h

/-- A loader has put the module at a place that it can have, and an engine has instantiated it there. -/
structure Placed (m : Module) (size : Nat) (places : Base → Nat) (globals : Nat → Nat) : Prop where
  fixed : places .fixed = 0
  room : places (homeBase m)+memorySize m ≤ size
  small : size ≤ 2^addressBits m
  aligned : places .memory%2^memoryAlign m = 0
  looks : Looks m (bootFrame m) places globals

theorem Placed.fits {m size places globals} (h : Placed m size places globals) : Fits m (bootFrame m).room size places :=
  ⟨h.fixed, fun b r hr => by
    simp only [bootFrame] at hr
    split at hr <;> simp only [Option.some.injEq, reduceCtorEq] at hr
    next hb => rw [hb, ← hr]; exact h.room, h.small⟩

theorem Once.at {m b flag before name first always ready filled size places globals}
    (h : Once m b flag before name first always ready filled) (hp : Placed m size places globals) :
    flag.at (addressBits m) places = places (homeBase m)+flag.offset ∧ (places (homeBase m)+flag.offset)%4 = 0 ∧
      places (homeBase m)+flag.offset+4 ≤ size := by
  have h1 := h.inside
  have h2 := hp.room
  have h3 := hp.small
  have h4 := h.aligned
  refine ⟨by rw [Address.at, h.home, Nat.mod_eq_of_lt (by omega)], ?_, by omega⟩
  have : places (homeBase m)%4 = 0 := by
    unfold homeBase
    split
    · next hm =>
      have := Nat.dvd_trans (Nat.pow_dvd_pow 2 (h.loader hm)) (Nat.dvd_of_mod_eq_zero hp.aligned)
      exact Nat.mod_eq_zero_of_dvd this
    · rw [hp.fixed]
  omega

theorem boot_base {m : Module} {a n} (h : (bootFrame m).fits a n = true) : a.base = homeBase m := by
  obtain ⟨r, hr, -⟩ := fits_iff.mp h
  simp only [bootFrame] at hr
  split at hr
  · assumption
  · simp at hr

/-- Stores of the start function, seen from the start of the module's memory. -/
theorem byteAt_eq {m b} (h : boot? m = some b) (hs : sharedMemory m = true) {size places s memory globals} (hf : Fits m (bootFrame m).room size places)
    (ha : Agrees m (bootFrame m) places memory globals b.first s) (none_ : b.first.fields = []) (x : Nat)
    (hx : memory (places (homeBase m)+x) = loaded m x) : s.memory (places (homeBase m)+x) = byteAt m x := by
  rw [ha.memory, none_]
  show stored _ _ _ _ _ = _
  rw [stored_eq (fun w => w.write.byte? x)]
  · rw [byteAt, writes, h, hx, loaded]
    simp only [hs, ite_true, Option.map_some, Option.getD_some, List.findSome?_append, List.findSome?_map,
      Function.comp_def]
    cases b.first.stores.findSome? fun w => w.write.byte? x <;> rfl
  · intro w hw
    have := ha.inside.1 w hw
    exact store_byte hf this (boot_base this)

/-- What the instance sees once start-up is over and nothing else has run. -/
structure Started (m : Module) (b : Boot) (flag : Address) (places : Base → Nat) (old : Nat → UInt8) (globals : Nat → Nat) (s : State) : Prop where
  done : numberAt s.memory (places (homeBase m)+flag.offset) 4 = 2
  memory : ∀ x < memorySize m, ¬ (flag.offset ≤ x ∧ x < flag.offset+4) → s.memory (places (homeBase m)+x) = byteAt m x
  others : ∀ x, ¬ (places (homeBase m) ≤ x ∧ x < places (homeBase m)+memorySize m) → s.memory x = old x
  globals : ∀ g, s.globals g = ((b.first.sets.lookup g).map (·.at (addressBits m) places)).getD (globals g)
  dropped : ∀ d, s.dropped d = b.first.drops.contains d

theorem agrees_moved {m frame places memory globals e s memory'} (h : Agrees m frame places memory globals e s) (h1 : e.stores = []) (h2 : e.fields = []) :
    Agrees m frame places memory' globals e {s with memory := memory'} :=
  ⟨h.stack, h.locals, by simp [h1, h2, stored, fielded], h.globals, h.dropped, h.small, h.inside, h.apart⟩

theorem start_agrees {m frame places memory globals locals} :
    Agrees m frame places memory globals {} ⟨[], locals, memory, globals, fun _ => false⟩ :=
  ⟨rfl, by simp, rfl, fun _ => rfl, fun _ => rfl, by simp, by simp, List.Pairwise.nil⟩

/-- With a flag that is still 0, starting an instance fills the module's memory as `byteAt` says, and leaves the flag at 2. -/
theorem start_first {m b flag size places memory globals locals} (h : boot? m = some b) (hm : sharedMemory m = true) (hf : b.flag = some flag)
    (hp : Placed m size places globals) (hx : ∀ x < memorySize m, memory (places (homeBase m)+x) = loaded m x)
    (hw : numberAt memory (places (homeBase m)+flag.offset) 4 = 0) :
    ∃ code s, startCode? m = some code ∧ exec m size none ⟨[], locals, memory, globals, fun _ => false⟩ code = .done s ∧
      Started m b flag places memory globals s := by
  obtain ⟨code, hc, ⟨h', -⟩ | ⟨flag', before, name, first, always, ready, filled, h', rfl, ho⟩⟩ := boot_code h
  · simp [hf] at h'
  obtain rfl : flag = flag' := by simpa [hf] using h'
  have hfit := hp.fits
  obtain ⟨f1, f2, f3⟩ := ho.at hp
  obtain ⟨n1, n2⟩ := names_sound size ho.names hp.fixed
  obtain ⟨-, n3⟩ := names_sound size ho.still hp.fixed
  rw [f1] at n2 n3
  have r1 := run_keeps ho.others
  have r2 := run_keeps ho.finish
  obtain ⟨s0, e0, a0, t0⟩ := run_sound (size := size) (rest := once name first always) hfit hp.looks (start_agrees (memory := memory) (locals := locals)) ho.before
  have still := nothing r1.1 ho.quiet.1
  have m0 : s0.memory = memory := by rw [a0.memory, still, nothing r1.2 ho.quiet.2.1]; rfl
  have a1 := agrees_moved (memory' := putNumber memory (places (homeBase m)+flag.offset) 4 1) a0 still (nothing r1.2 ho.quiet.2.1)
  obtain ⟨s2, e2, a2, t2⟩ := run_sound (size := size) (rest := [name, .const false 2, .mark, name, .const false (2^32-1), .notify, .drop, .br 1, .«end»,
    name, .const false 1, .const true (2^64-1), .wait, .drop, .«end»] ++ always) hfit hp.looks a1 ho.first
  -- Nothing else touches the flag, so it might as well have been 2 from the start.
  have clear_ : ∀ w ∈ b.first.stores, w.size = 0 ∨ w.start.at (addressBits m) places+w.size ≤ places (homeBase m)+flag.offset ∨
      places (homeBase m)+flag.offset+4 ≤ w.start.at (addressBits m) places := by
    intro w hw
    rcases Nat.eq_zero_or_pos w.size with h0 | h0
    · exact .inl h0
    refine .inr ?_
    have hi := a2.inside.1
    have hs := ho.apart w hw
    have hfits : (bootFrame m).fits w.start w.size = true := by
      obtain ⟨s3, -, a3, -⟩ := run_sound (size := size) (rest := []) hfit hp.looks a2 ho.finish
      exact a3.inside.1 w hw
    rw [hfit.at hfits h0, boot_base hfits]
    omega
  have none2 := nothing r2.2 ho.quiet.2.2
  have a3 : Agrees m (bootFrame m) places (putNumber memory (places (homeBase m)+flag.offset) 4 2) globals filled
      {s2 with memory := putNumber s2.memory (places (homeBase m)+flag.offset) 4 2} := by
    refine ⟨a2.stack, a2.locals, ?_, a2.globals, a2.dropped, a2.small, a2.inside, a2.apart⟩
    show putNumber s2.memory _ 4 2 = _
    rw [a2.memory, none2]
    show putNumber (stored _ _ _ _) _ 4 2 = stored _ _ _ _
    rw [stored_putNumber fun w hw => clear_ w (r2.1 w hw), putNumber_twice]
  obtain ⟨s4, e4, a4, -⟩ := run_sound (rest := []) (size := size) hfit hp.looks a3 ho.finish
  have at2 := exec_step (rest := [.const false 2, .mark, name, .const false (2^32-1), .notify, .drop, .br 1, .«end»,
    name, .const false 1, .const true (2^64-1), .wait, .drop, .«end»] ++ always) (n3 s2 a2.locals)
  have at3 := exec_step (rest := [.const false (2^32-1), .notify, .drop, .br 1, .«end»,
    name, .const false 1, .const true (2^64-1), .wait, .drop, .«end»] ++ always)
    (n3 {s2 with memory := putNumber s2.memory (places (homeBase m)+flag.offset) 4 2} a2.locals)
  have one : Straight [name] := by intro op hop; simp only [List.mem_singleton] at hop; subst hop; exact n1
  have skip1 := fun k s rest => exec_skip (m := m) (size := size) (k := k) (s := s) (rest := rest) one
  simp only [List.cons_append, List.nil_append] at skip1
  have at0 := exec_step (rest := [.const false 0, .const false 1, .exchange, .brTable [0, 1] 2, .«end»] ++ (first ++ ([name, .const false 2, .mark, name, .const false (2^32-1), .notify, .drop, .br 1, .«end»,
    name, .const false 1, .const true (2^64-1), .wait, .drop, .«end»] ++ always))) (n2 s0 a0.locals)
  obtain ⟨st0, lo0, me0, gl0, dr0⟩ := s0
  obtain ⟨st2, lo2, me2, gl2, dr2⟩ := s2
  dsimp only at t0 t2 m0
  subst t0 t2 m0
  refine ⟨_, s4, hc, ?_, ?_, fun x hx' hx'' => byteAt_eq h hm hfit a4 ho.quiet.2.2 x ?_, fun x hx' => ?_, a4.globals, a4.dropped⟩
  · rw [e0]
    simp only [once, List.append_assoc, List.cons_append, List.nil_append, exec] at at0 at2 at3 e2 ⊢
    rw [at0]
    simp only [step, f2, f3, hw]
    simp only [List.append_nil] at e4
    simp only [step, f2, f3] at at2 at3
    simp [exec, e2, at2, at3, skip1, e4]
  · rw [a4.memory, ho.quiet.2.2]
    show numberAt (stored _ _ _ _) _ 4 = 2
    rw [← stored_putNumber clear_, number_put]
  · rw [putNumber_outside (by omega)]; exact hx x hx'
  · rw [a4.memory, ho.quiet.2.2]
    show stored _ _ _ _ _ = _
    rw [stored_eq fun _ => none]
    · rw [List.findSome?_eq_none_iff.2 fun _ _ => rfl, Option.getD_none, putNumber_outside]
      have := ho.inside
      omega
    · intro w hw
      rcases Nat.eq_zero_or_pos w.size with h0 | h0
      · rw [h0, byte_none]
      · have hfits := a4.inside.1 w hw
        obtain ⟨r, hr, hle⟩ := fits_iff.mp hfits
        have hb := boot_base hfits
        rw [hfit.at hfits h0, hb, Write.byte?, ite_eq_right]
        simp only [bootFrame, hb, ite_true, Option.some.injEq] at hr
        dsimp only
        omega

/-- In a link with shared memory that is zero at first, the first instance fills the module's part as `byteAt` says. -/
theorem start_shared {l : Link} {out im b flag size places memory globals locals} (h : Preserves l out im) (hl : l.options.shared = true)
    (hb : boot? out = some b) (hf : b.flag = some flag) (hp : Placed out size places globals)
    (zero : ∀ x < memorySize out, memory (places (homeBase out)+x) = 0) :
    im.at (.made flagName) = some flag.offset ∧ ∃ code s, startCode? out = some code ∧
      exec out size none ⟨[], locals, memory, globals, fun _ => false⟩ code = .done s ∧ Started out b flag places memory globals s := by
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
  have inside : flag.offset+4 ≤ memorySize out := by
    obtain ⟨_, -, ⟨h', -⟩ | ⟨_, _, _, _, _, _, _, h', -, ho⟩⟩ := boot_code hb
    · simp [hf] at h'
    · obtain rfl : flag = _ := by simpa [hf] using h'
      exact ho.inside
  refine ⟨by simpa [hf] using hq, start_first hb hm hf hp (fun x hx => by simp [zero x hx, loaded, none_active]) ?_⟩
  refine (number_digits (v := 0) fun i hi => ?_).trans (Nat.zero_mod _)
  rw [Nat.add_assoc, zero _ (by omega)]; simp

/-- What starting an instance that comes later does: it sets only the globals that are the same in every thread. -/
structure Follows (m : Module) (b : Boot) (places : Base → Nat) (s s' : State) : Prop where
  memory : s'.memory = s.memory
  globals : ∀ g, s'.globals g = ((b.others.sets.lookup g).map (·.at (addressBits m) places)).getD (s.globals g)
  dropped : ∀ d, s'.dropped d = b.others.drops.contains d

theorem Once.follows {m b flag before name first always ready filled size places memory globals s now}
    (h : Once m b flag before name first always ready filled) (hp : Placed m size places globals)
    (ha : Agrees m (bootFrame m) places memory globals ready s) :
    ∃ s', exec m size none {s with memory := now} always = .done s' ∧ s'.memory = now ∧
      (∀ g, s'.globals g = ((b.others.sets.lookup g).map (·.at (addressBits m) places)).getD (globals g)) ∧
      ∀ d, s'.dropped d = b.others.drops.contains d := by
  have r := run_keeps h.others
  have a := agrees_moved (memory' := now) ha (nothing r.1 h.quiet.1) (nothing r.2 h.quiet.2.1)
  obtain ⟨s', he, a', -⟩ := run_sound (rest := []) hp.fits hp.looks a h.others
  exact ⟨s', by simpa [exec] using he, by rw [a'.memory, h.quiet.1, h.quiet.2.1]; rfl, a'.globals, a'.dropped⟩

/-- Once the flag is 2, starting another instance does not change memory. -/
theorem start_later {m b flag size places memory globals locals} (h : boot? m = some b) (hf : b.flag = some flag)
    (hp : Placed m size places globals) (hw : numberAt memory (places (homeBase m)+flag.offset) 4 = 2) :
    ∃ code s, startCode? m = some code ∧ exec m size none ⟨[], locals, memory, globals, fun _ => false⟩ code = .done s ∧
      Follows m b places ⟨[], locals, memory, globals, fun _ => false⟩ s := by
  obtain ⟨code, hc, ⟨h', -⟩ | ⟨flag', before, name, first, always, ready, filled, h', rfl, ho⟩⟩ := boot_code h
  · simp [hf] at h'
  obtain rfl : flag = flag' := by simpa [hf] using h'
  obtain ⟨f1, f2, f3⟩ := ho.at hp
  obtain ⟨n1, n2⟩ := names_sound size ho.names hp.fixed
  rw [f1] at n2
  have r1 := run_keeps ho.others
  obtain ⟨s0, e0, a0, t0⟩ := run_sound (size := size) (rest := once name first always) hp.fits hp.looks (start_agrees (memory := memory) (locals := locals)) ho.before
  have m0 : s0.memory = memory := by rw [a0.memory, nothing r1.1 ho.quiet.1, nothing r1.2 ho.quiet.2.1]; rfl
  obtain ⟨s, e, g1, g2, g3⟩ := ho.follows (now := memory) hp a0
  have at0 := fun rest => exec_step (rest := rest) (n2 s0 a0.locals)
  have one : Straight [name] := by intro op hop; simp only [List.mem_singleton] at hop; subst hop; exact n1
  have skip1 := fun k s rest => exec_skip (m := m) (size := size) (k := k) (s := s) (rest := rest) one
  obtain ⟨st0, lo0, me0, gl0, dr0⟩ := s0
  dsimp only at t0 m0
  subst t0 m0
  refine ⟨_, s, hc, ?_, g1, g2, g3⟩
  rw [e0]
  simp only [List.cons_append, List.nil_append] at skip1
  simp [once, exec, at0, step, f2, f3, hw, exec_skip (run_straight ho.first), skip1, e]

/-- While the flag is 1, starting another instance waits for the first one to change it, and then does not change memory. The first
does so after everything else, as `once` stores 2 last. -/
theorem start_between {m b flag size places memory globals locals} (h : boot? m = some b) (hf : b.flag = some flag)
    (hp : Placed m size places globals) (hw : numberAt memory (places (homeBase m)+flag.offset) 4 = 1) :
    ∃ code s rest, startCode? m = some code ∧
      exec m size none ⟨[], locals, memory, globals, fun _ => false⟩ code = .waits (places (homeBase m)+flag.offset) s rest ∧ s.memory = memory ∧
      ∀ now, ∃ s', exec m size none {s with stack := [0], memory := now} rest = .done s' ∧
        Follows m b places ⟨[], locals, now, globals, fun _ => false⟩ s' := by
  obtain ⟨code, hc, ⟨h', -⟩ | ⟨flag', before, name, first, always, ready, filled, h', rfl, ho⟩⟩ := boot_code h
  · simp [hf] at h'
  obtain rfl : flag = flag' := by simpa [hf] using h'
  obtain ⟨f1, f2, f3⟩ := ho.at hp
  obtain ⟨n1, n2⟩ := names_sound size ho.names hp.fixed
  rw [f1] at n2
  have r1 := run_keeps ho.others
  obtain ⟨s0, e0, a0, t0⟩ := run_sound (size := size) (rest := once name first always) hp.fits hp.looks (start_agrees (memory := memory) (locals := locals)) ho.before
  have m0 : s0.memory = memory := by rw [a0.memory, nothing r1.1 ho.quiet.1, nothing r1.2 ho.quiet.2.1]; rfl
  have at0 := fun rest => exec_step (rest := rest) (n2 s0 a0.locals)
  have one : Straight [name] := by intro op hop; simp only [List.mem_singleton] at hop; subst hop; exact n1
  have skip1 := fun k s rest => exec_skip (m := m) (size := size) (k := k) (s := s) (rest := rest) one
  have later := fun now => ho.follows (now := now) hp a0
  obtain ⟨st0, lo0, me0, gl0, dr0⟩ := s0
  dsimp only at t0 m0
  subst t0 m0
  refine ⟨_, ⟨[], lo0, me0, gl0, dr0⟩, .drop :: .«end» :: always, hc, ?_, rfl, fun now => ?_⟩
  · rw [e0]
    simp only [List.cons_append, List.nil_append] at skip1
    simp [once, exec, at0, step, f2, f3, hw, exec_skip (run_straight ho.first), skip1]
  · obtain ⟨s, e, g1, g2, g3⟩ := later now
    exact ⟨s, by simpa [exec, step] using e, g1, g2, g3⟩

/-! ## A new thread -/

/-- `__wasm_init_tls` gives the block at its argument the bytes that the first thread's block starts with, and then stores
the addresses that belong there. It changes no other byte. `__tls_base` then leads to the block. -/
theorem thread_exact {l : Link} {out im n b size places arg s} (h : Preserves l out im) (hn : im.at (.made threadName) = some n)
    (hb : boot? out = some b) (hd : ∀ d, s.dropped d = b.first.drops.contains d) (hk : s.stack = []) (ha : s.locals 0 = arg)
    (hr : arg+im.threadSize ≤ size) (hs : size < 2^addressBits out) (h0 : places .fixed = 0) (h1 : places .argument = arg)
    (hg : ∀ g v, (startup out).global? out g = some v → s.globals g = v.at (addressBits out) places) :
    ∃ e type body code s', setup? out im n = some e ∧ functionAt out n = some (type, body) ∧ inlined? out body = some code ∧
      exec out size none s code = .done s' ∧
      (∀ i < im.threadSize, (∀ f ∈ e.fields, ¬ (f.1.offset ≤ i ∧ i < f.1.offset+addressSize out)) → s'.memory (arg+i) = byteAt out (im.threadBase+i)) ∧
      (∀ f ∈ e.fields, l.StoredIn im (im.threadBase+f.1.offset) ∧
        numberAt s'.memory (arg+f.1.offset) (addressSize out) = f.2.at (addressBits out) places) ∧
      (∀ x, ¬ (arg ≤ x ∧ x < arg+im.threadSize) → s'.memory x = s.memory x) ∧
      (0 < im.threadSize → ∃ g, im.at (.made "__tls_base") = some g ∧ s'.globals g = arg) := by
  obtain ⟨e, he, base, known, hbytes⟩ : l.SetsUp out im n := h.placed _ _ hn
  have he' := he
  simp only [setup?, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at he
  obtain ⟨⟨type, body⟩, hf, he⟩ := he
  split at he
  · simp at he
  simp only [Option.bind_eq_some_iff] at he
  obtain ⟨code, hc, he⟩ := he
  let frame : Frame := ⟨(startup out).global? out, fun base => if base = .argument then some im.threadSize else none⟩
  have fit : Fits out frame.room size places := ⟨h0, fun b r hb => by
    simp only [frame] at hb
    split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb
    next hx => rw [hx, h1, ← hb]; exact hr, by omega⟩
  have own {a k} (h : frame.fits a k = true) : a.base = .argument ∧ a.offset+k ≤ im.threadSize := by
    obtain ⟨r, hr, hk⟩ := fits_iff.mp h
    simp only [frame] at hr
    split at hr <;> simp only [Option.some.injEq, reduceCtorEq] at hr
    next hx => exact ⟨hx, hr ▸ hk⟩
  have start : Agrees out frame places s.memory s.globals {locals := [(0, ⟨.argument, 0⟩)], drops := b.first.drops} s := by
    refine ⟨hk, fun i v hv => ?_, rfl, fun _ => rfl, hd, by simp [Nat.pow_pos], by simp, List.Pairwise.nil⟩
    simp only [List.lookup] at hv
    split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv
    next hi =>
    subst hv
    rw [show i = 0 by simpa using hi, ha, Address.at, h1, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s', hx, ha', -⟩ := run_sound (rest := []) (size := size) fit hg start he
  have width : 0 < addressSize out := by simp only [addressSize]; split <;> decide
  have field_at : ∀ f ∈ e.fields, f.1.at (addressBits out) places = arg+f.1.offset ∧ f.1.offset+addressSize out ≤ im.threadSize := fun f hm => by
    have := ha'.inside.2 f hm
    exact ⟨by rw [fit.at this width, (own this).1, h1], (own this).2⟩
  refine ⟨e, type, body, code, s', he', hf, hc, by simpa [exec] using hx, fun i hi hn => ?_, fun f hm => ⟨known f hm, ?_⟩, fun x hx => ?_, fun hp => ?_⟩
  · rw [ha'.memory, fielded_outside, stored_eq fun w => if w.start.base = .argument then w.write.byte? i else none]
    · have := hbytes i hi
      simp only [Work.byte?] at this
      rw [this]; rfl
    · intro w hw
      have hw := ha'.inside.1 w hw
      rw [ite_eq_left (own hw).1, ← h1]
      exact store_byte fit hw (own hw).1
    · intro f hm
      have := hn f hm
      rw [(field_at f hm).1]
      omega
  · have := ha'.fields fit f hm
    rwa [(own (ha'.inside.2 f hm)).1, h1] at this
  · rw [ha'.memory, fielded_outside, stored_eq fun _ => none]
    · rw [List.findSome?_eq_none_iff.2 fun _ _ => rfl]; rfl
    · intro w hw
      rcases Nat.eq_zero_or_pos w.size with hz | hz
      · rw [hz, byte_none]
      · have hw := ha'.inside.1 w hw
        have := (own hw).2
        rw [fit.at hw hz, (own hw).1, h1, Write.byte?, ite_eq_right]
        dsimp only
        omega
    · intro f hm
      have := field_at f hm
      rw [this.1]
      omega
  · obtain ⟨g, hg1, hg2⟩ := base hp
    refine ⟨g, hg1, ?_⟩
    rw [ha'.globals, hg2]
    simp only [Option.map_some, Option.getD_some, Address.at, h1, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)

end WasmLink.Meaning
