import WasmLinkPrepareBoot
import WasmLinkPrepareValid
import WasmLinkMeaningStart

/-! What runs when a loader places a module: its start function sets globals to addresses and clears memory, and the relocator stores
addresses in data. Bald writes this code from the numbers of the link (`WasmRuntimeLoad`). -/
namespace WasmLink.Meaning
open CoreLink

/-- Set globals to addresses. -/
def setOps (wide : Bool) (sets : List (Nat × Computed)) : List Op := sets.flatMap fun (g, value) => value.ops wide ++ [.globalSet g]

/-- Set the pieces to zero that have no segment. -/
def Home.clearOps (h : Home) (pieces : List Chunk) : List Op :=
  (pieces.filter (·.segment.isNone)).flatMap fun p => h.addressOps p.address ++ [.const false 0, .const h.wide p.size, .fill]

/-! ## Effects -/

/-- How many bits an address has. -/
def bitsOf (wide : Bool) : Nat := if wide then 64 else 32

theorem bits_wide {wide : Bool} : ((wide = true) = (bitsOf wide = 64)) = True := by cases wide <;> simp [bitsOf]

theorem from_small {bits n : Nat} {base : Base} (h : n < 2^bits) : Address.from bits base (n : Int) = ⟨base, n⟩ := by
  simp only [Address.from, Address.mk.injEq, true_and]
  have : (n : Int) < 2^bits := by exact_mod_cast h
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) this]
  rfl

variable {look : Nat → Option Address} {home : Base} {wide : Bool}

/-- What `runOps` does, with nothing that depends on what comes after `os`. -/
def Affects (look : Nat → Option Address) (wide : Bool) (home : Base) (os : List Op) (e e' : Effects) : Prop :=
  ∀ rest stack, runOps look (bitsOf wide) home (os++rest) stack e = runOps look (bitsOf wide) home rest stack e'

theorem Affects.nil {e} : Affects look wide home [] e e := fun _ _ => rfl

theorem Affects.append {os ps e e' e''} (h : Affects look wide home os e e') (k : Affects look wide home ps e' e'') : Affects look wide home (os++ps) e e'' := by
  intro rest stack
  rw [List.append_assoc, h, k]

theorem Affects.whole {os e e'} (h : Affects look wide home os e e') : runOps look (bitsOf wide) home os [] e = some ([], e') := by
  have := h [] []
  rwa [List.append_nil] at this

/-- The instructions that come after an address. -/
def Op.takes : Op → Bool
  | .globalSet _ | .store _ _ | .add _ => true
  | _ => false

theorem run_const {n : Nat} {o : Op} {rest stack} {e : Effects} (ends : o.takes = true) (small : n < 2^(bitsOf wide)) :
    runOps look (bitsOf wide) home (.const wide n::o::rest) stack e = runOps look (bitsOf wide) home (o::rest) (⟨.fixed, n⟩::stack) e := by
  cases o <;> simp only [Op.takes, Bool.false_eq_true] at ends <;> rw [runOps] <;> try simp only [bits_wide, ite_true, from_small small]
  all_goals simp

theorem run_get {g : Nat} {a : Address} {rest stack} {e : Effects} (known : look g = some a) :
    runOps look (bitsOf wide) home (.globalGet g::rest) stack e = runOps look (bitsOf wide) home rest (a::stack) e := by
  rw [runOps, known]

/-- An offset from an address. -/
theorem run_add {a : Address} {n : Nat} {rest stack} {e : Effects} (small : a.offset+n < 2^(bitsOf wide)) :
    runOps look (bitsOf wide) home (.add wide::rest) (⟨.fixed, n⟩::a::stack) e = runOps look (bitsOf wide) home rest (⟨a.base, a.offset+n⟩::stack) e := by
  rw [runOps]
  have no : ¬ ((wide = true) ≠ (bitsOf wide = 64)) := by cases wide <;> simp [bitsOf]
  have sum : ((a.offset : Int)+(n : Nat)) = ((a.offset+n : Nat) : Int) := by push_cast; rfl
  simp only [no, ite_false, sum, from_small small]
  split
  · rename_i h; rw [h]
  · simp

/-- An address from an offset. -/
theorem run_add' {a : Address} {n : Nat} {rest stack} {e : Effects} (small : n+a.offset < 2^(bitsOf wide)) :
    runOps look (bitsOf wide) home (.add wide::rest) (a::⟨.fixed, n⟩::stack) e = runOps look (bitsOf wide) home rest (⟨a.base, n+a.offset⟩::stack) e := by
  rw [runOps]
  have no : ¬ ((wide = true) ≠ (bitsOf wide = 64)) := by cases wide <;> simp [bitsOf]
  have sum : ((n : Int)+(a.offset : Nat)) = ((n+a.offset : Nat) : Int) := by push_cast; rfl
  simp only [no, ite_false, sum, from_small small, ite_true]

theorem run_value {c : Computed} {v : Address} {o : Op} {rest stack} {e : Effects} (fits : c.Fits wide look v) (ends : o.takes = true) :
    runOps look (bitsOf wide) home (c.ops wide++o::rest) stack e = runOps look (bitsOf wide) home (o::rest) (v::stack) e := by
  obtain ⟨is, small⟩ := fits
  have small : v.offset < 2^(bitsOf wide) := small
  have sum {g n : Nat} (h : (look g).map (fun a => (⟨a.base, a.offset+n⟩ : Address)) = some v) :
      runOps look (bitsOf wide) home (.globalGet g::.const wide n::.add wide::o::rest) stack e =
        runOps look (bitsOf wide) home (o::rest) (v::stack) e := by
    obtain ⟨a, known, rfl⟩ := Option.map_eq_some_iff.mp h
    dsimp only at small
    rw [run_get known, run_const rfl (by omega), run_add small]
  cases c with
  | absolute n =>
    obtain rfl := Option.some.inj is
    exact run_const ends small
  | plus g n => exact sum is
  | given g n =>
    simp only [Computed.ops]
    split
    · rename_i zero
      subst zero
      obtain ⟨a, known, rfl⟩ := Option.map_eq_some_iff.mp is
      exact run_get known
    · exact sum is

theorem affects_set {c : Computed} {v : Address} {g : Nat} {e : Effects} (fits : c.Fits wide look v) :
    Affects look wide home (c.ops wide++[.globalSet g]) e {e with globals := e.globals.insert g v} := by
  intro rest stack
  rw [List.append_assoc, List.singleton_append, run_value fits rfl, runOps]

/-- How a store finds the module's memory. -/
def Reaches (look : Nat → Option Address) (home : Base) : Option Nat → Prop
  | none => home = .fixed
  | some g => look g = some ⟨home, 0⟩

theorem run_place {base : Option Nat} {n : Nat} {os rest stack} {e : Effects} (at_ : Reaches look home base) (small : n < 2^(bitsOf wide))
    (first : base = none → ∃ o os', os++rest = o::os' ∧ (n = 0 → wide = false → ∀ w s r, o::os' ≠ .const w s::.fill::r)) :
    runOps look (bitsOf wide) home (.const wide n::((base.map fun g => [.globalGet g, .add wide]).getD []++os)++rest) stack e =
      runOps look (bitsOf wide) home (os++rest) (⟨home, n⟩::stack) e := by
  cases base with
  | none =>
    obtain ⟨o, os', e', clear⟩ := first rfl
    simp only [Option.map_none, Option.getD_none, List.nil_append, List.cons_append]
    rw [e', runOps]
    · simp only [bits_wide, ite_true, from_small small, show home = .fixed from at_]
    · intro w s r a st h1 h2 h3
      exact fun zero => clear zero h3 w s r h2
  | some g =>
    have known : look g = some ⟨home, 0⟩ := at_
    simp only [Option.map_some, Option.getD_some, List.nil_append, List.cons_append]
    rw [runOps]
    · simp only [bits_wide, ite_true, from_small small]
      rw [run_get known, run_add' (by simpa using small)]
      rfl
    · simp

/-- Nothing that starts an address is followed by `memory.fill`. -/
theorem Computed.starts {c : Computed} {off : Nat} {rest : List Op} : ∃ o os', c.ops wide++.store wide off::rest = o::os' ∧
    ∀ w s r, o::os' ≠ .const w s::.fill::r := by
  cases c with
  | absolute => exact ⟨_, _, rfl, by simp⟩
  | plus => exact ⟨_, _, rfl, by simp⟩
  | given g n => simp only [Computed.ops]; split <;> exact ⟨_, _, rfl, by simp⟩

/-- How many bytes an address takes. -/
def bytesOf (wide : Bool) : Nat := if wide then 8 else 4

theorem affects_store {base : Option Nat} {c : Computed} {v : Address} {n : Nat} {e : Effects} (at_ : Reaches look home base) (small : n < 2^(bitsOf wide))
    (fits : c.Fits wide look v) (fresh : e.stores.contains n = false) :
    Affects look wide home (.const wide n::((base.map fun g => [.globalGet g, .add wide]).getD []++(c.ops wide++[.store wide 0]))) e
      {e with stores := e.stores.insert n (bytesOf wide, v)} := by
  intro rest stack
  have flat : (c.ops wide++[.store wide 0])++rest = c.ops wide++.store wide 0::rest := by simp
  rw [run_place at_ small, flat, run_value fits rfl, runOps]
  · simp only [bits_wide, Nat.add_zero, fresh, and_self, ite_true, bytesOf]
  · intro _
    obtain ⟨o, os', e, no⟩ := c.starts (wide := wide) (off := 0) (rest := rest)
    exact ⟨o, os', flat.trans e, fun _ _ => no⟩

theorem affects_clear {h : Home} {n size : Nat} {e : Effects} (at_ : Reaches look home h.base) (small : n < 2^(bitsOf h.wide)) :
    Affects look h.wide home (h.addressOps n++[.const false 0, .const h.wide size, .fill]) e {e with zeros := (n, size)::e.zeros} := by
  intro rest stack
  have := run_place (os := [.const false 0, .const h.wide size, .fill]) (rest := rest) (stack := stack) (e := e) at_ small fun _ =>
    ⟨_, _, rfl, fun _ _ => by simp⟩
  unfold Home.addressOps
  rw [List.cons_append, this]
  simp only [List.cons_append, List.nil_append]
  rw [runOps]
  simp only [bits_wide, and_self, ite_true]

/-- **Setting globals sets these alone**, to the addresses. -/
theorem affects_sets : ∀ {sets : List (Nat × Computed)} {e : Effects}, (∀ s ∈ sets, ∃ v, s.2.Fits wide look v) → sets.Pairwise (·.1 ≠ ·.1) →
    (∀ s ∈ sets, e.globals[s.1]? = none) →
    ∃ globals, Affects look wide home (setOps wide sets) e {e with globals} ∧
      ∀ g v, globals[g]? = some v ↔ e.globals[g]? = some v ∨ ∃ s ∈ sets, s.1 = g ∧ s.2.value look = some v
  | [], e, _, _, _ => ⟨e.globals, .nil, by simp⟩
  | (g, c)::sets, e, fits, apart, fresh => by
    obtain ⟨v, fit⟩ := fits _ List.mem_cons_self
    obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
    obtain ⟨globals, does, is⟩ := affects_sets (sets := sets) (e := {e with globals := e.globals.insert g v})
      (fun s m => fits s (List.mem_cons_of_mem _ m)) apart fun s m => by
        simp only [Std.HashMap.getElem?_insert, beq_iff_eq, first s m, ite_false]
        exact fresh s (List.mem_cons_of_mem _ m)
    refine ⟨globals, (affects_set fit).append does, fun g' v' => ?_⟩
    have none_ : e.globals[g]? = none := fresh _ List.mem_cons_self
    have val : c.value look = some v := fit.1
    rw [is, Std.HashMap.getElem?_insert]
    simp only [List.mem_cons, exists_eq_or_imp, beq_iff_eq]
    by_cases same : g = g'
    · subst same
      simp [none_, val]
    · simp [same]

/-- **The stores of the relocator** put each address in its place, and change nothing else. -/
theorem affects_stores {base : Option Nat} (at_ : Reaches look home base) : ∀ {stores : List (Nat × Computed)} {e : Effects},
    (∀ s ∈ stores, s.1 < 2^(bitsOf wide) ∧ ∃ v, s.2.Fits wide look v) → stores.Pairwise (·.1 ≠ ·.1) → (∀ s ∈ stores, e.stores[s.1]? = none) →
    ∃ there, Affects look wide home (storeOps wide base stores) e {e with stores := there} ∧
      ∀ a n v, there[a]? = some (n, v) ↔ e.stores[a]? = some (n, v) ∨ n = bytesOf wide ∧ ∃ s ∈ stores, s.1 = a ∧ s.2.value look = some v
  | [], e, _, _, _ => ⟨e.stores, .nil, by simp⟩
  | (a, c)::stores, e, fits, apart, fresh => by
    obtain ⟨small, v, fit⟩ := fits _ List.mem_cons_self
    obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
    obtain ⟨there, does, is⟩ := affects_stores at_ (stores := stores) (e := {e with stores := e.stores.insert a (bytesOf wide, v)})
      (fun s m => fits s (List.mem_cons_of_mem _ m)) apart fun s m => by
        simp only [Std.HashMap.getElem?_insert, beq_iff_eq, first s m, ite_false]
        exact fresh s (List.mem_cons_of_mem _ m)
    have none_ : e.stores[a]? = none := fresh _ List.mem_cons_self
    have val : c.value look = some v := fit.1
    refine ⟨there, ?_, fun a' n v' => ?_⟩
    · have := (affects_store at_ small fit (by rw [Std.HashMap.contains_eq_isSome_getElem?, none_]; rfl)).append does
      simpa only [storeOps, List.flatMap_cons, List.append_assoc] using this
    · rw [is, Std.HashMap.getElem?_insert]
      simp only [List.mem_cons, exists_eq_or_imp, beq_iff_eq]
      by_cases same : a = a'
      · subst same
        simp only [none_, val, ite_true, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_or, true_and]
        grind
      · simp [same]

/-- **Clearing pieces** is all that their code does. -/
theorem affects_clears {h : Home} (at_ : Reaches look home h.base) : ∀ {pieces : List Chunk} {e : Effects}, (∀ p ∈ pieces, p.address < 2^(bitsOf h.wide)) →
    Affects look h.wide home (h.clearOps pieces) e
      {e with zeros := ((pieces.filter (·.segment.isNone)).map fun p => (p.address, p.size)).reverse++e.zeros}
  | [], e, _ => .nil
  | p::ps, e, small => by
    have rest {e : Effects} := affects_clears at_ (pieces := ps) (e := e) fun q m => small q (List.mem_cons_of_mem _ m)
    unfold Home.clearOps at rest ⊢
    cases k : p.segment.isNone with
    | false => simpa only [List.filter_cons, k, Bool.false_eq_true, ite_false] using rest
    | true =>
      have := (affects_clear (e := e) (size := p.size) at_ (small p List.mem_cons_self)).append rest
      simpa only [List.filter_cons, k, ite_true, List.flatMap_cons, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        using this

/-! ## The start function, if memory is not shared -/

/-- Without a loader's help, code can use only the bases of its own module. -/
def ownBases (m : Module) (i : Nat) : Option Address := (importedGlobal? m i).filter fun a => a.base = .memory ∨ a.base = .table

/-- Function `n` runs the instructions `os`: they are its code, or that of the functions that it calls. -/
def Begun (m : Module) (n : Nat) (os : List Op) : Prop :=
  ∃ code parts, ((functionAt m n).bind fun x => ops? x.2) = some code ∧
    (code.mapM fun | .call n => (functionAt m n).bind (fun x => ops? x.2) | op => some [op]) = some parts ∧ parts.flatten = os

theorem Begun.alone {m : Module} {n T body os} (there : functionAt m n = some (T, body)) (code : ops? body = some os)
    (plain : ∀ o ∈ os, ∀ k, o ≠ .call k) : Begun m n os := by
  refine ⟨os, os.map ([·]), by rw [there]; exact code, ?_, by rw [← List.flatMap_def]; exact List.flatMap_singleton' os⟩
  clear code
  induction os with
  | nil => rfl
  | cons o os ih =>
    have := ih fun p k => plain p (List.mem_cons_of_mem _ k)
    rw [List.mapM_cons, this]
    cases o <;> first | rfl | exact absurd rfl (plain _ List.mem_cons_self _)

theorem Begun.calls {m : Module} {n T body} {parts : List (Nat × List Op)} (there : functionAt m n = some (T, body))
    (code : ops? body = some (parts.map fun p => .call p.1)) (each : ∀ p ∈ parts, ∃ T body, functionAt m p.1 = some (T, body) ∧ ops? body = some p.2) :
    Begun m n (parts.flatMap (·.2)) := by
  refine ⟨_, parts.map (·.2), by rw [there]; exact code, ?_, List.flatMap_def.symm⟩
  clear code
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨T, body, at_, is⟩ := each p List.mem_cons_self
    have := ih fun q k => each q (List.mem_cons_of_mem _ k)
    simp only [List.map_cons, List.mapM_cons, at_, Option.bind_some, is, this]
    rfl

theorem Begun.effects {m : Module} {n os} {e : Effects} (h : Begun m n os) (start : m.start = some n) (own : sharedMemory m = false)
    (does : Affects (ownBases m) (wideMemory m) (homeBase m) os {} e) (still : e.stores.isEmpty = true) : startEffects? m = some e := by
  obtain ⟨code, parts, h1, h2, rfl⟩ := h
  have run := does.whole
  unfold startEffects?
  simp only [own, Bool.false_eq_true, ite_false, start]
  exact Option.bind_eq_some_iff.mpr ⟨code, h1, Option.bind_eq_some_iff.mpr ⟨parts, h2,
    Option.bind_eq_some_iff.mpr ⟨([], e), run, ite_eq_left still⟩⟩⟩

/-- The numbers of the loader's part name what they should. -/
structure Home.Loaded (m : Module) (h : Home) (sets : List (Nat × Computed)) (pieces : List Chunk) : Prop where
  wide : h.wide = wideMemory m
  base : Reaches (ownBases m) (homeBase m) h.base
  fits : ∀ s ∈ sets, ∃ v, s.2.Fits h.wide (ownBases m) v
  /-- Each global is set once. -/
  once : sets.Pairwise (·.1 ≠ ·.1)
  small : ∀ p ∈ pieces, p.address < 2^(bitsOf h.wide)

/-- **The start function sets these globals and clears these pieces**, and does nothing else. -/
theorem Home.Loaded.effects {m : Module} {h : Home} {sets pieces n} (ready : h.Loaded m sets pieces) (start : m.start = some n)
    (own : sharedMemory m = false) (begun : Begun m n (setOps h.wide sets++h.clearOps pieces)) :
    ∃ e, startEffects? m = some e ∧ (∀ g v, e.globals[g]? = some v ↔ ∃ s ∈ sets, s.1 = g ∧ s.2.value (ownBases m) = some v) ∧
      e.zeros = ((pieces.filter (·.segment.isNone)).map fun p => (p.address, p.size)).reverse := by
  obtain ⟨globals, d1, is⟩ := affects_sets (home := homeBase m) (e := {}) ready.fits ready.once (by simp)
  have d2 := affects_clears (e := {globals}) ready.base ready.small
  have both := d1.append d2
  have w : ∀ {os e e'}, Affects (ownBases m) h.wide (homeBase m) os e e' → Affects (ownBases m) (wideMemory m) (homeBase m) os e e' := fun d => ready.wide ▸ d
  refine ⟨_, begun.effects start own (w both) Std.HashMap.isEmpty_empty, fun g v => ?_, List.append_nil _⟩
  simpa using is g v

/-- **Such a global holds its address** while the program runs. -/
theorem Home.Loaded.holds {m : Module} {h : Home} {sets pieces n} (ready : h.Loaded m sets pieces) (start : m.start = some n)
    (own : sharedMemory m = false) (begun : Begun m n (setOps h.wide sets++h.clearOps pieces)) {s : Nat × Computed} {v : Address} (mem : s ∈ sets)
    (value : s.2.value (ownBases m) = some v) (type : ∃ g, defined? m isGlobal m.globals s.1 = some g ∧ g.type.type = pointerType m) : HoldsAddress m s.1 v := by
  obtain ⟨e, he, globals, _⟩ := ready.effects start own begun
  refine ⟨?_, type⟩
  have started : (startup m).start = some e := he
  unfold Startup.global?
  rw [started, Option.bind_some]
  unfold Effects.global?
  rw [(globals s.1 v).mpr ⟨s, mem, rfl, value⟩]

/-- **The relocator stores these addresses.** `start` is what the start function did. -/
theorem relocates {m : Module} {wide : Bool} {base : Option Nat} {stores : List (Nat × Computed)} {start : Effects} {e body}
    (found : (m.exports.find? fun e => e.name = relocator ∧ e.space = .func) = some e) (there : functionAt m e.index = some (⟨[], []⟩, body))
    (code : ops? body = some (storeOps wide base stores)) (w : wide = wideMemory m) (at_ : Reaches (start.global? m) (homeBase m) base)
    (fits : ∀ s ∈ stores, s.1 < 2^(bitsOf wide) ∧ ∃ v, s.2.Fits wide (start.global? m) v) (apart : stores.Pairwise (·.1 ≠ ·.1)) :
    ∃ e, relocate? m start = some e ∧
      ∀ a n v, e.stores[a]? = some (n, v) ↔ n = bytesOf wide ∧ ∃ s ∈ stores, s.1 = a ∧ s.2.value (start.global? m) = some v := by
  obtain ⟨there', does, is⟩ := affects_stores at_ (e := {}) fits apart (by simp)
  refine ⟨{stores := there'}, ?_, fun a n v => by simpa using is a n v⟩
  unfold relocate?
  rw [found]
  simp only [there, code, Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ite_false]
  subst w
  change (runOps _ (bitsOf (wideMemory m)) _ _ _ _).bind _ = _
  rw [does.whole]
  simp

/-- The relocator of a module, from the addresses that it stores. If the module has none, there is nothing to store. -/
structure Relocates (l : Link) (im : Image) (out : Module) (h : Home) (stores : List (Nat × Computed)) (start : Effects) : Prop where
  code : ((out.exports.find? fun e => e.name = relocator ∧ e.space = .func) = none ∧ stores = []) ∨
    ∃ e body, (out.exports.find? fun e => e.name = relocator ∧ e.space = .func) = some e ∧ functionAt out e.index = some (⟨[], []⟩, body) ∧
      ops? body = some (storeOps h.wide h.base stores)
  base : Reaches (start.global? out) (homeBase out) h.base
  fits : ∀ s ∈ stores, s.1 < 2^(bitsOf h.wide) ∧ ∃ v, s.2.Fits h.wide (start.global? out) v
  apart : stores.Pairwise (·.1 ≠ ·.1)
  /-- They are places in the data of the inputs that hold addresses. -/
  stored : ∀ s ∈ stores, l.StoredIn im s.1

/-- A global that the program cannot tell has changed. Each thread has the same `__tls_base` if memory is not shared. -/
def Quiet (im : Image) (out : Module) (g : Nat) : Prop :=
  (importsOf out isGlobal).size ≤ g ∧ (∀ f i, im.at (.global f i) ≠ some g) ∧ ∀ name ∈ madeGlobals, name ≠ "__tls_base" → im.at (.made name) ≠ some g

/-- `Loads` holds if the start function changes no more than it may, and the relocator stores the addresses that the inputs ask for. -/
theorem loads_from {l : Link} {im : Image} {out : Module} {h : Home} {stores e} (wide : h.wide = wideMemory out) (does : startEffects? out = some e)
    (quiet : ∀ g ∈ e.globals, Quiet im out g) (inside : ∀ r ∈ e.zeros, r.1+r.2 ≤ memorySize out) (r : Relocates l im out h stores e) : Loads l out im := by
  have started : (startup out).start = some e := does
  refine ⟨⟨e, started, quiet⟩, fun e' h' r m => ?_, fun e' h' a s stored => ?_⟩
  · cases started.symm.trans h'
    exact inside r m
  · have h' : relocate? out e = some e' := by
      have : (startup out).loaded = (startEffects? out).bind (relocate? out) := rfl
      rwa [this, does] at h'
    rcases r.code with ⟨none_, _⟩ | ⟨x, body, found, there, code⟩
    · unfold relocate? at h'
      rw [none_] at h'
      cases h'
      simp at stored
    · obtain ⟨e'', h'', is⟩ := relocates found there code wide r.base r.fits r.apart
      cases h'.symm.trans h''
      obtain ⟨_, s, m, rfl, _⟩ := (is a s.1 s.2).mp stored
      exact .inl (r.stored s m)

/-- **Before the program runs, only these globals and places change.** This is all of `Loads`, if memory is not shared. -/
theorem Home.Loaded.loads {l : Link} {im : Image} {out : Module} {h : Home} {sets pieces stores n} (ready : h.Loaded out sets pieces)
    (start : out.start = some n) (own : sharedMemory out = false) (begun : Begun out n (setOps h.wide sets++h.clearOps pieces))
    (quiet : ∀ s ∈ sets, Quiet im out s.1) (inside : ∀ p ∈ pieces, p.segment = none → p.address+p.size ≤ memorySize out)
    (relocated : ∀ e, startEffects? out = some e → Relocates l im out h stores e) : Loads l out im := by
  obtain ⟨e, he, globals, zeros⟩ := ready.effects start own begun
  refine loads_from ready.wide he (fun g m => ?_) (fun r m => ?_) (relocated e he)
  · obtain ⟨s, m', rfl, _⟩ := (globals g _).mp (Std.HashMap.getElem?_eq_some_getElem m)
    exact quiet s m'
  · rw [zeros, List.mem_reverse] at m
    obtain ⟨p, m', rfl⟩ := List.mem_map.mp m
    obtain ⟨m, none_⟩ := List.mem_filter.mp m'
    exact inside p m (Option.isNone_iff_eq_none.mp none_)

/-- The same if there is no start function. -/
theorem loads_idle {l : Link} {im : Image} {out : Module} {h : Home} {stores} (wide : h.wide = wideMemory out) (none_ : out.start = none)
    (own : sharedMemory out = false) (relocated : Relocates l im out h stores {}) : Loads l out im :=
  loads_from wide (e := {}) (by simp [startEffects?, own, none_]) (by simp) (by simp) relocated

/-! ## The same with shared memory

Every instance has its own globals. So each sets them before the one that comes first fills memory. -/

/-- Whether an address counts from global `g`. -/
def Computed.Reads (g : Nat) : Computed → Prop
  | .absolute _ => False
  | .plus g' _ | .given g' _ => g' = g

theorem Computed.value_same {look look' : Nat → Option Address} {c : Computed} (same : ∀ g, c.Reads g → look g = look' g) : c.value look = c.value look' := by
  cases c with
  | absolute => rfl
  | plus g | given g => simp only [Computed.value, same g rfl]

/-- Code gives each of these globals an address that counts from none of them. -/
def Sets (out : Module) (wide : Bool) (sets : List (Nat × Computed)) : Prop :=
  ∀ s ∈ sets, (∃ v, s.2.Fits wide (Work.global? {} out (bootFrame out)) v) ∧ ∀ t ∈ sets, ¬ s.2.Reads t.1

/-- The addresses that it gives them. -/
def valuesOf (out : Module) (sets : List (Nat × Computed)) : List (Nat × Address) :=
  sets.map fun s => (s.1, (s.2.value (Work.global? {} out (bootFrame out))).getD ⟨.fixed, 0⟩)

theorem lookup_none {g : Nat} : ∀ {l : List (Nat × Address)}, (∀ v ∈ l, v.1 ≠ g) → l.lookup g = none
  | [], _ => rfl
  | (g', v)::l, h => by
    rw [List.lookup_cons, show (g == g') = false by simpa using fun k : g = g' => h _ List.mem_cons_self k.symm]
    exact lookup_none fun v m => h v (List.mem_cons_of_mem _ m)

theorem runs_sets {out : Module} {wide : Bool} (w : wide = wideMemory out) {sets : List (Nat × Computed)} (all : Sets out wide sets) :
    Traces out (bootFrame out) (setOps wide sets) {} {sets := (valuesOf out sets).reverse} := by
  suffices ∀ {ss : List (Nat × Computed)} {before : List (Nat × Address)}, (∀ s ∈ ss, s ∈ sets) → (∀ v ∈ before, ∃ s ∈ sets, v.1 = s.1) →
      Traces out (bootFrame out) (setOps wide ss) {sets := before} {sets := (valuesOf out ss).reverse++before} by
    simpa using this (before := []) (fun _ m => m) (by simp)
  intro ss
  induction ss with
  | nil => intro _ _ _; exact .nil
  | cons s ss ih =>
    intro before sub old
    obtain ⟨g, c⟩ := s
    obtain ⟨⟨v, is, small⟩, apart⟩ := all _ (sub _ List.mem_cons_self)
    have fits : c.Fits wide (Work.global? {sets := before} out (bootFrame out)) v := by
      refine ⟨Eq.trans (Computed.value_same fun g reads => ?_) is, small⟩
      have none_ : before.lookup g = none := lookup_none fun v m k => by
        obtain ⟨s, ms, e⟩ := old v m
        exact apart s ms (by rw [← e, k]; exact reads)
      simp [Work.global?, none_]
    have first := (runs_computed w (e := {sets := before}) fits).append (b := [.globalSet g]) (.cons rfl .nil)
    have rest := ih (before := (g, v)::before) (fun q m => sub q (List.mem_cons_of_mem _ m)) fun q m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, sub _ List.mem_cons_self, rfl⟩
      · exact old q m
    have := first.append rest
    dsimp only at is
    simpa [setOps, valuesOf, is] using this

/-- **Setting globals first** leaves the rest of the start function as it is. -/
theorem opens_sets {out : Module} {h : Home} (w : h.wide = wideMemory out) {sets : List (Nat × Computed)}
    (all : Sets out h.wide sets) (kept : ∀ g, h.base = some g → ∀ s ∈ sets, s.1 ≠ g) : Opens out h (setOps h.wide sets) (valuesOf out sets).reverse where
  plain := by
    intro o m
    obtain ⟨s, _, m⟩ := List.mem_flatMap.mp m
    rintro rfl
    rcases List.mem_append.mp m with m | m
    · obtain ⟨_, c⟩ := s
      cases c <;> simp only [Computed.ops] at m <;> (try split at m) <;> simp at m
    · simp at m
  runs := runs_sets w all
  kept := fun g is => lookup_none fun v m => by
    obtain ⟨s, m', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
    exact kept g is s m'

/-- A start function that calls two others does what they do. Only the second may have locals. -/
theorem inlined_two {m : Module} {a b : Nat} {body first second : Bytes} {A B : List Op} (code : code? body = some [.call a, .call b]) (ne : a ≠ b)
    (ha : functionAt m a = some (⟨[], []⟩, first)) (ca : code? first = some A) (hb : functionAt m b = some (⟨[], []⟩, second)) (cb : code? second = some B)
    (plain : usesLocals A = false) : inlined? m body = some (A++B) := by
  have few : (([Op.call a, .call b]::[A, B]).filter usesLocals).length ≤ 1 := by
    simp only [List.filter_cons, plain, show usesLocals [Op.call a, .call b] = false from rfl, Bool.false_eq_true, ite_false, List.filter_nil]
    split <;> simp
  unfold inlined?
  simp only [code, Option.bind_eq_bind, Option.bind_some, List.filterMap_cons, List.filterMap_nil, List.mapM_cons, List.mapM_nil, ha, hb, ca, cb,
    ne_eq, not_true_eq_false, ite_false, Option.pure_def]
  refine (ite_eq_left few).trans ?_
  simp [List.lookup_cons, show (b == a) = false by simpa using ne.symm]

/-- Setting globals takes no locals. -/
theorem sets_plain {wide : Bool} {sets : List (Nat × Computed)} : usesLocals (setOps wide sets) = false := by
  unfold usesLocals setOps
  rw [List.any_flatMap]
  refine List.any_eq_false.mpr fun s _ => ?_
  obtain ⟨g, c⟩ := s
  cases c <;> simp only [Computed.ops] <;> (try split) <;> simp

/-- `Loads`, if memory is shared. -/
theorem Block.Ready.loads {l : Link} {im : Image} {out : Module} {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n : Nat} {body : Bytes}
    {pre : List Op} {sets : List (Nat × Address)} {stores} (ready : b.Ready out h flag pieces) (opens : Opens out h pre sets) (start : out.start = some n)
    (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre++b.startOps h flag pieces)) (shared : sharedMemory out = true)
    (quiet : ∀ s ∈ sets, Quiet im out s.1) (relocated : ∀ e, startEffects? out = some e → Relocates l im out h stores e) : Loads l out im := by
  obtain ⟨_, _, boot⟩ := ready.boot_after opens start there code
  have he : startEffects? out = some {globals := .ofList sets.reverse} := by
    unfold startEffects?
    simp only [shared, ite_true, boot, Option.map_some]
  refine loads_from ready.home.wide he (fun g m => ?_) (by simp) (relocated _ he)
  have : g ∈ sets.reverse.map (·.1) := by simpa using m
  obtain ⟨s, m', rfl⟩ := List.mem_map.mp this
  exact quiet s (List.mem_reverse.mp m')

/-- **None of this code sets a variable of the program**, if none of the numbers that it gets is one. -/
theorem Block.Ready.untouched {im : Image} {out : Module} {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n : Nat} {body : Bytes}
    {pre : List Op} {sets : List (Nat × Address)} (ready : b.Ready out h flag pieces) (opens : Opens out h pre sets) (start : out.start = some n)
    (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre++b.startOps h flag pieces))
    (thread : ∀ e, setup out im = some e → e.sets = b.sets)
    (own : b.size ≠ 0 ∨ pieces.any (·.local_) = true → ∀ t, im.at t = some b.global → t.variable = false)
    (pointers : ∀ p ∈ b.pointers, ∀ t, im.at t = some p.1 → t.variable = false) (first : ∀ s ∈ sets, ∀ t, im.at t = some s.1 → t.variable = false) :
    ∀ g ∈ touched out im, ∀ t, im.at t = some g → t.variable = false := by
  obtain ⟨_, _, boot⟩ := ready.boot_after opens start there code
  intro g m
  simp only [touched, boot, Option.map_some, Option.getD_some, List.map_append, List.mem_append, List.mem_map] at m
  rcases m with (⟨s, m, rfl⟩ | ⟨s, m, rfl⟩) | m
  · unfold Block.firstSets at m
    split at m
    · rename_i any
      rcases List.mem_append.mp m with m | m
      · obtain ⟨p, m', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
        exact pointers p m'
      · obtain rfl := List.mem_singleton.mp m
        exact own (.inr any)
    · cases m
  · exact first s m
  · cases found : setup out im with
    | none => simp [found] at m
    | some e =>
      simp only [found, Option.map_some, Option.getD_some, thread e found] at m
      obtain ⟨s, m, rfl⟩ := m
      unfold Block.sets at m
      split at m
      · cases m
      · rename_i some_
        rcases List.mem_append.mp m with m | m
        · obtain ⟨p, m', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
          exact pointers p m'
        · obtain rfl := List.mem_singleton.mp m
          exact own (.inl some_)

/-! ## Types -/

section
variable {C : Context} {os : List Op} {s : List Ty} {res : List ValType} {h : Home}

theorem sets_good (k : GoodCode C os s res) : ∀ {sets : List (Nat × Computed)}, (∀ s ∈ sets, Context.Holds C wide true s.1 ∧ s.2.Named C wide) →
    GoodCode C (setOps wide sets++os) s res
  | [], _ => k
  | (g, c)::sets, each => by
    obtain ⟨free, named⟩ := each _ List.mem_cons_self
    have rest := sets_good k (sets := sets) fun q m => each q (List.mem_cons_of_mem _ m)
    simp only [setOps, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact c.good named (free.set rest)

theorem Home.clear_good (memory : Context.Memory C h.wide) (base : ∀ g, h.base = some g → Context.Holds C h.wide false g)
    (k : GoodCode C os s res) (pieces : List Chunk) : GoodCode C (h.clearOps pieces++os) s res := by
  unfold Home.clearOps
  induction pieces.filter (·.segment.isNone) with
  | nil => exact k
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    exact h.address_good base (.const (n := 0) (wide := false) (.const (n := p.size) (.fill memory ih)))

/-- **Setting globals and storing addresses is valid** if the numbers name what they should. -/
theorem sets_stores_valid {out : Module} {k c body} {base : Option Nat} {sets stores : List (Nat × Computed)} {f : Function}
    (hh : defined? out isFunc out.functions k = some f) (at_ : functionAt out k = some (⟨[], []⟩, body))
    (made : body = 0::((setOps wide sets++storeOps wide base stores).flatMap Op.code++[0x0b]))
    (fits : ∀ o ∈ setOps wide sets++storeOps wide base stores, o.Fits) (memory : Context.Memory (out.context c) wide)
    (own : ∀ g, base = some g → Context.Holds (out.context c) wide false g)
    (first : ∀ s ∈ sets, Context.Holds (out.context c) wide true s.1 ∧ s.2.Named (out.context c) wide)
    (second : ∀ s ∈ stores, s.2.Named (out.context c) wide) : f.Valid (out.context c) := by
  let C := Context.enter {out.context c with locals := #[], results := []} []
  have good := sets_good (C := C) (stores_good (C := C) (free := false) (os := []) (s := []) (res := []) memory (fun _ => own) second (.nil rfl)) first
  rw [List.append_nil] at good
  obtain ⟨code, sp, ty⟩ := good
  exact coded_valid (head := [0]) (locals := #[]) hh at_ made no_locals (by simp) fits sp (ty _)

theorem Home.clear_valid {out : Module} {k c body} {pieces : List Chunk} {f : Function}
    (hh : defined? out isFunc out.functions k = some f) (at_ : functionAt out k = some (⟨[], []⟩, body))
    (made : body = 0::((h.clearOps pieces).flatMap Op.code++[0x0b])) (fits : ∀ o ∈ h.clearOps pieces, o.Fits)
    (memory : Context.Memory (out.context c) h.wide) (base : ∀ g, h.base = some g → Context.Holds (out.context c) h.wide false g) :
    f.Valid (out.context c) := by
  have good := h.clear_good (C := Context.enter {out.context c with locals := #[], results := []} []) (os := []) (s := []) (res := [])
    memory base (.nil rfl) pieces
  rw [List.append_nil] at good
  obtain ⟨code, sp, ty⟩ := good
  exact coded_valid (head := [0]) (locals := #[]) hh at_ made no_locals (by simp) fits sp (ty _)
end

end WasmLink.Meaning
