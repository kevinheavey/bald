import WasmLinkPrepareRun

/-! What `__wasm_init_memory` does: `boot?` finds in its code what the numbers of the link say. -/
namespace WasmLink.Meaning
open CoreLink

/-- `parts?` takes apart what `once` has put together. -/
theorem parts_once {before : List Op} {flag : Op} {first always : List Op} (b : ∀ op ∈ before, op ≠ .block) (f : ∀ op ∈ first, op ≠ .mark)
    (n : flag ≠ .mark) : parts? (before ++ once flag first always) = some (before, flag, first, always) := by
  let tail : List Op := [.const false 0, .const false 1, .exchange, .brTable [0, 1] 2, .«end»] ++ first ++
    ([flag, .const false 2] ++ .mark :: ([flag, .const false (2^32-1), .notify, .drop, .br 1, .«end»,
      flag, .const false 1, .const true (2^64-1), .wait, .drop, .«end»] ++ always))
  have whole : once flag first always = .block :: .block :: .block :: flag :: tail := by simp [once, tail]
  have start : (before ++ once flag first always).takeWhile (· != .block) = before := by
    rw [whole, List.takeWhile_append_of_pos (by simpa using b)]
    simp
  have middle : (tail.drop 5).takeWhile (· != .mark) = first ++ [flag, .const false 2] := by
    have : tail.drop 5 = (first ++ [flag, .const false 2]) ++ .mark :: ([flag, .const false (2^32-1), .notify, .drop, .br 1, .«end»,
      flag, .const false 1, .const true (2^64-1), .wait, .drop, .«end»] ++ always) := by simp [tail]
    rw [this, List.takeWhile_append_of_pos]
    · simp
    · intro op m
      rcases List.mem_append.mp m with m | m
      · simpa using f op m
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · simpa using n
        · rfl
  have last : tail.drop (first.length+20) = always := by
    have : tail = ([.const false 0, .const false 1, .exchange, .brTable [0, 1] 2, .«end»] ++ first ++ [flag, .const false 2, .mark, flag,
      .const false (2^32-1), .notify, .drop, .br 1, .«end», flag, .const false 1, .const true (2^64-1), .wait, .drop, .«end»]) ++ always := by simp [tail]
    rw [this, List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append]
  unfold parts?
  simp only [start, List.drop_left]
  generalize code : before ++ once flag first always = all
  rw [whole]
  simp only [middle, List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left, last]
  rw [← code, ite_eq_left rfl]

section
variable {m : Module} {frame : Frame}

/-- The start of the module's data is where the code expects it, in a frame that knows its global. -/
structure Home.In (h : Home) (m : Module) (frame : Frame) : Prop where
  wide : h.wide = wideMemory m
  room : frame.room (homeBase m) = some (memorySize m)
  base : match h.base with
    | none => homeBase m = .fixed
    | some g => homeBase m = .memory ∧ frame.look g = some ⟨.memory, 0⟩

/-- Nothing that has run set the global with the start of the data. -/
def Home.Kept (h : Home) (e : Work) : Prop := ∀ g, h.base = some g → e.sets.lookup g = none

theorem Home.In.known {h : Home} (good : h.In m frame) {e : Work} (kept : h.Kept e) {g} (is : h.base = some g) :
    e.global? m frame g = some ⟨homeBase m, 0⟩ := by
  have := good.base
  rw [is] at this
  simp [Work.global?, kept g is, this.1, this.2]

theorem runs_address {h : Home} (good : h.In m frame) {e : Work} (kept : h.Kept e) {a} (small : a < 2^(if h.wide then 64 else 32)) :
    Traces m frame (h.addressOps a) e {e with stack := ⟨homeBase m, a⟩ :: e.stack} := by
  unfold Home.addressOps
  cases is : h.base with
  | none =>
    have := good.base
    rw [is] at this
    rw [this]
    exact .cons (step_const (fun k => good.wide ▸ k) small) .nil
  | some g =>
    have home := good.base
    rw [is] at home
    have known := good.known kept is
    refine .cons (step_const (fun k => good.wide ▸ k) small) (.cons (step_global (e := {e with stack := ⟨.fixed, a⟩ :: e.stack}) known) (.cons ?_ .nil))
    have := step_add' (m := m) (frame := frame) (e := e) good.wide (a := ⟨homeBase m, 0⟩) (n := a) (stack := e.stack)
      (by rw [home.1]; simp) (by simpa using small)
    simpa using this

/-- What filling a piece stores. A piece without a segment gets zeros. -/
def Chunk.store (m : Module) (p : Chunk) : Store :=
  ⟨⟨homeBase m, p.address⟩, p.size, match p.segment with
    | some s => (m.data[s]?.map (·.bytes)).getD .empty
    | none => .empty⟩

/-- A piece is in memory, and its segment still has its bytes. -/
structure Chunk.Good (m : Module) (wide : Bool) (drops : List Nat) (p : Chunk) : Prop where
  inside : p.address+p.size ≤ memorySize m
  small : p.address < 2^(if wide then 64 else 32)
  few : p.size < 2^32
  segment : ∀ s, p.segment = some s → ∃ bytes, Segment? m drops s p.size bytes

theorem runs_contents {h : Home} (good : h.In m frame) {p : Chunk} {e : Work} (ok : p.Good m h.wide e.drops) (none_ : e.fields = []) :
    Traces m frame (match p.segment with
      | some s => [.const false 0, .const false p.size, .copy s]
      | none => [.const false 0, .const h.wide p.size, .fill]) {e with stack := ⟨homeBase m, p.address⟩ :: e.stack}
      {e with stores := p.store m :: e.stores} := by
  have fits : frame.fits ⟨homeBase m, p.address⟩ p.size = true := by simp [Frame.fits, good.room, ok.inside]
  unfold Chunk.store
  cases is : p.segment with
  | some s =>
    obtain ⟨bytes, found, large, kept⟩ := ok.segment s is
    refine .cons (step_const (by simp) (by simp)) (.cons (step_const (by simp) (by simpa using ok.few)) (.cons ?_ .nil))
    simp only [Work.step, found, none_, large, fits, kept, Bool.not_false, and_self, ite_true, Option.map_some, Option.getD_some]
  | none =>
    have small : p.size < 2^(if h.wide then 64 else 32) := by have := ok.few; split <;> omega
    refine .cons (step_const (by simp) (by simp)) (.cons (step_const (fun k => good.wide ▸ k) small) (.cons ?_ .nil))
    simp only [Work.step, none_, fits, and_self, ite_true]

/-- Setting the base of the first thread's block, whose address is on the stack. -/
theorem runs_keep {h : Home} (good : h.In m frame) (b : Block) {e : Work} (small : b.base < 2^(if h.wide then 64 else 32)) {stack} :
    ∃ locals_, locals_.lookup 0 = e.locals.lookup 0 ∧
      Traces m frame (b.keepOps h) {e with stack := ⟨homeBase m, b.base⟩ :: stack}
        {e with stack := ⟨homeBase m, b.base⟩ :: stack, locals := locals_, sets := (b.global, ⟨homeBase m, b.base⟩) :: e.sets} := by
  unfold Block.keepOps
  cases is : h.base with
  | none =>
    have fixed := good.base
    rw [is] at fixed
    refine ⟨e.locals, rfl, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    refine .cons (step_const (fun k => good.wide ▸ k) small) (.cons ?_ .nil)
    rw [fixed]
    rfl
  | some g =>
    refine ⟨(1, ⟨homeBase m, b.base⟩) :: e.locals, by simp [List.lookup_cons], ?_⟩
    simp only [Option.isSome_some, ite_true]
    refine .cons rfl (.cons rfl (.cons ?_ .nil))
    simp [Work.step]

/-- What is in the globals once some pieces are filled. -/
def Block.based (m : Module) (b : Block) (set : Bool) (pieces : List Chunk) : List (Nat × Address) :=
  if !set && pieces.any b.starts then [(b.global, ⟨homeBase m, b.base⟩)] else []

theorem runs_fillAll {h : Home} (good : h.In m frame) (b : Block) (other : ∀ g, h.base = some g → b.global ≠ g) :
    ∀ {pieces : List Chunk} {set : Bool} {e : Work}, h.Kept e → e.fields = [] → (∀ p ∈ pieces, p.Good m h.wide e.drops) →
    ∃ locals_, locals_.lookup 0 = e.locals.lookup 0 ∧
      Traces m frame (b.fillAll h set pieces) e
        {e with locals := locals_, stores := (pieces.map (·.store m)).reverse ++ e.stores, sets := b.based m set pieces ++ e.sets}
  | [], set, e, _, _, _ => ⟨e.locals, rfl, by simpa [Block.based, Block.fillAll] using Traces.nil⟩
  | p::ps, set, e, kept, none_, ok => by
    have mine := ok p List.mem_cons_self
    -- The address, and maybe the base.
    obtain ⟨l1, keep1, first⟩ : ∃ locals_, locals_.lookup 0 = e.locals.lookup 0 ∧
        Traces m frame (h.addressOps p.address ++ if b.starts p && !set then b.keepOps h else []) e
          {e with stack := ⟨homeBase m, p.address⟩ :: e.stack, locals := locals_, sets := b.based m set [p] ++ e.sets} := by
      have here := runs_address good kept mine.small
      by_cases start : (b.starts p && !set) = true
      · have at_ : p.address = b.base := by
          simp only [Block.starts, Bool.and_eq_true, beq_iff_eq] at start
          exact start.1.2
        have some_ : b.based m set [p] = [(b.global, ⟨homeBase m, b.base⟩)] := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at start
          simp [Block.based, start.1, start.2]
        obtain ⟨l, keep, set_⟩ := runs_keep good b (e := e) (stack := e.stack) (at_ ▸ mine.small)
        refine ⟨l, keep, ?_⟩
        rw [ite_eq_left start, some_, at_]
        rw [at_] at here
        exact here.append set_
      · have none_ : b.based m set [p] = [] := by
          unfold Block.based
          rw [ite_eq_right]
          simpa [Bool.and_comm] using start
        refine ⟨e.locals, rfl, ?_⟩
        rw [ite_eq_right start, List.append_nil, none_]
        exact here
    let e1 : Work := {e with locals := l1, stores := p.store m :: e.stores, sets := b.based m set [p] ++ e.sets}
    have second := runs_contents good (p := p) (e := {e with locals := l1, sets := b.based m set [p] ++ e.sets}) mine none_
    have kept1 : h.Kept e1 := by
      intro g is
      have := other g is
      simp only [e1, Block.based]
      split
      · rw [List.cons_append, List.nil_append, List.lookup_cons, show (g == b.global) = false by simpa using fun k => this k.symm]
        exact kept g is
      · exact kept g is
    obtain ⟨l2, keep2, rest⟩ := runs_fillAll good b other (pieces := ps) (set := set || b.starts p) (e := e1) kept1 none_
      (fun q m => ok q (List.mem_cons_of_mem _ m))
    refine ⟨l2, keep2.trans keep1, ?_⟩
    have sets : b.based m set (p::ps) ++ e.sets = b.based m (set || b.starts p) ps ++ (b.based m set [p] ++ e.sets) := by
      unfold Block.based
      cases set <;> cases k : b.starts p <;> simp [k]
    rw [sets, List.map_cons, List.reverse_cons, List.append_assoc]
    unfold Block.fillAll Block.fillOps
    rw [← List.append_assoc (h.addressOps _)]
    exact (first.append second).append rest


/-- Dropping segments touches nothing else. -/
theorem runs_drops (m : Module) (frame : Frame) : ∀ {pieces : List Chunk} {e : Work}, (∀ p ∈ pieces, ∀ s, p.segment = some s → s < m.data.size) →
    Traces m frame (dropOps pieces) e {e with drops := (pieces.filterMap fun p => if p.local_ then none else p.segment).reverse ++ e.drops}
  | [], e, _ => .nil
  | p::ps, e, ok => by
    have rest := fun q m => ok q (List.mem_cons_of_mem _ m)
    cases local_ : p.local_ with
    | true => simpa [dropOps, List.filterMap_cons, local_] using runs_drops m frame (e := e) rest
    | false =>
      cases is : p.segment with
      | none => simpa [dropOps, List.filterMap_cons, local_, is] using runs_drops m frame (e := e) rest
      | some s =>
        have there := ok p List.mem_cons_self s is
        have := runs_drops m frame (pieces := ps) (e := {e with drops := s :: e.drops}) rest
        simp only [dropOps, List.filterMap_cons, local_, is, Bool.false_eq_true, ite_false, Option.map_some, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        exact .cons (by simp only [Work.step, there, ite_true]) this


/-! ## The whole function -/

/-- The globals that the first thread sets, last first. -/
def Block.firstSets (m : Module) (b : Block) (pieces : List Chunk) : List (Nat × Address) :=
  if pieces.any (·.local_) then (b.pointers.map fun p => (p.1, ⟨homeBase m, b.base+p.2⟩)).reverse ++ [(b.global, ⟨homeBase m, b.base⟩)] else []

/-- Addresses that a segment cannot hold are left to a loader (`__wasm_init_tls`). -/
theorem runs_finish {h : Home} (good : h.In m frame) (b : Block) {e : Work} (kept : h.Kept e) (set : Bool)
    (small : b.base < 2^(if h.wide then 64 else 32)) (plain : h.base = none → b.stores = [])
    (pointers : ∀ p ∈ b.pointers, p.1 ≠ b.global ∧ b.base+p.2 < 2^(if h.wide then 64 else 32)) {rest : List (Nat × Address)}
    (is : e.sets = (if set then [(b.global, ⟨homeBase m, b.base⟩)] else []) ++ rest) :
    Traces m frame (b.finishOps h set) e
      {e with sets := (b.pointers.map fun p => (p.1, ⟨homeBase m, b.base+p.2⟩)).reverse ++ ((b.global, ⟨homeBase m, b.base⟩) :: rest)} := by
  have last : (if h.base.isSome then [] else storeOps h.wide none (b.stores.map fun (offset, value) => (b.base+offset, value))) = [] := by
    cases k : h.base with
    | none => rw [plain k]; rfl
    | some g => rfl
  unfold Block.finishOps
  rw [last, List.append_nil]
  let based : Work := {e with sets := (b.global, ⟨homeBase m, b.base⟩) :: rest}
  have first : Traces m frame (if set then [] else h.addressOps b.base ++ [.globalSet b.global]) e based := by
    cases set with
    | true =>
      have : e = based := by
        simp only [based]
        rw [show (b.global, ⟨homeBase m, b.base⟩) :: rest = e.sets by rw [is]; rfl]
      rw [← this]
      exact .nil
    | false =>
      have : rest = e.sets := by rw [is]; rfl
      simp only [based, this]
      exact (runs_address good kept small).append (.cons rfl .nil)
  exact first.append (runs_pointers (m := m) (frame := frame) good.wide b ⟨homeBase m, b.base⟩ (e := based)
    (by simp [Work.global?, based]) pointers)

/-- The numbers of the link are good for the function that fills memory. -/
structure Block.Ready (out : Module) (h : Home) (flag : Nat) (b : Block) (pieces : List Chunk) : Prop where
  home : h.In out (bootFrame out)
  small : flag < 2^(if h.wide then 64 else 32)
  filled : ∀ p ∈ pieces, p.Good out h.wide []
  other : ∀ g, h.base = some g → b.global ≠ g ∧ ∀ p ∈ b.pointers, p.1 ≠ g
  base : b.base < 2^(if h.wide then 64 else 32)
  pointers : ∀ p ∈ b.pointers, p.1 ≠ b.global ∧ b.base+p.2 < 2^(if h.wide then 64 else 32)
  /-- Without a loader, nothing in the block has to be computed. -/
  plain : h.base = none → b.stores = []
  /-- The flag is a word of its own. -/
  aligned : flag%4 = 0 ∧ (isMovable out = true → 2 ≤ memoryAlign out) ∧ flag+4 ≤ memorySize out
  apart : ∀ p ∈ pieces, p.address+p.size ≤ flag ∨ flag+4 ≤ p.address


theorem Block.firstOps_plain {h : Home} {b : Block} {pieces : List Chunk} : ∀ op ∈ b.firstOps h pieces, op ≠ .mark ∧ ∀ n, op ≠ .call n := by
  let plain (op : Op) : Bool := !(op matches .mark | .call _)
  have address : ∀ a, (h.addressOps a).all plain = true := by
    intro a; unfold Home.addressOps; cases h.base <;> rfl
  have keep : (b.keepOps h).all plain = true := by unfold Block.keepOps; split <;> rfl
  have fill : ∀ set p, (b.fillOps h set p).all plain = true := by
    intro set p
    unfold Block.fillOps
    rw [List.all_append, List.all_append, address, Bool.true_and, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · split
      · exact keep
      · rfl
    · split <;> rfl
  have all : ∀ set ps, (b.fillAll h set ps).all plain = true := by
    intro set ps
    induction ps generalizing set with
    | nil => rfl
    | cons p ps ih => unfold Block.fillAll; rw [List.all_append, fill, ih]; rfl
  have value : ∀ c : Computed, (c.ops h.wide).all plain = true := by
    intro c
    cases c <;> simp only [Computed.ops] <;> (try split) <;> rfl
  have finish : ∀ set, (b.finishOps h set).all plain = true := by
    intro set
    unfold Block.finishOps
    simp only [List.all_append, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_⟩
    · split
      · rfl
      · rw [List.all_append, address]; rfl
    · simp [Block.pointerOps, List.all_flatMap, plain]
    · split
      · rfl
      · unfold storeOps
        rw [List.all_flatMap]
        refine List.all_eq_true.mpr fun s _ => ?_
        simp only [Option.map_none, Option.getD_none, List.nil_append, List.all_cons, List.all_append, value]
        rfl
  intro op m
  have : plain op = true := by
    refine List.all_eq_true.mp ?_ op m
    unfold Block.firstOps
    rw [List.all_append, all]
    split
    · exact finish _
    · rfl
  constructor
  · rintro rfl; simp [plain] at this
  · rintro n rfl; simp [plain] at this

/-- The segments that every instance drops, last first. -/
def dropped (pieces : List Chunk) : List Nat := (pieces.filterMap fun p => if p.local_ then none else p.segment).reverse

/-- What may come before: code that every instance runs, which only sets globals to `sets`. -/
structure Opens (out : Module) (h : Home) (pre : List Op) (sets : List (Nat × Address)) : Prop where
  plain : ∀ op ∈ pre, op ≠ .block
  runs : Traces out (bootFrame out) pre {} {sets}
  /-- It leaves the loader's global alone. -/
  kept : ∀ g, h.base = some g → sets.lookup g = none

theorem Opens.nil {out : Module} {h : Home} : Opens out h [] [] := ⟨(fun _ m => nomatch m), .nil, fun _ _ => rfl⟩

/-- **Memory is filled once.** This is all that the start function does after `pre`, in the first thread and in others. -/
theorem Block.Ready.boot_after {out : Module} {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n : Nat} {body : Bytes} {pre : List Op}
    {sets : List (Nat × Address)} (ready : b.Ready out h flag pieces) (opens : Opens out h pre sets) (start : out.start = some n)
    (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre ++ b.startOps h flag pieces)) :
    ∃ l l', boot? out = some ⟨some ⟨homeBase out, flag⟩,
      ⟨[], l, (pieces.map (·.store out)).reverse, [], b.firstSets out pieces ++ sets, dropped pieces⟩,
      ⟨[], l', [], [], sets, dropped pieces⟩⟩ := by
  have good := ready.home
  have dropsOk : ∀ p ∈ pieces, ∀ s, p.segment = some s → s < out.data.size := by
    intro p m s is
    obtain ⟨bytes, found, -⟩ := (ready.filled p m).segment s is
    exact (Array.getElem?_eq_some_iff.mp found).1
  -- Finding the flag.
  obtain ⟨l0, before, named⟩ : ∃ l0, Traces out (bootFrame out) (pre ++ h.before flag) {} {locals := l0, sets} ∧
      ∀ e : Work, e.stack = [] → e.locals.lookup 0 = l0.lookup 0 → e.names? out (h.flagOp flag) = some ⟨homeBase out, flag⟩ := by
    unfold Home.before Home.flagOp
    cases is : h.base with
    | none =>
      have fixed := good.base
      rw [is] at fixed
      refine ⟨[], by simpa using opens.runs, fun e empty _ => ?_⟩
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Work.names?, empty,
        step_const (m := out) (frame := bootFrame out) (e := e) (fun k => good.wide ▸ k) ready.small, List.head?_cons, fixed]
    | some g =>
      refine ⟨[(0, ⟨homeBase out, flag⟩)], ?_, fun e empty here => ?_⟩
      · have known := good.known (e := {sets}) opens.kept is
        refine opens.runs.append (.cons (step_global known) (.cons (step_const (fun k => good.wide ▸ k) ready.small)
          (.cons (e' := {stack := [⟨homeBase out, flag⟩], sets}) ?_ (.cons rfl .nil))))
        have := step_add (m := out) (frame := bootFrame out) (e := {sets}) good.wide (a := ⟨homeBase out, 0⟩) (n := flag) (stack := [])
          (by simpa using ready.small)
        simpa using this
      · simp only [Option.isSome_some, ite_true, Work.names?, empty, Work.step, here]
        simp
  -- What only the first thread does.
  obtain ⟨l1, keep1, filled⟩ := runs_fillAll good b (fun g is => (ready.other g is).1) (pieces := pieces) (set := false) (e := {locals := l0, sets})
    opens.kept rfl ready.filled
  have first : Traces out (bootFrame out) (b.firstOps h pieces) {locals := l0, sets}
      {locals := l1, stores := (pieces.map (·.store out)).reverse, sets := b.firstSets out pieces ++ sets} := by
    unfold Block.firstOps Block.firstSets
    split
    · refine Traces.append filled ?_
      have := runs_finish good b (e := {locals := l1, stores := (pieces.map (·.store out)).reverse, sets := b.based out false pieces ++ sets})
        (by
          intro g is
          have := (ready.other g is).1
          simp only [Block.based]
          split
          · rw [List.cons_append, List.nil_append, List.lookup_cons, show (g == b.global) = false by simpa using fun k => this k.symm]
            exact opens.kept g is
          · exact opens.kept g is) (pieces.any b.starts) ready.base ready.plain ready.pointers (rest := sets) (by simp [Block.based])
      simpa using this
    · rename_i none_
      have : pieces.any b.starts = false := by
        rw [List.any_eq_false]
        intro p m k
        simp only [Block.starts, Bool.and_eq_true] at k
        exact none_ (List.any_eq_true.mpr ⟨p, m, k.1⟩)
      rw [List.append_nil]
      simpa [Block.based, this] using filled
  have always : ∀ e : Work, e.stack = [] → e.drops = [] → Work.run out (bootFrame out) (dropOps pieces) e = some {e with drops := dropped pieces} := by
    intro e empty none_
    have := runs_drops out (bootFrame out) (pieces := pieces) (e := e) dropsOk
    rw [none_, List.append_nil] at this
    exact this.run empty
  have taken : parts? (pre ++ b.startOps h flag pieces) = some (pre ++ h.before flag, h.flagOp flag, b.firstOps h pieces, dropOps pieces) := by
    unfold Block.startOps
    rw [← List.append_assoc]
    refine parts_once (fun op m => ?_) (fun op m => (Block.firstOps_plain op m).1) ?_
    · rcases List.mem_append.mp m with m | m
      · exact opens.plain op m
      · unfold Home.before at m
        cases is : h.base with
        | none => rw [is] at m; cases m
        | some g => rw [is] at m; rintro rfl; simp at m
    · unfold Home.flagOp; split <;> simp
  refine ⟨l1, l0, ?_⟩
  have away : ((pieces.map (·.store out)).reverse).all (fun s => decide (s.start.offset+s.size ≤ flag ∨ flag+4 ≤ s.start.offset)) = true := by
    rw [List.all_eq_true]
    intro s m
    obtain ⟨p, mp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
    exact decide_eq_true (ready.apart p mp)
  have named0 := named {locals := l0, sets} rfl rfl
  have named1 := named {locals := l1, stores := (pieces.map (·.store out)).reverse, sets := b.firstSets out pieces ++ sets} rfl keep1
  have always0 := always {locals := l0, sets} rfl rfl
  have always1 := always {locals := l1, stores := (pieces.map (·.store out)).reverse, sets := b.firstSets out pieces ++ sets} rfl rfl
  unfold boot?
  simp only [start, there, code, taken, Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ite_false,
    before.run rfl, first.run rfl, named0, named1, always0, always1]
  rw [ite_eq_left ⟨trivial, rfl, rfl, rfl, trivial, ready.aligned.1, ready.aligned.2.1, ready.aligned.2.2, away⟩]

end

/-! ## The block of the first thread and those of others -/

def Chunk.Apart (p q : Chunk) : Prop := p.address+p.size ≤ q.address ∨ q.address+q.size ≤ p.address

/-- A byte of a store is there or not. -/
theorem byte_store {a size : Nat} {bytes : ByteArray} {i : Nat} :
    (Write.mk a size bytes).byte? i = if a ≤ i ∧ i-a < size then some ((bytes.data[i-a]?).getD 0) else none := rfl

/-- **New threads get what the first one has.** The pieces of memory don't overlap, and only thread-locals are in the block. -/
theorem Block.same_contents {out : Module} {b : Block} {pieces : List Chunk}
    (shared : (writes out) = ((pieces.map (·.store out)).reverse.map Store.write))
    (apart : pieces.Pairwise Chunk.Apart)
    (inside : ∀ p ∈ pieces, if p.local_ then b.base ≤ p.address else p.address+p.size ≤ b.base ∨ b.base+b.size ≤ p.address)
    (there : ∀ p ∈ pieces, ∀ s, p.segment = some s → s < out.data.size) : b.Same out pieces := by
  intro i small
  have go : ∀ l : List Chunk, l.Pairwise Chunk.Apart →
      (∀ p ∈ l, if p.local_ then b.base ≤ p.address else p.address+p.size ≤ b.base ∨ b.base+b.size ≤ p.address) →
      (∀ p ∈ l, ∀ s, p.segment = some s → s < out.data.size) →
      (((l.map (·.store out)).map Store.write).findSome? (·.byte? (b.base+i))).getD 0 =
        (((b.copies out l).map Store.write).findSome? (·.byte? i)).getD 0 := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons p l ih =>
      intro apart inside there
      obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
      have rest := ih apart (fun q m => inside q (List.mem_cons_of_mem _ m)) (fun q m => there q (List.mem_cons_of_mem _ m))
      have mine := inside p List.mem_cons_self
      -- Nothing else has a byte that this piece has.
      have alone : p.address ≤ b.base+i → b.base+i-p.address < p.size → ((b.copies out l).map Store.write).findSome? (·.byte? i) = none := by
        intro low high
        rw [List.findSome?_eq_none_iff]
        intro w mw
        obtain ⟨t, mt, rfl⟩ := List.mem_map.mp mw
        obtain ⟨q, mq, h⟩ := List.mem_filterMap.mp mt
        have other := first q mq
        have low' := inside q (List.mem_cons_of_mem _ mq)
        unfold Chunk.Apart at other
        split at h
        · rename_i s local_ _
          obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [local_, ite_eq_left rfl] at low'
          simp only [Store.write, byte_store]
          rw [ite_eq_right (by omega)]
        · cases h
      rw [List.map_cons, List.map_cons, List.findSome?_cons]
      simp only [Chunk.store, Store.write, byte_store]
      obtain ⟨segment, address, size, local_⟩ := p
      simp only at mine alone
      cases local_ with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at mine
        dsimp only
        rw [ite_eq_right (by omega)]
        exact rest
      | true =>
        simp only [ite_true] at mine
        cases segment with
        | none =>
          have same : b.copies out (⟨none, address, size, true⟩ :: l) = b.copies out l := rfl
          rw [same]
          split
          · rename_i x hit
            split at hit
            · rename_i here
              rw [alone here.1 here.2]
              cases hit
              simp
            · cases hit
          · exact rest
        | some s =>
          obtain ⟨d, found⟩ : ∃ d, out.data[s]? = some d := ⟨_, Array.getElem?_eq_getElem (there _ List.mem_cons_self s rfl)⟩
          have same : b.copies out (⟨some s, address, size, true⟩ :: l) = ⟨⟨.argument, address-b.base⟩, size, d.bytes⟩ :: b.copies out l := by
            simp [Block.copies, found]
          rw [same, List.map_cons, List.findSome?_cons]
          simp only [Store.write, byte_store, found, Option.map_some, Option.getD_some]
          by_cases here : address ≤ b.base+i ∧ b.base+i-address < size
          · rw [ite_eq_left here, ite_eq_left (by omega), show b.base+i-address = i-(address-b.base) by omega]
          · rw [ite_eq_right here, ite_eq_right (by omega)]
            exact rest
  have symm : ∀ {p q : Chunk}, p.Apart q → q.Apart p := fun h => h.symm
  have copies : (b.copies out pieces).reverse = b.copies out pieces.reverse := by
    unfold Block.copies; rw [List.filterMap_reverse]
  unfold byteAt
  rw [shared, copies, ← List.map_reverse]
  exact go pieces.reverse (List.pairwise_reverse.mpr (apart.imp symm)) (fun p m => inside p (List.mem_reverse.mp m))
    (fun p m => there p (List.mem_reverse.mp m))

/-- How the pieces of memory lie. -/
structure Laid (out : Module) (b : Block) (pieces : List Chunk) : Prop where
  apart : pieces.Pairwise Chunk.Apart
  /-- The block is around the thread-locals, and around nothing else. -/
  inside : ∀ p ∈ pieces, if p.local_ then b.base ≤ p.address ∧ p.address+p.size ≤ b.base+b.size
    else p.address+p.size ≤ b.base ∨ b.base+b.size ≤ p.address
  /-- Each piece has its own segment. -/
  distinct : ∀ p ∈ pieces, ∀ q ∈ pieces, p.local_ = true → q.local_ = false → p.segment ≠ none → p.segment ≠ q.segment
  shared : sharedMemory out = true
  passive : ∀ d ∈ out.data, ∀ i e, d.placement ≠ .active i e

/-- **Shared memory begins as the claim asks.** One thread fills it, and no segment is active. -/
theorem Block.Ready.begins {out : Module} {im : Image} {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n : Nat} {body : Bytes}
    {pre : List Op} {sets : List (Nat × Address)} (ready : b.Ready out h flag pieces) (laid : Laid out b pieces) (opens : Opens out h pre sets)
    (start : out.start = some n) (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre ++ b.startOps h flag pieces))
    (named : im.at (.made flagName) = some flag) :
    ∃ b, boot? out = some b ∧ (∀ d ∈ out.data, ∀ i e, d.placement ≠ .active i e) ∧
      match b.flag with
      | some a => im.at (.made flagName) = some a.offset
      | none => b.first.stores = [] := by
  obtain ⟨l, l', boot⟩ := ready.boot_after opens start there code
  exact ⟨_, boot, laid.passive, named⟩

/-- Shared memory gets each piece as a whole, from the thread that fills it. -/
theorem Block.Ready.writes {out : Module} {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n : Nat} {body : Bytes}
    {pre : List Op} {sets : List (Nat × Address)} (ready : b.Ready out h flag pieces) (laid : Laid out b pieces) (opens : Opens out h pre sets)
    (start : out.start = some n) (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre ++ b.startOps h flag pieces)) :
    writes out = ((pieces.map (·.store out)).reverse.map Store.write) := by
  obtain ⟨l1, l2, boot⟩ := ready.boot_after opens start there code
  have none_ : actives out = [] := by
    unfold actives
    refine List.filterMap_eq_nil_iff.mpr fun d m => ?_
    have := laid.passive d (Array.mem_toList_iff.mp (List.mem_reverse.mp m))
    split
    · rename_i e is; exact absurd is (this _ _)
    · rfl
  unfold WasmLink.Meaning.writes
  simp only [laid.shared, ite_true, boot, Option.map_some, Option.getD_some, none_, List.append_nil]

/-- The first thread's own block is the one that memory has. -/
theorem Block.Ready.first {out : Module} {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n : Nat} {body : Bytes}
    {pre : List Op} {sets : List (Nat × Address)} (ready : b.Ready out h flag pieces) (opens : Opens out h pre sets)
    (start : out.start = some n) (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre ++ b.startOps h flag pieces))
    (own : pieces.any (·.local_) = true) : firstValue? out b.global = some ⟨homeBase out, b.base⟩ := by
  obtain ⟨_, _, boot⟩ := ready.boot_after opens start there code
  have found : ∀ (l : List (Nat × Address)) rest, (∀ p ∈ l, p.1 ≠ b.global) →
      (l ++ (b.global, (⟨homeBase out, b.base⟩ : Address)) :: rest).lookup b.global = some ⟨homeBase out, b.base⟩ := by
    intro l rest
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro h
      rw [List.cons_append, List.lookup_cons, show (b.global == p.1) = false by simpa using fun k => h p List.mem_cons_self k.symm]
      exact ih fun q m => h q (List.mem_cons_of_mem _ m)
  unfold firstValue?
  rw [boot]
  simp only [Option.bind_some, Block.firstSets, own, ite_true, List.append_assoc, List.cons_append, List.nil_append]
  rw [found _ _ fun p m => ?_]
  · rfl
  · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
    exact (ready.pointers q mq).1

/-- What `__wasm_init_tls`, which is function `k`, has to be. -/
structure Block.Copies (l : Link) (out : Module) (im : Image) (h : Home) (b : Block) (pieces : List Chunk) (k : Nat) : Prop where
  code : ∃ body, functionAt out k = some (⟨[pointerType out], []⟩, body) ∧ ops? body = some (b.threadOps h.wide pieces)
  size : im.threadSize = b.size
  base : im.threadBase = b.base
  small : b.size < 2^(if h.wide then 64 else 32)
  stores : ∀ s ∈ b.stores, s.1+addressSize out ≤ b.size ∧ s.1 < 2^(if h.wide then 64 else 32) ∧
    ∃ v, s.2.Fits h.wide (Work.global? {sets := b.sets} out (threadFrame out im)) v
  apart : b.stores.Pairwise (fun s t => s.1+addressSize out ≤ t.1 ∨ t.1+addressSize out ≤ s.1)
  named : 0 < b.size → im.at (.made "__tls_base") = some b.global
  stored : ∀ s ∈ b.stores, l.StoredIn im (b.base+s.1)

theorem Block.Copies.good {l : Link} {out : Module} {im : Image} {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {k : Nat}
    (copies : b.Copies l out im h pieces k) (ready : b.Ready out h flag pieces) (laid : Laid out b pieces) :
    b.Good out (threadFrame out im) h.wide (dropped pieces) pieces := by
  refine ⟨ready.home.wide, by simp [threadFrame, copies.size], copies.small,
    fun p m => ⟨(ready.pointers p m).1, by have := (ready.pointers p m).2; omega⟩, ?_, copies.stores, copies.apart⟩
  intro p m local_ s is
  have fine := ready.filled p m
  obtain ⟨bytes, found, large, -⟩ := fine.segment s is
  have within := laid.inside p m
  rw [local_, ite_eq_left rfl] at within
  refine ⟨⟨bytes, found, large, ?_⟩, within.1, by omega, fine.small, fine.few⟩
  unfold dropped
  simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_reverse]
  intro mem
  obtain ⟨q, mq, h⟩ := List.mem_filterMap.mp mem
  split at h
  · cases h
  · rename_i other
    exact laid.distinct p m q mq local_ (by simpa using other) (by simp [is]) (is.trans h.symm)

/-- **Each new thread gets its thread-locals**, as the first one has them. -/
theorem Block.Ready.setsUp {l : Link} {out : Module} {im : Image} {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n k : Nat} {body : Bytes}
    {pre : List Op} {sets : List (Nat × Address)} (ready : b.Ready out h flag pieces) (laid : Laid out b pieces) (opens : Opens out h pre sets)
    (start : out.start = some n) (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre ++ b.startOps h flag pieces))
    (copies : b.Copies l out im h pieces k) : l.SetsUp out im k ∧ ∃ e, setup? out im k = some e ∧ e.sets = b.sets := by
  obtain ⟨l1, l2, boot⟩ := ready.boot_after opens start there code
  have filled := ready.writes laid opens start there code
  have good := copies.good ready laid
  obtain ⟨body', there', read⟩ := copies.code
  refine ⟨Block.setsUp boot there' read good copies.named copies.base copies.stored (Block.same_contents filled laid.apart ?_ ?_),
    _, Block.setup_reads boot there' read good, rfl⟩
  · intro p m
    have := laid.inside p m
    split at this <;> rename_i k
    · rw [ite_eq_left k]; exact this.1
    · rw [ite_eq_right k]; exact this
  · intro p m s is
    obtain ⟨bytes, found, -⟩ := (ready.filled p m).segment s is
    exact (Array.getElem?_eq_some_iff.mp found).1

#print axioms Block.Ready.begins
#print axioms Block.Ready.first
#print axioms Block.Ready.setsUp

end WasmLink.Meaning
