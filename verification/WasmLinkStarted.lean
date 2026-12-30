import WasmLinkPrepareLoad
import WasmLinkStages

/-! Stage `Starting` from the numbers that Bald gives its own code. What the start function, the relocator and `__wasm_init_tls`
do is known (`WasmLinkPrepareLoad`), so this has only what those numbers have to be. -/
namespace WasmLink.Meaning
open CoreLink

/-! ## Globals that code sets -/

theorem Work.step_sets {m : Module} {frame : Frame} {e e' : Work} {o : Op} (h : Work.step m frame e o = some e') :
    ∀ s ∈ e'.sets, s ∈ e.sets ∨ o = .globalSet s.1 := by
  intro s mem
  cases o
  case globalSet g =>
    simp only [Work.step] at h
    split at h
    · cases h
      rcases List.mem_cons.mp mem with rfl | old
      · exact .inr rfl
      · exact .inl old
    · cases h
  case const wide n =>
    left
    cases wide <;> simp only [Work.step] at h
    · cases h; exact mem
    · split at h
      · cases h; exact mem
      · cases h
  all_goals
    left
    simp only [Work.step] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact mem)
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact mem)

theorem Work.run_sets {m : Module} {frame : Frame} : ∀ {code : List Op} {e e' : Work}, Work.run m frame code e = some e' →
    ∀ s ∈ e'.sets, s ∈ e.sets ∨ .globalSet s.1 ∈ code
  | [], e, e', h, s, mem => by
    simp only [Work.run, List.foldlM_nil, Option.pure_def, Option.bind_some] at h
    split at h
    · cases h; exact .inl mem
    · cases h
  | o::os, e, e', h, s, mem => by
    simp only [Work.run, List.foldlM_cons, Option.bind_eq_bind, Option.bind_assoc] at h
    obtain ⟨e1, one, rest⟩ := Option.bind_eq_some_iff.mp h
    rcases Work.run_sets (code := os) rest s mem with old | later
    · rcases Work.step_sets one s old with old | is
      · exact .inl old
      · exact .inr (is ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ later)

/-- **The start function sets only the globals that its code names.** -/
theorem boot_sets {m : Module} {b : Boot} {n T body os} (h : boot? m = some b) (start : m.start = some n) (there : functionAt m n = some (T, body))
    (code : inlined? m body = some os) : ∀ s ∈ b.first.sets, .globalSet s.1 ∈ os := by
  intro s mem
  unfold boot? at h
  simp only [start, there, code, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · cases h
  split at h
  · rename_i before flag first always parts
    have is : os = before ++ once flag first always := by
      unfold parts? at parts
      dsimp only at parts
      split at parts
      · split at parts
        · rename_i e; cases parts; exact e
        · cases parts
      · cases parts
    obtain ⟨e0, r0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e1, r1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e2, r2, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      rw [is]
      simp only [once, List.mem_append]
      rcases Work.run_sets r2 s mem with old | m2
      · rcases Work.run_sets r1 s old with old | m1
        · rcases Work.run_sets r0 s old with old | m0
          · cases old
          · exact .inl m0
        · exact .inr (.inl (.inl (.inr m1)))
      · exact .inr (.inr m2)
    · cases h
  · obtain ⟨e, r, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      rcases Work.run_sets r s mem with old | m0
      · cases old
      · exact m0
    · cases h

/-- A global that the program cannot tell has changed is none of its variables. -/
theorem Quiet.variable {im : Image} {out : Module} {g : Nat} (h : Quiet im out g) : ∀ t, im.at t = some g → t.variable = false := by
  intro t at_
  cases t <;> try rfl
  · exact absurd at_ (h.2.1 _ _)
  · rename_i name
    unfold Thing.variable
    cases e : name == "__stack_pointer" with
    | false => simpa using e
    | true =>
      obtain rfl := beq_iff_eq.mp e
      exact absurd at_ (h.2.2 _ (by decide) (by decide))

/-! ## Names -/

/-- The names whose meaning follows from what the start function and `__wasm_init_tls` do, or from `Numbers.marks`. -/
def settled : List String := ["__tls_base", threadName, "__wasm_init_memory", flagName, "__data_end", "__global_base", "__rodata_start", "__rodata_end",
  "__stack_high", "__stack_low", tableName, "__heap_base", "__dso_handle"]

/-- What the rest of the linker owes for the stage: it is about its own functions, globals and addresses, apart from the start function. -/
structure Owned (l : Link) (im : Image) (m : Module) : Prop where
  names : ∀ name n, im.at (.made name) = some n → name ∉ settled → l.Made m im n name
  /-- The heap begins in memory, and so does the data. `Sized.inside` gives this. -/
  inside : ∀ name ∈ ["__heap_base", "__dso_handle"], ∀ n, im.at (.made name) = some n → n ≤ memorySize m
  commands : ∀ t n, im.at (.command t) = some n → l.Placed m im n (.command t)
  shared : (memory? m).map (·.shared) = some l.options.shared
  written : isMovable m = false → (importsOf m isMemory).isEmpty = false → ∀ t n x, im.at t = some n → t.file?.isSome = true →
    l.span? t n = some x → x.size = 0 ∨ ∃ w ∈ writes m, w.start ≤ x.start ∧ x.start+x.size ≤ w.start+w.size
  block : ∀ t n x, im.at t = some n → l.threadLocal t = true → l.span? t n = some x →
    im.threadBase ≤ x.start ∧ x.start+x.size ≤ im.threadBase+im.threadSize ∧ (l.options.shared = true →
      im.threadAlign = 2^im.threadAlign.log2 ∧ ∀ a, l.alignment? t = some a → im.threadBase % a = 0 ∧ im.threadAlign % a = 0)

variable {l : Link} {k : Kept} {im : Image} {out : Module}

theorem Owned.made (h : Owned l im out) (num : Numbers l k im)
    (base : ∀ n, im.at (.made "__tls_base") = some n → l.Made out im n "__tls_base")
    (thread : ∀ n, im.at (.made threadName) = some n → l.SetsUp out im n)
    (first : ∀ n, im.at (.made "__wasm_init_memory") = some n → ∃ start, out.start = some start ∧ Leads out start n)
    (flag : ∀ n, im.at (.made flagName) = some n → (boot? out).map (·.flag) = some (some ⟨homeBase out, n⟩)) :
    ∀ t n, im.at t = some n → (match t with | .made _ | .command _ => True | _ => False) → l.Placed out im n t := by
  intro t n at_ which
  cases t with
  | command t => exact h.commands t n at_
  | made name =>
    have marks := num.marks name n at_
    by_cases mem : name ∈ settled
    · unfold Link.Marks at marks
      simp only [settled, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact base n at_
      · exact thread n at_
      · exact first n at_
      · exact flag n at_
      · exact marks.2.1 rfl
      · exact marks.2.2.1 rfl
      · exact marks.2.2.2.1 rfl
      · exact marks.2.2.2.2.1 rfl
      · exact marks.2.2.2.2.2.1 rfl
      · exact marks.2.2.2.2.2.2.1 rfl
      · exact marks.2.2.2.2.2.2.2 rfl
      · exact ⟨h.inside _ (by simp) n at_, (marks.1 rfl).2, (marks.1 rfl).1⟩
      · exact h.inside _ (by simp) n at_
    · exact h.names name n at_ mem
  | _ => cases which

/-! ## Memory of one thread -/

/-- **Stage `Starting`, if threads don't share memory.** `sets` are the globals that the start function sets, `pieces` the memory
that it clears, and `stores` the addresses that the relocator puts into data. Without a start function, there is nothing to set or clear. -/
theorem starting_alone {h : Home} {sets : List (Nat × Computed)} {pieces : List Chunk} {stores : List (Nat × Computed)}
    (num : Numbers l k im) (owned : Owned l im out) (alone : l.options.shared = false) (ready : h.Loaded out sets pieces)
    (start : (out.start = none ∧ sets = [] ∧ pieces = []) ∨ ∃ n, out.start = some n ∧ Begun out n (setOps h.wide sets++h.clearOps pieces) ∧
      ∃ T body, functionAt out n = some (T, body) ∧ inlined? out body = some (setOps h.wide sets++h.clearOps pieces))
    (quiet : ∀ s ∈ sets, Quiet im out s.1) (inside : ∀ p ∈ pieces, p.segment = none → p.address+p.size ≤ memorySize out)
    (relocated : ∀ e, startEffects? out = some e → Relocates l im out h stores e)
    (absent : ∀ name ∈ sharedNames, im.at (.made name) = none)
    (base : ∀ n, im.at (.made "__tls_base") = some n →
      if l.options.movable then im.threadSize = 0 ∨ ((n, .plus (h.base.getD 0) im.threadBase) ∈ sets ∧ h.base.isSome = true ∧
          im.threadBase < 2^(bitsOf h.wide) ∧ ∃ g, defined? out isGlobal out.globals n = some g ∧ g.type.type = pointerType out)
        else StartsAt out n im.threadBase false ∨ StartsAt out n im.threadBase true) :
    Starting l im out := by
  have own : sharedMemory out = false := by
    have := owned.shared
    unfold sharedMemory
    cases e : memory? out <;> simp [e, alone] at this ⊢
    exact this
  have gone : ∀ {name n} {P : Prop}, name ∈ sharedNames → im.at (.made name) = some n → P := fun m at_ => by rw [absent _ m] at at_; cases at_
  refine ⟨owned.made num (fun n at_ => ?_) (fun n at_ => gone (by decide) at_) (fun n at_ => gone (by decide) at_) fun n at_ => gone (by decide) at_, ?_, ?_⟩
  · unfold Link.Made
    have := base n at_
    simp only [alone, Bool.false_eq_true, ite_false]
    split at this <;> rename_i movable
    · rw [ite_eq_left movable]
      refine this.imp_right fun ⟨mem, some_, small, type⟩ => ?_
      obtain ⟨g, is⟩ := Option.isSome_iff_exists.mp some_
      rw [is, Option.getD_some] at mem
      rcases start with ⟨_, none_, _⟩ | ⟨n, start, begun, _⟩
      · rw [none_] at mem; cases mem
      · refine ready.holds start own begun mem ?_ type
        have at_ := ready.base
        rw [is] at at_
        have movable' : homeBase out = .memory := by
          have : ownBases out g = some ⟨homeBase out, 0⟩ := at_
          unfold ownBases at this
          obtain ⟨-, which⟩ := Option.filter_eq_some_iff.mp this
          rcases (by simpa using which : homeBase out = .memory ∨ homeBase out = .table) with h | h
          · exact h
          · unfold homeBase at h; split at h <;> cases h
        have look : ownBases out g = some ⟨.memory, 0⟩ := by rw [← movable']; exact at_
        simp [Computed.value, look]
    · rw [ite_eq_right movable]
      exact this
  · rcases start with ⟨none_, rfl, rfl⟩ | ⟨n, start, begun, _⟩
    · exact loads_idle ready.wide none_ own (relocated _ (by simp [startEffects?, own, none_]))
    · exact ready.loads start own begun quiet inside relocated
  · refine ⟨by simp [alone], owned.shared, ?_, owned.written, owned.block⟩
    intro g mem
    have thread : setup out im = none := by simp [setup, absent _ (show threadName ∈ sharedNames by decide)]
    simp only [touched, thread, Option.map_none, Option.getD_none, List.append_nil, List.mem_map] at mem
    obtain ⟨s, mem, rfl⟩ := mem
    rcases start with ⟨none_, _, _⟩ | ⟨n, start, _, T, body, there, code⟩
    · simp [boot?, none_] at mem
    · cases found : boot? out with
      | none => simp [found] at mem
      | some b =>
        simp only [found, Option.map_some, Option.getD_some] at mem
        rcases List.mem_append.mp (boot_sets found start there code s mem) with m | m
        · obtain ⟨⟨g, c⟩, ms, m⟩ := List.mem_flatMap.mp m
          have : g = s.1 := by
            cases c <;> simp only [Computed.ops] at m <;> (try split at m) <;> simp at m <;> exact m.symm
          exact this ▸ (quiet _ ms).variable
        · obtain ⟨p, _, m⟩ := List.mem_flatMap.mp m
          unfold Home.addressOps at m
          cases e : h.base <;> simp [e] at m

/-! ## Memory that threads share -/

/-- **Stage `Starting`, if threads share memory.** `sets` are the globals that each thread sets before the first one fills memory with `pieces`. -/
theorem starting_shared {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n : Nat} {body : Bytes} {pre : List Op} {sets : List (Nat × Address)}
    {stores : List (Nat × Computed)}
    (num : Numbers l k im) (owned : Owned l im out) (ready : b.Ready out h flag pieces) (laid : Laid out b pieces) (opens : Opens out h pre sets)
    (start : out.start = some n) (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre++b.startOps h flag pieces))
    (quiet : ∀ s ∈ sets, Quiet im out s.1) (relocated : ∀ e, startEffects? out = some e → Relocates l im out h stores e)
    (named : im.at (.made flagName) = some flag)
    (first : ∀ n', im.at (.made "__wasm_init_memory") = some n' → Leads out n n')
    (thread : ∀ k, im.at (.made threadName) = some k → b.Copies l out im h pieces k)
    -- The globals of a thread's block.
    (own : Quiet im out b.global) (pointers : ∀ p ∈ b.pointers, Quiet im out p.1)
    (base : ∀ n', im.at (.made "__tls_base") = some n' → n' = b.global ∧ Changes out n' ∧ im.threadBase = b.base ∧
      (im.threadSize = 0 ∨ pieces.any (·.local_) = true)) :
    Starting l im out := by
  have shared : l.options.shared = true := by
    have := owned.shared
    have s := laid.shared
    unfold sharedMemory at s
    cases e : memory? out <;> simp [e] at this s
    exact this.symm.trans s
  obtain ⟨_, _, boot⟩ := ready.boot_after opens start there code
  have sets_up := fun k at_ => ready.setsUp laid opens start there code (thread k at_)
  refine ⟨owned.made num (fun n' at_ => ?_) (fun k at_ => (sets_up k at_).1) (fun n' at_ => ⟨n, start, first n' at_⟩) (fun n' at_ => ?_),
    ready.loads opens start there code laid.shared quiet relocated, fun _ => ready.begins laid opens start there code named, owned.shared, ?_,
    owned.written, owned.block⟩
  · obtain ⟨rfl, changes, is, some_⟩ := base n' at_
    unfold Link.Made
    simp only [shared, ite_true]
    exact ⟨changes, some_.imp_right fun any => is ▸ ready.first opens start there code any⟩
  · cases named.symm.trans at_
    rw [boot]; rfl
  · refine ready.untouched opens start there code (fun e found => ?_) (fun _ => own.variable) (fun p m => (pointers p m).variable) fun s m => (quiet s m).variable
    unfold setup at found
    obtain ⟨k, at_, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, e', is, same⟩ := sets_up k at_
    cases is.symm.trans found
    exact same

#print axioms starting_alone
#print axioms starting_shared
end WasmLink.Meaning
