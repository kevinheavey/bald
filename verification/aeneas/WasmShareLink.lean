import WasmReachLink
import WasmShareWitness

/-! Two threads mark what the walk of `WasmReachLink` marks: one the queue, and another what that leads to. Each keeps the contract that `job_exact`
assumes, and `jobs_exact` says that nothing is left to follow. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk RunForward
namespace WasmReach.Linked
open WasmReachCases
open WasmReach.Example (Board.marks Board.gave)

/-- What a job of the first thread's queue finds marked: that queue, and all that the job marks itself. -/
def after (b : Board) (n : Node) : Prop := Board.marks b n ∨ n = .symbol (0#usize, 0#usize)

theorem after_contract : Contract board target after Board.marks Board.gave := by
  obtain ⟨resolve, symbol, code, data, global, tag, split, spawn⟩ := Example.board_contract
  have more : ∀ {w w' n b}, Marking Board.marks Board.marks Board.gave w w' n b → Marking after Board.marks Board.gave w w' n b :=
    fun h => ⟨.inl h.there, fun k => .imp_left (h.grows k), h.sent, h.won⟩
  exact ⟨resolve, fun w r b w' h => more (symbol w r b w' h), fun w r b w' h => more (code w r b w' h), fun w r b w' h => more (data w r b w' h),
    fun w r b w' h => more (global w r b w' h), fun w r b w' h => more (tag w r b w' h), fun w b w' h => ⟨fun n => .imp_left ((split w b w' h).1 n), (split w b w' h).2⟩,
    fun w batch w' h => ⟨fun n => .imp_left ((spawn w batch w' h).1 n), (spawn w batch w' h).2⟩⟩

def seeds : Board := { symbols := [(0#usize, 0#usize)] }
def found : Board := { symbols := [(0#usize, 2#usize), (1#usize, 0#usize)], code := [(1#usize, 0#usize), (0#usize, 0#usize)], data := [(0#usize, 0#usize)] }

theorem seeded : bald_wasm_reachability.worker.seed board {} objects (slice [(0#usize, 0#usize)]) = ok (vec [(0#usize, 0#usize)], seeds) := by
  set_option maxRecDepth 100000 in
  forward [board, seeds, objects, first_, second, bits, vec, slice, WasmReachCases.object, symbol, chunk, WasmReachCases.target, divide, doubleBy, zero, no_vec, no_slice]
theorem worked : bald_wasm_reachability.worker.work board {} objects (vec [(0#usize, 0#usize)]) = ok (true, found) := by
  set_option maxRecDepth 100000 in
  forward [board, found, objects, first_, second, bits, vec, slice, WasmReachCases.object, symbol, chunk, WasmReachCases.target, divide, doubleBy, zero, no_vec, no_slice]

/-- What the threads leave. -/
def ended : reach.Marks := {
  symbols := bits [(0#usize, 3#usize), (1#usize, 2#usize)] [5#u64, 1#u64]
  code := bits [(0#usize, 1#usize), (1#usize, 2#usize)] [1#u64, 1#u64]
  data := bits [(0#usize, 1#usize), (1#usize, 0#usize)] [1#u64]
  globals := ⟨[], false⟩
  tags := ⟨[], false⟩ }

/-- `held` by plain numbers. -/
def bit (rows : List (Nat × Nat)) (words : List Nat) (a b : Nat) : Bool := match rows[a]? with
  | some (base, len) => decide (b < len) && (words[(base*64+b)/64]?).any (·.testBit ((base*64+b)%64))
  | none => false

theorem held_is {rows : List Ref} {words : List Std.U64} {h h'} (q : Ref) :
    held (bits rows words h h') q ↔ bit (rows.map fun r => (r.1.val, r.2.val)) (words.map (·.val)) q.1.val q.2.val = true := by
  unfold bits held bit bit?
  dsimp only
  rw [vec_is, vec_is]
  simp only [List.getElem?_map]
  cases rows[q.1.val]? with
  | none => simp
  | some r =>
    obtain ⟨base, len⟩ := r
    by_cases lt : q.2.val < len.val
    · simp only [lt, ite_true, Option.some.injEq, exists_and_left, exists_eq_left', Option.map_some, decide_true, Bool.true_and]
      cases words[(base.val*64+q.2.val)/64]? with
      | none => simp
      | some w => simp [BitVec.getLsbD]
    · simp [lt]

/-- The rows and columns of a bitmap that can have something. -/
theorem within {rows : List (Nat × Nat)} {words : List Nat} {a b : Nat} (h : bit rows words a b = true) : ∃ r, rows[a]? = some r ∧ b < r.2 := by
  unfold bit at h
  split at h
  · rename_i base len e; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨_, e, h.1⟩
  · cases h

theorem symbols_are {a b : Nat} : bit [(0,3),(1,2)] [5,1] a b = true ↔ (a,b) ∈ [(0,0),(0,2),(1,0)] := by
  constructor
  · intro h
    obtain ⟨r, hr, lt⟩ := within h
    match a, b with
    | 0, 0 => decide
    | 0, 1 => exact absurd h (by decide)
    | 0, 2 => decide
    | 0, b+3 => cases hr; simp at lt
    | 1, 0 => decide
    | 1, 1 => exact absurd h (by decide)
    | 1, b+2 => cases hr; simp at lt
    | a+2, _ => cases hr
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
theorem code_are {a b : Nat} : bit [(0,1),(1,2)] [1,1] a b = true ↔ (a,b) ∈ [(1,0),(0,0)] := by
  constructor
  · intro h
    obtain ⟨r, hr, lt⟩ := within h
    match a, b with
    | 0, 0 => decide
    | 0, b+1 => cases hr; simp at lt
    | 1, 0 => decide
    | 1, 1 => exact absurd h (by decide)
    | 1, b+2 => cases hr; simp at lt
    | a+2, _ => cases hr
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
theorem data_are {a b : Nat} : bit [(0,1),(1,0)] [1] a b = true ↔ (a,b) ∈ [(0,0)] := by
  constructor
  · intro h
    obtain ⟨r, hr, lt⟩ := within h
    match a, b with
    | 0, 0 => decide
    | 0, b+1 => cases hr; simp at lt
    | 1, b => cases hr; simp at lt
    | a+2, _ => cases hr
  · intro h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by simpa using h
    decide

theorem plain_mem {q : Ref} {l : List Ref} : (q.1.val, q.2.val) ∈ l.map (fun r => (r.1.val, r.2.val)) ↔ q ∈ l := by
  constructor
  · intro h
    obtain ⟨r, mem, e⟩ := List.mem_map.mp h
    have : r = q := Prod.ext (UScalar.eq_of_val_eq (congrArg Prod.fst e)) (UScalar.eq_of_val_eq (congrArg Prod.snd e))
    exact this ▸ mem
  · exact fun h => List.mem_map.mpr ⟨q, h, rfl⟩

/-- Both threads together have marked it. -/
theorem nodes (n : Node) : Marks.node ended n ↔ Board.marks seeds n ∨ Board.marks found n := by
  cases n with
  | symbol q =>
    show held (bits _ _ _ _) q ↔ q ∈ _ ∨ q ∈ _
    rw [held_is]
    refine symbols_are.trans ((plain_mem (l := [(0#usize, 0#usize), (0#usize, 2#usize), (1#usize, 0#usize)])).trans ?_)
    simp [seeds, found]
  | code q =>
    show held (bits _ _ _ _) q ↔ q ∈ _ ∨ q ∈ _
    rw [held_is]
    refine code_are.trans ((plain_mem (l := [(1#usize, 0#usize), (0#usize, 0#usize)])).trans ?_)
    simp [seeds, found]
  | data q =>
    show held (bits _ _ _ _) q ↔ q ∈ _ ∨ q ∈ _
    rw [held_is]
    refine data_are.trans ((plain_mem (l := [(0#usize, 0#usize)])).trans ?_)
    simp [seeds, found]
  | global q => exact ⟨fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim, fun h => h.elim (nomatch ·) (nomatch ·)⟩
  | tag q => exact ⟨fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim, fun h => h.elim (nomatch ·) (nomatch ·)⟩

/-- **When both threads are done, nothing is left to follow**, and the claim's words hold for their marks. -/
theorem jobs_link : Inv objects.val target [] ended ∧ (marksOf ended).Reached sel link ((marksOf ended).marks sel link []) := by
  have none_ : ∀ n, ¬Board.marks {} n := by intro n h; cases n <;> cases h
  have quiet : ∀ r, ¬Board.gave {} r := by rintro r ⟨_, h, _⟩; cases h
  obtain ⟨one, queued, _⟩ := seed_exact (F := Marks.node ended) Example.board_contract none_ quiet seeded fun n h => (nodes n).mpr (.inl h)
  have two := job_exact (F := Marks.node ended) after_contract numbered (fun r mem => .inr (by rw [vec_is] at mem; rw [List.mem_singleton.mp mem])) none_ worked
    fun n h => (nodes n).mpr (h.elim .inr fun e => .inl (e ▸ List.mem_cons_self))
  have start : Inv objects.val target [(0#usize, 0#usize)] marks :=
    ⟨fresh.sound, fun r _ _ h => (fresh.symbols r h).elim, fun r _ _ h => (fresh.code r h).elim, fun r _ _ h => (fresh.data r h).elim⟩
  have good : Sound ended := by
    refine ⟨?_, ?_, ?_⟩ <;> refine ⟨?_, ?_⟩ <;> simp [vec_is, Rows.Good, Rows.Fits]
  have inv := (jobs_exact start good
    ⟨fun r h => (fresh.symbols r h).elim, fun r h => (fresh.code r h).elim, fun r h => (fresh.data r h).elim, fun r h => (fresh.globals r h).elim, fun r h => (fresh.tags r h).elim⟩
    (fun r mem => queued r (by rw [show (slice _).val = _ from Slice.from_val _ _]; exact mem))
    (jobs := [⟨[], Board.marks seeds, (· ∈ (vec [(0#usize, 0#usize)]).val)⟩, ⟨(vec [(0#usize, 0#usize)]).val, Board.marks found, Board.gave found⟩])
    (fun j mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact one
      · exact two)
    (fun j mem r sent => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, sent⟩
      · obtain ⟨_, h, _⟩ := sent; cases h)
    fun n h => .inr (((nodes n).mp h).elim (fun h => ⟨_, List.mem_cons_self, h⟩) fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)).1
  exact ⟨inv, reached_exact inv reads⟩

#print axioms jobs_link
end WasmReach.Linked
