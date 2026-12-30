import RunForward
import EndShareTable

/-! A table of the names `ab` and `b`, in which `b` is the end of `ab`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_string_tail RunForward
namespace EndShareExample

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

def names : Slice (Slice Std.U8) := slice [slice [97#u8, 98#u8], slice [98#u8]]

instance foreign : Foreign Unit where

/-- Where the names start. The writer has to say what its slots hold in the end. -/
def answers : List Std.U64 := [2#u64, 3#u64]
open Classical in
noncomputable def told {T : Type} (v : bald_parallel_write.UninitVec T) :
    Result (bald_parallel_write.SharedInit T × (bald_parallel_write.SharedInit T → bald_parallel_write.UninitVec T)) :=
  if h : T = Std.U64 then
    h ▸ ok (fun slot x => decide (answers[slot.val]? = some x), fun _ => .from (answers.map some) (by simp [answers]; scalar_tac))
  else ok (fun _ _ => false, fun _ => v)
noncomputable instance calls : Calls Unit where function0 := told
theorem writes (v : bald_parallel_write.UninitVec Std.U64) : bald_parallel_write.UninitVec.writer v =
    ok (fun slot x => decide (answers[slot.val]? = some x), fun _ => .from (answers.map some) (by simp [answers]; scalar_tac)) := by
  show told v = _
  unfold told
  rw [dite_eq_left rfl]
theorem honest : EndShareWrite.Honest (σ := Unit) := by
  intro v final back h slot o yes
  rw [writes] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [Slice.from_val, List.getElem?_map, of_decide_eq_true yes]
  rfl


theorem chunk : CHUNK = ok 16384#usize := by
  obtain ⟨m, run, is⟩ := Straight.sizeOne 14#i32 (by decide)
  unfold CHUNK
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq is)

/-- The names by their last bytes, with their numbers. -/
abbrev first_ : Std.U64 × Std.U32 := (7088947288457871360#u64, 0#u32)
abbrev second_ : Std.U64 × Std.U32 := (7061644215716937728#u64, 1#u32)
def before (a b : Std.U64 × Std.U32) : Bool := a.2 = 0#u32 ∧ b.2 = 1#u32

def compare (a b : Std.U64 × Std.U32) : Result Ordering := do
  let (o, _) ← lay_out.closure_1.Insts.CoreOpsFunctionFnMutPairShared5PairU64U32Shared6PairU64U32Ordering.call_mut names (a, b)
  ok o

theorem compared : compare first_ first_ = ok .eq ∧ compare first_ second_ = ok .lt ∧ compare second_ first_ = ok .gt ∧ compare second_ second_ = ok .eq := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> forward [compare, names, slice, first_, second_]

theorem sorted {h h1 h2 h3} : core.slice.Slice.sort_unstable_by lay_out.closure_1.Insts.CoreOpsFunctionFnMutPairShared5PairU64U32Shared6PairU64U32Ordering
    (.from [first_, second_] h)
    (.from [.from [97#u8, 98#u8] h1, .from [98#u8] h2] h3) = ok (.from [first_, second_] h) := by
  obtain ⟨a, b, c, d⟩ := compared
  have val : (Slice.from [first_, second_] h).val = [first_, second_] := Slice.from_val _ _
  have order : bald_par.sort.Order compare (Slice.from [first_, second_] h).val before := by
    rw [val]
    unfold bald_par.sort.Order
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨⟨⟨_, a, by decide⟩, ⟨_, b, by decide⟩⟩, ⟨_, c, by decide⟩, ⟨_, d, by decide⟩⟩, by decide, by decide⟩
  obtain ⟨out, run, same, ordered⟩ := ParLaws.unstable_ok order
  refine Eq.trans run (congrArg ok ((Slice.eq_iff ..).mpr ?_))
  rw [val] at same ⊢
  generalize out.val = l at same ordered
  rcases show l = [first_, second_] ∨ l = [second_, first_] by simpa [List.permutations] using List.mem_permutations.mpr same with rfl | rfl
  · rfl
  · exact absurd ordered (by decide)

/-- Two bytes of room come first. -/
theorem laid : lay_out none names 2#usize = ok (⟨slice [0#u8, 0#u8, 97#u8, 98#u8, 0#u8]⟩, ⟨slice [2#u64, 3#u64]⟩) := by
  set_option maxRecDepth 100000 in
  forward [slice, names, chunk, writes, answers, sorted, first_, second_]

/-- `b` starts inside `ab`. -/
theorem shared (wide : 2^32+2^14 ≤ Std.Usize.max) : ∃ (bytes : alloc.vec.Vec Std.U8) (offsets : alloc.vec.Vec Std.U64), lay_out none names 2#usize = ok (bytes, offsets) ∧
    offsets.val = [2#u64, 3#u64] ∧ ∃ o : Std.U64, offsets.val[1]? = some o ∧ 2 ≤ o.val ∧ (bytes.val.drop o.val).take 2 = [98#u8, 0#u8] := by
  refine ⟨_, _, laid, Slice.from_val _ _, ?_⟩
  exact EndShareWrite.lay_out_wide honest wide laid (i := 1) (n := slice [98#u8]) (by rw [show names.val = _ from Slice.from_val _ _]; rfl)

/-- After the two bytes come names with their zeros, and nothing else. -/
theorem names_only (wide : 2^32+2^14 ≤ Std.Usize.max) : ∃ (front : List Std.U8) (ns : List (List Std.U8)), front.length = 2 ∧ (∀ n ∈ ns, ∃ s ∈ names.val, s.val = n) ∧
    [0#u8, 0#u8, 97#u8, 98#u8, 0#u8] = front ++ (ns.map (· ++ [0#u8])).flatten := by
  have few : names.val.length = 2 := by rw [show names.val = _ from Slice.from_val _ _]; rfl
  exact EndShareWrite.lay_out_only honest (by rw [few]; omega) laid

#print axioms shared
#print axioms names_only

end EndShareExample
