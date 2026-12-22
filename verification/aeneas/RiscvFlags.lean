import RiscvEflags
import Aeneas.Std.IteratorPeekable
import Mathlib.Tactic.IntervalCases

/-! RISC-V header flags merge exactly when the ABIs agree, for any number of inputs. -/
open Aeneas Aeneas.Std Result bald_riscv_eflags
namespace RiscvFlags

/-- The float ABI, RVE and RV64ILP32 bits. -/
def abiOf (x : Std.U32) : BitVec 32 := x.bv &&& 0x2e#32
def narrow (arch : bald_elf_types.Arch) : Prop := arch = .Riscv32 ∨ arch = .Riscv32Be

/-- Every input has the first one's ABI, and no 32-bit file claims the 64-bit ILP32 ABI. -/
def Mergeable (arch : bald_elf_types.Arch) : List Std.U32 → Prop
  | [] => True
  | first :: more => (∀ x ∈ more, abiOf x = abiOf first) ∧ (narrow arch → first.bv &&& 32#32 = 0#32)

/-- The compressed-code and memory-model capabilities of all inputs. -/
def capabilities (xs : List Std.U32) : BitVec 32 := xs.foldr (fun x rest => x.bv &&& 17#32 ||| rest) 0#32

/-- The first input's flags with every capability. -/
def union : List Std.U32 → BitVec 32
  | [] => 0#32
  | first :: more => first.bv ||| capabilities more

private theorem differs (x : Std.U32) : (x != 0#u32) = true ↔ ¬ x.bv = 0#32 := by
  rw [bne_iff_ne,ne_eq,UScalar.eq_equiv_bv_eq]
  rfl

private theorem split (a b : BitVec 32) : b &&& 0x2e#32 = a &&& 0x2e#32 ↔
    (a ^^^ b) &&& 6#32 = 0#32 ∧ (a ^^^ b) &&& 8#32 = 0#32 ∧ (a ^^^ b) &&& 32#32 = 0#32 := by
  constructor
  · intro h
    have both : (a ^^^ b) &&& 0x2e#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have := congrArg (·.getLsbD k) h
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor] at *
      revert this
      cases a.getLsbD k <;> cases b.getLsbD k <;> cases (0x2e#32).getLsbD k <;> simp
    refine ⟨?_,?_,?_⟩
    · rw [show 6#32 = 0x2e#32 &&& 6#32 by rfl,← BitVec.and_assoc,both,BitVec.zero_and]
    · rw [show 8#32 = 0x2e#32 &&& 8#32 by rfl,← BitVec.and_assoc,both,BitVec.zero_and]
    · rw [show 32#32 = 0x2e#32 &&& 32#32 by rfl,← BitVec.and_assoc,both,BitVec.zero_and]
  · rintro ⟨float,rve,wide⟩
    have both : (a ^^^ b) &&& 0x2e#32 = 0#32 := by
      rw [show 0x2e#32 = 6#32 ||| 8#32 ||| 32#32 by rfl,BitVec.and_or_distrib_left,BitVec.and_or_distrib_left,
        float,rve,wide]
      rfl
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have := congrArg (·.getLsbD k) both
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_zero] at *
    revert this
    cases a.getLsbD k <;> cases b.getLsbD k <;> cases (0x2e#32).getLsbD k <;> simp

variable {T I : Type} (into : core.iter.traits.collect.IntoIterator T Std.U32 I)
open core.iter.adapters.peekable core.iter.traits.iterator

private theorem at_object {i t : Peekable I Std.U32} {f : Std.U32}
    (step : Peekable.next into.iteratorInst i = ok (some f,t)) (first merged : Std.U32) :
    (abiOf f = abiOf first ∧ combine_loop1.body into (1#u32 ||| 16#u32) first i merged =
      ok (.cont (t,merged ||| (f &&& (1#u32 ||| 16#u32))))) ∨
    (¬ abiOf f = abiOf first ∧ ∃ e, combine_loop1.body into (1#u32 ||| 16#u32) first i merged = ok (.done (.Err e))) := by
  have agree := split first.bv f.bv
  have a := differs ((first ^^^ f) &&& 6#u32)
  have b := differs ((first ^^^ f) &&& 8#u32)
  have c := differs ((first ^^^ f) &&& 32#u32)
  change _ ↔ ¬ (first.bv ^^^ f.bv) &&& 6#32 = 0#32 at a
  change _ ↔ ¬ (first.bv ^^^ f.bv) &&& 8#32 = 0#32 at b
  change _ ↔ ¬ (first.bv ^^^ f.bv) &&& 32#32 = 0#32 at c
  change abiOf f = abiOf first ↔ _ at agree
  simp only [combine_loop1.body,step,bind_ok,uncurry,lift,EF_RISCV_FLOAT_ABI,EF_RISCV_RVE,EF_RISCV_RV64ILP32]
  split
  · rename_i h
    exact .inr ⟨fun e => a.mp h (agree.mp e).1,_,rfl⟩
  split
  · rename_i h
    exact .inr ⟨fun e => b.mp h (agree.mp e).2.1,_,rfl⟩
  split
  · rename_i h
    exact .inr ⟨fun e => c.mp h (agree.mp e).2.2,_,rfl⟩
  rename_i ha hb hc
  exact .inl ⟨agree.mpr ⟨by_contra fun h => ha (a.mpr h),by_contra fun h => hb (b.mpr h),
    by_contra fun h => hc (c.mpr h)⟩,rfl⟩

private theorem at_end {i t : Peekable I Std.U32} (stop : Peekable.next into.iteratorInst i = ok (none,t))
    (mask first merged : Std.U32) :
    combine_loop1.body into mask first i merged = ok (.done (.Ok merged)) := by
  simp only [combine_loop1.body,stop,bind_ok,uncurry]

private theorem merge_loop {i : Peekable I Std.U32} {xs : List Std.U32}
    (run : (IteratorPeekable into.iteratorInst).Yields i xs) (first : Std.U32) : ∀ merged,
    ∃ r, combine_loop1 into i (1#u32 ||| 16#u32) first merged = ok r ∧
      match r with
      | .Ok v => (∀ x ∈ xs, abiOf x = abiOf first) ∧ v.bv = merged.bv ||| capabilities xs
      | .Err _ => ¬ ∀ x ∈ xs, abiOf x = abiOf first := by
  induction run with
  | nil stop =>
    intro merged
    refine ⟨.Ok merged,?_,by simp,by simp [capabilities]⟩
    rw [combine_loop1,loop.eq_def]
    simp only [at_end into stop,bind_ok]
  | @cons s t f xs step rest ih =>
    intro merged
    rcases at_object into step first merged with ⟨same,turn⟩|⟨other,e,done⟩
    · obtain ⟨r,run,spec⟩ := ih (merged ||| (f &&& (1#u32 ||| 16#u32)))
      refine ⟨r,?_,?_⟩
      · rw [combine_loop1,loop.eq_def]
        simp only [turn,bind_ok]
        exact run
      cases r with
      | Ok v =>
        refine ⟨List.forall_mem_cons.mpr ⟨same,spec.1⟩,?_⟩
        rw [spec.2]
        exact BitVec.or_assoc ..
      | Err e => exact fun h => spec (List.forall_mem_cons.mp h).2
    · refine ⟨.Err e,?_,fun h => other (h f (by simp))⟩
      rw [combine_loop1,loop.eq_def]
      simp only [done,bind_ok]

/-- After the 32-bit check, the first input starts the loop. -/
private def begin (i : Peekable I Std.U32) : Result (core.result.Result Std.U32 Str) := do
  let (o,rest) ← Peekable.next into.iteratorInst i
  match o with
  | none => ok (.Ok 0#u32)
  | some first => combine_loop1 into rest (1#u32 ||| 16#u32) first first

private theorem from_first {i : Peekable I Std.U32} {xs : List Std.U32}
    (run : (IteratorPeekable into.iteratorInst).Yields i xs) (arch : bald_elf_types.Arch)
    (fits : narrow arch → ∀ x ∈ xs.head?, x.bv &&& 32#32 = 0#32) :
    ∃ r, begin into i = ok r ∧
      match r with
      | .Ok v => Mergeable arch xs ∧ v.bv = union xs
      | .Err _ => ¬ Mergeable arch xs := by
  cases run with
  | @nil _ t stop =>
    change Peekable.next into.iteratorInst i = _ at stop
    exact ⟨.Ok 0#u32,by simp only [begin,stop,bind_ok,uncurry],trivial,rfl⟩
  | @cons _ t f xs step rest =>
    change Peekable.next into.iteratorInst i = _ at step
    obtain ⟨r,run,spec⟩ := merge_loop into rest f f
    refine ⟨r,?_,?_⟩
    · simp only [begin,step,bind_ok,uncurry]
      exact run
    cases r with
    | Ok v => exact ⟨⟨spec.1,fun h => fits h f rfl⟩,spec.2⟩
    | Err e => exact fun h => spec h.1

private theorem unchecked (arch : bald_elf_types.Arch) (wide : ¬ narrow arch) (flags : T) {i : I}
    (start : into.into_iter flags = ok i) : combine into arch flags = begin into ⟨i,none⟩ := by
  cases arch <;> first
    | exact absurd (.inl rfl) wide
    | exact absurd (.inr rfl) wide
    | (simp only [combine,lift,bind_ok,start,EF_RISCV_RVC,EF_RISCV_TSO,Iterator.peekable.default]
       rfl)

private theorem checked (arch : bald_elf_types.Arch) (small : narrow arch) (flags : T) {i : I}
    (start : into.into_iter flags = ok i) {o : Option Std.U32} {t : Peekable I Std.U32}
    (peek : Peekable.peek into.iteratorInst ⟨i,none⟩ = ok (o,t)) :
    ((∃ x ∈ o, ¬ x.bv &&& 32#32 = 0#32) → ∃ e, combine into arch flags = ok (.Err e)) ∧
    ((∀ x ∈ o, x.bv &&& 32#32 = 0#32) → combine into arch flags = begin into t) := by
  constructor
  · rintro ⟨x,hx,claims⟩
    obtain rfl := Option.mem_def.mp hx
    have claims := (differs (x &&& 32#u32)).mpr claims
    rcases small with rfl|rfl <;> (
      apply Exists.intro
      simp only [combine,lift,bind_ok,start,EF_RISCV_RVC,EF_RISCV_TSO,Iterator.peekable.default,peek,uncurry,
        core.option.Option.is_some_and,combine.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once,
        core.ops.bit.BitAndSharedU32.bitand,EF_RISCV_RV64ILP32,claims,ite_true]
      rfl)
  · intro clear
    cases o with
    | none =>
      rcases small with rfl|rfl <;>
        simp only [combine,lift,bind_ok,start,EF_RISCV_RVC,EF_RISCV_TSO,Iterator.peekable.default,peek,uncurry,
          core.option.Option.is_some_and,Bool.false_eq_true,ite_false] <;> rfl
    | some x =>
      have clear : ¬ (x &&& 32#u32 != 0#u32) = true := fun h => (differs _).mp h (clear x rfl)
      rcases small with rfl|rfl <;>
        simp only [combine,lift,bind_ok,start,EF_RISCV_RVC,EF_RISCV_TSO,Iterator.peekable.default,peek,uncurry,
          core.option.Option.is_some_and,combine.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once,
          core.ops.bit.BitAndSharedU32.bitand,EF_RISCV_RV64ILP32,clear] <;> rfl

/-- The merge accepts exactly the inputs whose ABIs agree, in any number, and
returns the first input's flags with the capabilities of all of them. -/
theorem combine_consensus (arch : bald_elf_types.Arch) (flags : T) {i : I} {xs : List Std.U32}
    (start : into.into_iter flags = ok i) (run : into.iteratorInst.Yields i xs) :
    ∃ r, combine into arch flags = ok r ∧
      match r with
      | .Ok v => Mergeable arch xs ∧ v.bv = union xs
      | .Err _ => ¬ Mergeable arch xs := by
  by_cases small : narrow arch
  · obtain ⟨t,peek,rest⟩ := run.peekable.peek
    obtain ⟨bad,good⟩ := checked into arch small flags start peek
    by_cases clear : ∀ x ∈ xs.head?, x.bv &&& 32#32 = 0#32
    · rw [good clear]
      exact from_first into rest arch fun _ => clear
    · push Not at clear
      obtain ⟨e,done⟩ := bad clear
      refine ⟨.Err e,done,?_⟩
      obtain ⟨x,hx,claims⟩ := clear
      cases xs with
      | nil => simp at hx
      | cons first more =>
        obtain rfl : first = x := by simpa using hx
        exact fun h => claims (h.2 small)
  · rw [unchecked into arch small flags start]
    exact from_first into run.peekable arch fun h => absurd h small

#print axioms combine_consensus

end RiscvFlags
