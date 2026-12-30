import ParLaws
import WasmRun
import ParModel
import Lean

/-! What translated code returns for given numbers and lists, by simplification. For examples. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace RunForward

/-- Only the first step is simplified, so that a loop runs once at a time. -/
theorem first {α β : Type} {m m' : Result α} {k : α → Result β} (h : m = m') : (m >>= k) = (m' >>= k) := by rw [h]

theorem first_ok {α β : Type} {m : Result α} {x : α} {k : α → Result β} (h : m = ok x) : (m >>= k) = k x := by rw [h, bind_tc_ok]

open Lean Meta Simp in
/-- The first of two steps. The second is only looked at once the first has a value, so that a loop runs one round at a time. -/
def run (e : Expr) : SimpM Step := do
  let e ← instantiateMVars e
  unless e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``Aeneas.Std.bind 4 do return .continue
  let m := e.appFn!.appArg!
  let k := e.appArg!
  let β := e.appFn!.appFn!.appArg!
  let α := e.appFn!.appFn!.appFn!.appArg!
  let r ← Simp.simp m
  let r := { r with expr := (← instantiateMVars r.expr).headBeta.consumeMData }
  let known ← mkExpectedTypeHint (← r.getProof) (← mkEq m r.expr)
  if r.expr.isAppOfArity ``Aeneas.Std.Result.ok 2 then
    return .visit { expr := (mkApp k r.expr.appArg!).headBeta, proof? := some (mkApp6 (mkConst ``first_ok) α β m r.expr.appArg! k known) }
  let expr := mkApp (mkApp e.appFn!.appFn! r.expr) k
  if r.proof?.isNone then return .done { expr } else return .done { expr, proof? := some (mkApp6 (mkConst ``first) α β m r.expr k known) }

simproc_decl next (@Bind.bind Result _ _ _ _ _) := run
simproc_decl next' (Aeneas.Std.bind _ _) := run

theorem pure_ok {α : Type} (x : α) : (pure x : Result α) = ok x := rfl

theorem vec_val {α : Type} {s : Slice α} : (⟨s⟩ : alloc.vec.Vec α).val = s.val := rfl

theorem next_ok {α : Type} (it : alloc.vec.into_iter.IntoIter α) : alloc.vec.into_iter.IteratorIntoIter.next it =
    ok ((alloc.vec.Vec.val it).head?, ⟨.from (alloc.vec.Vec.val it).tail (by rw [List.length_tail]; exact (Nat.sub_le _ _).trans (alloc.vec.Vec.property it))⟩) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · next e =>
    have : it = ⟨.from (alloc.vec.Vec.val it).tail (by rw [List.length_tail]; exact (Nat.sub_le _ _).trans (alloc.vec.Vec.property it))⟩ :=
      alloc.vec.Vec.ext _ _ (by rw [vec_val, Slice.from_val]; simp [e])
    rw [← this, e]; rfl
  · next e =>
    congr 2
    · rw [e]; rfl
    · exact alloc.vec.Vec.ext _ _ ((alloc.vec.Vec.from_val _ _).trans (by rw [vec_val, Slice.from_val]; simp [e]))

/-- What is left as it is. The rest is arithmetic, which the lemmas below do, and `loop`. -/
def keeps : List Lean.Name := [``Aeneas.Std.Result.ok, ``Aeneas.Std.Result.fail, ``Aeneas.Std.Result.vis, ``Aeneas.Std.Result.div, ``Aeneas.Std.bind, ``Bind.bind, ``ite, ``dite, ``loop, ``lift, ``bald_par.sort.stable, ``bald_par.sort.unstable,
  ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``Pure.pure]

open Lean Meta Simp in
/-- Any other function that returns a `Result` is unfolded, and a function that a trait has is looked up. -/
def opened (e : Expr) : SimpM Step := do
  let e ← instantiateMVars e
  let some f := e.getAppFn.constName? | return .continue
  if keeps.contains f || !(`Aeneas.Std.core.cmp.impls).isPrefixOf f && !((← instantiateMVars (← inferType e)).isAppOfArity ``Aeneas.Std.Result 1) then return .continue
  let env ← getEnv
  if (← getMatcherInfo? f).isSome then return .continue
  if let some info ← getProjectionFnInfo? f then
    let args := e.getAppArgs
    unless info.numParams < args.size do return .continue
    let s ← withDefault <| whnf args[info.numParams]!
    let some c := s.getAppFn.constName? | return .continue
    let some (.ctorInfo c) := env.find? c | return .continue
    let field := s.getArg! (c.numParams + info.i)
    let expr := (mkAppN field (args.extract (info.numParams+1) args.size)).headBeta
    return .visit { expr, proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e expr)) }
  let some eqn ← if f == ``alloc.vec.into_iter.IteratorIntoIter.next then pure (some ``next_ok) else getUnfoldEqnFor? f (nonRec := true) | return .continue
  let r ← mkConstWithFreshMVarLevels eqn
  let (xs, _, type) ← forallMetaTelescope (← inferType r)
  let some (_, lhs, rhs) := type.eq? | return .continue
  let extra := e.getAppNumArgs - lhs.getAppNumArgs
  unless ← withDefault <| isDefEq lhs (e.stripArgsN extra) do return .continue
  let rest := e.getAppArgs.extract (e.getAppNumArgs - extra) e.getAppNumArgs
  let mut proof := mkAppN r xs
  for x in rest do proof ← mkCongrFun proof x
  let expr := (mkAppN (← instantiateMVars rhs) rest).headBeta
  return .visit { expr, proof? := some (← instantiateMVars proof) }

theorem round {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : x = y) :
    loop body x = (body y >>= fun r => match r with | .cont y => loop body y | .done z => ok z) := h ▸ WasmRun.unroll body x

open Lean Meta Simp in
/-- One round of a loop from a state in its simplest form. The body is only simplified for that state. -/
def rounds (e : Expr) : SimpM Step := do
  let e ← instantiateMVars e
  let_expr loop α β body x := e | return .continue
  let r ← Simp.simp x
  let proof := mkApp6 (mkConst ``round) α β body x r.expr (← mkExpectedTypeHint (← r.getProof) (← mkEq x r.expr))
  let some (_, _, rhs) := (← inferType proof).eq? | return .continue
  return .visit { expr := (← Core.betaReduce rhs), proof? := some proof }

simproc_decl turn (loop _ _) := rounds

theorem apart {α β γ : Type} {f : α → β → Result γ} {p : α × β} {a : α} {b : β} (h : p = (a, b)) : uncurry f p = f a b := by rw [h]; rfl

open Lean Meta Simp in
/-- What takes a pair apart waits for it too. -/
def pairs (e : Expr) : SimpM Step := do
  let e ← instantiateMVars e
  let_expr uncurry α β γ f p := e | return .continue
  let r ← Simp.simp p
  let_expr Prod.mk _ _ a b := r.expr | return .done { expr := e }
  let_expr Aeneas.Std.Result γ := γ | return .continue
  let proof := mkAppN (mkConst ``apart) #[α, β, γ, f, p, a, b, ← mkExpectedTypeHint (← r.getProof) (← mkEq p r.expr)]
  return .visit { expr := f.beta #[a, b], proof? := some proof }

simproc_decl pair (uncurry _ _) := pairs

open Lean Meta Simp in
/-- A choice that is still open: its branches are left alone, as they can hold a loop. -/
def waits (e : Expr) : SimpM Step := do
  let some f := e.getAppFn.constName? | return .continue
  if f == ``ite || f == ``dite then
    if e.getAppNumArgs < 5 then return .continue
    let r ← Simp.simp e.getAppArgs[1]!
    if r.expr.isTrue || r.expr.isFalse then return .continue
    return .done { expr := e }
  let some info ← getMatcherInfo? f | return .continue
  if e.getAppNumArgs < info.arity then return .continue
  if let some r ← simpMatchDiscrs? info e then return .visit r
  match ← simpMatchCore f e with
  | .continue _ => return .done { expr := e }
  | r => return r

simproc_decl wait (_) := waits
simproc_decl opens (_) := opened

variable {a b : Nat} {ty : UScalarTy}

abbrev num (ty : UScalarTy) (a : Nat) (h : a < 2^ty.numBits) : UScalar ty := UScalar.ofNatCore a h

theorem same_num {ha hb} : (num ty a ha = num ty b hb) = (a = b) := by
  apply propext
  constructor
  · intro h
    have := congrArg UScalar.val h
    simpa [UScalar.ofNatCore_val_eq] using this
  · rintro rfl; rfl

theorem less_num {ha hb} : (num ty a ha < num ty b hb) = (a < b) := by
  apply propext
  rw [UScalar.lt_equiv, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]

theorem le_num {ha hb} : (num ty a ha ≤ num ty b hb) = (a ≤ b) := by
  apply propext
  rw [UScalar.le_equiv, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]

theorem below_two {n : Nat} (h : n ≤ 4294967295) : n < 2^UScalarTy.Usize.numBits := by
  have : (2:Nat)^32 ≤ 2^UScalarTy.Usize.numBits := by
    have := Std.UScalarTy.Usize.numBits
    apply Nat.pow_le_pow_right (by decide)
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> omega
  omega

theorem fits_max {n : Nat} (h : n ≤ 4294967295) : (n ≤ UScalar.max .Usize) = True := by
  rw [UScalar.max_USize_eq]; exact eq_true (by scalar_tac)
theorem lt_max {n : Nat} (h : n < 4294967295) : (n < UScalar.max .Usize) = True := by
  rw [UScalar.max_USize_eq]; exact eq_true (by scalar_tac)
theorem fits_usize {n : Nat} (h : n ≤ 4294967295) : (n ≤ Std.Usize.max) = True := eq_true (by scalar_tac)

theorem fits {n : Nat} (h : n ≤ 4294967295) : n ≤ Std.Usize.max := by scalar_tac

theorem sum {ha hb} (h : a+b ≤ 4294967295) : (num .Usize a ha + num .Usize b hb : Result Std.Usize) = ok (num .Usize (a+b) (below_two h)) ∧
    Std.Usize.wrapping_add (num .Usize a ha) (num .Usize b hb) = num .Usize (a+b) (below_two h) := by
  obtain ⟨w, run, wrapped, is⟩ := Straight.plusSize (num .Usize a ha) (num .Usize b hb) (by
    rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]; exact fits h)
  have : w = num .Usize (a+b) (below_two h) := UScalar.eq_of_val_eq (by
    rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq])
  exact ⟨by rw [run, this], by rw [wrapped, this]⟩

theorem difference {ha hb} (h : b ≤ a) : (num .Usize a ha - num .Usize b hb : Result Std.Usize) = ok (num .Usize (a-b) (by omega)) ∧
    Std.Usize.wrapping_sub (num .Usize a ha) (num .Usize b hb) = num .Usize (a-b) (by omega) := by
  obtain ⟨w, run, wrapped, is⟩ := Straight.minusSize (num .Usize a ha) (num .Usize b hb) (by
    rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]; exact h)
  have : w = num .Usize (a-b) (by omega) := UScalar.eq_of_val_eq (by
    rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq])
  exact ⟨by rw [run, this], by rw [wrapped, this]⟩

theorem add {ha hb} (h : a+b ≤ 4294967295) : (num .Usize a ha + num .Usize b hb : Result Std.Usize) = ok (num .Usize (a+b) (below_two h)) := (sum h).1
theorem wrapping_add {ha hb} (h : a+b ≤ 4294967295) : Std.Usize.wrapping_add (num .Usize a ha) (num .Usize b hb) = num .Usize (a+b) (below_two h) := (sum h).2
theorem sub {ha hb} (h : b ≤ a) : (num .Usize a ha - num .Usize b hb : Result Std.Usize) = ok (num .Usize (a-b) (by omega)) := (difference h).1
theorem wrapping_sub {ha hb} (h : b ≤ a) : Std.Usize.wrapping_sub (num .Usize a ha) (num .Usize b hb) = num .Usize (a-b) (by omega) := (difference h).2

theorem saturating_sub {ha hb} : UScalar.saturating_sub (num ty a ha) (num ty b hb) = num ty (a-b) (by omega) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  simp only [UScalar.saturating_sub, UScalar.val]
  have x : (num ty a ha).bv.toNat = a := UScalar.ofNatCore_val_eq ha
  have y : (num ty b hb).bv.toNat = b := UScalar.ofNatCore_val_eq hb
  rw [x, y, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The number in these bytes, the lowest first. -/
def little : List Std.U8 → Nat
  | [] => 0
  | b :: l => b.val + 256 * little l

theorem little_lt : ∀ l : List Std.U8, little l < 2^(8*l.length)
  | [] => by simp [little]
  | b :: l => by
    have := little_lt l
    have : b.val < 256 := b.bv.isLt
    rw [little, List.length_cons, show 8*(l.length+1) = 8*l.length+8 by omega, Nat.pow_add]
    omega

theorem little_bits : ∀ l : List Std.U8, (BitVec.fromLEBytes (l.map U8.bv)).toNat = little l
  | [] => rfl
  | b :: l => by
    have ih := little_bits l
    have lt := little_lt l
    have small : b.val < 2^8 := b.bv.isLt
    have all := little_lt (b :: l)
    rw [little, List.length_cons] at all
    have p : 2^(8*(l.length+1)) = 2^(8*l.length)*256 := by rw [show 8*(l.length+1) = 8*l.length+8 by omega, Nat.pow_add]
    show (BitVec.setWidth (8 * (b.bv :: l.map U8.bv).length) b.bv ||| ((BitVec.fromLEBytes (l.map U8.bv)).setWidth (8 * (b.bv :: l.map U8.bv).length) <<< 8)).toNat = _
    have one : b.bv.toNat = b.val := rfl
    simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, ih, one, List.length_cons, List.length_map]
    rw [Nat.mod_eq_of_lt (a := b.val) (by omega), Nat.mod_eq_of_lt (a := little l) (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq, little]
    omega

theorem word (a : Array Std.U8 8#usize) : core.num.U64.from_le_bytes a = num .U64 (little a.val) (by
    have := little_lt a.val
    have len : a.val.length = 8 := by simp
    rwa [len] at this) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq, ← little_bits]
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast]

theorem slice_clone {α : Type} {s : Slice α} {clone : α → Result α} (h : ∀ x, clone x = ok x) : Slice.clone clone s = ok s := by
  obtain ⟨a, run, rfl⟩ := Straight.result (Slice.clone_spec (clone := clone) (s := s) fun x _ => h x)
  exact run

theorem slice_next {α : Type} {l : List α} {h : l.length ≤ Std.Usize.max} {n : Nat} : core.slice.iter.IteratorSliceIter.next ⟨.from l h, n⟩ =
    match l[n]? with
      | some x => ok (some x, ⟨.from l h, n+1⟩)
      | none => ok (none, ⟨.from l h, n⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases lt : n < l.length
  · have : (Slice.from l h)[n]'(by simpa using lt) = l[n] := by
      show (Slice.from l h).val[n]'(by simpa using lt) = _
      simp [Slice.from_val]
    simp [lt]
    exact this
  · simp [lt]

theorem wrapping_add' {ha hb} (h : a+b ≤ 4294967295) : UScalar.wrapping_add (num .Usize a ha) (num .Usize b hb) = num .Usize (a+b) (below_two h) := (sum h).2
theorem wrapping_sub' {ha hb} (h : b ≤ a) : UScalar.wrapping_sub (num .Usize a ha) (num .Usize b hb) = num .Usize (a-b) (by omega) := (difference h).2

theorem fill {α : Type} {inst : core.clone.Clone α} {s : Slice α} {v : α} (h : inst.clone v = ok v) :
    core.slice.Slice.fill inst s v = ok (.from (List.replicate s.val.length v) (by rw [List.length_replicate]; exact s.property)) := by
  unfold core.slice.Slice.fill
  have all : ∀ l : List α, List.mapM_with_length (fun _ => inst.clone v) l = ok ⟨List.replicate l.length v, List.length_replicate⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.mapM_with_length, ih, bind_tc_ok]
      dsimp only
      rw [h, bind_tc_ok]
      rfl
  rw [all, bind_tc_ok]

theorem vec_new {α : Type} : alloc.vec.Vec.new α = ⟨.from [] (Nat.zero_le _)⟩ := rfl

theorem fits_u32 {n : Nat} (h : n ≤ 4294967295) : (n ≤ Std.U32.max) = True := eq_true (by scalar_tac)

theorem cast {to_ : UScalarTy} {ha} (h : a < 2^to_.numBits) : UScalar.cast to_ (num ty a ha) = num to_ a h := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt h]

theorem cast_size {ha} (h : a ≤ 4294967295) : UScalar.cast .Usize (num ty a ha) = num .Usize a (below_two h) := cast _
theorem cast_word {ha} (h : a ≤ 4294967295) : UScalar.cast .U64 (num ty a ha) = num .U64 a (by show _ < 2^64; omega) := cast _
theorem cast_half {ha} (h : a ≤ 4294967295) : UScalar.cast .U32 (num ty a ha) = num .U32 a (by show _ < 2^32; omega) := cast _

theorem compare_less (h : a < b) : compare a b = .lt := Nat.compare_eq_lt.mpr h
theorem compare_more (h : b < a) : compare a b = .gt := Nat.compare_eq_gt.mpr h

/-- What `forward` uses in every program. -/
macro "forward" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [↓next, ↓next', ↓pair, ↓wait, ↓turn, opens, pure_ok, fits_max, lt_max, fits_usize, slice_clone, compare_less, compare_more, alloc.vec.Vec.deref_mut, cast_size, cast_word, cast_half, Slice.set, Slice.setAtNat, vec_new, alloc.vec.Vec.with_capacity, fits_u32, RunForward.fill, vec_val, slice_next, wrapping_add', wrapping_sub', core.num.Usize.wrapping_add, core.num.Usize.wrapping_sub, alloc.vec.Vec.deref, alloc.vec.Vec.from, WasmRun.unroll, bind_ok, lift, RunForward.add, RunForward.wrapping_add, RunForward.sub, RunForward.wrapping_sub, RunForward.saturating_sub, same_num, less_num, le_num,
    Slice.from_val, Slice.len, Usize.ofNatCore, U32.ofNatCore, U64.ofNatCore, core.num.Usize.saturating_sub, word, little,
    - Std.Usize.wrapping_sub_val_eq, - Std.Usize.wrapping_add_val_eq, - UScalar.wrapping_add_val_eq, - UScalar.wrapping_sub_val_eq,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.array.Array.index_mut, Array.to_slice, Array.from_slice,
    core.slice.Slice.copy_from_slice, Slice.drop, Array.repeat, Slice.index_usize, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.Slice.index, List.setSlice!, UScalar.ofNatCore_val_eq, $ls,*])

end RunForward
