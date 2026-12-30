import WasmRun
import Lean

/-! What translated code returns for given numbers and lists. `forward` runs it, for the examples in clanker-docs/aeneas.md.

It is `simp` with a few additions. A step whose first part has no value yet is left as it is, together with what follows, and so are the
branches of a choice that is still open. So loops and recursion run one round at a time, and stop where they get stuck. -/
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

theorem split_ok {α : Type} (s : Slice α) : core.slice.Slice.split_first s =
    ok (s.val.head?.map fun x => (x, .from s.val.tail (by rw [List.length_tail]; exact (Nat.sub_le _ _).trans s.property))) := by
  unfold core.slice.Slice.split_first
  split
  · next e => simp [e]
  · next e => simp [e]

/-- What is left as it is. The rest is arithmetic, which the lemmas below do, and `loop`. Only entries with `parallel = true` have the sorts. -/
def keeps : List Lean.Name := [``Aeneas.Std.Result.ok, ``Aeneas.Std.Result.fail, ``Aeneas.Std.Result.vis, ``Aeneas.Std.Result.div, ``Aeneas.Std.bind, ``Bind.bind, ``ite, ``dite, ``loop, ``lift,
  `bald_par.sort.stable, `bald_par.sort.unstable,
  ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``Pure.pure]

open Lean Meta Simp in
/-- Rewrite with this equation, whatever has to be unfolded to see that it is about `e`. -/
def apply (eqn : Name) (e : Expr) : SimpM Step := do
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

open Lean Meta Simp in
/-- Any other function that returns a `Result` is unfolded, and a function that a trait has is looked up. -/
def opened (e : Expr) : SimpM Step := do
  let e ← instantiateMVars e
  let some f := e.getAppFn.constName? | return .continue
  if keeps.contains f then return .continue
  unless (`Aeneas.Std.core.cmp.impls).isPrefixOf f || (← instantiateMVars (← inferType e)).isAppOfArity ``Aeneas.Std.Result 1 do return .continue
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
  let known := if f == ``alloc.vec.into_iter.IteratorIntoIter.next then some ``next_ok else
    if f == ``core.slice.Slice.split_first then some ``split_ok else none
  let some eqn ← known.elim (getUnfoldEqnFor? f (nonRec := true)) (pure ∘ some) | return .continue
  apply eqn e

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

theorem slice_at {α : Type} {l : List α} {h : l.length ≤ Std.Usize.max} {n : Nat} {lt} : (Slice.from l h)[n]'lt = l[n]'(by simpa using lt) := by
  show (Slice.from l h).val[n]'lt = _
  simp [Slice.from_val]

simproc_decl place ((Slice.from _ _)[_]) := RunForward.apply ``slice_at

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
  | .continue _ =>
    -- The equations of a match on numbers want a proof that this one is another. Evaluation needs none.
    let .reduced expr ← withDefault <| reduceMatcher? e | return .done { expr := e }
    return .visit { expr, proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e expr)) }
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

theorem below {n : Nat} (h : n ≤ UScalar.max ty) : n < 2^ty.numBits := by
  have := Nat.one_le_two_pow (n := ty.numBits)
  simp only [UScalar.max] at h
  omega

theorem add {ha hb} (h : a+b ≤ UScalar.max ty) : (num ty a ha + num ty b hb : Result (UScalar ty)) = ok (num ty (a+b) (below h)) := by
  obtain ⟨z, run, is⟩ := Straight.result (UScalar.add_spec (x := num ty a ha) (y := num ty b hb) (by
    rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]; exact h))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]))

theorem times {ha hb} (h : a*b ≤ UScalar.max ty) : (num ty a ha * num ty b hb : Result (UScalar ty)) = ok (num ty (a*b) (below h)) := by
  obtain ⟨z, run, is⟩ := Straight.result (UScalar.mul_spec (x := num ty a ha) (y := num ty b hb) (by
    rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]; exact h))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]))

theorem checked_add {ha hb} (h : a+b ≤ UScalar.max ty) : core.num.checked_add_UScalar (num ty a ha) (num ty b hb) = some (num ty (a+b) (below h)) := by
  have := core.num.checked_add_UScalar_bv_spec (num ty a ha) (num ty b hb)
  rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq] at this
  split at this
  · next z e => rw [e]; exact congrArg some (UScalar.eq_of_val_eq (by rw [this.2.1, UScalar.ofNatCore_val_eq]))
  · omega

theorem checked_sub {ha hb} (h : b ≤ a) : core.num.checked_sub_UScalar (num ty a ha) (num ty b hb) = some (num ty (a-b) (by omega)) := by
  have := core.num.checked_sub_UScalar_bv_spec (num ty a ha) (num ty b hb)
  rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq] at this
  split at this
  · next z e => rw [e]; exact congrArg some (UScalar.eq_of_val_eq (by rw [this.2.1, UScalar.ofNatCore_val_eq]))
  · omega

theorem wrapping_add {ha hb} (h : a+b ≤ 4294967295) : Std.Usize.wrapping_add (num .Usize a ha) (num .Usize b hb) = num .Usize (a+b) (below_two h) := (sum h).2
theorem sub {ha hb} (h : b ≤ a) : (num ty a ha - num ty b hb : Result (UScalar ty)) = ok (num ty (a-b) (by omega)) := by
  obtain ⟨z, run, is, -⟩ := Straight.result (UScalar.sub_spec (x := num ty a ha) (y := num ty b hb) (by
    rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]; exact h))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]))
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

theorem list_clone {α : Type} {clone : α → Result α} (h : ∀ x, clone x = ok x) : ∀ l : List α, List.clone clone l = ok ⟨l, rfl⟩
  | [] => rfl
  | x :: l => by
    have ih := list_clone h l
    unfold List.clone at ih ⊢
    rw [List.mapM_with_length, ih, bind_tc_ok]
    dsimp only
    rw [h, bind_tc_ok]
    rfl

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

theorem cast {to_ : UScalarTy} {ha} (h : a < 2^to_.numBits) : UScalar.cast to_ (num ty a ha) = num to_ a h := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt h]

theorem cast_size {ha} (h : a ≤ 4294967295) : UScalar.cast .Usize (num ty a ha) = num .Usize a (below_two h) := cast _
theorem cast_word {ha} (h : a ≤ 4294967295) : UScalar.cast .U64 (num ty a ha) = num .U64 a (by show _ < 2^64; omega) := cast _
theorem cast_half {ha} (h : a ≤ 4294967295) : UScalar.cast .U32 (num ty a ha) = num .U32 a (by show _ < 2^32; omega) := cast _

theorem shift {i : Std.I32} (h : 0 ≤ i.val ∧ i.val < 32) : (1#usize <<< i : Result Std.Usize) = ok (num .Usize (2^i.val.toNat) (below_two (by
    have : 2^i.val.toNat ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
    omega))) := by
  obtain ⟨m, run, is⟩ := Straight.sizeOne i ⟨h.1, by show i.val.toNat < 32; omega⟩
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq]))

theorem half {i : Std.I32} {ha} (h : 0 ≤ i.val ∧ i.val < 64) : (num .U64 a ha >>> i : Result Std.U64) =
    ok (num .U64 (a / 2^i.val.toNat) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  obtain ⟨m, run, is, -⟩ := Straight.result (UScalar.ShiftRight_IScalar_spec (num .U64 a ha) i h.1 h.2)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.shiftRight_eq_div_pow]))

theorem double {i : Std.I32} {ha} (h : 0 ≤ i.val ∧ i.val < 64) (small : a * 2^i.val.toNat ≤ 18446744073709551615) : (num .U64 a ha <<< i : Result Std.U64) =
    ok (num .U64 (a * 2^i.val.toNat) (Nat.lt_succ_of_le small)) := by
  obtain ⟨m, run, is, -⟩ := Straight.result (UScalar.ShiftLeft_IScalar_spec (num .U64 a ha) i _ h.1 h.2 rfl)
  rw [run]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by rw [show UScalar.size .U64 = 18446744073709551616 by simp [Std.U64.size, Std.U64.numBits]]; exact Nat.lt_succ_of_le small)

theorem signed_half {x : Std.I64} {i : Std.I32} (h : 0 ≤ i.val ∧ i.val < 64) : (x >>> i : Result Std.I64) = ok ⟨x.bv.sshiftRight i.toNat⟩ :=
  Straight.sar x i ⟨h.1, by show i.val.toNat < 64; omega⟩
theorem signed_half' {x : Std.I32} {i : Std.I32} (h : 0 ≤ i.val ∧ i.val < 32) : (x >>> i : Result Std.I32) = ok ⟨x.bv.sshiftRight i.toNat⟩ :=
  Straight.sar x i ⟨h.1, by show i.val.toNat < 32; omega⟩

theorem top : core.num.U64.MAX = num .U64 18446744073709551615 (by decide) := UScalar.eq_of_val_eq (by simp [UScalar.ofNatCore_val_eq, Std.U64.rMax])

theorem add128 {x y : Std.I128} (h : -170141183460469231731687303715884105728 ≤ x.val + y.val ∧ x.val + y.val < 170141183460469231731687303715884105728) : (x + y : Result Std.I128) = ok (Std.I128.wrapping_add x y) := by
  obtain ⟨z, run, is⟩ := Straight.result (IScalar.add_spec (x := x) (y := y) (by simp [Std.I128.min, Std.I128.numBits]; omega) (by simp [Std.I128.max, Std.I128.numBits]; omega))
  rw [run]
  exact congrArg ok (IScalar.eq_of_val_eq (by rw [is, Std.I128.wrapping_add_val_eq, Int.bmod_eq_of_le (by omega) (by omega)]))

theorem sub128 {x y : Std.I128} (h : -170141183460469231731687303715884105728 ≤ x.val - y.val ∧ x.val - y.val < 170141183460469231731687303715884105728) : (x - y : Result Std.I128) = ok (Std.I128.wrapping_sub x y) := by
  obtain ⟨z, run, is⟩ := Straight.result (IScalar.sub_spec (x := x) (y := y) (by simp [Std.I128.min, Std.I128.numBits]; omega) (by simp [Std.I128.max, Std.I128.numBits]; omega))
  rw [run]
  exact congrArg ok (IScalar.eq_of_val_eq (by rw [is, Std.I128.wrapping_sub_val_eq, Int.bmod_eq_of_le (by omega) (by omega)]))

theorem add64 {x y : Std.I64} (h : -9223372036854775808 ≤ x.val + y.val ∧ x.val + y.val < 9223372036854775808) : (x + y : Result Std.I64) = ok (Std.I64.wrapping_add x y) := by
  obtain ⟨z, run, is⟩ := Straight.result (IScalar.add_spec (x := x) (y := y) (by simp [Std.I64.min, Std.I64.numBits]; omega) (by simp [Std.I64.max, Std.I64.numBits]; omega))
  rw [run]
  exact congrArg ok (IScalar.eq_of_val_eq (by rw [is, Std.I64.wrapping_add_val_eq, Int.bmod_eq_of_le (by omega) (by omega)]))

theorem sub64 {x y : Std.I64} (h : -9223372036854775808 ≤ x.val - y.val ∧ x.val - y.val < 9223372036854775808) : (x - y : Result Std.I64) = ok (Std.I64.wrapping_sub x y) := by
  obtain ⟨z, run, is⟩ := Straight.result (IScalar.sub_spec (x := x) (y := y) (by simp [Std.I64.min, Std.I64.numBits]; omega) (by simp [Std.I64.max, Std.I64.numBits]; omega))
  rw [run]
  exact congrArg ok (IScalar.eq_of_val_eq (by rw [is, Std.I64.wrapping_sub_val_eq, Int.bmod_eq_of_le (by omega) (by omega)]))

theorem rest_ {ha hb} (h : b ≠ 0) : (num ty a ha % num ty b hb : Result (UScalar ty)) = ok (num ty (a%b) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)) := by
  obtain ⟨m, run, is⟩ := Straight.result (UScalar.rem_spec (num ty a ha) (y := num ty b hb) (by rw [UScalar.ofNatCore_val_eq]; exact h))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]))

theorem least {n : Nat} (h : n ≤ 4294967295) : min n Std.Usize.max = n := Nat.min_eq_left (fits h)

theorem valued {x : UScalar ty} {n : Nat} (h : x.val = n) (lt : n < 2^ty.numBits) : x = num ty n lt := UScalar.eq_of_val_eq (by rw [h, UScalar.ofNatCore_val_eq])

open Lean Meta Simp in
/-- Arithmetic on numbers of a fixed width, which evaluation does. -/
def fixed (e : Expr) : SimpM Step := do
  let some f := e.getAppFn.constName? | return .continue
  unless [`wrapping_add, `wrapping_sub, `wrapping_mul, `wrapping_shr, `wrapping_shl, `hcast, `cast, `from_le_bytes, `hOr, `hAnd, `hXor].any (f.getString! == ·.toString) ||
    (`Aeneas.Std.core.convert.num).isPrefixOf f do return .continue
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return .continue
  let t ← withDefault <| whnfR (← inferType e)
  let_expr Aeneas.Std.UScalar ty := t | return .continue
  unless [``UScalarTy.U8, ``UScalarTy.U16, ``UScalarTy.U32, ``UScalarTy.U64].any ty.isConstOf do return .continue
  let val ← mkAppM ``UScalar.val #[e]
  let some n ← withDefault <| do (return (← whnf val).rawNatLit?) | return .continue
  let lit := mkNatLit n
  let same ← mkExpectedTypeHint (← mkEqRefl val) (← mkEq val lit)
  let lt ← mkDecideProof (← mkAppM ``LT.lt #[lit, ← mkAppM ``HPow.hPow #[mkNatLit 2, ← mkAppM ``UScalarTy.numBits #[ty]]])
  let proof ← mkAppOptM ``valued #[ty, e, lit, same, lt]
  return .visit { expr := ← mkAppOptM ``num #[ty, lit, lt], proof? := some proof }

simproc_decl words (_) := fixed

theorem compare_less (h : a < b) : compare a b = .lt := Nat.compare_eq_lt.mpr h
theorem compare_more (h : b < a) : compare a b = .gt := Nat.compare_eq_gt.mpr h

theorem hcast_size {ha} (h : a ≤ 4294967295) : UScalar.hcast .I64 (num .Usize a ha) = IScalar.ofIntCore (ty := .I64) a (by simp only [IScalarTy.numBits]; omega) := by
  apply IScalar.eq_of_val_eq
  rw [UScalar.hcast_val_eq, IScalar.ofInt_val_eq, UScalar.ofNatCore_val_eq]
  exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)

/-- Run the program of the goal, as far as its numbers and lists are known. `ls` has the definitions of the example, and equations for calls
whose code isn't there. A program that ends leaves an equation of results, or none. Otherwise the goal shows the step that `forward` can't
do: it needs an equation, here or in the example. -/
macro "forward" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [
    ↓next, ↓next', ↓pair, ↓wait, ↓turn, opens, pure_ok, fits_max, lt_max, fits_usize, slice_clone, place, half, double, times, signed_half,
    signed_half', RunForward.checked_add, RunForward.checked_sub, U64.max_eq, U32.max_eq, Std.Usize.checked_add, Std.Usize.checked_sub,
    Std.U64.checked_add, Std.U64.checked_sub, Std.U32.checked_add, Std.U32.checked_sub, rest_, top, add128, sub128, add64, sub64, least, words, List.findIdx?_cons,
    List.findIdx?_nil, list_clone, shift, compare_less, compare_more, alloc.vec.Vec.deref_mut, cast_size, cast_word, cast_half, hcast_size, Slice.set,
    Slice.setAtNat, vec_new, alloc.vec.Vec.with_capacity, RunForward.fill, vec_val, slice_next, wrapping_add', wrapping_sub',
    core.num.Usize.wrapping_add, core.num.Usize.wrapping_sub, alloc.vec.Vec.deref, alloc.vec.Vec.from, lift, RunForward.add,
    RunForward.wrapping_add, RunForward.sub, RunForward.wrapping_sub, RunForward.saturating_sub, same_num, less_num, le_num, Slice.from_val,
    Slice.len, Usize.ofNatCore, U32.ofNatCore, U64.ofNatCore, core.num.Usize.saturating_sub, word, little, - Std.Usize.wrapping_sub_val_eq,
    - Std.Usize.wrapping_add_val_eq, - UScalar.wrapping_add_val_eq, - UScalar.wrapping_sub_val_eq,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
    core.array.Array.index_mut, Array.to_slice, Array.from_slice, core.slice.Slice.copy_from_slice, Slice.drop, Array.repeat,
    Slice.index_usize, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.Slice.index, List.setSlice!,
    UScalar.ofNatCore_val_eq, $ls,*])

end RunForward
