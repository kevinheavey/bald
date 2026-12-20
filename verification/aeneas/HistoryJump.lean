import Calls
import HistoryBounds

/-! A forwarded call uses the previously verified site to look up the
old key. Both the instruction end and its signed displacement must fit. -/
open Aeneas Aeneas.Std Result calls
namespace Evidence.Jump

def delta (d : Std.I32) := core.convert.num.FromI64I32.from d

private theorem signedCast {m n : Nat} (h : m = n) (x : BitVec m) :
    (x.cast h).toInt = x.toInt := by subst n; rfl

theorem decode (d : Std.I32) :
    core.num.I32.from_le_bytes (core.num.I32.to_le_bytes d) = d := by
  apply IScalar.eq_of_val_eq
  change ((BitVec.fromLEBytes ((core.num.I32.to_le_bytes d).val.map Std.U8.bv)).cast
    (by simp) : BitVec 32).toInt = _
  rw [signedCast,core.num.I32.to_le_bytes,Array.from_val,List.map_map]
  change (BitVec.fromLEBytes (d.bv.toLEBytes.map id)).toInt = _
  rw [List.map_id,BitVec.fromLEBytes_toLEBytes (by decide),signedCast]
  rfl

theorem sign (d : Std.I32) : (delta d).val = d.val := by
  exact core.convert.num.FromI64I32.from_val_eq d

def width (ibt : Bool) : Std.U64 := if ibt then 9#u64 else 5#u64

def computed (site : Std.U64) (ibt : Bool) (d : Std.I32) : Option Std.U64 :=
  (Std.U64.checked_add site (width ibt)).bind fun x => Std.U64.checked_add_signed x (delta d)

def Points (site : Std.U64) (ibt : Bool) (d : Std.I32) (pc : Std.U64) : Prop :=
  let next := site.val + if ibt then 9 else 5
  next ≤ Std.U64.max ∧ (next : Int) + d.val = (pc.val : Int)

theorem target (site : Std.U64) (ibt : Bool) (d : Std.I32) (pc : Std.U64) :
    computed site ibt d = some pc ↔ Points site ibt d pc := by
  have w : (width ibt).val = if ibt then 9 else 5 := by cases ibt <;> rfl
  unfold computed Points
  rcases add site (width ibt) with ⟨ha,over⟩|⟨n,ha,hn⟩
  · simp [ha,← w,not_le.mpr over]
  rw [ha, Option.bind_some, Std.U64.checked_add_signed,← w,← hn]
  have fits : n.val ≤ Std.U64.max := by scalar_tac
  have valid : pc.val ≤ Std.U64.max := by scalar_tac
  have bound := UScalar.max_UScalarTy_U64_eq
  have spec := UScalar.checked_add_signed_spec n (delta d)
  dsimp only at spec
  cases h : UScalar.checked_add_signed n (delta d) with
  | none =>
    rw [h,sign] at spec
    simp
    omega
  | some z =>
    rw [h,sign] at spec
    obtain ⟨_,_,sum⟩ := spec
    rw [Option.some.injEq, and_iff_right fits]
    constructor
    · rintro rfl
      exact sum.symm
    · intro eq
      exact UScalar.eq_of_val_eq (Int.ofNat_inj.mp (sum.trans eq))

def getName (T : Type) : core.ops.function.FnOnce
    (Std.U64 → Option T) Std.U64 (Option T) where
  call_once f x := ok (f x)

def identity (T : Type) [DecidableEq T] : core.cmp.Eq T where
  partialEqInst := {eq := fun x y => ok (decide (x = y))}

def Named {T : Type} (previous : Std.U64 → Option T)
    (current : Std.U64 → Option (T × Bool)) (old pc : Std.U64) : Prop :=
  ∃ key, previous old = some key ∧ current pc = some (key,true)

abbrev Answer := core.result.Result Std.U64 forward.JumpError

def proposes {T : Type} [DecidableEq T] (site : Std.U64) (ibt : Bool) (d : Std.I32)
    (old : Option Std.U64) (previous : Std.U64 → Option T)
    (current : Std.U64 → Option (T × Bool)) :=
  forward.checked_jump (identity T) (getName T) (getName (T × Bool)) site ibt
    (core.num.I32.to_le_bytes d) old previous current

theorem approved {T : Type} [DecidableEq T] (site : Std.U64) (ibt : Bool) (d : Std.I32)
    (old : Option Std.U64) (previous : Std.U64 → Option T)
    (current : Std.U64 → Option (T × Bool)) :
    proposes site ibt d old previous current ⦃ result =>
      (result = .Err .Overflow ↔ computed site ibt d = none) ∧
      ∀ pc, result = .Ok pc ↔
        Points site ibt d pc ∧ Named previous current (old.getD site) pc ⦄ := by
  have step : (if ibt then ok 9#u64 else ok 5#u64) = ok (width ibt) :=
    by cases ibt <;> rfl
  simp only [proposes,forward.checked_jump,step,bind_ok,lift]
  have follow : ∀ x,
      forward.checked_jump.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once
        (identity T) (getName T) (getName (T × Bool)) (core.num.I32.to_le_bytes d) x =
      ok (Std.U64.checked_add_signed x (delta d)) := by
    intro x
    unfold forward.checked_jump.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once
    rw [decode]
    simp [lift,delta]
  have dest : ∀ v,
      core.option.Option.and_then
        (forward.checked_jump.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64
          (identity T) (getName T) (getName (T × Bool))) v (core.num.I32.to_le_bytes d) =
        ok (v.bind fun x => Std.U64.checked_add_signed x (delta d)) := by
    rintro (_|x)
    · rfl
    · exact follow x
  simp only [dest, ← target, ← computed.eq_def]
  cases h : computed site ibt d with
  | none =>
    simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some z =>
    have prior : core.option.Option.unwrap_or old site = old.getD site := by cases old <;> rfl
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      prior,getName]
    cases hp : previous (old.getD site) with
    | none => simp [Named,hp]
    | some key =>
      cases hc : current z with
      | none => simp [Named,hp,hc]
      | some pair =>
        rcases pair with ⟨after,_|_⟩
        · simp [Named,hp,hc]
        · simp [Named,hp,core.cmp.impls.PartialEqShared.eq,identity]
          split <;> simp_all [eq_comm]

#print axioms target
#print axioms approved
end Evidence.Jump
