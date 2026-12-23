import DynRust
import DynHeadersFinal

/-! Straight-line operations and normal MIR edges in RegionChecks::place.
The replay decodes each block of a newly compiled body in Lean. -/
namespace Relr.Dynamic.Region
open Rust
inductive Op where
  | args | start | nop | message (part : Nat) | report
  | endRange | range | contains | outsideEnd | cursor | zero | endAddr | higher
  | store | tbmax | storeTb | check | ok
  deriving Repr, DecidableEq

def signature := "fn <impl at crates/bald-layout-script-regions/src/lib.rs:13:1: 13:18>::place(_1: &mut RegionChecks, _2: &mut Region, _3: usize, _4: &[u8], _5: (u64, u64), _6: (bool, bool, bool)) -> Result<(), anyhow::Error>"

-- Keep the formatting blocks distinct even though they leave the cursor
-- untouched. Only the Vec::push after them records the failure.
def dictionary : Dictionary Op := [
  (["_7 = copy (_5.0: u64)",
    "_8 = copy (_5.1: u64)",
    "_9 = copy (_6.0: bool)",
    "_10 = copy (_6.1: bool)",
    "_11 = copy (_6.2: bool)"],.args),
  (["_13 = copy ((*_2).1: u64)",
    "_12 = Lt(copy _7, move _13)"],.start),
  (["_14 = String::from_utf8_lossy(copy _4) -> return"],.message 0),
  (["_19 = &((*_2).0: bald_script_name::Name)",
    "_20 = &_7",
    "_21 = &_14",
    "_18 = (move _19, move _20, move _21)",
    "_48 = no_retag copy (_18.1: &u64)",
    "_23 = core::fmt::rt::Argument::<'_>::new_lower_hex::<u64>(copy _48) -> return"],.message 1),
  (["_49 = no_retag copy (_18.2: &std::borrow::Cow<'_, str>)",
    "_24 = core::fmt::rt::Argument::<'_>::new_display::<Cow<'_, str>>(copy _49) -> return"],.message 2),
  (["_50 = no_retag copy (_18.0: &bald_script_name::Name)",
    "_25 = core::fmt::rt::Argument::<'_>::new_display::<bald_script_name::Name>(copy _50) -> return"],.message 3),
  (["_22 = [move _23, move _24, move _25]",
    "_26 = const b\"\\x08address \\xc1 \\x00\\x80`\\r of section `\\xc0\\x18\\' is not within region `\\xc0\\x01\\'\\x00\"",
    "_27 = &_22",
    "_17 = Arguments::<'_>::new::<58, 3>(move _26, copy _27) -> return"],.message 4),
  (["_16 = format(move _17) -> return"],.message 5),
  (["_15 = must_use::<String>(move _16) -> return"],.message 6),
  (["_29 = &mut ((*_1).1: std::vec::Vec<(usize, std::string::String)>)",
    "_30 = (copy _3, copy _15)",
    "_28 = Vec::<(usize, String)>::push(move _29, move _30) -> return"],.report),
  (["drop(_14) -> return"],.message 7),
  ([],.nop),
  (["_34 = copy ((*_2).1: u64)",
    "_36 = copy ((*_2).1: u64)",
    "_37 = copy ((*_2).2: u64)",
    "_35 = core::num::<impl u64>::saturating_add(move _36, move _37) -> return"],.endRange),
  (["_33 = std::ops::RangeInclusive::<u64>::new(move _34, move _35) -> return"],.range),
  (["_32 = &_33",
    "_38 = &_7",
    "_31 = std::ops::RangeInclusive::<u64>::contains::<u64>(move _32, copy _38) -> return"],.contains),
  (["_41 = copy ((*_2).3: u64)",
    "_40 = <u64 as Ord>::max(move _41, copy _7) -> return"],.tbmax),
  (["_39 = core::num::<impl u64>::saturating_add(move _40, copy _8) -> return"],.outsideEnd),
  (["_42 = core::num::<impl u64>::saturating_add(copy _7, copy _8) -> return"],.endAddr),
  (["_43 = copy ((*_2).3: u64)"],.cursor),
  (["_43 = const 0_u64"],.zero),
  (["_39 = <u64 as Ord>::max(move _42, move _43) -> return"],.higher),
  (["((*_2).3: u64) = move _39"],.store),
  (["_45 = copy ((*_2).3: u64)",
    "_44 = <u64 as Ord>::max(move _45, copy _7) -> return"],.tbmax),
  (["((*_2).3: u64) = move _44"],.storeTb),
  (["_47 = &(*_2)",
    "_46 = RegionChecks::check(copy _1, move _47, copy _3, copy _4) -> return"],.check),
  (["_0 = Result::<(), anyhow::Error>::Ok(const ())"],.ok)]

def program : Code Op := [
  ⟨.args,.branch 11 [(0,1)] 11⟩, ⟨.start,.branch 12 [(0,11)] 2⟩, ⟨.message 0,.next 3⟩,
  ⟨.message 1,.next 4⟩, ⟨.message 2,.next 5⟩, ⟨.message 3,.next 6⟩,
  ⟨.message 4,.next 7⟩, ⟨.message 5,.next 8⟩, ⟨.message 6,.next 9⟩,
  ⟨.report,.next 10⟩, ⟨.message 7,.next 11⟩, ⟨.nop,.branch 9 [(0,25)] 12⟩,
  ⟨.endRange,.next 13⟩, ⟨.range,.next 14⟩, ⟨.contains,.next 15⟩,
  ⟨.nop,.branch 11 [(0,19)] 16⟩, ⟨.nop,.branch 31 [(0,17)] 19⟩, ⟨.tbmax,.next 18⟩,
  ⟨.outsideEnd,.next 24⟩, ⟨.endAddr,.next 20⟩, ⟨.nop,.branch 10 [(0,22)] 21⟩,
  ⟨.cursor,.next 23⟩, ⟨.zero,.next 23⟩, ⟨.higher,.next 24⟩,
  ⟨.store,.next 28⟩, ⟨.nop,.branch 11 [(0,26)] 28⟩, ⟨.tbmax,.next 27⟩,
  ⟨.storeTb,.next 28⟩, ⟨.check,.next 29⟩, ⟨.ok,.done⟩,
  ⟨.nop,.trap⟩, ⟨.nop,.trap⟩]

def high := 2^64-1
def sat (v : Nat) := min high v

structure Bank where
  origin : Nat
  length : Nat
  deriving Repr, DecidableEq

def Bank.stop (b : Bank) := b.origin + b.length

structure Visit where
  start : Nat
  size : Nat
  advances : Bool
  overlay : Bool
  lld : Bool
  deriving Repr, DecidableEq

def Visit.below (x : Visit) (b : Bank) := decide (x.start < b.origin)
def Visit.inside (x : Visit) (b : Bank) :=
  decide (b.origin ≤ x.start ∧ x.start ≤ sat b.stop)

structure Locals where
  temp : Nat := 0
  floor : Nat := 0
  cursor : Nat := 0
  reported : Bool := false
  exhausted : Bool := false

/-- The range and start comparisons are parameters here. The next theorem
instantiates them with the actual inclusive range and address comparisons. -/
def machine (x : Visit) (b : Bank) (below inside : Bool) : Machine Op Locals where
  apply op s := some (match op with
    | .cursor => {s with floor := s.cursor}
    | .zero => {s with floor := 0}
    | .outsideEnd => {s with temp := sat (s.temp + x.size)}
    | .endAddr => {s with temp := sat (x.start + x.size)}
    | .higher => {s with temp := max s.temp s.floor}
    | .tbmax => {s with temp := max s.cursor x.start}
    | .store | .storeTb => {s with cursor := s.temp}
    | .report => {s with reported := true}
    | .check => {s with exhausted := decide (b.stop < s.cursor)}
    | _ => s)
  read i _ := match i with
    | 9 => some x.advances.toNat
    | 10 => some x.overlay.toNat
    | 11 => some x.lld.toNat
    | 12 => some below.toNat
    | 31 => some inside.toNat
    | _ => none

def observe : Result Locals → Option (Nat × Bool)
  | .stopped s => some (s.cursor,s.reported || s.exhausted)
  | _ => none

def nextCursor (x : Visit) (cur : Nat) (inside : Bool) : Nat :=
  if x.advances then
    if x.lld && !inside then sat (max cur x.start + x.size)
    else max (sat (x.start + x.size)) (if x.overlay then cur else 0)
  else if x.lld then cur else max cur x.start

/-- A provisional GNU start below the origin records a diagnostic. The
cursor still advances, and the updated cursor is checked for exhaustion. -/
def outcome (x : Visit) (b : Bank) (cur : Nat) (below inside : Bool) : Nat × Bool :=
  let n := nextCursor x cur inside
  (n, (!x.lld && below) || decide (b.stop < n))

def place (b : Bank) (cur : Nat) (x : Visit) := outcome x b cur (x.below b) (x.inside b)

/-- From block 11, even the longest advancing path stops within 13 steps.
The incoming diagnostic bit is independent of the cursor update. -/
private theorem suffix (x : Visit) (b : Bank) (cur : Nat) (below inside reported : Bool)
    (extra : Nat) :
    let n := nextCursor x cur inside
    observe (steps (machine x b below inside) program (13+extra)
      (.pending 11 {cursor := cur,reported := reported})) =
      some (n,reported || decide (b.stop < n)) := by
  have done :
      let n := nextCursor x cur inside
      observe (steps (machine x b below inside) program 13
        (.pending 11 {cursor := cur,reported := reported})) =
        some (n,reported || decide (b.stop < n)) := by
    obtain ⟨_,_,advance,ov,lld⟩ := x
    cases advance
    · cases lld <;> rfl
    · cases lld
      · cases ov <;> rfl
      · cases inside
        · rfl
        · cases ov <;> rfl
  rw [Rust.compose]
  generalize steps _ _ 13 _ = r at done ⊢
  cases r <;> simp only [observe,Rust.finished] at done ⊢ <;> first | contradiction | exact done

theorem transition (x : Visit) (b : Bank) (cur : Nat) (below inside : Bool) :
    observe (steps (machine x b below inside) program 32 (.pending 0 {cursor := cur})) =
      some (outcome x b cur below inside) := by
  obtain ⟨start,size,advance,ov,lld⟩ := x
  cases lld
  · cases below
    · rw [Rust.compose _ _ 2 30]
      exact suffix ⟨start,size,advance,ov,false⟩ b cur false inside false 17
    · rw [Rust.compose _ _ 11 21]
      exact suffix ⟨start,size,advance,ov,false⟩ b cur true inside true 8
  · rw [Rust.compose _ _ 1 31]
    exact suffix ⟨start,size,advance,ov,true⟩ b cur below inside false 18

theorem compiled {src : String} (ok : Rust.decode src signature dictionary = some program)
    (b : Bank) (cur : Nat) (x : Visit) :
    observe (execute (machine x b (x.below b) (x.inside b)) dictionary src signature 32 {cursor := cur}) =
      some (place b cur x) := by
  rw [Rust.verified _ ok,transition]; rfl

theorem clean {b : Bank} {cur : Nat} {x : Visit} {n : Nat} :
    place b cur x = (n,false) ↔ nextCursor x cur (x.inside b) = n ∧
      (x.lld = false → b.origin ≤ x.start) ∧ n ≤ b.stop := by
  simp only [place,outcome,Prod.mk.injEq]
  apply and_congr_right
  intro h
  rw [h]
  cases x.lld <;> simp [Visit.below]

theorem fits {b : Bank} {cur : Nat} {x : Visit} {n : Nat}
    (h : place b cur x = (n,false)) (endOk : x.start+x.size ≤ high) (advance : x.advances) :
    x.start+x.size ≤ b.stop ∧ (x.lld = false → b.origin ≤ x.start) := by
  obtain ⟨rfl,lo,bound⟩ := clean.mp h
  refine ⟨?_,lo⟩
  simp only [nextCursor,advance,ite_true,sat,Nat.min_eq_right endOk] at bound
  split at bound <;> omega

/-- Both kinds of diagnostic remain recorded even across a later rewind.
Only finish decides whether to suppress them for a provisional pass. -/
def walk (b : Bank) (cur : Nat) (bad : Bool) : List Visit → Nat × Bool
  | [] => (cur,bad)
  | x::xs =>
    let (n,err) := place b cur x
    walk b n (bad || err) xs

def finish (defer : Bool) (result : Nat × Bool) : Option Nat :=
  if defer || !result.2 then some result.1 else none

inductive Trace (b : Bank) : Nat → List Visit → Nat → Prop where
  | nil (n : Nat) : Trace b n [] n
  | step {n k z x xs} : nextCursor x n (x.inside b) = k →
      (x.lld = false → b.origin ≤ x.start) → k ≤ b.stop →
      Trace b k xs z → Trace b n (x::xs) z

theorem accepted (b : Bank) (n z : Nat) (bad : Bool) (xs : List Visit) :
    walk b n bad xs = (z,false) ↔ bad = false ∧ Trace b n xs z := by
  induction xs generalizing n bad with
  | nil =>
    simp only [walk,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,.nil _⟩
    · rintro ⟨rfl,t⟩; cases t; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [walk]
    constructor
    · cases h : place b n x with
      | mk k err =>
        intro r
        obtain ⟨p,t⟩ := (ih k _).mp r
        simp at p
        obtain ⟨rfl,rfl⟩ := p
        obtain ⟨move,lo,hi⟩ := clean.mp h
        exact ⟨rfl,.step move lo hi t⟩
    · rintro ⟨rfl,t⟩
      cases t with
      | step move lo hi r =>
        rw [clean.mpr ⟨move,lo,hi⟩]
        exact (ih _ _).mpr ⟨rfl,r⟩

theorem rewind (b : Bank) (n cur : Nat) (xs : List Visit) :
    walk b n true xs ≠ (cur,false) := fun h => Bool.noConfusion ((accepted ..).mp h).1

theorem provisional (b : Bank) (cur : Nat) (bad : Bool) (xs : List Visit) :
    finish true (walk b cur bad xs) =
      some (xs.foldl (fun n x => nextCursor x n (x.inside b)) cur) := by
  induction xs generalizing cur bad with
  | nil => rfl
  | cons x xs ih =>
    rw [walk,List.foldl_cons]
    exact ih _ _

theorem finalPass (b : Bank) (n z : Nat) (xs : List Visit) :
    finish false (walk b n false xs) = some z ↔ Trace b n xs z := by
  have h := accepted b n z false xs
  simp only [true_and, eq_self] at h
  rw [← h]
  cases walk b n false xs with
  | mk cur err => cases err <;> simp [finish]

end Relr.Dynamic.Region
