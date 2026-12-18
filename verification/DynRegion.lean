import DynRust
import DynHeadersFinal

/-! Straight-line operations and normal MIR edges in RegionChecks::place.
The replay decodes each block of a newly compiled body in Lean. -/
namespace Relr.Dynamic.Region
open Rust
inductive Op where
  | args | start | nop | disc | reject | endRange | range | contains | outsideEnd | cursor | zero | endAddr | higher | store | tbmax | storeTb | check | ok
  deriving Repr, DecidableEq

def signature := "fn <impl at crates/bald-layout-script-regions/src/checks.rs:6:1: 6:18>::place(_1: &mut RegionChecks, _2: &mut Region, _3: usize, _4: &[u8], _5: (u64, u64), _6: (bool, bool, bool)) -> Result<(), anyhow::Error>"

def dictionary : Dictionary Op := [
  (["_7 = copy (_5.0: u64)",
    "_8 = copy (_5.1: u64)",
    "_9 = copy (_6.0: bool)",
    "_10 = copy (_6.1: bool)",
    "_11 = copy (_6.2: bool)"],.args),
  (["_14 = &(*_2)",
    "_13 = check_start(move _14, copy _7, copy _4) -> return"],.start),
  (["_12 = <Result<(), anyhow::Error> as Try>::branch(move _13) -> return"],.nop),
  (["_15 = discriminant(_12)"],.disc),
  ([],.nop),
  (["_16 = move ((_12 as Break).0: std::result::Result<!, anyhow::Error>)",
    "_0 = <Result<(), anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _16) -> return"],.reject),
  (["_20 = copy ((*_2).1: u64)",
    "_22 = copy ((*_2).1: u64)",
    "_23 = copy ((*_2).2: u64)",
    "_21 = core::num::<impl u64>::saturating_add(move _22, move _23) -> return"],.endRange),
  (["_19 = std::ops::RangeInclusive::<u64>::new(move _20, move _21) -> return"],.range),
  (["_18 = &_19",
    "_24 = &_7",
    "_17 = std::ops::RangeInclusive::<u64>::contains::<u64>(move _18, copy _24) -> return"],.contains),
  (["_27 = copy ((*_2).3: u64)",
    "_26 = <u64 as Ord>::max(move _27, copy _7) -> return"],.tbmax),
  (["_25 = core::num::<impl u64>::saturating_add(move _26, copy _8) -> return"],.outsideEnd),
  (["_28 = core::num::<impl u64>::saturating_add(copy _7, copy _8) -> return"],.endAddr),
  (["_29 = copy ((*_2).3: u64)"],.cursor),
  (["_29 = const 0_u64"],.zero),
  (["_25 = <u64 as Ord>::max(move _28, move _29) -> return"],.higher),
  (["((*_2).3: u64) = move _25"],.store),
  (["_31 = copy ((*_2).3: u64)",
    "_30 = <u64 as Ord>::max(move _31, copy _7) -> return"],.tbmax),
  (["((*_2).3: u64) = move _30"],.storeTb),
  (["_33 = &(*_2)",
    "_32 = RegionChecks::check(copy _1, move _33, copy _3, copy _4) -> return"],.check),
  (["_0 = Result::<(), anyhow::Error>::Ok(const ())"],.ok)]

def program : Code Op := [
  ⟨.args,.branch 11 [(0,1)] 6⟩, ⟨.start,.next 2⟩, ⟨.nop,.next 3⟩,
  ⟨.disc,.branch 15 [(0,6),(1,5)] 4⟩, ⟨.nop,.trap⟩, ⟨.reject,.next 25⟩,
  ⟨.nop,.branch 9 [(0,20)] 7⟩, ⟨.endRange,.next 8⟩, ⟨.range,.next 9⟩,
  ⟨.contains,.next 10⟩, ⟨.nop,.branch 11 [(0,14)] 11⟩, ⟨.nop,.branch 17 [(0,12)] 14⟩,
  ⟨.tbmax,.next 13⟩, ⟨.outsideEnd,.next 19⟩, ⟨.endAddr,.next 15⟩,
  ⟨.nop,.branch 10 [(0,17)] 16⟩, ⟨.cursor,.next 18⟩, ⟨.zero,.next 18⟩,
  ⟨.higher,.next 19⟩, ⟨.store,.next 23⟩, ⟨.nop,.branch 11 [(0,21)] 23⟩,
  ⟨.tbmax,.next 22⟩, ⟨.storeTb,.next 23⟩, ⟨.check,.next 24⟩, ⟨.ok,.next 25⟩, ⟨.nop,.done⟩]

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
  rejected : Bool := false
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
    | .reject => {s with rejected := true}
    | .check => {s with exhausted := decide (b.stop < s.cursor)}
    | _ => s)
  read i _ := match i with
    | 9 => some x.advances.toNat
    | 10 => some x.overlay.toNat
    | 11 => some x.lld.toNat
    | 15 => some below.toNat
    | 17 => some inside.toNat
    | _ => none

def observe : Result Locals → Option (Option (Nat × Bool))
  | .stopped s => some (if s.rejected then none else some (s.cursor,s.exhausted))
  | _ => none

def update (x : Visit) (cur : Nat) (below inside : Bool) : Option Nat :=
  if !x.lld && below then none
  else if x.advances then
    some (if x.lld && !inside then sat (max cur x.start + x.size)
          else max (sat (x.start + x.size)) (if x.overlay then cur else 0))
  else if x.lld then some cur else some (max cur x.start)

def move (b : Bank) (cur : Nat) (x : Visit) := update x cur (x.below b) (x.inside b)

set_option maxHeartbeats 2000000 in
theorem transition (x : Visit) (b : Bank) (cur : Nat) (below inside : Bool) :
    observe (steps (machine x b below inside) program 24 (.pending 0 {cursor := cur})) =
      some ((update x cur below inside).map fun n => (n,decide (b.stop < n))) := by
  obtain ⟨_,_,advance,ov,lld⟩ := x
  cases lld <;> cases below <;> cases advance <;> cases ov <;> cases inside <;> rfl

theorem compiled {src : String} (ok : Rust.decode src signature dictionary = some program)
    (b : Bank) (cur : Nat) (x : Visit) :
    observe (execute (machine x b (x.below b) (x.inside b)) dictionary src signature 24 {cursor := cur}) =
      some ((move b cur x).map fun n => (n,decide (b.stop < n))) := by
  rw [Rust.verified _ ok,transition]; rfl

theorem fits {b : Bank} {cur : Nat} {x : Visit} {n : Nat}
    (h : move b cur x = some n) (endOk : x.start+x.size ≤ high)
    (advance : x.advances) (inside : n ≤ b.stop) :
    x.start+x.size ≤ b.stop ∧ (x.lld = false → b.origin ≤ x.start) := by
  unfold move update at h
  split at h
  · contradiction
  · rename_i allowed
    simp only [advance,if_true,Option.some.injEq,sat,Nat.min_eq_right endOk] at h
    constructor
    · split at h <;> omega
    · intro gnu
      simp [Visit.below,gnu] at allowed
      omega

/-- An early overflow stays recorded even if an explicit VMA later
moves the cursor backwards. Defer only suppresses exhaustion errors. -/
def walk (b : Bank) (cur : Nat) (bad : Bool) : List Visit → Option (Nat × Bool)
  | [] => some (cur,bad)
  | x::xs => do
    let n ← move b cur x
    walk b n (bad || decide (b.stop < n)) xs

inductive Trace (b : Bank) : Nat → List Visit → Nat → Prop where
  | nil (n : Nat) : Trace b n [] n
  | step {n k z x xs} : move b n x = some k → k ≤ b.stop → Trace b k xs z → Trace b n (x::xs) z

theorem accepted (b : Bank) (n z : Nat) (bad : Bool) (xs : List Visit) :
    walk b n bad xs = some (z,false) ↔ bad = false ∧ Trace b n xs z := by
  induction xs generalizing n bad with
  | nil =>
    simp only [walk,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,.nil _⟩
    · rintro ⟨rfl,t⟩; cases t; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [walk]
    constructor
    · cases h : move b n x with
      | none => simp
      | some k =>
        intro r
        obtain ⟨p,t⟩ := (ih k _).mp r
        simp at p
        exact ⟨p.1,.step h p.2 t⟩
    · rintro ⟨rfl,t⟩
      cases t with
      | step h le r =>
        rw [h]
        exact (ih _ _).mpr ⟨by simp [le],r⟩

theorem rewind (b : Bank) (n cur : Nat) (xs : List Visit) :
    walk b n true xs ≠ some (cur,false) := fun h => Bool.noConfusion ((accepted ..).mp h).1

end Relr.Dynamic.Region
