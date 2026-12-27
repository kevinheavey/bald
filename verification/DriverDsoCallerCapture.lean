import DriverDsoCaller
import DriverDsoCallerExtract

/-! Connect raw execution on the measured dump with the unfiltered
entry_by_name observations. This is a local preservation result at the
FileSeed boundary, not a statement that a DSO is selected by the linker.
The record continuation must use the same captured context and initial
seed. It receives a key, ordinal and optional symbol, not the key position. -/
namespace DriverDsoCaller
open Relr.Dynamic.Rust

def budget (s : Snapshot) := 5 + (10 + (6 * s.keyCount + 4))

/-- A bound from the input alone: no need to know how many keys matched. -/
theorem sufficient (i : Invocation) (s : Snapshot) : fuel i s ≤ budget s := by
  have h : (orderedHits s).length ≤ s.keyCount := by
    unfold orderedHits successes
    exact Nat.le_trans (List.length_filterMap_le ..) (by simp)
  unfold fuel first toLoop budget
  split <;> split <;> omega

/-- Production observations on either scheduling decision. The code
checks include the actual captured locations and the mode of the arithmetic.
`Mir.measured` also supplies raw execution equality for the three closures
at arbitrary machine states and step counts. -/
theorem captured {checks : Bool} {src : String} (ok : Mir.project checks src = true)
    (i : Invocation) (s : Snapshot) (positive : 0 < s.keyCount)
    (size : s.keyCount ≤ 2^63 - 1) (cut : LengthCut s) :
    (stopped (Mir.raw (machine checks i s) src (budget s) {})).map State.calls =
      some ((orderedHits s).map (arguments s)) := by
  rw [(Mir.measured ok _ _ _).1]
  have eq := collect_dso_definitions checks i s positive size cut
  unfold run at eq
  cases hp : steps (machine checks i s) Mir.caller (fuel i s) (.pending 0 {}) with
  | stopped v => rw [stable hp (sufficient i s)]; rwa [hp] at eq
  | _ => simp [hp, stopped] at eq

theorem captured_bypass {checks : Bool} {src : String} (ok : Mir.project checks src = true)
    (i : Invocation) (s : Snapshot) (hz : s.keyCount = 0) :
    Mir.raw (machine checks i s) src (first i) {} =
    .pending 24 {ordered := i.lld && !i.refsEmpty} := by
  rw [(Mir.measured ok _ _ _).1]
  exact bypass checks i s hz

/-- Feed the exact calls to any deterministic interpretation of the
captured record closure (including order-sensitive seed updates). -/
theorem seed {checks : Bool} {src : String} (ok : Mir.project checks src = true)
    (i : Invocation) (s : Snapshot) (positive : 0 < s.keyCount)
    (size : s.keyCount ≤ 2^63 - 1) (cut : LengthCut s)
    {α : Type} (record : α → EntryRef → Key → Option Nat → α) (initial : α) :
    let applyCall := fun x (c : Call) => record x c.hit.target c.hit.key c.symbol
    ((stopped (Mir.raw (machine checks i s) src (budget s) {})).map State.calls).map
      (fun calls => calls.foldl applyCall initial) =
      some ((orderedHits s).foldl
        (fun x h => record x h.target h.key (s.record h.index)) initial) := by
  rw [captured ok i s positive size cut]
  simp [List.foldl_map, arguments]

/-- Both policies collect the same successful entries on the same snapshot.
Only the scheduler inputs may differ. The record effect also needs identical
closure captures, as in `seed`. -/
theorem same_snapshot {checks : Bool} {src : String} (ok : Mir.project checks src = true)
    (i : Invocation) (workers : Nat) (s : Snapshot) (positive : 0 < s.keyCount)
    (size : s.keyCount ≤ 2^63 - 1) (cut : LengthCut s) :
    (stopped (Mir.raw (machine checks i s) src (budget s) {})).map State.calls =
    (stopped (Mir.raw (machine checks {i with threads := workers} s) src (budget s) {})).map
      State.calls := by
  rw [captured ok i s positive size cut, captured ok _ s positive size cut]

#print axioms same_snapshot
#print axioms captured
#print axioms captured_bypass
#print axioms seed
end DriverDsoCaller
