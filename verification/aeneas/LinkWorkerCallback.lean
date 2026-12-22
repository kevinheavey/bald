import LinkWorkerSlices

/-! A successful serial callback supplies the observations used
for each ID. A swept slot is skipped before the callback and has
no output record. Both paths use the same checked record position. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Worker
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Callback (G V R : Type) := Nat → G → V → Result (Row G V R)

def marked (c : Config) (swept : List Std.U64) (i : Nat) : Bool :=
  swept[i/c.bits]?.any fun word => word.val &&& (1 <<< (i%c.bits)) != 0

theorem marked_iff (requested : Std.Usize) (swept : List Std.U64) (i : Nat) :
    marked (config requested) swept i ↔
      ∃ word, swept[i/64]? = some word ∧ word.val.testBit (i%64) := by
  have test (word : Std.U64) : (word.val &&& (1 <<< (i%64)) != 0) = word.val.testBit (i%64) := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow]
    cases word.val.testBit (i%64) <;> simp
  simp only [marked,config,Option.any_eq_true,test]

variable {G V R : Type} {c : Config} {swept : List Std.U64} {f : Callback G V R}
    {before after : Columns G V R} {x : Iteration}

def skip (w : Nat) (s : Columns G V R) (x : Iteration) : Columns G V R :=
  { s with records := s.records.set (boundary w s.records.length x.chunk + x.offset) none }

def visit (c : Config) (swept : List Std.U64) (f : Callback G V R)
    (s : Columns G V R) (x : Iteration) : Result (Columns G V R) := do
  let i := x.id c.width
  if i > Std.Usize.max then fail .integerOverflow
  else if marked c swept i then ok (skip c.width s x)
  else
    match (block c.width x.chunk s.globals)[x.offset]?, (block c.width x.chunk s.values)[x.offset]? with
    | some g,some v =>
      let output ← f i g v
      ok (commit c.width s x output)
    | _,_ => fail .arrayOutOfBounds

structure Serial (c : Config) (swept : List Std.U64) (f : Callback G V R)
    (before after : Columns G V R) : Prop where
  fits : before.globals.length ≤ Std.Usize.max
  outside : ∀ i, before.globals.length ≤ i → after.get i = before.get i
  row : ∀ i, i < before.globals.length → ∃ g v old,
    before.get i = (some g,some v,some old) ∧
      if marked c swept i then after.get i = (some g,some v,some none)
      else ∃ a, f i g v = ok a ∧ after.get i = a.words

theorem skipped {w : Nat} (s : Columns G V R) (records : x.id w < s.records.length)
    (fits : x.id w ≤ Std.Usize.max) :
    Effect Columns.get s (skip w s x) (x.id w)
      (s.globals[x.id w]?,s.values[x.id w]?,some none) := by
  have start : boundary w s.records.length x.chunk + x.offset = x.id w := by
    unfold Iteration.id base at records fits ⊢
    unfold boundary
    omega
  constructor
  · simp only [skip,Columns.get,start,List.getElem?_set_self records]
  · intro j ne
    simp only [skip,Columns.get,start,List.getElem?_set_ne (Ne.symm ne)]

theorem Serial.independent (serial : Serial c swept f before after) :
    Independent (Iteration.id c.width) Columns.get (visit c swept f) before after.get
      (tasks c.width before.globals.length) := by
  intro x mem s cell
  obtain ⟨_,within,inside⟩ := task mem
  have room := Nat.le_trans inside.le serial.fits
  obtain ⟨g,v,old,original,step⟩ := serial.row _ inside
  have hit := cell.trans original
  simp only [Columns.get,Prod.mk.injEq] at hit
  obtain ⟨global,value,record⟩ := hit
  have atRecord := (List.getElem?_eq_some_iff.mp record).choose
  simp only [visit,ite_eq_right (Nat.not_lt.mpr room)]
  split at step
  · rename_i yes
    refine ⟨skip c.width s x,by rw [ite_eq_left yes],?_⟩
    rw [step,← global,← value]
    exact skipped s atRecord room
  · rename_i no
    obtain ⟨a,call,expected⟩ := step
    refine ⟨commit c.width s x a,?_,?_⟩
    · rw [ite_eq_right no,local_read _ within,local_read _ within,global,value]
      simp only [call,bind_ok]
    · rw [expected]
      exact committed s a within (List.getElem?_eq_some_iff.mp global).choose
        (List.getElem?_eq_some_iff.mp value).choose atRecord room

theorem Serial.collected (serial : Serial c swept f before after) (positive : 0 < c.width)
    {schedule : List Iteration} (order : schedule.Perm (tasks c.width before.globals.length)) :
    run (visit c swept f) schedule before = ok after := by
  have unique : ((tasks c.width before.globals.length).map (Iteration.id c.width)).Nodup := by
    rw [coverage positive]
    exact List.nodup_range
  obtain ⟨last,run,read⟩ := serial.independent.execute unique order
  have eq : last = after := by
    apply same_columns
    intro i
    rw [read,coverage positive]
    by_cases h : i < before.globals.length
    · exact ite_eq_left (List.mem_range.mpr h)
    · rw [ite_eq_right (mt List.mem_range.mp h),serial.outside i (Nat.le_of_not_gt h)]
  rw [run,eq]

end LinkReference.Worker
