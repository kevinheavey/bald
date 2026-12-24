import Straight
import LayoutScriptPhdrMembers
import DynPlaceScript

/-! The rounds of a script layout and the program headers they leave room for. The Rust takes the steps of the
model in `DynPlaceScript`, which proves that the table of the last round holds every header (`replay`). The
snapshots of the sections and the RELRO region are compared elsewhere, so they are arbitrary here. -/
open Aeneas Aeneas.Std Result bald_layout_script_phdr_members.reserve
open Relr.Dynamic.Place.Script (Control Measured Snapshot Counts)
namespace HeaderRounds
set_option linter.unusedSimpArgs false

abbrev Model := Relr.Dynamic.Place.Script.Reserve

def reserve (request : Std.U64) (r : Reserve) : Model := ⟨request.val,r.requested.map (·.val),r.floor.val⟩

/-- The state of the model that this one stands for. -/
def control (r : HeaderRoom) (prior : Option Snapshot) (relro : Option (Nat × Nat)) : Control :=
  ⟨prior,reserve r.loads r.load_reserve,reserve r.extras r.extra_reserve,r.floor.val,
    ⟨r.dropped.val,r.declared.map (·.val),relro⟩⟩

/-- What a pass with a table of `table` rows made. -/
def measured (table : Std.U64) (m : Made) (relro : Option (Nat × Nat)) (result : Snapshot) : Measured :=
  ⟨⟨m.dropped.val,m.declared.map (·.val),relro⟩,m.extras.val,{ result with count := m.loads.val },table.val⟩

theorem sum (x y : Std.U64) (h : x.val + y.val < 2 ^ 64) :
    ∃ z, x + y = ok z ∧ Std.U64.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have run := Straight.add x y (by scalar_tac)
  have := UScalar.add_equiv x y
  rw [run] at this
  exact ⟨_,run,rfl,this.2.1⟩

theorem max_val (x y : Std.U64) : (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := core.cmp.impls.OrdU64.max_val ..

theorem min_val (x y : Std.U64) : (core.cmp.impls.OrdU64.min x y).val = min x.val y.val := core.cmp.impls.OrdU64.min_val ..

theorem same (a b : Option Std.U64) :
    core.option.PartialEqOption.eq core.cmp.PartialEqU64 a b = ok (a.map (·.val) == b.map (·.val)) := by
  cases a <;> cases b <;> simp [core.option.PartialEqOption.eq,core.cmp.PartialEqU64,UScalar.eq_equiv];
    exact Bool.eq_iff_iff.mpr (by simp)

theorem covers (r : Reserve) (request actual : Std.U64) :
    r.covers request actual = ok ((reserve request r).covers actual.val) := by
  unfold Reserve.covers
  by_cases a : actual = request
  · simp [a,reserve,Relr.Dynamic.Place.Script.Reserve.covers,Relr.Dynamic.Place.Script.Mir.covers]
  · have a' : ¬ actual.val = request.val := fun h => a (UScalar.eq_of_val_eq h)
    by_cases z : r.floor = 0#u64
    · simp [a,a',z,reserve,Relr.Dynamic.Place.Script.Reserve.covers,Relr.Dynamic.Place.Script.Mir.covers]
    · have z' : ¬ r.floor.val = 0 := fun h => z (UScalar.eq_of_val_eq h)
      simp [a,a',z,z',reserve,Relr.Dynamic.Place.Script.Reserve.covers,Relr.Dynamic.Place.Script.Mir.covers]
      exact decide_eq_decide.mpr Iff.rfl

theorem next (r : Reserve) (request actual : Std.U64) :
    ∃ n r', r.next request actual = ok (n,r') ∧ reserve n r' = (reserve request r).next actual.val := by
  have apart : (actual != request) = (actual.val != request.val) := Bool.eq_iff_iff.mpr (by simp [UScalar.eq_equiv])
  unfold Reserve.next
  simp only [same,bind_ok,lift,Option.map_some,apart]
  cases seen : (r.requested.map (·.val) == some actual.val) <;> cases moved : (actual.val != request.val) <;>
    simp [reserve,Relr.Dynamic.Place.Script.Reserve.next,Relr.Dynamic.Place.Script.retry,Relr.Dynamic.Place.Script.Mir.bump,
      seen,moved,max_val]

/-- The headers that a pass can have, in the words of the model. -/
def count (r : HeaderRoom) : Nat := (r.declared.map (·.val)).getD (r.loads.val + r.extras.val)

theorem count_exact (r : HeaderRoom) (small : r.loads.val + r.extras.val < 2 ^ 64) :
    ∃ z, r.count = ok z ∧ z.val = count r := by
  obtain ⟨x,run,wrap,is⟩ := sum r.loads r.extras small
  refine ⟨_,by simp only [HeaderRoom.count,run,wrap,lift,bind_ok]; rfl,?_⟩
  cases d : r.declared <;> simp [count,d,core.option.Option.unwrap_or,is]

theorem needed_exact (r : HeaderRoom) (m : Made) (small : r.loads.val + r.extras.val < 2 ^ 64)
    (made : m.loads.val + m.extras.val < 2 ^ 64) :
    ∃ z, r.needed m = ok z ∧ z.val = min (m.loads.val + m.extras.val) (count r) := by
  obtain ⟨x,run,wrap,is⟩ := sum m.loads m.extras made
  obtain ⟨c,run',is'⟩ := count_exact r small
  exact ⟨_,by simp only [HeaderRoom.needed,run,wrap,run',lift,bind_ok]; rfl,by rw [min_val,is,is']⟩

theorem short_exact (r : HeaderRoom) (table : Std.U64) (m : Made) (small : r.loads.val + r.extras.val < 2 ^ 64)
    (made : m.loads.val + m.extras.val < 2 ^ 64) :
    r.short table m = ok (Relr.Dynamic.Place.Script.Mir.shortTable r.lld (r.declared.map (·.val)).isNone table.val
      (min (m.loads.val + m.extras.val) (count r))) := by
  obtain ⟨z,run,is⟩ := needed_exact r m small made
  unfold HeaderRoom.short
  rw [← is]
  cases r.lld <;> cases r.declared <;>
    simp [Relr.Dynamic.Place.Script.Mir.shortTable,core.option.Option.is_none,run,UScalar.lt_equiv]

/-- The table has the rows that LLD predicts, or one for each header, and at least those that an earlier deficit asked for. -/
theorem table_exact (r : HeaderRoom) (predicted : Option Std.U64)
    (small : r.loads.val + r.extras.val < 2 ^ 64) (small' : count r + r.dropped.val < 2 ^ 64) :
    ∃ t, r.table predicted = ok t ∧ t.val = max ((predicted.map (·.val)).getD (count r + r.dropped.val)) r.floor.val := by
  obtain ⟨c,run,is⟩ := count_exact r small
  obtain ⟨x,run',wrap,is'⟩ := sum c r.dropped (by omega)
  refine ⟨_,by simp only [HeaderRoom.table,run,run',wrap,lift,bind_ok]; rfl,?_⟩
  rw [max_val]
  cases predicted <;> simp [core.option.Option.unwrap_or,is',is]

/-- The image has no more headers than its table has rows. -/
theorem rows_exact (r : HeaderRoom) (table : Std.U64) (small : r.loads.val + r.extras.val < 2 ^ 64) :
    ∃ n, r.rows table = ok n ∧ n.val = min (count r) table.val := by
  obtain ⟨c,run,is⟩ := count_exact r small
  exact ⟨_,by simp only [HeaderRoom.rows,run,lift,bind_ok]; rfl,by rw [min_val,is]⟩

/-- A round counts as settled exactly if the model's does, given that nothing else moved. -/
theorem settled_exact (r : HeaderRoom) (table : Std.U64) (m : Made) (small : r.loads.val + r.extras.val < 2 ^ 64)
    (made : m.loads.val + m.extras.val < 2 ^ 64) :
    ∃ b, r.settled table m = ok b ∧ ∀ (final : Bool) (prior relro relro' result),
      Relr.Dynamic.Place.Script.finalPass r.lld final (control r prior relro) (measured table m relro' result) =
        (b && relro == relro' && prior.any fun a => Relr.Dynamic.Place.Script.same final a { result with count := m.loads.val }) := by
  have drop : decide (m.dropped = r.dropped) = (r.dropped.val == m.dropped.val) := by
    by_cases h : m.dropped = r.dropped
    · simp [h]
    · have h' : ¬ r.dropped.val = m.dropped.val := fun e => h (UScalar.eq_of_val_eq e.symm)
      simp [h,h']
  have turn : (m.declared.map (·.val) == r.declared.map (·.val)) = (r.declared.map (·.val) == m.declared.map (·.val)) :=
    Bool.beq_comm
  have is_some : core.option.Option.is_some r.declared = (r.declared.map (·.val)).isSome := by cases r.declared <;> rfl
  have run : r.settled table m = ok (!Relr.Dynamic.Place.Script.Mir.shortTable r.lld (r.declared.map (·.val)).isNone table.val
      (min (m.loads.val + m.extras.val) (count r)) && (r.dropped.val == m.dropped.val) &&
      (r.declared.map (·.val) == m.declared.map (·.val)) && (reserve r.extras r.extra_reserve).covers m.extras.val &&
      ((r.declared.map (·.val)).isSome || (reserve r.loads r.load_reserve).covers m.loads.val)) := by
    unfold HeaderRoom.settled
    simp only [short_exact r table m small made,same,covers,turn,is_some,bind_ok,← drop]
    repeat' split
    all_goals simp_all
  refine ⟨_,run,fun final prior relro relro' result => ?_⟩
  have all : ∀ a b c d e f g h : Bool, Relr.Dynamic.Place.Script.Mir.done a b c d e f g h =
      (!a && b && c && d && e && f && (g || h)) := by decide
  simp only [Relr.Dynamic.Place.Script.finalPass,Relr.Dynamic.Place.Script.settled,all,
    Relr.Dynamic.Place.Script.shortTable,Relr.Dynamic.Place.Script.needed,control,measured,reserve,count]
  ac_rfl

/-- After a round that did not settle, the room is that of the model's restart. -/
theorem advance_exact (r : HeaderRoom) (table : Std.U64) (m : Made) (small : r.loads.val + r.extras.val < 2 ^ 64)
    (made : m.loads.val + m.extras.val < 2 ^ 64) :
    ∃ r', r.advance table m = ok r' ∧ r'.lld = r.lld ∧ ∀ (prior relro relro' result),
      control r' (some { result with count := m.loads.val }) relro' =
        Relr.Dynamic.Place.Script.restart r.lld (control r prior relro) (measured table m relro' result) := by
  obtain ⟨z,need,is⟩ := needed_exact r m small made
  obtain ⟨e,re,run,extra⟩ := next r.extra_reserve r.extras m.extras
  obtain ⟨l,rl,run',load⟩ := next r.load_reserve r.loads m.loads
  cases short : Relr.Dynamic.Place.Script.Mir.shortTable r.lld (r.declared.map (·.val)).isNone table.val
      (min (m.loads.val + m.extras.val) (count r)) with
  | false =>
    refine ⟨{ r with declared := m.declared, loads := l, extras := e, dropped := m.dropped, load_reserve := rl, extra_reserve := re },
      by simp only [HeaderRoom.advance,short_exact r table m small made,short,bind_ok,Bool.false_eq_true,ite_false,run,run',uncurry_apply_pair],
      rfl,fun prior relro relro' result => ?_⟩
    simp only [count] at short
    simp only [control,measured,Relr.Dynamic.Place.Script.restart,Relr.Dynamic.Place.Script.shortTable,
      Relr.Dynamic.Place.Script.needed,Relr.Dynamic.Place.Script.Mir.headerFloor,extra,load]
    simp only [reserve,short,Bool.false_eq_true,ite_false]
  | true =>
    refine ⟨{ r with floor := z, declared := m.declared, loads := l, extras := e, dropped := m.dropped, load_reserve := rl, extra_reserve := re },
      by simp only [HeaderRoom.advance,short_exact r table m small made,short,bind_ok,ite_true,need,run,run',uncurry_apply_pair],
      rfl,fun prior relro relro' result => ?_⟩
    simp only [count] at short is
    simp only [control,measured,Relr.Dynamic.Place.Script.restart,Relr.Dynamic.Place.Script.shortTable,
      Relr.Dynamic.Place.Script.needed,Relr.Dynamic.Place.Script.Mir.headerFloor,extra,load]
    simp only [reserve,short,ite_true,is]

#print axioms table_exact
#print axioms rows_exact
#print axioms settled_exact
#print axioms advance_exact
end HeaderRounds
