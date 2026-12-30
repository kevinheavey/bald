import UnwindRows

/-! An x64 image with two functions, for which the assumptions about exception records hold. The first has a handler. -/
open Aeneas Aeneas.Std Result bald_pe_incr_unwinds
namespace UnwindExample

instance : Foreign Unit := ⟨Nat → Option Std.U32,fun get x => ok (get x.val)⟩

/-- Rows of twelve bytes for the functions at 16 and 32, whose unwind data is at 64 and 68. That is byte 100 of the file. -/
def words : Nat → Option Std.U32
  | 0 => some 16#u32
  | 8 => some 64#u32
  | 12 => some 32#u32
  | 20 => some 68#u32
  | 100 => some 9#u32
  | 104 => some 1#u32
  | _ => none

def outputs : alloc.vec.Vec (Std.U64 × Std.U64 × Std.U64) := ⟨.from [(64#u64,100#u64,8#u64)] (by scalar_tac)⟩
def records : Records := ⟨words,false,some (0#usize,24#usize),outputs⟩
def rows : List (Std.U32 × Std.U32) := [(16#u32,64#u32),(32#u32,68#u32)]

/-- **From address 0 on, both have a record**, and only the second is without a handler. From 32 on, only the second is there. -/
theorem read : (∃ v, Records.within records 0#u64 64#u64 = ok (some v) ∧ v.val.map (fun r => (r.begin.val,r.alone)) = [(16,false),(32,true)]) ∧
    ∃ v, Records.within records 32#u64 64#u64 = ok (some v) ∧ v.val.map (fun r => (r.begin.val,r.alone)) = [(32,true)] := by
  have table : UnwindRows.Table words 0 12 rows := by
    intro i h
    match i, h with
    | 0, _ => exact ⟨rfl,rfl⟩
    | 1, _ => exact ⟨rfl,rfl⟩
  have placed : UnwindRows.Placed records.outputs.val := by
    intro o h
    obtain rfl := List.mem_singleton.mp (show o ∈ [(64#u64,100#u64,8#u64)] from h)
    constructor <;> scalar_tac
  have all (start) := UnwindRows.within_exact records words (fun _ => rfl) placed 0#usize 24#usize rfl
    (by simp; scalar_tac) rows 12 rfl rfl table (by simp [rows]) start 64#u64
  have shown (start) (l : List (Nat × Bool)) (is : ((rows.filter fun x => decide (start.val ≤ x.1.val ∧ x.1.val < 64)).mapM
      (UnwindRows.decode words records.outputs.val false)).map (·.map fun r => (r.begin.val,r.alone)) = some l) :
      ∃ v, Records.within records start 64#u64 = ok (some v) ∧ v.val.map (fun r => (r.begin.val,r.alone)) = l := by
    obtain ⟨v,run,same⟩ := all start
    change v.map (·.val) = (rows.filter fun x => decide (start.val ≤ x.1.val ∧ x.1.val < 64)).mapM (UnwindRows.decode words records.outputs.val false) at same
    rw [← same] at is
    cases v with
    | none => cases is
    | some v => exact ⟨v,run,Option.some.inj is⟩
  have listed : records.outputs.val = [(64#u64,100#u64,8#u64)] := rfl
  have room : 104 ≤ Std.Usize.max ∧ 100 ≤ Std.Usize.max := by constructor <;> scalar_tac
  constructor <;> apply shown <;> simp [rows,UnwindRows.decode,UnwindRows.wordAt,listed,words,room]

/-- An image without a table has none. -/
theorem without : ∃ v, Records.within {records with table := none} 0#u64 64#u64 = ok (some v) ∧ v.val = [] :=
  UnwindRows.none_exact _ rfl _ _

#print axioms read
#print axioms without
end UnwindExample
