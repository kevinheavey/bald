import MachoUnwindTable

/-! Small tables and choices of the unwind encoders. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_table
namespace UnwindTableCases

def list {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by scalar_tac) : Slice α := .from l h

def one : Slice UnwindEntry := list [⟨4#u32,1#u32,none⟩]

/-- The regular table of one function that starts at the end offset. -/
def table : Option (List Std.U8) := match (regular one (list []) 4#u32).match with
  | .ok (.Ok v) => some v.val
  | _ => none

/-- The number of rows in the index, which has one more than the pages. -/
def UnwindIndexRows : Option Nat := table.bind fun l => (l[24]?).map (·.val)

def UnwindSentinel : Option Nat := table.map (·.length)

def UnwindSize : Option Nat := match (regular_size 1#usize 0#usize 0#usize).match with
  | .ok (.Ok n) => some n.val
  | _ => none

/-- Two encodings that are not common. -/
def UnwindLocal : Option (List Nat) :=
  match (plan.fill (list [⟨4#u32,1#u32,none⟩,⟨8#u32,2#u32,none⟩]) (alloc.vec.Vec.new Std.U32)
      (Std.Array.repeat 512#usize 0#u16)).match with
  | .ok r => some (r.1.val.map (·.val))
  | _ => none

def UnwindFoldLsda : Option Nat :=
  match (plan.fold (list [⟨4#u32,1#u32,none⟩,⟨8#u32,1#u32,some 9#u32⟩]) false).match with
  | .ok v => some v.val.length
  | _ => none

/-- The encoding of the row that ends a function. -/
def UnwindStop : Option Nat := match (UnwindEntry.with_end ⟨4#u32,1#u32,none⟩ 4#u32).match with
  | .ok (some r) => r.val[1]?.map (·.encoding.val)
  | _ => none

end UnwindTableCases
