import OutputDynMeta
import LeFields

/-! A small table: the hashes 2, 4 and 3 in two buckets, from symbol 5 on. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_meta
namespace GnuTableCases

private def hashes : core.ops.function.Fn Unit Std.Usize (core.result.Result Std.U32 anyhow.Error) where
  FnMutInst := ⟨⟨fun _ _ => fail .panic⟩,fun _ _ => fail .panic⟩
  call _ i := ok (.Ok (([2#u32,4#u32,3#u32] : List Std.U32).getD i.val 0#u32))

/-- What the function leaves in a section full of ones. -/
private def table : Option (List Std.U8) :=
  match (write_gnu_table hashes (Slice.from (List.replicate 44 255#u8) (by simp; scalar_tac)) ⟨2#u32,1#u32⟩ 64#u32 5#u32 3#usize ()).match with
  | .ok (.Ok _,t) => some t.val
  | _ => none

private def words (from_ count : Nat) : Option (List Nat) := table.map fun t => (List.range count).map fun i => LeFields.word t (from_+4*i)

/-- The first symbol of each bucket. -/
def GnuHeads : Option (List Nat) := words 24 2

/-- The hashes, with the ends of the buckets. -/
def GnuChains : Option (List Nat) := words 32 3

/-- The bits of the filter. -/
def GnuFilter : Option (List Nat) := words 16 2

end GnuTableCases
