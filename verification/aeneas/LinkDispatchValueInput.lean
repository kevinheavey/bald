import LinkDispatchValues

/-! The adapter reads a production SymbolValue slice and the matching
flag byte at the ELF symbol index, before dispatching a relocation. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_merge bald_output_apply_merge.bald_input_types
namespace LinkReference.Dispatch.Values
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Table where
  first : Bool
  file : ObjectFile
  values : Slice SymbolValue
  flags : Slice Std.U8

structure Input (n : Std.U32) (v : Std.U64) extends Table where
  address : values.val[n.val]? = some v
  entry : ∃ f, flags.val[n.val]? = some f ∧ f.val &&& 8 = 0 ∧ f.val &&& 1 = 0

variable {n : Std.U32} {v : Std.U64}

def fetch (i : Table) (n : Std.U32) : Result (Option Std.U64) := do
  let result ← symbol_value i.first i.file i.values i.flags n
  match result with
  | .Ok (addr,false) => ok (some addr)
  | _ => ok none

theorem fetch_eq (i : Input n v) : fetch i.toTable n = ok (some v) := by
  obtain ⟨_,found,resolved,plain⟩ := i.entry
  simp [fetch,ordinary i.first i.file i.address found resolved plain]

private def fill {α : Type} (n : Std.U32) (fits : n.val < Std.Usize.max) (a : α) : Slice α :=
  .from (List.replicate (n.val + 1) a) (by simpa using fits)

private theorem hit {α : Type} (n : Std.U32) (fits : n.val < Std.Usize.max) (a : α) :
    (fill n fits a).val[n.val]? = some a := by
  simp [fill]

/-- Both table read orders have an input for every ELF index on a 64-bit host. -/
def sample (host : System.Platform.numBits = 64) (first : Bool) (n : Std.U32)
    (v : Std.U64) : Input n v := by
  have fits : n.val < Std.Usize.max := by
    have max : Std.Usize.max = 2^64 - 1 := by simp [Std.Usize.max,Std.Usize.numBits,host]
    rw [max]
    scalar_tac
  let file : ObjectFile := by
    repeat' first | exact none | exact default | exact ⟨0⟩ | exact Nat.zero_le _ | constructor!
  exact ⟨⟨first,file,fill n fits v,fill n fits 0#u8⟩,hit n fits v,
    0#u8,hit n fits 0#u8,by decide,by decide⟩

end LinkReference.Dispatch.Values
