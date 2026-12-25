import LinkTargetLookup
/-! The names that can require a data-placement check. Use the
generated static array, including its byte literals and slice comparisons. -/
open Aeneas Aeneas.Std Result bald_elf_replace_resolve

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def dataNames := ["__data_start","_edata","edata","__bss_start","_end","end",
  "__DATA_BEGIN__","__SDATA_BEGIN__","__BSS_END__"].map (fun s => s.toList.map Char.toNat)

private theorem membership (input : Bytes) (names : List Bytes) :
    names.anyM (fun s => core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 input s) =
      ok ((names.map fun s => s.val.map UScalar.val).contains (input.val.map UScalar.val)) := by
  induction names with
  | nil => rfl
  | cons n ns ih =>
    rw [List.anyM,core.slice.cmp.PartialEqSlice.eq_u8 input n,List.map_cons,List.contains_cons,bind_tc_ok]
    cases (input.val.map UScalar.val == n.val.map UScalar.val)
    · exact ih
    · rfl

theorem data_bound (s : Bytes) :
    bounds.data_bound s = ok (dataNames.contains (s.val.map UScalar.val)) := by
  have names : (bald_elf_reserved_symbols.DATA_BOUNDS.val.map fun n => n.val.map UScalar.val) =
      dataNames := by
    rw [bald_elf_reserved_symbols.DATA_BOUNDS]
    decide +kernel
  simp only [bounds.data_bound,lift,bind_ok,core.slice.Slice.contains,Array.val_to_slice]
  exact (membership s _).trans (by rw [names])

theorem within_iff (q : Query) : Within q ↔
    q.key.val.map UScalar.val ∉ dataNames ∨ q.callback.call q.escape () = ok false := by
  by_cases present : q.key.val.map UScalar.val ∈ dataNames <;> simp [Within,data_bound,present]

end LinkReference.Binding
