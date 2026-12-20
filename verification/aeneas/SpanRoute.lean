import SpanSuffix

/-! Choose the protected segment whenever it exists, even when the
ordinary data segment also has room. Inspect both returned borrows. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans cursor
namespace LinkAllocation.Extracted

abbrev Pair := Cursor × Cursor
abbrev Publication := core.result.Result Std.U64 String × Pair

def selected (relro : Cursor) (c : Pair) : Cursor :=
  if relro.end = 0#u64 then c.2 else c.1

def alternate (relro : Cursor) (c : Pair) : Cursor :=
  if relro.end = 0#u64 then c.1 else c.2

def template (c : Cursor) (n a : Std.U64) :=
  suffix (project c) (max n.val 1) (max a.val 8)

theorem route (r d : Cursor) (n a : Std.U64) (hr : r.next ≤ r.end) (hd : d.next ≤ d.end) :
    Cursor.reserve_template r d n a ⦃ out =>
      alternate r out.2 = alternate r (r,d) ∧
      result (out.1,selected r out.2) = template (selected r (r,d)) n a ⦄ := by
  let bytes := core.cmp.impls.OrdU64.max n 1#u64
  let step := core.cmp.impls.OrdU64.max a 8#u64
  have bn : bytes.val = max n.val 1 := by simp [bytes]
  have ba : step.val = max a.val 8 := by simp [step]
  by_cases absent : r.end = 0#u64
  · obtain ⟨⟨answer,after⟩,run,eq⟩ := returns (tail d bytes step hd)
    rw [bn,ba] at eq
    simp [Cursor.reserve_template,Cursor.impl.end,absent,alternate,selected,template,lift,
      show core.cmp.impls.OrdU64.max n 1#u64 = bytes from rfl,
      show core.cmp.impls.OrdU64.max a 8#u64 = step from rfl,run,eq]
  · obtain ⟨⟨answer,after⟩,run,eq⟩ := returns (tail r bytes step hr)
    rw [bn,ba] at eq
    have present : r.end.val ≠ 0 := by scalar_tac
    simp [Cursor.reserve_template,Cursor.impl.end,absent,present,alternate,selected,template,lift,
      show core.cmp.impls.OrdU64.max n 1#u64 = bytes from rfl,
      show core.cmp.impls.OrdU64.max a 8#u64 = step from rfl,run,eq]

#print axioms route

end LinkAllocation.Extracted
