import DriverPcHosts

/-! Vary the real lookup, store and placement calls independently.
In particular an empty .bss is a host before renumbering. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open LinkReference.Equivalence.DriverPositiveExample
open LayoutExample (value)
namespace DriverPcHosts.Controls

theorem rejectsLegacy {out rows} (run : Run PC.program out rows) :
    ¬ (vector out).val.Perm (DriverPcWritable.hosts PC.program) := by
  rw [(projected run).1,DriverPcWritable.concrete]
  intro h
  have m := h.subset (List.mem_cons_self (a := primary DriverPcWritable.code))
  have : (primary DriverPcWritable.code).script_name_primary = false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with e|e|e <;> rw [e] <;> rfl
  cases this

theorem rejectsEarlyDrop {out rows} (run : Run PC.program out rows) :
    (vector out).val.length ≠ 2 := by
  rw [(projected run).1,DriverPcWritable.concrete]; decide

theorem rejectsMissingByte :
    PC.program.atoms.toList.map source ≠ inputs 0 (left.eraseIdx 1) ++ inputs 1 right := by
  rw [feed]
  intro h
  exact absurd (congrArg List.length h) (by decide)

def lookup (n : Slice Std.U8) : Option (Nat × Nat) := do
  let (i,t) ← value (initial.get_default_sec data.called data.flags data.kind)
  let (j,u) ← value (t.get_default_sec n data.flags data.kind)
  return (j.val,u.secs.val.length + i.val)

#guard lookup data.called == some (0,1)
#guard lookup bss.called == some (1,2)

def write (s : bald_layout_merge_types.OutputSection) (input : Stored) :
    Option (Option (Nat × Nat × Nat × Nat)) := do
  let (r,t) ← value (store s input 62#u16 false false)
  match r with
  | .Ok offset => return some (offset.val,t.size.val,t.flags.val,t.align.val)
  | .Err _ => return none

#guard write aData data.stored == some (some (1,2,3,1))
#guard write aData {data.stored with align := 4#u64} == some (some (4,5,3,4))
#guard write aData {data.stored with flags := 1027#u64} == some none
#guard write aData {data.stored with flags := 7#u64} == some (some (1,2,7,1))
#guard write aBss bss.stored == some (some (0,0,3,1))
#guard (value (write_row (blank 6#usize) 6#usize 0#u32 0#u64)).isNone
#guard (value (write_row (blank 6#usize) 2#usize 1#u32 1#u64)).any fun rows =>
  rows.val[2]?.any fun row => row.offset.val == 1 && row.out_sec.val == 4294967294

#print axioms rejectsLegacy
#print axioms rejectsEarlyDrop
#print axioms rejectsMissingByte
end DriverPcHosts.Controls
