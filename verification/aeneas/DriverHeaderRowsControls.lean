import DriverHeaderRows
import DriverHeaderRowsBase

/-! Controls on the actual writer's LOADs. In particular reversing
the rows or editing the file extent of even one LOAD breaks agreement. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderRows
variable {l : HeaderStage.Layout} {a : BaldStage.Addresses}
  {rs : alloc.vec.Vec HeaderRows.Phdr}

theorem Emitted.reversed (e : Emitted l a rs) :
    (HeaderKinds.of 1 rs.val.reverse).map HeaderRead.program ≠ a.loads := by
  intro h
  unfold HeaderKinds.of at h
  rw [List.filter_reverse,List.map_reverse] at h
  change ((HeaderKinds.of 1 rs.val).map HeaderRead.program).reverse = _ at h
  rw [e.loads] at h
  have bad := congrArg (List.map LinkReference.Program.flags) h
  rw [List.map_reverse,e.permissions] at bad
  contradiction

theorem Emitted.resized (e : Emitted l a rs) {pre post : List HeaderRows.Phdr}
    {r : HeaderRows.Phdr} (at_ : HeaderKinds.of 1 rs.val = pre ++ r :: post)
    {bytes : Std.U64} (changed : bytes.val ≠ r.p_filesz.val) :
    (pre ++ {r with p_filesz := bytes} :: post).map HeaderRead.program ≠ a.loads := by
  intro eq
  rw [← e.loads,at_,List.map_append,List.map_append,List.map_cons,List.map_cons] at eq
  exact changed (congrArg (fun p : LinkReference.Program => p.segment.filesz)
    (List.cons.inj (List.append_cancel_left eq)).1)

namespace Controls

/-- No assumed header layout, Pass, or Rows witness. The source of
the sections here is the translated serial run for PC.program. -/
theorem actual :
    ∃ l a rs, Emitted l a rs ∧ HeaderImage.Rowed l a a.finish ∧
      (∀ r ∈ rs.val, r.p_offset.val + r.p_filesz.val ≤ a.finish) ∧ rs.val.length = 4 ∧
      (HeaderKinds.of 1 rs.val.reverse).map HeaderRead.program ≠ a.loads ∧
      ∃ r tail, HeaderKinds.of 1 rs.val = r :: tail ∧
        ({r with p_filesz := (if r.p_filesz.val = 0 then 1#u64 else 0#u64)} :: tail).map
          HeaderRead.program ≠ a.loads := by
  obtain ⟨_,_,run,_⟩ := DriverPcHosts.serial
  let seed : BaldStage.Addresses := ⟨[],[],0,none,none,0,0,fun _ _ => 0,0⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alone,e⟩ := pc run base seed
  refine ⟨_,_,_,e,e.rowed,e.bounds (e.front alone) le_rfl,e.length.trans e.count,e.reversed,?_⟩
  have perm := e.permissions
  rw [← e.loads] at perm
  generalize h : HeaderKinds.of 1 _ = rows at perm
  cases rows with
  | nil => contradiction
  | cons r tail =>
    refine ⟨r,tail,rfl,e.resized (pre := []) h ?_⟩
    split
    · rename_i z; rw [z]; decide
    · exact Ne.symm (by assumption)

#print axioms Emitted.reversed
#print axioms Emitted.resized
#print axioms actual
end Controls
end DriverHeaderRows
