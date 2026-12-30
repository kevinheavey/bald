import ResourceTake
import ResourceHeld
import ResourceRowCases

/-! `rows_match` for the tree of `ResourceRowCases`, which has one type `A` with one name and one language. The memory is the tree as it is in the file. -/
open Aeneas Aeneas.Std Result bald_pe_resources_read
open PeLink ResourceRows ResourceMatch ResourceHeld
namespace ResourceRowsExample

/-- Where nothing is relocated, everything that Bald reads stays as it is. -/
theorem unmoved {l : List Std.U8} {types} (root : DirAt l 0 (types.map (·.1))) (names_ : ∀ t ∈ types, NamesAt l t.1 t.2) : Apart (held l) l types := by
  have kept : ∀ {p n}, p+n ≤ l.length → Kept (held l) l p n := fun room => by unfold Kept; rw [Nat.zero_add]; exact number room
  have still : ∀ {p es}, DirAt l p es → Still (held l) l p es := by
    intro p es d
    refine ⟨kept (by have := d.room; omega),kept (by have := d.room; omega),fun i e he => ?_⟩
    have lt := (List.getElem?_eq_some_iff.mp he).1
    have room := d.room
    refine ⟨kept (by omega),kept (by omega),fun cs is s at_ => ?_⟩
    have named := (d.each i e he).1
    rw [is] at named
    obtain ⟨s',_,at',text⟩ := named
    obtain rfl : s = s' := by omega
    exact ⟨kept (by have := text.1; omega),fun j lt => kept (by have := text.1; omega)⟩
  have mod : ∀ {e : tree.Entry} {d}, Leads e d → e.offset.val%2^31 = d := by
    rintro e d ⟨small,is⟩
    rw [is]; simp only [Nat.reducePow] at small ⊢; omega
  refine ⟨still root,fun t mt => ?_,fun t mt n mn => ?_,fun t mt n mn x mx => ?_⟩
  · obtain ⟨d,leads,dir,_⟩ := names_ t mt
    rw [mod leads]; exact still dir
  · obtain ⟨_,_,_,inner⟩ := names_ t mt
    obtain ⟨d,leads,dir,_⟩ := inner n mn
    rw [mod leads]; exact still dir
  · obtain ⟨_,_,_,inner⟩ := names_ t mt
    obtain ⟨_,_,_,each⟩ := inner n mn
    have := (each x mx).room
    exact ⟨kept (by omega),kept (by omega)⟩

def bytes : Slice Std.U8 := .from (ResourceRowCases.tree1.map fun n => ⟨BitVec.ofNat 8 n⟩) (by simp [ResourceRowCases.tree1]; scalar_tac)

/-- What the Lean linker finds: two bytes at 96 in code page 1252. -/
theorem found : ∃ t, (held bytes.val).resourcesAt 0 98 = .ok t ∧ (flat t).map (·.2) = [⟨96,2,1252⟩] := by
  rw [show bytes.val = _ from Slice.from_val ..]
  exact ⟨_,rfl,by decide +kernel⟩

#guard match (tree.rows bytes).match with
  | .ok (.Ok _) => true
  | _ => false

/-- Bald finds one row, and it is that one. -/
theorem matched {rows : alloc.vec.Vec tree.Row} (run : tree.rows bytes = ok (.Ok rows)) : rows.val.map (·.size.val) = [2] := by
  obtain ⟨t,read,are⟩ := found
  have all := rows_match run read fun _ => unmoved
  have sizes : (flat t).map (·.2.size) = rows.val.map (·.size.val) := by
    clear are read run
    generalize flat t = fs at all ⊢
    generalize rows.val = rs at all ⊢
    induction all with
    | nil => rfl
    | cons h _ ih => simp [h.size,ih]
  rw [← sizes]
  have := congrArg (List.map Resource.size) are
  simpa using this

#print axioms matched
end ResourceRowsExample
