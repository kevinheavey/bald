import ResourceJoin
import ResourceJoinCases

/-! `joined` for the inputs of [the cases](ResourceJoinCases.lean): the merge gets three resources, and there is one message. -/
open Aeneas Aeneas.Std Result bald_pe_resources ResourceJoinCases
namespace ResourceJoinExample

#guard match ResourceJoinCases.joined.match with
  | .ok (some _,m) => m.val.length == 1
  | _ => false

theorem all_three {out new} (run : ResourceJoinCases.joined = ok (some out,new)) :
    ∃ (pieces : List bald_pe_resource_values.merge.Piece), pieces.map (fun p => (p.source.val,p.language.val)) = [(0,7),(0,8),(1,9)] ∧ new.val.length = 1 := by
  obtain ⟨read,each,numbers,order,pieces,merged,tree,relocations,are,ran,_,_,messages⟩ := (ResourceJoin.joined run).is
  have read_is : read = [file] := by
    cases each with
    | cons one rest =>
      cases rest
      have one : (ok (some file) : Result (Option _)) = ok (some _) := one
      simpa using one.symm
  subst read_is
  obtain ⟨a,b,rfl,ha,hb⟩ : ∃ a b, numbers = [a,b] ∧ a.val = 0 ∧ b.val = 1 := by
    match numbers with
    | [a,b] =>
      have order : [a.val,b.val] = [0,1] := order
      exact ⟨a,b,rfl,by simpa using order⟩
    | [] | [_] | _ :: _ :: _ :: _ => have := congrArg List.length order; simp at this
  refine ⟨pieces.val,?_,?_⟩
  · rw [are]
    change [(a.val,7),(a.val,8),(b.val,9)] = _
    rw [ha,hb]
  · have ran : ok (ResourceJoinCases.merged pieces.deref) = ok merged := ran
    have ran : ResourceJoinCases.merged pieces.deref = merged := by simpa using ran
    rw [messages,← ran]
    rfl

#print axioms all_three
end ResourceJoinExample
