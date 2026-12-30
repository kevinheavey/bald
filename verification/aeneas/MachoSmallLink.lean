import MachoDriverSelection
import MachoLinkResolve
import IteratorStream

/-! What the Lean linker does with `main.o`, which calls `_f` and `_h`, and with `a.o`, which has `_f` and calls `_g`, and `b.o`, which has `_g` and `_h`, in archives. A library ahead of `b.o` has `_h`. -/
open Aeneas Aeneas.Std
open CoreLink MachoLink
namespace MachoSmallLink

def symbol (name_ : String) (location : Location) : Symbol := { «name» := name_, location, value := 0, external := true, hidden := false, desc := 0 }

def object (path : String) (defines wants : List String) : ObjectFile :=
  { (default : ObjectFile) with path, symbols := (defines.map (symbol · .absolute) ++ wants.map (symbol · .undefined)).toArray }

def mainFile := object "main.o" ["_main"] ["_f","_h"]
def aFile := object "libx.a(a.o)" ["_f"] ["_g"]
def bFile := object "libx.a(b.o)" ["_g","_h"] []

/-- The files, at the given places of the command line. -/
def main (place : Nat) : Candidate := { Candidate.new mainFile.path (.ok mainFile) true 0 with place }
def a (position place : Nat) : Candidate := { Candidate.new aFile.path (.ok aFile) false position with place }
def b (position place : Nat) : Candidate := { Candidate.new bFile.path (.ok bFile) false position with place }

/-- The library is at 1. -/
def start : Resolved := { offered := (∅ : Std.HashMap String Offered).insert "_h" ⟨⟨.library 0,false,false⟩,1⟩ }

def slice {T : Type} (l : List T) (h : l.length ≤ Std.Usize.max := by scalar_tac) : Slice T := Slice.from l h
theorem slice_val {T : Type} (l : List T) (h) : (slice l h).val = l := Slice.from_val _ _
theorem reads {T : Type} (l : List T) (h) : IteratorStream.Reads (core.iter.traits.iterator.IteratorSliceIter T).next ⟨slice l h,0⟩ l := by
  have := IteratorStream.slice (slice l h); rwa [slice_val] at this
def vec {T : Type} (l : List T) (h : l.length ≤ Std.Usize.max := by scalar_tac) : alloc.vec.Vec T := .from l h
theorem vec_val {T : Type} (l : List T) (h) : (vec l h).val = l := alloc.vec.Vec.from_val _ _
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

section
variable (n m : Nat)

theorem main_tasks : (main n).tasks = [.start (main n),.need ⟨"_f",1,true,true⟩,.need ⟨"_h",2,true,true⟩,.finish] := rfl
theorem a_tasks : (a m n).tasks = [.start (a m n),.need ⟨"_g",1,true,true⟩,.finish] := rfl
theorem b_tasks : (b m n).tasks = [.start (b m n),.finish] := rfl
theorem main_offers : (main n).summary.offers = #[⟨"_main",0,{}⟩] := rfl
theorem a_offers : (a m n).summary.offers = #[⟨"_f",0,{}⟩] := rfl
theorem b_offers : (b m n).summary.offers = #[⟨"_g",0,{}⟩,⟨"_h",1,{}⟩] := rfl
theorem main_file : (main n).file = .ok mainFile := rfl
theorem a_file : (a m n).file = .ok aFile := rfl
theorem b_file : (b m n).file = .ok bFile := rfl
end

/-- One task of the Lean linker. -/
macro "one_task" : tactic => `(tactic| (rw [Walk.go]; simp [Choosing.walk,Choosing.step,Choosing.provided,start,Table.need,Table.add,Table.define,Table.find?,Table.missing,Global.missing,Table.put,
  Table.demand,Table.supplier,Table.offer,Claim.join,Pool.take,Pool.work?,Bind.bind,Except.bind,pure,Except.pure,main_offers,a_offers,b_offers,main_file,a_file,b_file,a_tasks,b_tasks,
  Std.HashMap.getElem?_insert,Std.HashMap.getElem_insert,Std.HashMap.contains_insert]))

set_option linter.unusedSimpArgs false in
/-- `main.o library libx.a`, with both members in `libx.a`. -/
theorem linked : ∃ r, Resolved.run start [[main 0],[a 2 1,b 2 2]] ["_main"] {} = .ok r := by
  suffices h : ∃ x, Choosing.walk.run { resolved := start } #[some (a 2 1).tasks,some (b 2 2).tasks]
      ([.need ⟨"_main",0,true,true⟩] ++ (main 0).tasks ++ [.offer "_f" 0 2,.offer "_g" 1 2,.offer "_h" 1 2]) = .ok x by
    obtain ⟨x,h⟩ := h
    refine ⟨_,(?_ : Resolved.run start [[main 0],[a 2 1,b 2 2]] ["_main"] {} = (do let (c,_) ← (.ok x : CoreLink.Result (Choosing × Pool Task)); return c.resolved.reorder c.done))⟩
    rw [← h]; rfl
  simp only [main_tasks,List.cons_append,List.nil_append]
  unfold Walk.run
  repeat one_task

set_option linter.unusedSimpArgs false in
/-- `libx.a main.o library liby.a`, with `a.o` in `libx.a` and `b.o` in `liby.a`. -/
theorem linked_line : ∃ r, Resolved.run start [[a 0 0],[main 1],[b 2 2]] ["_main"] { byPlace := true } = .ok r := by
  suffices h : ∃ x, Choosing.walk.run { resolved := start } #[some (a 0 0).tasks,some (b 2 2).tasks]
      ([.need ⟨"_main",0,true,true⟩,.offer "_f" 0 0] ++ (main 1).tasks ++ [.offer "_g" 1 2,.offer "_h" 1 2]) = .ok x by
    obtain ⟨x,h⟩ := h
    refine ⟨_,(?_ : Resolved.run start [[a 0 0],[main 1],[b 2 2]] ["_main"] { byPlace := true } = (do let (c,_) ← (.ok x : CoreLink.Result (Choosing × Pool Task)); return c.resolved.reorder (c.order true)))⟩
    rw [← h]; rfl
  simp only [main_tasks,List.cons_append,List.nil_append]
  unfold Walk.run
  repeat one_task

end MachoSmallLink
