import MovedSymbolRows

/-! Move x from inside a data range. y, at the exclusive end, is still
read by a retained row. Keeping x as well would violate Follows. -/
namespace MovedSymbolRowsCases
open MovedSymbolRows
open ReplacedLink (Layout Placed Follows)

private def data : Old String :=
  ⟨false,[⟨64,8,false⟩,⟨72,0,true⟩],[("x",68)]⟩
private def unchanged : Old String := ⟨true,[⟨72,8,true⟩],[("y",72)]⟩
private def objects := [unchanged,data]

example : replaced false objects = [(64,8),(72,0)] := rfl
example : replaced true objects = [(72,0)] := rfl
example : "y" ∈ globals objects := by decide
example : "z" ∉ globals objects := by decide

private def row (name : String) (start : Nat) : Placed String Nat :=
  ⟨⟨[0],[name],fun names _ _ => some (names name),
     fun _ h => by rw [h name (by simp)],1,false,false,false⟩,0,1,start,start+1⟩
private def x := row "x" 0
private def y := row "y" 1
private def old : Layout String Nat :=
  ⟨[],fun n => if n = "x" then 68 else 72,[x,y],fun _ => none,fun _ _ _ => 0,0,none⟩
private def new : Layout String Nat :=
  { old with names := fun n => if n = "x" then 128 else old.names n }

private theorem moved : Definition objects "x" (old.names "x") :=
  ⟨data,by simp [objects],by simp [data,old],rfl,⟨64,8,false⟩,by simp [data],by decide⟩

example : Covers (replaced false objects) 68 := (collected moved).1

private theorem outside : ¬Covers (replaced false objects) 72 := by
  rw [show replaced false objects = [(64,8),(72,0)] from rfl]
  simp [Covers]

example : Follows old new [y] := by
  apply follows (single (new := new) (destination := 128) moved (fun _ => rfl))
  intro p mem n reads hit
  simp only [List.mem_singleton] at mem
  subst p
  have : n = "y" := List.mem_singleton.mp reads
  subst n
  exact (outside hit).elim

example : ¬Follows old new [x,y] := by
  intro follows_
  exact (by decide : 128 ≠ 68) (follows_ x (by simp) "x" (by simp [x,row]))

end MovedSymbolRowsCases
