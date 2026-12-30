import PeResourcesRead

/-! A tree of one type `A` with one name, 5, and one language, 1033. Its data entry at 72 has the address 96, two bytes and code page 1252. -/
open Aeneas Aeneas.Std Result bald_pe_resources_read
namespace ResourceRowCases

def tree1 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
   88, 0, 0, 128, 24, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 1, 0, 5, 0, 0, 0, 48, 0, 0, 128,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
   9, 4, 0, 0, 72, 0, 0, 0, 96, 0, 0, 0, 2, 0, 0, 0,
   228, 4, 0, 0, 0, 0, 0, 0, 1, 0, 65, 0]

/-- For each row the name, language, place of the data entry, address, size and code page. -/
def rows : Option (List (List Nat)) :=
  match (tree.rows (.from (tree1.map fun n => ⟨BitVec.ofNat 8 n⟩) (by simp [tree1]; scalar_tac))).match with
  | .ok (.Ok rs) => some (rs.val.map fun r => (match r.name with | .Id n => n.val | .String _ => 0) :: [r.language,r.addend,r.size,r.codepage].map (·.val) ++ [r.leaf.val])
  | _ => none

def RowsNamed := rows
def RowsSize := rows

/-- Two bytes, one after the symbol at byte 2. -/
def TakeAddend : Option (List Nat) :=
  match (tree.data (.from ([10,11,12,13,14,15].map fun n : Nat => (⟨BitVec.ofNat 8 n⟩ : Std.U8)) (by simp; scalar_tac)) 2#u32 1#u32 2#u32).match with
  | .ok (some d) => some (d.val.map (·.val))
  | _ => none

/-- The data of an entry at 72, whose relocation is for byte 1 of the second section. -/
def TakeEntry : Option (List (List Nat)) :=
  let row : tree.Row := ⟨.Id 1#u32,.Id 1#u32,0#u32,72#usize,1#u32,1#u32,0#u32⟩
  let symbol := fun at_ : Std.Usize => (.Ok (if at_ = 72#usize then 2#i32 else 1#i32,1#u32) : core.result.Result (Std.I32 × Std.U32) Str)
  let part := fun i : Std.Usize => if i = 0#usize then some (Slice.from [1#u8,2#u8,3#u8] (by simp; scalar_tac)) else if i = 1#usize then some (Slice.from [4#u8,5#u8,6#u8] (by simp; scalar_tac)) else none
  match (tree.datas (⟨⟨fun _ i => ok (symbol i)⟩,fun _ i => ok (symbol i,())⟩ : core.ops.function.FnMut Unit Std.Usize _) (⟨⟨⟨fun _ i => ok (part i)⟩,fun _ i => ok (part i,())⟩,fun _ i => ok (part i)⟩ :
      core.ops.function.Fn Unit Std.Usize (Option (Slice Std.U8))) (.from [row] (by simp; scalar_tac)) () ()).match with
  | .ok (.Ok ds) => some (ds.val.map fun d => d.val.map (·.val))
  | _ => none

end ResourceRowCases
