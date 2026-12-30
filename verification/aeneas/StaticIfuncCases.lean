import LayoutDynGot

/-! One file with four sites: two address words of an indirect function, one with an addend, and one of another type. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_got
namespace StaticIfuncCases

instance : Foreign Unit where
  type0 := Std.U32
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit

def rows : List bald_elf_abi.Rela := [⟨0#u64,0x100000001#u64,0#i64⟩,⟨8#u64,0x100000001#u64,0#i64⟩,⟨16#u64,0x100000001#u64,8#i64⟩,⟨24#u64,0x10000000a#u64,0#i64⟩]
instance : Calls Unit := by
  constructor
  all_goals first
    | exact fun _ _ => ok (.Ok (.Full (Slice.from rows (by simp [rows]; scalar_tac))))
    | exact fun _ _ _ _ => ok (some (.Global (7#u32 : Std.U32)))
    | exact fun rows i => match rows with
      | .Full rows => match rows.val[i.val]? with
        | some r => ok r
        | none => fail .panic
      | .Compact _ => fail .panic

def files : Slice (bald_input_types.ObjectFile (σ := Unit)) := Slice.from [()] (by simp; scalar_tac)
def sites : Slice (alloc.vec.Vec bald_input_types.SectionRelocationId) :=
  Slice.from [alloc.vec.Vec.from [⟨1#u32,0#u32⟩,⟨1#u32,1#u32⟩,⟨1#u32,2#u32⟩,⟨1#u32,3#u32⟩] (by simp; scalar_tac)] (by simp; scalar_tac)

def StaticIfuncAddend : Option Nat :=
  match (static_ifunc.static_ifunc_words files () (Slice.from [] (by simp)) () sites).match with
  | .ok (.Ok n) => some n.val
  | _ => none
def StaticIfuncType : Option Nat := StaticIfuncAddend

end StaticIfuncCases
