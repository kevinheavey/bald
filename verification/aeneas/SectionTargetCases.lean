import ElfReplaceReferences

/-! Relocations of section 1 against a table with a local of section 1, a weak definition there, a strong one in section 2 and
an undefined name. -/
open Aeneas Aeneas.Std Result bald_elf_replace_references
namespace SectionTargetCases

def symbol (binding : Std.U8) (section_ : Std.U32) : bald_elf_replace_elf.Symbol :=
  ⟨0#u32,match binding with | 0#uscalar => 0#u8 | 1#uscalar => 16#u8 | _ => 32#u8,0#u8,section_,0#u64,0#u64⟩
def table : List bald_elf_replace_elf.Symbol := [symbol 0#u8 1#u32,symbol 2#u8 1#u32,symbol 1#u8 2#u32,symbol 1#u8 0#u32]
def keep : core.ops.function.FnMut (List (Nat × Nat)) Target (core.result.Result Unit bald_failure.Failure) :=
  let f := fun l t => (.Ok (),l ++ [match t with | .Section n => (0,n.val) | .Name n => (1,n.val)])
  ⟨⟨fun l t => ok (f l t).1⟩,fun l t => ok (f l t)⟩

/-- What the callback hears of one relocation: 0 with a section, or 1 with a symbol. -/
def heard (sym : Std.U32) : List (Nat × Nat) :=
  match (of keep 1#usize (.from [⟨0#u64,sym,2#u32,0#i64⟩] (by simp; scalar_tac)) (.from table (by simp [table]; scalar_tac)) []).match with
  | .ok (_,l) => l
  | _ => [(9,9)]
def OwnWeak := [heard 0#u32,heard 1#u32]
def OtherSection := [heard 2#u32,heard 3#u32]

/-- Which section of a group keeps which. -/
def GroupRing :=
  let tell : core.ops.function.FnMut (List (Nat × Nat)) (Std.Usize × Std.Usize) Unit :=
    let f := fun l p => ((),l ++ [(p.1.val,p.2.val)])
    ⟨⟨fun l p => ok (f l p).1⟩,fun l p => ok (f l p)⟩
  match (group tell (.from [4#usize,5#usize,7#usize] (by simp; scalar_tac)) []).match with
  | .ok l => l
  | _ => [(9,9)]
end SectionTargetCases
