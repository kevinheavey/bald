import DsoGnuHash

/-! Three definitions in one bucket: `AB`, a weak `A` and a strong `A`. All have the same hash. -/
open Aeneas Aeneas.Std Result
open bald_dso_gnu_hash
namespace HashedNamesCases

instance : Foreign Unit := ⟨fun _ => ok 100#u32⟩

private def sym (at_ : Std.U32) (info : Std.U8) (index : Std.U16) : bald_elf_abi.Sym := ⟨at_,info,0#u8,index,0#u64,0#u64⟩
private def table : GnuHash :=
  ⟨1#u32,5#u32,.Wide (Array.make 1#usize [18446744073709551615#u64]).to_slice,(Array.make 1#usize [1#u32]).to_slice,
    (Array.make 3#usize [100#u32,100#u32,101#u32]).to_slice⟩
private def lookup : Lookup :=
  ⟨(Array.make 4#usize [sym 0#u32 0#u8 0#u16,sym 1#u32 16#u8 1#u16,sym 4#u32 32#u8 1#u16,sym 4#u32 16#u8 1#u16]).to_slice,
    (Array.make 6#usize [0#u8,65#u8,66#u8,0#u8,65#u8,0#u8]).to_slice,none,(Array.make 0#usize []).to_slice,1#usize,false,some table⟩
private def text : Slice Std.U8 := (Array.make 1#usize [65#u8]).to_slice

private def value {α β} (r : Result α) (f : α → β) : Option β :=
  match r.match with
  | .ok a => some (f a)
  | _ => none

/-- The symbol that `A` finds. -/
def RES6 : Option (Option Nat) := value (lookup.find_hashed text 100#u32) (·.map UScalar.val)

/-- The first three candidates for the hash. -/
def HashChain : Option (List (Option Nat)) :=
  value (do
    let c ← table.candidates 100#u32
    let (a,c) ← Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next c
    let (b,c) ← Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next c
    let (d,_) ← Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next c
    ok [a,b,d]) (·.map (·.map UScalar.val))

/-- Whether symbol 1, which is `AB`, passes for `A`. -/
def HashPrefix : Option Bool := value (lookup.named 1#usize text) (·.isSome)

/-- Whether a filter word with bits 0 and 32 lets a hash through that has bits 1 and 32. -/
def HashFilter : Option Bool :=
  value (GnuHash.may_have { table with bloom := .Wide (Array.make 1#usize [4294967297#u64]).to_slice } 32#u32) id

end HashedNamesCases
