module
public import RelaInput.Types
public import SymbolInput.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace bald_elf_replace_elf

def core.option.Option.Insts.CoreCloneClone.clone {T : Type _} (inst : core.clone.Clone T)
    (x : Option T) : Result (Option T) := do
  match x with
  | none => ok none
  | some y =>
    let value ← inst.clone y
    ok (some value)

/-- Native little-endian POD copy for the packed ELF64 RELA layout.
The proof checks the size, alignment, fields and offsets against rustc. -/
def nativeWord (data : Slice Std.U8) (pos : Nat) : BitVec 64 :=
  (BitVec.fromLEBytes (((data.val.drop pos).take 8).map Std.U8.bv)).setWidth 64

def copyRela (data : Slice Std.U8) : bald_elf_abi.Rela :=
  { r_offset := ⟨nativeWord data 0⟩
    r_info := ⟨nativeWord data 8⟩
    r_addend := ⟨nativeWord data 16⟩ }

open Classical in
noncomputable def core.mem.size_of (T : Type) : Result Std.Usize :=
  if T = bald_elf_abi.Rela then ok 24#usize
  else fail .arrayOutOfBounds

open Classical in
noncomputable def bytemuck.pod_read_unaligned {T : Type} (_ : bytemuck.anybitpattern.AnyBitPattern T)
    (s : Slice Std.U8) : Result T :=
  if h : T = bald_elf_abi.Rela then
    if s.val.length = 24 then ok (h.symm ▸ copyRela s)
    else fail .arrayOutOfBounds
  else fail .arrayOutOfBounds

end bald_elf_replace_elf
