import DriverRefusalJoinedRead
import DriverProductionRefusalControls
import Batteries.Tactic.OpenPrivate

/-! Byte-level rejection controls and a separate executable smoke test of
the translated serial diagnostic. Only this test supplies a concrete job. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose
namespace LinkReference.Equivalence.DriverRefusalJoined.Controls
open DriverRefusalRows DriverProductionRefusal DriverDiagLive
open DriverGnuDomain.MissingPair (first use)
open UndefinedCandidatesCases
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Changing the ELF binding byte leaves the relocation alone, but the
same parser no longer sees STB_GLOBAL at symbol 2. -/
def info (b : ByteArray) : Option Nat := do
  let f ← (Relr.Elf.Objects.readInfoAs 8 1 b).toOption
  return (← f.symbols[2]?).info

theorem binding :
    info first = some 16 ∧ info ⟨first.data.set! 132 32⟩ = some 32 ∧
    Edited.rowsFor ⟨first.data.set! 132 32⟩ caller text = some [referenceRow use] := by
  constructor
  · unfold info;rw [caller_read];rfl
  · constructor <;> kernel_rfl

theorem relocationBytes :
    Edited.rowsFor first caller text = some [referenceRow use] ∧
    Edited.rowsFor ⟨first.data.set! 176 1⟩ caller text ≠ some [referenceRow use] ∧
    Edited.rowsFor ⟨first.data.set! 184 253⟩ caller text ≠ some [referenceRow use] :=
  ⟨caller_row,changed⟩

open bald_elf_abi (Rela Sym Shdr)
open bald_input_types (GlobalId)
open private resolution from DriverProductionRefusalControls

private def section0 : Shdr :=
  ⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩
private def nullSymbol : Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩
private def defined : Sym := { nullSymbol with st_info := 16#u8, st_shndx := 1#u16 }
private def objectAt (caller_ weak : Bool) :=
  let sym := { nullSymbol with st_info := if weak then 32#u8 else 16#u8 }
  { object with
    sections := Slice.from [section0,{section0 with sh_type := 1#u32,sh_flags := 6#u64,sh_size := 8#u64}] (by scalar_tac)
    symbols := if caller_ then Slice.from [nullSymbol,defined,sym] (by scalar_tac)
      else Slice.from [nullSymbol,defined] (by scalar_tac) }

local instance : Calls Unit := { (inferInstance : Calls Unit) with
  function27 := fun r => ok ⟨BitVec.ofNat 32 (r.r_info.val / 2^32)⟩
  function40 := fun _ _ => ok textName
  function43 := fun obj sec =>
    if obj.symbols.val.length = 3 ∧ sec.val = 1 then
      ok (.Ok (.Full (Slice.from [DriverProductionRefusal.relocation pc] (by scalar_tac))))
    else ok (.Ok (.Full (Slice.new _))) }

private def trial (weak discarded : Bool) : Job Unit :=
  let mask := some (alloc.vec.Vec.from [false,discarded] (by scalar_tac))
  let g := global 0#u8 (if weak then 0#u32 else 3#u32)
  let strong := global 3#u8 0#u32
  let slots : Slice GlobalId := Slice.from [0#u32,1#u32] (by scalar_tac)
  let res := { resolution weak with
    globals := alloc.vec.Vec.from [strong,g,strong,strong,strong,strong] (by scalar_tac)
    file_globals := alloc.vec.Vec.from [slots,Slice.from [2#u32] (by scalar_tac)] (by scalar_tac)
    undefined := alloc.vec.Vec.from [1#u32] (by scalar_tac)
    undefined_tail := 3#usize }
  ⟨(),res,⟨true,false,false,none,Slice.from [mask,mask] (by scalar_tac),
    Slice.from [objectAt true weak,objectAt false false] (by scalar_tac),
    .Default,.Fail,Slice.new _,Slice.new _,false,false,false,.Keep⟩⟩

/-- The local reference exists for these file rows, even with three
additional non-input globals. The sole changed binding is decisive. -/
private def sourceAtTwo (weak : Bool) : Prop :=
  let j := trial weak false
  ∃ ref : Reference j.res j.args 1#u32, ref.source.file = 0 ∧ ref.source.index.val = 2

theorem sourceControl : sourceAtTwo false ∧ ¬ sourceAtTwo true := by
  constructor
  · let j := trial false false
    have nums : Numbers j 1#u32 :=
      ⟨⟨0#u32,2#u32,by decide,by decide,rfl⟩,by change 1 < 6; decide⟩
    have found : j.args.files.val[0]? = some (objectAt true false) := rfl
    obtain ⟨ref,file,index,_⟩ := DriverRefusalRows.reference nums found rfl
      (s := { nullSymbol with st_info := 16#u8 }) rfl rfl rfl
    exact ⟨ref,file,by rw [index];rfl⟩
  · rintro ⟨ref,file,index⟩
    have o : ref.source.obj = objectAt true true :=
      Option.some.inj (ref.source.atFile.symm.trans (by rw [file];rfl))
    have at_ := ref.source.atSymbol
    rw [o,index] at at_
    have bad : ref.sym = { nullSymbol with st_info := 32#u8 } := Option.some.inj at_.symm
    have info := ref.info
    rw [bad] at info
    exact (by decide : (32#u8 : Std.U8) ≠ 16#u8) info

private def outcome (weak discarded : Bool) : Option Bool :=
  match observe (some (trial weak discarded)) with
  | .returned (.error _) => some true
  | .returned (.ok _) => some false
  | _ => none

#guard outcome false false == some true
#guard outcome true false == some false
#guard outcome false true == some false
#print axioms sourceControl
#print axioms binding
#print axioms relocationBytes
end LinkReference.Equivalence.DriverRefusalJoined.Controls
