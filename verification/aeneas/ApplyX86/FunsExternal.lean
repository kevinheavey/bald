module
public import ApplyX86.Types
public import FreshStore
@[expose] public section

/-! Operations outside the ordinary static writer. The live queries
are parameters of the proof. Other handlers fail if reached. -/
open Aeneas Aeneas.Std Result

namespace Direct
open bald_output_apply_types bald_input_types bald_resolve_types
set_option linter.concreteInstances false

class Calls where
  size : RelocationLayout → ObjectFile → Resolution → SectionId →
    InputSymbolId → Result (Option Std.U64)

def bald_output_apply_types.RelocationLayout.impl.size_in_place [ops : Calls] :=
  ops.size

def bald_reloc.symbolic_word_gidx (_ : ObjectFile) (_ : Resolution)
    (_ : bald_layout_types.GlobalSet × Slice Std.U8) (_ : Std.Usize) (_ : InputSymbolId)
    (_ : Bool) : Result (Option GlobalId) := fail .panic

namespace bald_output_apply_types.RelocationLayout.applied_symbolic_word
def closure.Insts.CoreOpsFunctionFnOnceTupleUnappliedPlacesBool.call_once
    (_ : closure) (_ : UnappliedPlaces) : Result Bool := fail .panic

def closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared6GlobalId.call_once
    (_ : closure_1) (_ : Std.Usize) : Result (Option GlobalId) := fail .panic

def closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6GlobalIdBool.call_once
    (_ : closure_2) (_ : GlobalId) : Result Bool := fail .panic
end bald_output_apply_types.RelocationLayout.applied_symbolic_word

def bald_output_apply_x86_64_errors.located_reloc_err
    (_ : ObjectFile) (_ : Std.U32) (_ _ : Std.Usize) (_ : Std.U64) (_ : Str) :
    Result anyhow.Error := ok .range

def bald_output_apply_x86_64_errors.report_range_error
    (_ : RelocationLayout) (_ : ObjectFile) (_ : Std.U32) (_ _ : Std.Usize) (_ : Std.U64) (_ : Str) :
    Result (core.result.Result Unit anyhow.Error) := fail .panic

def bald_layout_types.GlobalSet.impl.contains (_ : bald_layout_types.GlobalSet) (_ : GlobalId) :
    Result Bool := fail .panic

def bald_output_apply_types.DynamicLayout.impl.plt_addr
    (_ : DynamicLayout) (_ : Slice bald_layout_merge_types.OutputSection) (_ : GlobalId) :
    Result (Option Std.U64) := fail .panic

/-- Diagnostics distinguish a rejected offset from a rejected value.
The dispatcher never reads the rendered message. -/
def bald_output_apply_x86_64_errors.reloc_err
    (_ : bald_input_types.ObjectFile) (_ : Std.U32) (_ : Std.Usize) (_ : Str) :
    Result anyhow.Error := ok .bounds

def bald_output_apply_x86_64_errors.unsupported_relocation
    (_ : Str) (_ : Std.U32) : Result anyhow.Error := ok .unsupported

/-- GOT and TLS routes are outside the static profile. Entering
either one is a failure in the model. -/
def got.apply (_ : Bool) (_ : Slice Std.U8) (_ : ApplyInput) (_ : got.Kind) :
    Result (core.result.Result Bool anyhow.Error × Slice Std.U8) := fail .panic

def tls.apply (_ : Bool) (_ : Slice Std.U8) (_ : ApplyInput) (_ : tls.Kind) :
    Result (core.result.Result Bool anyhow.Error × Slice Std.U8) := fail .panic

/-- The static profile has no dynamic definitions or branch routing. -/
def bald_resolve_types.Definition.impl.section (_ : Definition) :
    Result (Option InputSymbolId) := fail .panic

def bald_resolve_types.Resolution.impl.defined_ifunc
    (_ : Resolution) (_ : Slice ObjectFile) (_ : GlobalId) : Result Bool := fail .panic

def bald_veneer_routes.ShardedLookup.impl.get (_ : bald_veneer_routes.ShardedLookup) (_ : Std.U64) :
    Result (Option Std.U64) := fail .panic

def bald_elf_abi.Sym.impl.sym_type (_ : bald_elf_abi.Sym) : Result Std.U8 := fail .panic

def bald_output_apply_util.x86_branch_field (_ : Slice Std.U8) (_ : Std.Usize) :
    Result Bool := fail .panic

/- Byte and halfword relocation handlers lie outside the shared profile. -/
def core.ops.range.Range.impl.contains {Idx U : Type} (_ : core.cmp.PartialOrd Idx Idx)
    (_ : core.cmp.PartialOrd Idx U) (_ : core.cmp.PartialOrd U Idx)
    (_ : core.ops.range.Range Idx) (_ : U) : Result Bool := fail .panic

open bald_binary_read.endian

namespace I16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
def SIZE : Result Std.Usize := fail .panic
def from_bytes (_ : Array Std.U8 2#usize) (_ : Endian) : Result Std.I16 := fail .panic
def to_bytes (_ : Std.I16) (_ : Endian) : Result (Array Std.U8 2#usize) := fail .panic
end I16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError

namespace U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
def SIZE : Result Std.Usize := fail .panic
def from_bytes (_ : Array Std.U8 2#usize) (_ : Endian) : Result Std.U16 := fail .panic
def to_bytes (_ : Std.U16) (_ : Endian) : Result (Array Std.U8 2#usize) := fail .panic
end U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError

namespace bald_binary_read.endian

@[trait_default]
def ByteOrder.BIG.default {Self : Type} (_ : ByteOrder Self) : Result Bool := fail .panic

@[trait_default]
def ByteOrder.put_at.default {Self T Bytes E : Type} (_ : ByteOrder Self)
    (_ : bald_binary_read.endian.Int T Bytes E) (_ : Slice Std.U8) (_ : Std.Usize) (_ : T) :
    Result (Slice Std.U8) := fail .panic

def Order.Insts.CoreCloneClone.clone {BIG : Bool} (_ : Order BIG) : Result (Order BIG) := fail .panic
def Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN (_ : Bool) : Result Endian := fail .panic

end bald_binary_read.endian

end Direct
