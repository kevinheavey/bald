module
public import ApplyX86.Types
public import FreshStore
@[expose] public section

/-! Operations outside the ordinary static writer. Map emptiness uses cardinality.
Lookup of a discarded dynamic size is a parameter. Unsupported handlers fail
if reached. -/
open Aeneas Aeneas.Std Result

namespace Direct
open std.collections.hash.map bald_layout_placement bald_output_apply_types bald_input_types bald_resolve_types
set_option linter.concreteInstances false

class Calls where
  lookup : {K V S A Q : Type} → HashMap K V S A → Q → Result (Option V)

def std.collections.hash.map.HashMap.impl.is_empty {K V S A : Type}
    (m : HashMap K V S A) : Result Bool := ok (m.size == 0)

def std.collections.hash.map.HashMap.impl.get [ops : Calls] {K V S A Q H : Type}
    (_ : core.cmp.Eq K) (_ : core.hash.Hash K) (_ : core.hash.BuildHasher S H)
    (_ : core.borrow.Borrow K Q) (_ : core.hash.Hash Q) (_ : core.cmp.Eq Q)
    (m : HashMap K V S A) (q : Q) : Result (Option V) :=
  ops.lookup m q

def U32.Insts.CoreHashHash.hash {H : Type} (_ : core.hash.Hasher H) (_ : Std.U32) (_ : H) :
    Result H := fail .panic

def core.slice.Slice.impl.binary_search {T : Type} (_ : core.cmp.Ord T) (_ : Slice T) (_ : T) :
    Result (core.result.Result Std.Usize Std.Usize) := fail .panic

def bald_input_types.ObjectFile.impl.sym_real_section (_ : ObjectFile) (_ : Std.Usize) :
    Result (Option SectionId) := fail .panic

def bald_layout_placement.Deletions.impl.remap_size (_ : Deletions) (_ : InputSectionId) (_ _ : Std.U64) :
    Result Std.U64 := fail .panic

def bald_reloc.interposable_gidx (_ : ObjectFile) (_ : bald_resolve_types.Resolution)
    (_ : bald_layout_types.GlobalSet) (_ : InputSymbolId) : Result (Option GlobalId) := fail .panic

namespace rustc_hash

def FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.build_hasher (_ : FxBuildHasher) :
    Result FxHasher := fail .panic

def FxHasher.Insts.CoreHashHasher.finish (_ : FxHasher) : Result Std.U64 := fail .panic

def FxHasher.Insts.CoreHashHasher.write (_ : FxHasher) (_ : Slice Std.U8) :
    Result FxHasher := fail .panic

end rustc_hash

def bald_resolve_types.DynamicSource.impl.dso (_ : bald_resolve_types.DynamicSource) :
    Result (Option DsoId) := fail .panic

namespace bald_reloc.symbol_size.closure.closure_1.closure.Insts

set_option linter.dupNamespace false in
def CoreOpsFunctionFnOnceTupleSectionIdPairShared16DeletionsSectionId.call_once
    (_ : bald_reloc.symbol_size.closure.closure_1.closure) (_ : SectionId) :
    Result (Deletions × SectionId) := fail .panic

end bald_reloc.symbol_size.closure.closure_1.closure.Insts

namespace bald_output_apply_types.RelocationLayout.size_in_place.closure.Insts

def CoreOpsFunctionFnOnceTupleShared5DynamicLayoutShared7GlobalSet.call_once
    (_ : RelocationLayout.size_in_place.closure) (_ : DynamicLayout) :
    Result bald_layout_types.GlobalSet := fail .panic

end bald_output_apply_types.RelocationLayout.size_in_place.closure.Insts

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

/-- GOT and TLS routes are outside the static projection. Entering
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
def ByteOrder.put_at.default {Self T Bytes E Image : Type} (_ : ByteOrder Self)
    (_ : bald_binary_read.endian.Int T Bytes E)
    (_ : core.ops.index.IndexMut Image (core.ops.range.Range Std.Usize) (Slice Std.U8))
    (_ : Image) (_ : Std.Usize) (_ : T) : Result Image := fail .panic

def Order.Insts.CoreCloneClone.clone {BIG : Bool} (_ : Order BIG) : Result (Order BIG) := fail .panic
def Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN (_ : Bool) : Result Endian := fail .panic

end bald_binary_read.endian

end Direct
