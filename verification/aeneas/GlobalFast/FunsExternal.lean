module
public import GlobalFast.Types
@[expose] public section

/-! Fail if an operation outside the proved static cases is reached. -/
open Aeneas Aeneas.Std Result

namespace Globals

def U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from
    (n : Std.U32) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U16 n

/-- Model the checked conversion of the byte count and keep the
original borrowed slice in place of its live, immutable pointer. -/
def bald_global_name.NamePtr.impl.new
    (bytes : Slice Std.U8) : Result (bald_global_name.NamePtr × Std.U32) :=
  if bytes.val.length < 2^32 then ok (⟨bytes⟩,⟨BitVec.ofNat _ bytes.val.length⟩)
  else fail .panic

/-- The contract of NamePtr::new followed by get. The pointer
stands for the borrowed bytes throughout the link. Reject a mismatched
length. Validity of the underlying unsafe borrow is an input assumption. -/
def bald_global_name.NamePtr.impl.get
    (p : bald_global_name.NamePtr) (n : Std.U32) : Result (Slice Std.U8) :=
  if n.val = p.bytes.val.length then ok p.bytes else fail .panic

def bald_layout_assign_symbols.prep.GlobalPrep.impl.tls_offset
    (_ : bald_layout_assign_symbols.prep.GlobalPrep) (_ : bald_elf_abi.Sym) (_ : Std.U64) (_ : Str) :
    Result (core.result.Result Std.U64 anyhow.Error) := fail .panic

def bald_layout_placement.InputOffset.Insts.CoreConvertFromU64.from
    (_ : Std.U64) :
    Result bald_layout_placement.InputOffset := fail .panic

def bald_layout_placement.RelaxedOffset.impl.get
    (_ : bald_layout_placement.RelaxedOffset) :
    Result Std.U64 := fail .panic

def bald_layout_placement.Deletions.impl.remap_size
    (_ : bald_layout_placement.Deletions) (_ : bald_input_types.InputSectionId) (_ : Std.U64) (_ : Std.U64) :
    Result Std.U64 := fail .panic

def bald_layout_placement.Deletions.impl.remap
    (_ : bald_layout_placement.Deletions) (_ : bald_input_types.InputSectionId) (_ : bald_layout_placement.InputOffset) :
    Result bald_layout_placement.RelaxedOffset := fail .panic

def GlobalResolveContext.impl.resolve_general
    (_ : GlobalResolveContext) (_ : Std.Usize) (_ : (bald_resolve_types.Global × bald_input_types.SymbolValue)) :
    Result ((core.result.Result (Option GlobalOut) anyhow.Error) × bald_resolve_types.Global × bald_input_types.SymbolValue) := fail .panic

end Globals
