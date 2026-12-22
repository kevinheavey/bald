import LinkGlobalTable
import LinkKeyRanges

/-! Initialize a global with the translated Rust constructor. The
external name pointer represents the original live immutable slice.
The checked length, all other fields and the subsequent name read
are observable in the result. -/
open Aeneas Aeneas.Std Result Globals Globals.bald_resolve_types
namespace LinkReference.GlobalValue
set_option maxHeartbeats 3100000

def initial (key : Binding.Bytes) : Global :=
  { name_start := ⟨key⟩
    name_len := Keys.narrow key.val.length
    strong := 0#u32
    «def» := .WeakUndef
    rank := 0#u8
    undef_type := 0#u8
    visibility := 0#u8
    tls := 0#u8
    lost_copy := .None
    version_alias := false
    variant_cc := false
    unique := 0#u8 }

def initializeName (key : Binding.Bytes) : Result Binding.Bytes := do
  let g ← Global.impl.undefined key
  Global.impl.name g

variable {key : Binding.Bytes}

theorem undefined_global (fit : key.val.length < 2^32) :
    Global.impl.undefined key = ok (initial key) := by
  rw [Global.impl.undefined,bald_global_name.NamePtr.impl.new,ite_eq_left fit,bind_ok]
  simp only [initial,Keys.narrow,RANK_UNDEF,bald_elf_types.STT_NOTYPE,UniqueState.impl.NONE]
  rfl

theorem long_name (large : 2^32 ≤ key.val.length) :
    Global.impl.undefined key = fail .panic := by
  rw [Global.impl.undefined,bald_global_name.NamePtr.impl.new,ite_eq_right (Nat.not_lt.mpr large),bind_fail]

theorem initialized_name (fit : key.val.length < 2^32) :
    (initial key).name_len.val = key.val.length ∧ Global.impl.name (initial key) = ok key ∧
      initializeName key = ok key := by
  have len := Keys.narrow_val fit
  have read : Global.impl.name (initial key) = ok key := by
    simp [Global.impl.name,bald_global_name.NamePtr.impl.get,initial,len]
  exact ⟨len,read,by rw [initializeName,undefined_global fit,bind_ok,read]⟩

theorem winner_name (base : Base) (row : Winning.Row) (fit : key.val.length < 2^32) :
    (winning base row key).name_start = (initial key).name_start ∧
    (winning base row key).name_len = (initial key).name_len ∧
    Global.impl.name (winning base row key) = ok key := by
  exact ⟨rfl,rfl,(initialized_name fit).2.1⟩

end LinkReference.GlobalValue
