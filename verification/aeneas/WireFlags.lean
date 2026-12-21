import WireEnd

/-! Shared memories always have a maximum. The flag byte records that
presence, sharing, the index width, and an explicit one-byte page. -/
open Aeneas Aeneas.Std Result wire wire.bald_wasm_memory_policy
namespace Wasm.Wire

def limit : Growth → Option Std.U64
  | .Unbounded => none
  | .Bounded n | .Shared n => some n

def growthBits : Growth → Nat
  | .Unbounded => 0
  | .Bounded _ => 1
  | .Shared _ => 3

def explicit : PageSize → Bool
  | .Byte => true
  | .Standard => false

def flags (m : MemoryType) : Std.U32 :=
  UScalar.ofNatCore (growthBits m.growth + (if m.memory64 then 4 else 0) +
    (if explicit m.page then 8 else 0)) (by
      obtain ⟨_,g,p,b⟩ := m
      cases g <;> cases p <;> cases b <;> simp [growthBits,explicit])

def putMax (v : Buffer) : Option Std.U64 → Result Buffer
  | none => ok v
  | some n => bald_binary_write.write_uleb128 v n

def putPage (v : Buffer) (custom : Bool) : Result Buffer :=
  if custom then uint v 0#u32 else ok v

def fields (v : Buffer) (m : MemoryType) : Result Buffer := do
  let w ← uint v (flags m)
  let x ← bald_binary_write.write_uleb128 w m.initial
  let y ← putMax x (limit m.growth)
  putPage y (explicit m.page)

private theorem pageByte (p : PageSize) :
    PageSize.Insts.CoreCmpPartialEqPageSize.eq p .Byte = ok (explicit p) := by
  cases p <;> simp [PageSize.Insts.CoreCmpPartialEqPageSize.eq,explicit,
    Discriminant.read_discriminant,PageSize.read_discriminant]

private def mask (b : Bool) (k : Std.U32) : Std.U32 := if b then k else 0#u32

private theorem bit1 (b : Bool) :
    (core.convert.num.FromU32Bool.from b <<< 1#i32 = ok (mask b 2#u32)) ∧
      Std.U32.wrapping_shl (core.convert.num.FromU32Bool.from b) (IScalar.hcast .U32 1#i32) =
        mask b 2#u32 := by
  cases b <;> exact ⟨rfl,rfl⟩

private theorem bit2 (b : Bool) :
    (core.convert.num.FromU32Bool.from b <<< 2#i32 = ok (mask b 4#u32)) ∧
      Std.U32.wrapping_shl (core.convert.num.FromU32Bool.from b) (IScalar.hcast .U32 2#i32) =
        mask b 4#u32 := by
  cases b <;> exact ⟨rfl,rfl⟩

private theorem bit3 (b : Bool) :
    (core.convert.num.FromU32Bool.from b <<< 3#i32 = ok (mask b 8#u32)) ∧
      Std.U32.wrapping_shl (core.convert.num.FromU32Bool.from b) (IScalar.hcast .U32 3#i32) =
        mask b 8#u32 := by
  cases b <;> exact ⟨rfl,rfl⟩

private def shared : Growth → Bool
  | .Shared _ => true
  | _ => false

private theorem maximumEq (m : MemoryType) : m.maximum = ok (limit m.growth) := by
  obtain ⟨n,g,p,b⟩ := m
  cases g <;> rfl

private theorem sharedEq (m : MemoryType) : m.shared = ok (shared m.growth) := by
  obtain ⟨n,g,p,b⟩ := m
  cases g <;> rfl

private theorem assembled (m : MemoryType) :
    (core.convert.num.FromU32Bool.from (limit m.growth).isSome |||
      mask (shared m.growth) 2#u32 ||| mask m.memory64 4#u32 |||
      mask (explicit m.page) 8#u32) = flags m := by
  obtain ⟨n,g,p,b⟩ := m
  cases g <;> cases p <;> cases b <;> apply UScalar.eq_of_val_eq <;>
    simp [flags,mask,limit,shared,explicit,growthBits,core.convert.num.FromU32Bool.from]

theorem order (v : Buffer) (m : MemoryType) :
    memory_type v m = fields v m := by
  simp only [memory_type,maximumEq,MemoryType.impl.page,sharedEq,MemoryType.impl.memory64,
    MemoryType.impl.initial,core.option.Option.is_some,fields,pageByte,bit1,bit2,bit3,
    bind_ok,lift,assembled]
  rfl

theorem single (m : MemoryType) : (leb (flags m).val).length = 1 := by
  have low : (flags m).val < 128 := by
    obtain ⟨n,g,p,b⟩ := m
    cases g <;> cases p <;> cases b <;> simp [flags,growthBits,explicit]
  rw [leb,ite_eq_left low]
  rfl

#print axioms order
#print axioms single

end Wasm.Wire
