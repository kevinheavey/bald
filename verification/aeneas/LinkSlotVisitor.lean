import LinkSlotPrefix

/-! Instantiate the local loop with the values computed by the ELF
reader and placement lookup. The static cases require no merge,
discard or TLS flag, regardless of the symbol's binding or address. -/
open Aeneas Aeneas.Std Result Locals
open Locals.bald_input_types Locals.bald_layout_placement LinkReference.Batch
namespace LinkReference.Slots
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

private theorem smallLimitLocal : symbol_flags.SMALL_ADDRESS_LIMIT = ok 0x7f000000#u64 := by
  rw [symbol_flags.SMALL_ADDRESS_LIMIT,
    show 1#u64 <<< 31#i32 = ok 0x80000000#u64 by rfl,bind_ok,
    show 16#u64 <<< 20#i32 = ok 0x1000000#u64 by rfl,bind_ok]
  rfl

theorem local_flags (wide undefined : Bool) (ty : Std.U8) (target : Option Std.U32)
    (ordinary : ty ≠ 6#u8) (live : ∀ p ∈ target, 2 < p.val) (v : SymbolValue) :
    eager.flags wide ty undefined target v = ok (some (wideFlag wide v 0#u8)) := by
  cases target
  case' some p =>
    have lt := live p rfl
    have merge : p ≠ 2#u32 := by intro eq; simp [eq] at lt
    have drop : p ≠ 0#u32 := by intro eq; simp [eq] at lt
    simp only [eager.flags,PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,MERGE_SEC,DROPPED,
      PlacementTarget.impl.MERGE,PlacementTarget.impl.DROPPED,merge,drop,decide_false,ite_self]
  case' none => unfold eager.flags
  all_goals
    cases wide <;> by_cases high : 0x7f000000 ≤ v.val <;>
      simp [lift,core.convert.num.FromU8Bool.from,bald_elf_types.STT_TLS,ordinary,
        symbol_flags.MERGE,symbol_flags.DISCARDED,symbol_flags.TLS,symbol_flags.WIDE_ADDRESS,
        SymbolValue.impl.resolved_value,smallLimitLocal,Locals.core.mem.maybe_uninit.MaybeUninit.impl.new,
        wideFlag,high,zeroMul,wideBit]

/-- The shortcut chooses a static flag slice. Compare both address
bits, including the optional absolute FILE local. -/
theorem single_flags (wide file : Bool) (fv v : SymbolValue) :
    ∃ fs, eager.single_flags wide file fv v = ok fs ∧
      fs.val = (if file then [0#u8,wideFlag wide fv 0#u8] else [0#u8]) ++ [wideFlag wide v 0#u8] := by
  cases wide <;> cases file <;> by_cases high : 0x7f000000 ≤ v.val <;>
    by_cases localHigh : 0x7f000000 ≤ fv.val <;>
    simp [eager.single_flags,SymbolValue.impl.resolved_value,smallLimitLocal,
      symbol_flags.WIDE_ADDRESS,wideFlag,high,localHigh,Std.Array.to_slice,Std.Array.repeat]

def visitor (wide : Bool) (s : Symbols) : eager.Visitor Unit where
  visit _ i _ _ := do
    let v := (targetAt s i.val).address
    let flag ← eager.flags wide 0#u8 false none v
    ok ((),v,flag)

def localsFor (wide : Bool) (s : Symbols) :=
  eager.assign (visitor wide s) s.firstGlobal (valuesAt s 0) (flagsAt wide s 0) ()

theorem seeded {s : Symbols} (wide : Bool) (valid : Shape s) :
    localsFor wide s = ok (addresses s,flags wide s) := by
  apply fill_prefix valid (holds := fun _ _ => True) _ () trivial
  intro state i _ _
  refine ⟨(),trivial,?_⟩
  simp [visitor,local_flags _ _ 0#u8 none (by decide) (by simp)]

end LinkReference.Slots
