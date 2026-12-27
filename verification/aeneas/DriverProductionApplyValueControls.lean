import DriverProductionApplyValue

/-! Boundary checks for a swept global, WIDE_ADDRESS,
a stale cache and a different proposed PC32 target. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
namespace DriverProductionApplyValue.Controls

variable {σ μ L : Type} [Foreign σ] [bald_output_apply_merge.Foreign μ]
    {S : Section (σ := σ)} {n id : Std.U32} {slots : Slots.FileSymbolContext}
    {o : Slots.bald_input_types.ObjectFile} {f : Std.Usize} {ids : Slice Slots.bald_input_types.GlobalId}
    {wide : Bool}

/-- Sweeping changes the result of the very same callback, even if the
global value vector contains a nonzero address. -/
theorem swept (u : Use slots f o n id ids)
    (dead : DriverProductionApplyValue.swept slots id = true) (wide : Bool)
    (off i : Std.Usize) (pos : i.val = o.first_global.val + off.val) (eq : i.val = n.val) :
    ∃ s, o.symbols.val[i.val]? = some s ∧
      slot wide slots f o ids off i (s.st_info &&& 15#u8) = ok (0#u64,2#u8) ∧
      2#u8 &&& SPECIAL ≠ 0#u8 := by
  obtain ⟨s,read,plain,_⟩ := u.symbol
  have mapping := u.redirect
  rw [show n.val - o.first_global.val = off.val by omega] at mapping
  refine ⟨s,by rw [eq,read],?_,by decide +kernel⟩
  have run := DriverProductionApplyValue.discarded (obj := o) (f := f) (i := i)
    (ty := s.st_info &&& 15#u8) wide dead
  simpa [slot,Slots.assign_globals.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeU8PairSymbolValueU8.call,
    BuiltinFn,Slots.file_slot,Slots.bald_elf_types.STT_SECTION,plain,Slice.index_usize,mapping] using run

theorem threshold :
    DriverProductionApplyValue.wideFlag true 0x7effffff#u64 0#u8 = 0#u8 ∧
    DriverProductionApplyValue.wideFlag true 0x7f000000#u64 0#u8 = 32#u8 ∧
    32#u8 &&& SPECIAL = 0#u8 := by decide +kernel

theorem cached (look : Lookups L) (cache : L → bald_output_apply_merge.Cache (σ := μ) true)
    (l : L) (hit : (cache l).last_sym = UScalar.cast .Usize n) (v : Std.U64) :
    ¬ Apply.Plainly (viaCache look cache) l S n v := by
  intro h
  have miss := h.own
  simp [viaCache,bald_output_apply_merge.Cache.cached_symbol,bald_output_apply_merge.CachedSymbol.is,hit] at miss

theorem wrongWord {look : Lookups L} {l : L} {v w : Std.U64}
    (plain : Apply.Plainly look l S n v) (different : w.val ≠ v.val) :
    ¬ Apply.Plainly look l S n w := by
  intro other
  exact different (congrArg UScalar.val (Option.some.inj (other.value.symm.trans plain.value)))

#print axioms swept
#print axioms threshold
#print axioms cached
#print axioms wrongWord

end DriverProductionApplyValue.Controls
