import DriverProductionFlags
import DriverScanSeeds
import BaldStage

/-! Join the two ELF extractions on the definition column, in global ID
order. The reloc catalog has its own translation of the Rust types.
The scanner and
BaldStage use SharedTypes. Other columns (including names), file contents
and assignment tables may vary arbitrarily for this bit. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProductionFlags
open DriverScanSeeds

def definition : bald_reloc.bald_resolve_types.Definition → SharedTypes.bald_resolve_types.Definition
  | .Section o => .Section ⟨o.file,o.sym⟩
  | .Common size align => .Common size align
  | .LinkerDefined => .LinkerDefined
  | .Absolute a b c d => .Absolute a b c d
  | .WeakUndef => .WeakUndef
  | .DeferredUndef => .DeferredUndef
  | .Dynamic a b c d => .Dynamic a b c d
  | .DiscardedCommon size => .DiscardedCommon size

def regular : SharedTypes.bald_resolve_types.Definition → Prop
  | .Dynamic .. => False
  | _ => True

theorem regular_iff (g : bald_reloc.bald_resolve_types.Global) :
    regular (definition g.def) ↔ ¬ GlobalFlags.Library g := by
  unfold GlobalFlags.Library
  cases g.def <;> simp [definition,regular]

variable {ρ σ : Type} [bald_reloc.Foreign ρ] [bald_reloc_scan_x86_64.Foreign σ]

/-- Interface at the first scan_pre, before retries. The two equalities
on globals identify the producer, binding and scan resolution. The last
field identifies the ordered result with scan_prepare's ScanPrepare.gflags
as borrowed by scan_pre in ScanCommonInputs.global_flags.
On this path memtag is off, waived::mark returns immediately and neither
PowerPC update applies. No premise about bits of the resulting bytes. -/
structure Reached (files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ)))
    (r : bald_reloc.bald_resolve_types.Resolution (σ := ρ))
    (b : BaldStage.Binding σ) (p : Inputs σ) : Prop where
  gnu : p.common.lld = false
  fixed : p.pie = false
  exe : p.common.shared = false
  binding : r.globals.val.map (fun g => definition g.def) = b.globals.map (fun g => g.def)
  resolution : p.common.resolution.globals.val = b.globals
  built : collect (policy files r p.options.publish_weak) 0 r.globals.val = ok p.common.global_flags.val

variable {files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ))}
  {r : bald_reloc.bald_resolve_types.Resolution (σ := ρ)}
  {b : BaldStage.Binding σ} {p : Inputs σ}

/-- All slots count, even ones absent from every file's global map. -/
theorem Reached.exactly (h : Reached files r b p) :
    p.common.global_flags.val.length = p.common.resolution.globals.val.length ∧
    ((∀ f ∈ p.common.global_flags.val, f &&& 1#u8 = 0#u8) ↔
      ∀ g ∈ b.globals, regular g.def) := by
  obtain ⟨len,eq⟩ := collected (policy files r p.options.publish_weak) rfl 0 _ _ h.built
  refine ⟨?_,eq.trans ?_⟩
  · rw [h.resolution,len]
    simpa using congrArg List.length h.binding
  · have same := congrArg (fun ds => ∀ d ∈ ds, regular d) h.binding
    simpa [regular_iff] using Iff.of_eq same

theorem Reached.localOnly (h : Reached files r b p)
    (defs : ∀ g ∈ b.globals, regular g.def) :
    ∀ f ∈ p.common.global_flags.val, f &&& 1#u8 = 0#u8 :=
  h.exactly.2.mpr defs

/-- DriverScanSeeds' has_interposable reduction, independently of IFUNCs. -/
theorem Reached.disabled_iff (h : Reached files r b p) :
    ((context p).common.has_interposable = false ↔ ∀ g ∈ b.globals, regular g.def) ∧
    ((options p).has_interposable = false ↔ ∀ g ∈ b.globals, regular g.def) := by
  have reduction : interposable p.common.global_flags p.common.lld p.pie = false ↔
      ∀ f ∈ p.common.global_flags.val, f &&& 1#u8 = 0#u8 := by
    simp only [interposable,List.any_eq_false,h.fixed,Bool.and_false,Bool.false_and,
      Bool.or_false,bne_iff_ne,not_not]
  exact ⟨reduction.trans h.exactly.2,reduction.trans h.exactly.2⟩

theorem Reached.static (h : Reached files r b p)
    (defs : ∀ g ∈ b.globals, regular g.def) (wide : p.obj.elf32 = false)
    (ordinary : ∀ file ∈ p.options.files.val, p.hasIfunc file.symbol_features = false)
    (object : p.options.files.val[p.file.val]? = some p.obj)
    (globals : p.common.resolution.file_globals.val[p.file.val]? = some p.globals) :
    DriverScanSeeds.Static p :=
  ⟨wide,h.fixed,h.exe,h.localOnly defs,ordinary,object,globals⟩

#print axioms regular_iff
#print axioms Reached.exactly
#print axioms Reached.localOnly
#print axioms Reached.disabled_iff
#print axioms Reached.static
end LinkReference.Equivalence.DriverProductionFlags
