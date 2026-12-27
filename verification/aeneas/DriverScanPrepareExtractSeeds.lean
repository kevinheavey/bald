import DriverScanPrepareExtractProof
import DriverScanSeeds
import GlobalFlags

/-! Join the normal-path MIR slices to the catalog translations. The
first two arguments of FlagPolicy are unchanged. At 7330a74ccc the
right side of policy is DriverProductionFlags.policy, and the builder's
successful result is the list in DriverProductionFlags.Reached.built.
This module is independent of the choice of builder implementation. -/
open Aeneas Aeneas.Std
namespace LinkReference.Equivalence.DriverScanPrepareExtract

def byte (f : Std.U8) : UInt8 := ⟨f.bv⟩

variable {ρ : Type} [bald_reloc.Foreign ρ]
  (files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ)))
  (r : bald_reloc.bald_resolve_types.Resolution (σ := ρ))

def Call.policy (c : Call) : bald_reloc.FlagPolicy (σ := ρ) :=
  ⟨files,r,⟨⟨c.loaderWeak.toBitVec⟩,c.ignoredStrong,c.switches.1⟩,c.switches.2⟩

theorem policy (publishWeak : Bool) :
    (productionCall publishWeak).policy files r =
      (⟨files,r,⟨0#u8,false,!publishWeak⟩,true⟩ : bald_reloc.FlagPolicy (σ := ρ)) := rfl

private theorem low (f : Std.U8) :
    (byte f &&& 1 != 0) = (f &&& 1#u8 != 0#u8) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,← UInt8.toBitVec_inj,
    UScalar.eq_equiv_bv_eq]
  rfl

private theorem absBit (f : Std.U8) :
    (byte f &&& 14 == 2) = (f &&& 14#u8 == 2#u8) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,← UInt8.toBitVec_inj,UScalar.eq_equiv_bv_eq]
  rfl

open DriverScanSeeds
variable {σ : Type} [bald_reloc_scan_x86_64.Foreign σ]
  (p : Inputs σ) (build : Call → Slice Std.U8) (w : Option Bool)

def objects : List File :=
  p.options.files.val.map fun o => ⟨o.e_machine.val,p.hasIfunc o.symbol_features⟩

/-- Supply the first scan's actual flag bytes to the seed interface.
The remaining independent fields can vary. -/
def wired : Inputs σ :=
  { p with
    common := {p.common with
      lld := false
      shared := false
      preemptible := .Sparse ⟨[]⟩
      global_flags := build (productionCall (w == some true))}
    options := {p.options with publish_weak := w == some true}
    pie := false }

def commonFields (q : Inputs σ) : Common :=
  let c := (context q).common
  ⟨c.gnu_hidden_calls,c.defer_global_got,c.all_errors,c.global_flags.val.map byte,
    .defaultSet,c.shared,c.pic,c.has_ifuncs,c.has_interposable,c.lld⟩

def x86Fields (q : Inputs σ) : X86 :=
  let x := options q
  ⟨x.has_interposable,x.publish_weak,x.has_absolute,x.pie,x.no_reloc_overflow,x.keep_slots⟩

variable (arch : ((objects p).find? fun f => f.machine != 0).map File.machine = some 62)

include arch in
theorem scanPre_fields :
    let q := wired p build w
    scanPre (fun c => (build c).val.map byte) (objects p) true {dynamicWeak := w}
      false p.emitSymtab p.options.relax p.options.no_reloc_overflow none =
      some (commonFields q,x86Fields q) := by
  rw [firstScan _ _ _ arch]
  simp only [commonFields,x86Fields,options,context,wired,objects,interposable,absolute,
    List.any_map,Function.comp_def,low,absBit,Bool.and_false,Bool.false_and,
    Bool.or_false,Bool.or_true,Bool.not_false]
  rfl

/- The MIR arguments at link_classes coincide with DriverScanSeeds.start,
and the new_demands filter decision coincides with DriverScanSeeds.seed.
No restriction on absolute symbols, IFUNCs or interposition. -/
include arch in
theorem start_seed :
    let q := wired p build w
    let x := options q
    let c := (context q).common
    ((scanPre (fun a => (build a).val.map byte) (objects p) true {dynamicWeak := w}
      false p.emitSymtab p.options.relax p.options.no_reloc_overflow none).bind
      (fun pair => perFile pair p.obj.elf32)).map
        (fun (elf32,args,capture) => (elf32,args,filterImports capture)) =
    some (q.obj.elf32,[x.pie,c.shared,x.has_interposable || c.has_ifuncs ||
      (x.has_absolute && x.pie),x.no_reloc_overflow,x.has_absolute],x.has_interposable) := by
  rw [scanPre_fields p build w arch]
  let q := wired p build w
  have h := needs (commonFields q) (x86Fields q) rfl p.obj.elf32
  change (scanFileIn (commonFields q) (x86Fields q) p.obj.elf32).map _ = _
  rw [h.1,Option.map_some]
  dsimp only
  rw [h.2]
  have fixed : (options (wired p build w)).pie = false := rfl
  simp only [fixed,Bool.and_false,Bool.or_false]
  rfl

/-- These are the concrete fields needed by DriverProductionFlags.Reached.
Its binding, resolution and successful collection obligations remain. -/
theorem wired_columns :
    let q := wired p build w
    q.common.lld = false ∧ q.pie = false ∧ q.common.shared = false ∧
    (context q).common.preemptible = .Sparse ⟨[]⟩ ∧
    q.common.global_flags = build (productionCall q.options.publish_weak) ∧
    q.common.resolution = p.common.resolution :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

open Aeneas.Std.Result
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports

include arch in
theorem calls :
    let q := wired p build w
    ∃ (elf32 : Bool) (args : List Bool) (filter : Bool) (len : List.length args = (5#usize).val),
      ((scanPre (fun a => (build a).val.map byte) (objects p) true {dynamicWeak := w}
        false p.emitSymtab p.options.relax p.options.no_reloc_overflow none).bind
        (fun pair => perFile pair p.obj.elf32)).map
          (fun (wide,values,capture) => (wide,values,filterImports capture)) =
        some (elf32,args,filter) ∧
      start q = (do
        let table ← _root_.bald_reloc_scan_x86_64_classes.link_classes elf32
          (Array.make 5#usize args len)
        ok ⟨q.places,options q,table⟩) ∧
      ∀ table, seed (σ := σ) ⟨q.places,options q,table⟩ =
        if filter then bald_reloc_scan_x86_64.bald_reloc_scan_loop.demands.Demands.filter_imports fresh else ok fresh := by
  refine ⟨_,_,_,?_,start_seed p build w arch,?_,?_⟩
  · rfl
  · rfl
  · intro table
    rfl

/- Use the unabridged warning choice at the same seed interface. -/
include arch in
theorem callsWithWarnings (diagnostics noinhibit messagesEmpty : Bool) :
    let q := wired p build w
    ∃ (elf32 : Bool) (args : List Bool) (filter : Bool) (len : List.length args = (5#usize).val),
      ((scanPreWithWarnings (fun a => (build a).val.map byte) (objects p) true {dynamicWeak := w}
        false p.emitSymtab p.options.relax p.options.no_reloc_overflow none diagnostics noinhibit).bind
        (fun (pair,report,sink) =>
          perFileWithWarnings dispatchFields pair p.obj.elf32 report sink messagesEmpty)).map
          (fun (wide,values,capture) => (wide,values,filterImports capture)) =
        some (elf32,args,filter) ∧
      start q = (do
        let table ← _root_.bald_reloc_scan_x86_64_classes.link_classes elf32
          (Array.make 5#usize args len)
        ok ⟨q.places,options q,table⟩) ∧
      ∀ table, seed (σ := σ) ⟨q.places,options q,table⟩ =
        if filter then bald_reloc_scan_x86_64.bald_reloc_scan_loop.demands.Demands.filter_imports fresh else ok fresh := by
  simp only [firstDispatch _ _ _ arch]
  exact calls p build w arch

#print axioms callsWithWarnings
#print axioms policy
#print axioms wired_columns
#print axioms calls
#print axioms scanPre_fields
#print axioms start_seed
end LinkReference.Equivalence.DriverScanPrepareExtract
