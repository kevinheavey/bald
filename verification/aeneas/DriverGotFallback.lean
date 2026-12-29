import DriverGotFallbackGather
import DriverGotFallbackMerge
import DriverGotFallbackMir

/-! Fixed-address x86-64 GOT region of inputs::collect.

Use the DriverSlotsDispatch control manifest. For the functional translation
append these roots to layout-ifunc-aliases in the ELF catalog for this run:
bald_got_types::_::new, bald_elf_types::_::got_reserved,
bald_elf_types::_::is_loongarch, bald_elf_types::_::is_arm,
bald_elf_types::_::is_x86_64. The inclusion rules and models are unchanged.

This is a projection. It omits unrelated work between the regions, including
filtering absolute sites. It uses the same files, scan slice and table at
each use. The import closure and origins cache are arbitrary. -/
open Aeneas Aeneas.Std Result bald_layout_ifunc_aliases
open bald_layout_ifunc_aliases.bald_got_types bald_layout_ifunc_aliases.bald_elf_types
namespace LinkReference.Equivalence.DriverGotFallback
open DriverProductionSlots

private def normal {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

private theorem success {α : Type} (x : α) : normal (ok x) = some x := rfl

/-- Interpret the architecture tests in the projected graph with the
translated functions. Only the default reserved-word arm is in scope. -/
def startTable (lld : Bool) : Option GotTable := do
  let t ← normal (GotTable.new .X86_64)
  let t := {t with no_relaxable_addresses := true}
  let arm ← normal (Arch.is_arm .X86_64)
  let loong ← normal (Arch.is_loongarch .X86_64)
  let aarch ← normal (Arch.is_aarch64 .X86_64)
  let m68k ← normal (Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .M68k)
  let .true ← (Mir.defaultPath arm loong aarch m68k).map (Aeneas.Control.Boolean.Expr.eval fun _ => lld) | none
  let reserved ← normal (Arch.got_reserved .X86_64)
  let size ← normal (if Mir.checked then UScalar.mul reserved t.word
    else ok (UScalar.wrapping_mul reserved t.word))
  return {t with size}

theorem initialized (lld : Bool) : startTable lld = some initial := by
  have ctor : normal (GotTable.new .X86_64) = some {initial with no_relaxable_addresses := false} := by
    simp [GotTable.new,GotTable.Insts.CoreDefaultDefault.default,Arch.got_entry_size,Arch.word_size,Arch.is_32bit,normal,initial,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default]
    constructor <;> decide
  have arm : normal (Arch.is_arm .X86_64) = some false := rfl
  have loong : normal (Arch.is_loongarch .X86_64) = some false := rfl
  have aarch : normal (Arch.is_aarch64 .X86_64) = some false := rfl
  have m68k : normal (Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .M68k) = some false := by
    simp [normal,Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,Arch.read_discriminant]
  have words : normal (Arch.got_reserved .X86_64) = some 0#u64 := by
    simp [normal,Arch.got_reserved,Arch.is_aarch64,Arch.is_ppc64,Arch.is_riscv]
  simp only [startTable,ctor,arm,loong,aarch,m68k,words,Option.bind_eq_bind,Option.bind_some,Mir.useDefault]
  cases Mir.checked <;> rfl

variable {τ : Type} [Foreign τ] [ForeignCalls τ]
    {T : Type} (inst : core.ops.function.Fn T bald_input_types.GlobalId Bool)
    (imported : T) (files : Slice (bald_input_types.ObjectFile (σ := τ)))
    (o : origins.Origins (σ := τ)) (flags : Slice Std.U8)

def separate (lld : Bool) : Option Bool := do
  let descriptor ← normal (Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Ppc64V1)
  let x86 ← normal (Arch.is_x86_64 .X86_64)
  (Mir.directPath descriptor x86).map (Aeneas.Control.Boolean.Expr.eval fun _ => lld)

theorem separateDirect (lld : Bool) : separate lld = some (!lld) := by
  have ppc : normal (Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Ppc64V1) = some false := by
    simp [normal,Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,Arch.read_discriminant]
  have x86 : normal (Arch.is_x86_64 .X86_64) = some true := rfl
  simp only [separate,ppc,x86,Option.bind_eq_bind,Option.bind_some,Mir.direct]

/-- The dispatch produces the exact policy bit of DriverProductionSlots.merge
for both bindings, even if the GNU canonical bit is left arbitrary. -/
theorem selected (lld parallel gnu : Bool) (scans : Slice Scan)
    (empty : ∀ s ∈ scans.val, s.got.val = []) :
    (separate lld >>= fun direct =>
      DriverSlotsDispatch.dispatch Mir.checked (fun s : Scan => s.got.val)
        (·.deferred_global_addresses) scans.val parallel gnu direct lld) = some (true,true) := by
  simp only [separateDirect,Option.bind_eq_bind,Option.bind_some,
    DriverSlotsDispatch.fallback Mir.checked (fun s : Scan => s.got.val) _ _ empty]
  cases lld <;> simp

/-- Project the no-reservation path. Feed gather's returned tables and
the observed policy to dispatch. Absent means outside this projection. -/
def collect (lld parallel hasIfuncs : Bool) (scans : Slice Scan) := do
  let t ← startTable lld
  let direct ← separate lld
  let (some (largest,_),flags',iplt,_) ← normal
    (stubs.gather scans (files,o) ⟨lld,false,direct,false⟩ flags noStubs ⟨[]⟩) | none
  let .false ← Mir.reserve.map (Aeneas.Control.Boolean.Expr.eval fun _ =>
    decide (largest.val.length ≥ 64)) | none
  run inst imported files o.resolution flags' iplt Mir.checked parallel false direct lld false hasIfuncs scans t

private theorem afterGather (lld parallel hasIfuncs : Bool) (scans : Slice Scan)
    (empty : ∀ s ∈ scans.val, s.got.val = []) {sample f t d}
    (step : stubs.gather scans (files,o) ⟨lld,false,!lld,false⟩ flags noStubs ⟨[]⟩ =
      ok (some sample,f,t,d)) :
    collect inst imported files o flags lld parallel hasIfuncs scans = some (ok (.Ok (),initial)) := by
  have eq := longest o files ⟨lld,false,!lld,false⟩ flags scans empty _ step
  simp only [reduceCtorEq,Option.some.injEq,false_or] at eq
  subst sample
  have skip : Mir.reserve.map (Aeneas.Control.Boolean.Expr.eval fun _ =>
      decide (vacant.val.length ≥ 64)) = some false := Mir.bypass
  unfold collect
  simp only [initialized,separateDirect,Option.bind_eq_bind,Option.bind_some,step,success,skip]
  exact serial inst imported files o.resolution f t Mir.checked parallel false
    (!lld) lld false hasIfuncs scans empty initial

/-- In addition to the GOT, gather sees no IFUNC targets. The deferred
bit remains arbitrary. No result of dispatch, gathering or merging is
a premise. -/
theorem fallback (lld parallel hasIfuncs : Bool) (scans : Slice Scan)
    (empty : ∀ s ∈ scans.val, s.got.val = [] ∧ s.canonical_ifuncs = none ∧
      s.ifunc_targets.val = []) :
    collect inst imported files o flags lld parallel hasIfuncs scans = some (ok (.Ok (),initial)) := by
  exact afterGather inst imported files o flags lld parallel hasIfuncs scans
    (fun s m => (empty s m).1) (gather o files _ flags scans empty)

open IfuncSlots in
/-- For scans that also need IFUNC stubs, use the existing bounds and
resolver contracts for gathering. No eager flag, empty IPLT result or
assumption about the longest list is needed. -/
theorem withStubs (lld parallel hasIfuncs : Bool) (scans : Slice Scan)
    (empty : ∀ s ∈ scans.val, s.got.val = []) (right : Right o)
    (place : bald_got_key.GotTarget → Option Place) (few : total scans.val < 2^32)
    (knows : ∀ s ∈ scans.val, ∀ k ∈ s.ifunc_targets.val,
      (if lld then ok none else resolver_place files o.resolution k) = ok (place k))
    (known : ∀ s ∈ scans.val, ∀ g : bald_input_types.GlobalId,
      bald_got_key.GotTarget.Global g ∈ direct s → g.val < flags.val.length) :
    collect inst imported files o flags lld parallel hasIfuncs scans = some (ok (.Ok (),initial)) := by
  obtain ⟨_,_,_,_,step,_⟩ := link_gathers o right files scans ⟨lld,false,!lld,false⟩
    flags place few knows known
  exact afterGather inst imported files o flags lld parallel hasIfuncs scans empty step

/-- Identify the output with the witness of DriverProductionSlots.merge,
including all its table, size, retention and lookup observations. -/
theorem quietFiles (lld parallel hasIfuncs : Bool) (scans : Slice Scan)
    (all : ∀ s ∈ scans.val, s = quiet) :
    collect inst imported files o flags lld parallel hasIfuncs scans = some (ok (.Ok (),initial)) ∧
      NoDemand scans.val initial := by
  have empty : ∀ s ∈ scans.val, s.got.val = [] ∧ s.canonical_ifuncs = none ∧
      s.ifunc_targets.val = [] := by
    intro s m
    rw [all s m]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨fallback inst imported files o flags lld parallel hasIfuncs scans empty,?_⟩
  obtain ⟨t,merged,h⟩ := DriverProductionSlots.merge inst imported files o.resolution flags lld scans all
  rw [unchanged inst imported files o.resolution flags noStubs scans (fun s m => (empty s m).1)] at merged
  simp only [Result.ok.injEq,Prod.mk.injEq,true_and] at merged
  exact merged.symm ▸ h

#print axioms initialized
#print axioms selected
#print axioms fallback
#print axioms withStubs
#print axioms quietFiles
end LinkReference.Equivalence.DriverGotFallback
