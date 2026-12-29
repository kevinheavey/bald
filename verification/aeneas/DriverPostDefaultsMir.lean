import DriverPostDefaultsBuild
import DriverPostApplyCommand

/-! Normal MIR slice checked by driver_post_defaults.py. The three
callees can supply only None (Ok None for the two fallible calls) in
this fragment. A missing block is outside the proof. -/
namespace DriverPostDefaults
open Aeneas Aeneas.Std bald_args
open DriverPostApply (Captured atCall applied at_apply)

namespace Mir
inductive Fn where
  | caller | adjusted | exports | resolve

inductive Guard where
  | lld | emptyLto | script | provide | version | ctfError | failed

inductive Step where
  | test (g : Guard) (no yes : Nat)
  | jump (next : Nat)
  | call (f : Fn) (next : Nat)
  | absent | borrow

-- BEGIN MIR
def program : Fn → Nat → Option Step
  | .adjusted, 0 => some (.test .lld 58 1)
  | .adjusted, 58 => some (.jump 59)
  | .adjusted, 59 => some (.test .emptyLto 60 93)
  | .adjusted, 60 => some (.test .script 93 61)
  | .adjusted, 93 => some (.test .lld 94 100)
  | .adjusted, 94 => some (.jump 95)
  | .adjusted, 95 => some (.test .provide 100 96)
  | .adjusted, 100 => some (.absent)
  | .exports, 0 => some (.jump 1)
  | .exports, 1 => some (.jump 2)
  | .exports, 2 => some (.test .version 4 3)
  | .exports, 4 => some (.jump 41)
  | .exports, 41 => some (.absent)
  | .resolve, 0 => some (.test .script 2 1)
  | .resolve, 2 => some (.jump 17)
  | .resolve, 17 => some (.absent)
  | .caller, 18 => some (.call .adjusted 19)
  | .caller, 19 => some (.jump 20)
  | .caller, 20 => some (.jump 21)
  | .caller, 21 => some (.test .lld 22 27)
  | .caller, 22 => some (.jump 23)
  | .caller, 23 => some (.jump 24)
  | .caller, 24 => some (.jump 25)
  | .caller, 25 => some (.test .ctfError 27 26)
  | .caller, 27 => some (.jump 28)
  | .caller, 28 => some (.call .exports 29)
  | .caller, 29 => some (.jump 30)
  | .caller, 30 => some (.test .failed 31 32)
  | .caller, 31 => some (.jump 33)
  | .caller, 33 => some (.jump 34)
  | .caller, 34 => some (.jump 35)
  | .caller, 35 => some (.jump 36)
  | .caller, 36 => some (.jump 37)
  | .caller, 37 => some (.jump 38)
  | .caller, 38 => some (.jump 39)
  | .caller, 39 => some (.jump 40)
  | .caller, 40 => some (.jump 41)
  | .caller, 41 => some (.call .resolve 42)
  | .caller, 42 => some (.jump 43)
  | .caller, 43 => some (.test .failed 44 45)
  | .caller, 44 => some (.jump 46)
  | .caller, 46 => some (.jump 47)
  | .caller, 47 => some (.borrow)
  | _, _ => none
-- END MIR

structure Inputs where
  lld : Bool
  script : Bool
  version : Bool
  emptyLto : Bool
  early : Option Bool
  ctfError : Bool

inductive Exit where
  | absent | borrow

/-- The tests after Try are reached only for an observed normal return.
The optional early-facts observation is the result of testing its entries
for an active Provide. Option.is_some_and skips that callback on None. -/
def test (x : Inputs) : Guard → Bool
  | .lld => x.lld
  | .emptyLto => x.emptyLto
  | .script => x.script
  | .provide => x.early.any id
  | .version => x.version
  | .ctfError => x.ctfError
  | .failed => false

def walk (x : Inputs) : Nat → Fn → Nat → Option Exit
  | 0, _, _ => none
  | n+1, f, pc => do
    match ← program f pc with
    | .test g no yes => walk x n f (if test x g then yes else no)
    | .jump next => walk x n f next
    | .call callee next =>
      let .absent ← walk x n callee 0 | none
      walk x n f next
    | .absent => some .absent
    | .borrow => some .borrow

end Mir
variable {σ : Type} [Foreign σ]

/-- Read only the guards used by the selected MIR blocks. At 20, 35 and
46 the checked unwrap_or fallback is the preceding ELF or LinkArgs.
There is no update to the pair when all three calls return absent. -/
def adjusted (a : bald_args_elf.LinkArgs (σ := σ)) (emptyLto : Bool)
    (early : Option Bool) (ctfError : Bool) : Option (bald_args_elf.LinkArgs (σ := σ)) := do
  let x : Mir.Inputs := ⟨a.elf.linking.ld_lld,a.elf.script.script_sections.isSome,
    a.elf.dynamic.version_exports_section.isSome,emptyLto,early,ctfError⟩
  let .borrow ← Mir.walk x 32 .caller 18 | none
  return a

variable {a : bald_args_elf.LinkArgs (σ := σ)}

theorem retained (h : Off a) (emptyLto : Bool) :
    adjusted a emptyLto none false = some a := by
  rw [adjusted,h.lld,h.script,h.version]
  cases emptyLto <;> rfl

/-- Closure #18 borrows both fields of the same adjusted argument.
Only the path discriminant is observed by PostApply. -/
def capture (x : bald_args_elf.LinkArgs (σ := σ)) : Captured where
  no_define_common := x.elf.linking.no_define_common
  shared := match x.elf.output_kind with | .Shared => true | _ => false
  relocatable := match x.elf.output_kind with | .Relocatable => true | _ => false
  why_live := x.elf.diagnostics.why_live.val
  gc_sections := x.elf.layout.gc_sections
  print_symbol_counts := x.elf.diagnostics.print_symbol_counts.map fun p =>
    (String.fromUTF8? ⟨(p.map fun b => b.val.toUInt8).toArray⟩).getD ""
  ld_lld := x.elf.linking.ld_lld
  icf := CommandOptions.folding (.Mode x.common.icf)

def handoff (x : bald_args_elf.LinkArgs (σ := σ)) (emptyLto : Bool) :=
  (adjusted x emptyLto none false).map capture

/-- Compare only after deriving the fields from the production path.
Neither the reference words nor their negative tests establish a Rust default. -/
theorem samePair (h : Off a) : capture a = DriverPostApply.pair := by
  obtain ⟨_,gc,icf,kind,flavor,_⟩ := DriverPostApply.pair_flags
  unfold capture DriverPostApply.pair
  rw [h.define_,h.kind,h.names,h.gc,h.counts,h.lld,h.icf,gc,icf,kind,flavor]
  rfl

structure Applied (x : bald_args_elf.LinkArgs (σ := σ)) : Prop where
  handed : ∀ emptyLto, handoff x emptyLto = some (capture x)
  same : capture x = DriverPostApply.pair
  common : (capture x).no_define_common = false
  names : (capture x).why_live = []
  counts : (capture x).print_symbol_counts = none
  folding : (capture x).icf = none
  gc : (atCall (capture x)).gc = false
  gnu : (atCall (capture x)).lld = false
  executable : (atCall (capture x)).executable = true
  result : ∀ (F R D : Type) (r : R) (d : D), applied F (capture x) r d = some ([],r,d)

theorem applyOff (h : Off a) : Applied a := by
  have count : (capture a).print_symbol_counts = none := by simp only [capture,h.counts,Option.map_none]
  have mode : (capture a).icf = none := by rw [capture,h.icf]; rfl
  refine ⟨fun b => ?_,samePair h,h.define_,h.names,count,mode,h.gc,h.lld,?_,
    fun _ _ _ r d => at_apply (capture a) r d h.define_ h.names count mode⟩
  · rw [handoff,retained h]; rfl
  · rw [atCall,capture,h.kind]; rfl

#print axioms retained
#print axioms samePair
#print axioms applyOff
end DriverPostDefaults
