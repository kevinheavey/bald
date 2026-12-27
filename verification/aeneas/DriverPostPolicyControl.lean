import Control_bald_elf_partial_policy
import Control_bald_args_elf
import Control_bald_script_page_types
import Control_bald_elf_provide_facts

/-! Normal ULLBC edges and every typed write on them. Use scripts/aeneas-control.sh
control_program with the following selectors, plus elf-finish in DriverPostPolicyCaller.

elf-partial-policy +validate bald_elf_partial_policy::validate
elf-partial-policy +exports bald_elf_partial_policy::version_exports
args-elf +reloc *::is_relocatable
script-page-types +pages bald_script_page_types::resolve
elf-provide-facts +adjust bald_elf_provide_facts::adjusted

The observations include calls. Drop glue is followed on normal edges.
The interface stops at the next PC or at a real return. -/
namespace DriverPostPolicy
open Aeneas.Control Aeneas.Control.Data Control_bald_elf_partial_policy
open Control_bald_args_elf Control_bald_script_page_types Control_bald_elf_provide_facts
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Tests := List (Test × String)
abbrev Trace := Option (List Write × Option Nat)

def steps (p : Nat → Option Block) (d : Table) : Nat → Nat → Tests → Trace
  | 0, pc, [] => some ([], some pc)
  | 0, _, _ => none
  | n+1, pc, tests => do
    let b ← p pc
    let row ← d.row? pc
    let next (dest : Nat) (rest : Tests) : Trace := do
      let (ws, last) ← steps p d n dest rest
      return (row ++ ws, last)
    match b.exit with
    | .abort => none
    | .ret => guard (tests.isEmpty && n == 0); return (row, none)
    | .jump dest => next dest tests
    | .switch t arms fallback =>
      let (expected,v) :: rest := tests | none
      guard (t == expected)
      next (← arms.lookup v <|> fallback) rest

def walk (p : Program) := steps (fun i => p[i]?.join)

def mov (s : String) := Arg.move s .other
def put (s v : String) : Write := ⟨s, .other v⟩
def copy (s v : String) (ty := Scalar.other) : Write := ⟨s, .use (.copy v ty)⟩
def move (s v : String) : Write := ⟨s, .use (mov v)⟩
def call (s f : String) (args : List String) : Write := ⟨s, .call f (args.map mov)⟩
def opt (method : String) := "core::option::{core::option::Option<T>}::" ++ method
def absent (s : String) : Test × String := (.variant s, "core::option::Option::None")
def bit (s : String) (v : Bool) : Test × String := (.value ("move " ++ s), if v then "true" else "false")

theorem output (k : String) (h : k ≠ "bald_args_elf::OutputKind::Relocatable") :
    walk fn_reloc data_fn_reloc 3 0 [(.variant "_1", k)] =
      some ([⟨"_0", .use (.bool false)⟩], none) := by
  have miss : [("bald_args_elf::OutputKind::Relocatable", (1 : Nat))].lookup k = none := by
    simp only [List.lookup, beq_eq_false_iff_ne.mpr h]
  unfold walk
  change (do
    let dest ← [("bald_args_elf::OutputKind::Relocatable", (1 : Nat))].lookup k <|> some 2
    let (ws, last) ← walk fn_reloc data_fn_reloc 2 dest []
    pure ([] ++ ws, last)) = _
  rw [miss]
  rfl

theorem valid :
    walk fn_validate data_fn_validate 5 0 [bit "_5" false] = some ([
      copy "_6" "(*(*_1).elf).output_kind",
      call "_5" "bald_args_elf::{bald_args_elf::OutputKind}::is_relocatable" ["_6"],
      ⟨"_22", .construct "()" none []⟩,
      ⟨"_0", .construct "core::result::Result<(), anyhow::Error>" (some 0) [mov "_22"]⟩], none) := rfl

def noChange (ty : String) : List Write :=
  [⟨"_4", .construct ("core::option::Option<" ++ ty ++ ">") (some 0) []⟩,
   ⟨"_0", .construct ("core::result::Result<core::option::Option<" ++ ty ++ ">, anyhow::Error>")
      (some 0) [mov "_4"]⟩]

/-- None.as_ref().filter(_) never invokes the closure. In particular the
trace to Ok(None) does not even read the mutable slice _3. -/
def exportsReads : List Write :=
  [put "_8" "&(*_2).dynamic.version_exports_section", call "_7" (opt "as_ref") ["_8"],
   put "_10" "&(*_2)",
   ⟨"_9", .construct "bald_elf_partial_policy::version_exports::{closure}<'243, '244, '245, '246, '247>"
      none [mov "_10"]⟩, call "_6" (opt "filter") ["_7","_9"]]

theorem noExports :
    walk fn_exports data_fn_exports 6 0 [absent "_6"] =
      some (exportsReads ++ noChange "bald_args_elf::ElfArgs", none) := rfl

theorem noScript :
    walk fn_pages data_fn_pages 4 0 [absent "(*_6)"] =
      some ([put "_6" "&(*_1).script.script_sections"] ++
        noChange "alloc::boxed::Box<bald_args_elf::ElfArgs>", none) := rfl

#print axioms output
/-- No LTO definitions and early_defined = None. The two option
predicates thus use is_empty = true and is_some_and = false. -/
theorem noAdjustment :
    walk fn_adjust data_fn_adjust 10 0
      [bit "_10" false, bit "_123" true, bit "_180" false, bit "_181" false] =
    some ([copy "_7" "_5.0", copy "_8" "_5.1" .bool,
      ⟨"_9", .construct "core::option::Option<bald_args_elf::ElfArgs>" (some 0) []⟩,
      copy "_10" "(*(*_2).elf).linking.ld_lld" .bool,
      put "_124" "&(*_6) with_metadata(read _6.metadata)",
      call "_123" "core::slice::{[T]}::is_empty" ["_124"],
      copy "_180" "(*(*_2).elf).linking.ld_lld" .bool, copy "_182" "_7",
      ⟨"_183", .construct "bald_elf_provide_facts::adjusted::{closure#15}<'1590, '1591, '1592, '1593, '1594, '1595, '1596, '1597, '1598, '1599, '1600, '1601>" none []⟩,
      call "_181" (opt "is_some_and") ["_182","_183"], move "_0" "_9"], none) := rfl

#print axioms noAdjustment
#print axioms valid
#print axioms noExports
#print axioms noScript
end DriverPostPolicy
