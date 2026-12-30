import WasmOutputKind
import RunForward
import ParseRun
import WasmLinkFinish
import WasmLinkValidSpec

/-! How large Bald makes the table of functions, and what its limits are. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_wasm_output_kind ParseRun RunForward
namespace WasmTableExtent

/-- What layout does with the option `--table-base` and the number of functions whose address is taken. -/
def Made (base entries : Std.U64) (wide : Bool) (policy : table.Policy) (least : Std.U64) (most : Option Std.U64) : Prop :=
  ∃ e, table.Extent.new base entries wide = ok (.Ok e) ∧ table.Extent.minimum e = ok least ∧ table.Policy.maximum policy least = ok most

/-- **The table ends behind the last function.** It is as long as its type allows, and may not grow unless an option asks for that. -/
theorem made_ok {base entries least : Std.U64} {wide : Bool} {policy : table.Policy} {most : Option Std.U64} (made : Made base entries wide policy least most) :
    least.val = base.val+entries.val ∧ (wide = false → least.val < 2^32) ∧ ∀ n, most = some n ↔ n = least ∧ ∃ export_, policy = .Defined export_ false := by
  obtain ⟨e,new_,min_,max_⟩ := made
  have sum : e.end.val = base.val+entries.val ∧ (wide = false → e.end.val < 2^32) := by
    unfold table.Extent.new at new_
    obtain ⟨o,add,new_⟩ := bind_ok.mp new_
    obtain rfl := Result.ok_injective add
    have spec := core.num.checked_add_UScalar_bv_spec base entries
    unfold U64.checked_add at new_
    cases is : core.num.checked_add_UScalar base entries with
    | none =>
      rw [is] at new_
      obtain ⟨_,go,new_⟩ := bind_ok.mp new_
      obtain rfl := Result.ok_injective go
      obtain ⟨_,go,new_⟩ := bind_ok.mp new_
      obtain rfl := Result.ok_injective go
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at new_
    | some n =>
      rw [is] at new_ spec
      have value : n.val = base.val+entries.val := spec.2.1
      obtain ⟨_,go,new_⟩ := bind_ok.mp new_
      obtain rfl := Result.ok_injective go
      obtain ⟨_,go,new_⟩ := bind_ok.mp new_
      obtain rfl := Result.ok_injective go
      cases wide with
      | true => cases Result.ok_injective new_; exact ⟨value,nofun⟩
      | false =>
        obtain ⟨i,go,new_⟩ := bind_ok.mp new_
        obtain rfl := Result.ok_injective go
        split at new_
        · cases Result.ok_injective new_
        · rename_i low
          cases Result.ok_injective new_
          refine ⟨value,fun _ => ?_⟩
          have : ¬ (core.convert.num.FromU64U32.from core.num.U32.MAX).val < n.val := low
          have : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2^32-1 := by decide +kernel
          show n.val < 2^32
          omega
  obtain rfl := Result.ok_injective min_
  refine ⟨sum.1,sum.2,fun n => ?_⟩
  unfold table.Policy.maximum at max_
  cases policy with
  | Imported =>
    simp [core.bool.Bool.then_some] at max_
    subst max_
    simp
  | Defined a b =>
    cases b with
    | false =>
      simp [core.bool.Bool.then_some] at max_
      subst max_
      simp [eq_comm]
    | true =>
      simp [core.bool.Bool.then_some] at max_
      subst max_
      simp

/-- The table in the terms of the Lean linker. Its entries are functions or null. -/
def type (wide : Bool) (least : Std.U64) (most : Option Std.U64) : WasmLink.TableType := ⟨.ref true (-16),⟨least.val,most.map (·.val),false,wide,none⟩⟩

/-- **The table's type is valid** (`Tidy.tables`). -/
theorem type_valid {base entries least : Std.U64} {wide : Bool} {policy : table.Policy} {most : Option Std.U64} (made : Made base entries wide policy least most)
    (C : WasmLink.Context) : (type wide least most).valid C = true ∧ (type wide least most).element.hasDefault = true := by
  obtain ⟨_,low,max_⟩ := made_ok made
  have high : least.val ≤ if wide then 2^64-1 else 2^32-1 := by
    cases wide with
    | true => have := least.hBounds; simp only [ite_true]; scalar_tac
    | false => have := low rfl; simp only [Bool.false_eq_true,ite_false]; omega
  refine ⟨?_,rfl⟩
  have limits_ : (type wide least most).limits.valid (if wide then 2^64-1 else 2^32-1) = true := by
    cases most with
    | none => cases wide <;> simp [type,WasmLink.Limits.valid] at high ⊢ <;> omega
    | some n =>
      obtain rfl := ((max_ n).mp rfl).1
      cases wide <;> simp [type,WasmLink.Limits.valid] at high ⊢ <;> omega
  unfold WasmLink.TableType.valid
  rw [show (type wide least most).limits.wide = wide from rfl,limits_]
  rfl

/-- **All functions fit in the table** (`Limited.elements`, with `WasmTableEntries.entries_exact`): one that the module defines or imports with this type,
or the part of the program's table that a loader gives to it, for which `dylink.0` asks. There the functions start at that part's first entry. -/
theorem table_room {base entries least : Std.U64} {wide : Bool} {policy : table.Policy} {most : Option Std.U64} (made : Made base entries wide policy least most)
    {m : WasmLink.Module} {t : Nat} (own : ¬(WasmLink.Meaning.isMovable m = true ∧ t = 0) → WasmLink.Meaning.tableSize m t = least.val)
    (asked : WasmLink.Meaning.isMovable m = true → (WasmLink.Meaning.dylink? m).map (·.tableSize) = some least.val) :
    (if WasmLink.Meaning.isMovable m then 0 else base.val)+entries.val ≤ WasmLink.Meaning.tableSize m t := by
  have sum := (made_ok made).1
  by_cases loaded : WasmLink.Meaning.isMovable m = true ∧ t = 0
  · unfold WasmLink.Meaning.tableSize
    rw [ite_eq_left loaded,asked loaded.1,ite_eq_left loaded.1]
    simp [sum]
  · rw [own loaded,sum]
    split <;> omega

/-! ### Two functions behind the null entry -/

theorem small : Made 1#u64 2#u64 false (.Defined true false) 3#u64 (some 3#u64) :=
  ⟨⟨1#u64,3#u64⟩,by forward [],rfl,by forward [core.bool.Bool.then_some]⟩

/-- A program that has this table, and a shared library whose loader makes room for it. -/
def program : WasmLink.Module := {tables := #[type false 3#u64 (some 3#u64)]}
def library : WasmLink.Module where
  imports := #[⟨"env","__indirect_function_table",.table (type false 3#u64 none)⟩,⟨"env","__memory_base",.global ⟨.i32,false⟩⟩]
  customs := #[⟨"dylink.0",WasmLink.Tables.dylink.put {memorySize := 0, memoryAlign := 0, tableSize := 3, tableAlign := 0, needed := [], exports := [], imports := [], runpaths := []}⟩]

theorem large_enough : (type false 3#u64 (some 3#u64)).valid (program.context false) = true ∧ 1+2 ≤ WasmLink.Meaning.tableSize program 0 ∧
    0+2 ≤ WasmLink.Meaning.tableSize library 0 := by
  have fixed : WasmLink.Meaning.isMovable program = false := by with_unfolding_all rfl
  have moved : WasmLink.Meaning.isMovable library = true := by with_unfolding_all rfl
  have a := table_room small (m := program) (t := 0) (fun _ => by with_unfolding_all rfl) (fun h => by rw [fixed] at h; cases h)
  have b := table_room small (m := library) (t := 0) (fun h => absurd ⟨moved,rfl⟩ h) (fun _ => by with_unfolding_all rfl)
  rw [fixed] at a
  rw [moved] at b
  exact ⟨(type_valid small _).1,a,b⟩

#print axioms made_ok
#print axioms type_valid
#print axioms table_room
#print axioms large_enough
end WasmTableExtent
