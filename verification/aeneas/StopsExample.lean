import WholeStops
import SectionExample

/-! `Steps.program_decided` for a section with a call that can't reach its function, 4 GiB away. Bald refuses it. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace StopsExample
open SystemLink SystemLink.Meaning FieldsExample
open SectionExample (Bare lookups speaks)

def before : List Std.U8 := [0xe8#u8,0#u8,0#u8,0#u8,0#u8]
def section_ : Slice Std.U8 := .from before (by simp [before]; scalar_tac)
theorem was : section_.val = before := Slice.from_val _ _

noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Bare) := {(by fill : bald_output_apply_types.RelocationLayout (σ := Bare)) with
  arch := .X86_64, shared := false, pie := false, lld := false, unapplied := none}
def values : List Std.U64 := [0#u64,0x100400000#u64]
noncomputable def bald : Section (σ := Bare) := {(by fill : Section (σ := Bare)) with
  job := {(by fill : bald_output_apply_types.Job) with addr := 0x400000#u64}
  layout := layout, src := section_, base := 0#usize, values := .from values (by simp [values]; scalar_tac), symbol_flags := .from [0#u8,0#u8] (by simp; scalar_tac)
  shared_dyn := none, branch_routes := none, weak_calls := false, unallocated := false, tls_offsets := false, debug := none, deletions := none, jump_flip := none, direct_words := false}
def rows : List bald_elf_abi.Rela := [⟨1#u64,0x100000004#u64,(-4)#i64⟩]
def relas : bald_reloc_records.Relocations := .Full (.from rows (by simp [rows]; scalar_tac))

theorem table (i : Std.Usize) (r) (at_ : rows[i.val]? = some r) : bald_reloc_records.Relocations.at relas i = ok r := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) (.from rows (by simp [rows]; scalar_tac)) i = ok (some r) := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get]
    rw [Slice.getElem?_Usize_eq,Slice.from_val,at_]
  simp only [bald_reloc_records.Relocations.at,relas,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,bind_ok,bind_tc_ok]
  rfl

theorem steady : Apply.Steady bald where
  shared := rfl
  gnu := rfl
  whole := rfl
  preempted := rfl
  routes := rfl
  tls := rfl
  live := rfl
  kept := rfl
  flip := rfl
  guard := by simp [bald,Slice.from_val,values]

theorem away : Steps.Valued lookups (fun _ => True) bald 1#u32 0x100400000#u64 where
  value := by rw [show bald.values.val = values from Slice.from_val _ _]; rfl
  flag := ⟨0#u8,by rw [show bald.symbol_flags.val = [0#u8,0#u8] from Slice.from_val _ _]; rfl,by decide +kernel,by decide +kernel⟩
  own := fun _ _ => rfl
  empty := fun e => absurd e (by decide)

/-- The distance doesn't fit. -/
theorem call : Steps.Plainfield lookups (fun _ => True) bald before.length ⟨1#u64,0x100000004#u64,(-4)#i64⟩ 4#u32 1#u32 1#usize 0x100400000#u64 (.whole .branch 4 .signed) false :=
  ⟨by decide,by decide,by decide,rfl,by decide,away,fun _ => ⟨rfl,rfl⟩,fun e => absurd e (by decide),by decide +kernel⟩

noncomputable def effect (_ : Nat) : Steps.Effect := Steps.Plainfield.effect bald before 0 ⟨1#u64,0x100000004#u64,(-4)#i64⟩ 4#u32 1#u32 1#usize 0x100400000#u64 (.whole .branch 4 .signed)

variable (M D : Bool)

/-- **The link stops**, as the turn of the record does. -/
theorem link_stops : ∃ e l u, run M D false lookups bald () section_ relas 0#usize 1#usize = ok (.Err e,l,u) :=
  (call.stops (M := M) (D := D) (relas := relas) (j := 0) speaks steady rfl (by decide) (fun i is => table i _ (by rw [is]; rfl)) 0#usize rfl () trivial).fails (stop := 1#usize) (by decide) (by unfold Apply.Roomy; rw [was]; simp [before]; scalar_tac)
    (by rw [was]) fun _ _ _ => by rw [was]

/-- **The assumptions of `program_decided` hold together**, also where a value doesn't fit. -/
theorem either_way : (∃ e l u, run M D false lookups bald () section_ relas 0#usize 1#usize = ok (.Err e,l,u)) ∨ ∃ u, run M D false lookups bald () section_ relas 0#usize 1#usize = ok (.Ok false,(),u) := by
  have := Steps.program_decided (ready := trivial) (M := M) (D := D) (look := lookups) (S := bald) (l := ()) (rs := rows) (effect := effect) (first := 0#usize) (stop := 1#usize) rfl rfl table (fun j r at_ _ => by
    match j with
    | 0 =>
      cases at_
      exact .inr (call.decided speaks steady rfl (by decide) rfl fun i is => table i _ (by rw [is]; rfl))
    | j + 1 => simp [rows] at at_) (fun j j' r r' a b _ _ _ _ ne => by
      have la : j < 1 := (List.getElem?_eq_some_iff.mp a).1
      have lb : j' < 1 := (List.getElem?_eq_some_iff.mp b).1
      omega) section_ (by unfold Apply.Roomy; rw [was]; simp [before]; scalar_tac) was
  exact this.imp_right fun ⟨_,u,_,run,_⟩ => ⟨u,run⟩

#print axioms link_stops
#print axioms either_way
end StopsExample
