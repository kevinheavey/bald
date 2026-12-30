import LoadStage
import RelroNames
/-! The output sections of a small program: a note, code, thread-local data, other data and `.bss`. The examples of the layout proofs use them. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
set_option maxRecDepth 4000
namespace Sample
open LoadStage

/-- A section before layout, whose rank and places are zero. -/
def made (n : Slice Std.U8) (flags : Std.U64) (sh_type : Std.U32) (size align : Std.U64) : Step.Section :=
  { «name» := n, flags, sh_type, script_command := none, align, size, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16
    inputs := 1#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def note : Step.Section := made (.from [46#u8,110#u8,111#u8,116#u8,101#u8] (by scalar_tac)) 2#u64 7#u32 32#u64 4#u64
def text : Step.Section := made (.from [46#u8,116#u8,101#u8,120#u8,116#u8] (by scalar_tac)) 6#u64 1#u32 100#u64 16#u64
def tdata : Step.Section := made (.from [46#u8,116#u8,100#u8,97#u8,116#u8,97#u8] (by scalar_tac)) 1027#u64 1#u32 8#u64 8#u64
def data : Step.Section := made (.from [46#u8,100#u8,97#u8,116#u8,97#u8] (by scalar_tac)) 3#u64 1#u32 24#u64 8#u64
def bss : Step.Section := made (.from [46#u8,98#u8,115#u8,115#u8] (by scalar_tac)) 3#u64 8#u32 4096#u64 32#u64

def outs : Slice Step.Section := .from [note,text,tdata,data,bss] (by scalar_tac)

theorem outs_ : outs.val = [note,text,tdata,data,bss] := Slice.from_val _ _

theorem each {P : Step.Section → Prop} (a : P note) (b : P text) (c : P tdata) (d : P data) (e : P bss) : ∀ s ∈ outs.val, P s := by
  rw [outs_]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  exact ⟨a,b,c,d,e⟩

theorem names : bytes note.name = str ".note" ∧ bytes text.name = str ".text" ∧ bytes tdata.name = str ".tdata" ∧ bytes data.name = str ".data" ∧ bytes bss.name = str ".bss" := by
  simp only [bytes,note,text,tdata,data,bss,made,Slice.from_val]
  decide

/-- No slots of the linker. -/
theorem no_slots {s : Step.Section} (h : s.inputs = 1#u8) : bald_layout_builtin_step.bald_output_section_bits.HostedInputs.lazy_binding_slots s.inputs = ok false := by
  rw [h]
  unfold bald_layout_builtin_step.bald_output_section_bits.HostedInputs.lazy_binding_slots
  simp only [global_simps,lift,bind_ok]
  exact congrArg ok (by decide)

/-- What the two tests about RELRO say of such a section. -/
theorem asked {s : Step.Section} (h : s.inputs = 1#u8) (now : Bool) :
    bald_layout_builtin_step.relro.in_relro_for s now false = ok (RelroNames.kept (bytes s.name) s.flags.val s.sh_type.val s.rank.val now false) := by
  obtain ⟨lazy,is,b,run,rfl⟩ := RelroNames.kept_exact s now
  obtain rfl : lazy = false := by simpa using is.symm.trans (no_slots h)
  exact run

theorem no_header {s : Step.Section} (h : s.inputs = 1#u8) (plain : s.script_command = none) : bald_layout_builtin_step.relro.has_lazy_header s = ok false := by
  obtain ⟨lazy,is,b,run,rfl⟩ := RelroNames.header_exact s plain
  obtain rfl : lazy = false := by simpa using is.symm.trans (no_slots h)
  simpa using run

#print axioms asked
#print axioms no_header
end Sample
