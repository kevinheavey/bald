import LayoutDefaultAddresses
import LayoutStage
import FilePlaces

/-! `bald_layout_default_addresses::assign` calls functions of three other crates, which have translations of their own.
This gives `assign` those translations. Each translation has types of its own for the same Rust structures. -/
open Aeneas Aeneas.Std Result
namespace DefaultCalls
open LoadStage

namespace Given
abbrev Section := bald_layout_default_addresses.bald_layout_merge_types.OutputSection
abbrev Segment := bald_layout_default_addresses.bald_layout_placement.Segment
abbrev Rules := bald_layout_default_addresses.bald_layout_builtin_step.plain.Rules
abbrev Cursor := bald_layout_default_addresses.bald_layout_builtin_step.plain.Cursor
abbrev Overflow := bald_layout_default_addresses.bald_layout_builtin_step.plain.Overflow
abbrev Separate := bald_layout_default_addresses.bald_layout_control.SeparateCode
end Given
abbrev Rules := bald_layout_builtin_step.plain.Rules
abbrev Cursor := bald_layout_builtin_step.plain.Cursor

def taken (s : Given.Section) : Step.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

def given (s : Step.Section) : Given.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

def filed (s : Step.Section) : FilePlaces.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

def unfiled (s : FilePlaces.Section) : Step.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

def mapped (g : Given.Segment) : Seg.Segment :=
  { flags := g.flags, first := g.first, last := g.last, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset,
    filesz := g.filesz, memsz := g.memsz, align := g.align }

def back (g : Seg.Segment) : Given.Segment :=
  { flags := g.flags, first := g.first, last := g.last, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset,
    filesz := g.filesz, memsz := g.memsz, align := g.align }

def separate : Given.Separate → bald_layout_builtin_step.bald_layout_control.SeparateCode
  | .Loadable => .Loadable
  | .Code => .Code
  | .Off => .Off

def rules (r : Given.Rules) : Rules :=
  { pages := ⟨r.pages.load,r.pages.relro⟩, separate := separate r.separate, relro := r.relro, lazy := r.lazy, bss := r.bss, word := r.word,
    apart := r.apart }

def cursor (c : Given.Cursor) : Cursor :=
  { address := c.address, offset := c.offset, relro_start := c.relro_start, relro_end := c.relro_end }

def uncursor (c : Cursor) : Given.Cursor :=
  { address := c.address, offset := c.offset, relro_start := c.relro_start, relro_end := c.relro_end }

def overflow : bald_layout_builtin_step.plain.Overflow → Given.Overflow
  | .Load => .Load
  | .Section k => .Section k

def result : core.result.Result Unit bald_layout_builtin_step.plain.Overflow → core.result.Result Unit Given.Overflow
  | .Ok u => .Ok u
  | .Err e => .Err (overflow e)

def vec {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β := ⟨over f v.slice⟩

theorem over_over {α β : Type} {f : α → β} {g : β → α} (h : ∀ x, g (f x) = x) (s : Slice α) : over g (over f s) = s := by
  apply Slice.ext
  simp only [over,Slice.from_val,List.map_map]
  conv_rhs => rw [← List.map_id s.val]
  exact List.map_congr_left fun x _ => h x

/-- The shipped functions. -/
instance : bald_layout_default_addresses.Foreign Unit where
instance shipped : bald_layout_default_addresses.Calls Unit where
  function0 outs word := bald_layout_builtin_step.plain.padded_bss (over taken outs) word
  function1 outs order g base c r now := do
    let (res,outs',g',base',c') ← bald_layout_builtin_step.plain.layout_with_headers (over taken outs) order
      (vec (fun g => opened (mapped g)) g) base (cursor c) (rules r) now
    ok (result res,over given outs',vec (fun g => back (closed g)) g',base',uncursor c')
  function2 outs x base := bald_layout_builtin_step.relro.file_offset (over taken outs) x base
  function3 g outs order off headers := do
    let (g',off') ← bald_layout_segments.omit_empty_loads (vec mapped g) (over (fun s => grouped (taken s)) outs) order off headers
    ok (vec back g',off')
  function4 outs order off := do
    let (res,outs',off') ← bald_layout_unloaded.place (over (fun s => filed (taken s)) outs) order off
    ok (res,over (fun s => given (unfiled s)) outs',off')

end DefaultCalls
