import DriverPcRelro
import LayoutExample

open Aeneas Aeneas.Std Result
namespace DriverPcRelro.Controls
open LoadStage DriverAddressPass DriverAddressPass.Route
open LayoutExample (text data value)
open LinkReference.Equivalence.DriverPositiveExample.PC (program)

def order : Slice LoadBody.Id := .from [0#u32,1#u32] (by scalar_tac)

def got : Step.Section :=
  { data with «name» := .from [46#u8,103#u8,111#u8,116#u8] (by scalar_tac) }

#guard value (candidate text false) == some false
#guard value (candidate data false) == some false
#guard value (candidate got false) == some true
#guard value (candidate {got with size := 0#u64} false) == some false

open bald_layout_assign_addresses

def control : bald_layout_assign_addresses.bald_layout_control.LayoutControl :=
  { xosegment := false, gnu_rosegment := false, lrodata_after_bss := false, linker_version := false
    nmagic_relro := false, no_toc_sort := false, no_multi_toc := false, section_order := Route.nil
    section_align := Route.nil, physical_image_base := none, filler := none, keep_text_section_prefix := false
    separate_code := none, max_page_size := none, rodata_segment := none, ldata_segment := none
    short_segment_starts := Array.make 3#usize [none,none,none], ld_lld := false, dot_addresses := false }

def site : AddressInputs (σ := Unit) :=
  { diagnostics := (), rosegment := true, execute_only := false, script := none, early_defined := none
    section_start := empty, control, magic := .Normal, now := false, resolution := (), order
    script_dots := empty, script_plans := empty, script_objsyms := ⟨[]⟩, base := 4194304#u64
    page := 4096#u64, common_page := 4096#u64, headers_size := 288#u64, headerless := false
    arch := .X86_64, separate := .Loadable, headers_apart := true, ld_relro := false, relro_enabled := true
    join_loads := true }

theorem site_ok : Site site program := by
  refine ⟨rfl,by simp [site,empty],rfl,rfl,rfl,rfl,rfl,rfl,rfl,enabled.page.symm,rfl,enabled.later.symm,
    ⟨false,rfl⟩,?_⟩
  rw [enabled.on_]; rfl

/-- Run the actual caller and inspect the fields left by all four
defaults. Replacing .data by a protected GOT must change the range. -/
def observe (second : Step.Section) (planned : Bool) : Option (List Nat) := do
  let xs : Slice Step.Section := .from [text,second] (by scalar_tac)
  let gs ← value (bald_layout_segments.default_segments (over grouped xs) order LayoutExample.grouping)
  let outs := over wrap (over DefaultCalls.given xs)
  let loads := DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back gs)
  let some o ← value (ordinary.options (σ := Unit) site loads.slice outs) | none
  let (r,_,rest,w) ← value (ordinary.route (σ := Unit) site planned outs loads Route.nil)
  let some (.Ok a) := r | none
  return [o.relro.toNat,o.now.toNat,o.lazy.val,a.relro_addr.val,a.relro_offset.val,a.relro_size.val,
    a.block_bases.merged.val.length,a.script.script_regions.val.length,a.script_syms.entries.length,
    a.script_sym_sections.entries.length,rest.val.length,w.val.length]

#guard observe data false == some [1,0,24,0,0,0,0,0,0,0,0,0]
#guard (observe got false).any fun row => row[5]?.any (· > 0)
#guard (observe data true).isNone

#print axioms site_ok
end DriverPcRelro.Controls
