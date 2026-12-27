import DriverAddressPassRoute
import DriverAddressPassCommand
import LayoutExample

open Aeneas Aeneas.Std Result
namespace DriverAddressPass.Sample
open LoadStage
open LayoutExample (text data note tdata value)

def sections : Slice Step.Section := .from [text,data] (by scalar_tac)
def order : Slice LoadBody.Id := .from [0#u32,1#u32] (by scalar_tac)

theorem command : Command selected (some false) [.Missing,.Missing] :=
  ⟨settings.1,settings.2.1,settings.2.2.1,settings.2.2.2,by scalar_tac,by simp,by simp,by simp⟩

theorem input : Input sections order order [text,data] := by
  have e : sections.val = [text,data] := Slice.from_val _ _
  have f : order.val = [0#u32,1#u32] := Slice.from_val _ _
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,⟨fun _ => true,by simp⟩,?_⟩
  · rw [e]; simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨rfl,rfl⟩
  · rw [e]; intro s m; simp at m; rcases m with rfl|rfl <;> decide
  · rw [e]; intro s m; simp at m; rcases m with rfl|rfl <;> decide
  · rw [f,e]; rfl
  · rw [f]; decide
  · rw [f]; scalar_tac

theorem scansRun : ∃ s, Calls sections sections order order s ∧
    s.has = false ∧ s.tls = none ∧ s.pointer = 0#u64 ∧ s.groups.val = [] :=
  scans input.simple input.row rfl order

theorem rejectsTls : ¬ Simple (.from [text,tdata] (by scalar_tac)) := by
  intro h
  exact absurd (h.localFree tdata (by simp)) (by decide)

theorem rejectsNote : ¬ Simple (.from [note,data] (by scalar_tac)) := by
  intro h
  exact h.ordinary note (by simp) rfl

/-- Exercise the real default calls with two distinct, loaded sections.
With headers apart there is a read-only LOAD before code and data. -/
def placed : Option (List Nat) := do
  let gs ← value (bald_layout_segments.default_segments (over grouped sections) order LayoutExample.grouping)
  let some o ← value (bald_layout_default_addresses.options (link 4194304#u64 288#u64 true false false)
    (over DefaultCalls.given sections)) | none
  let (r,ys) ← value (bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given sections)
    order (DefaultCalls.vec DefaultCalls.back gs) o)
  let .Ok a := r | none
  let final_ := over DefaultCalls.taken ys
  let (tls,tp) ← value (bald_layout_segments.tls_layout_in (over grouped final_) .X86_64 4096#u64 (false,empty))
  let moved ← value (bald_layout_segment_numbers.renumber_segments (over LayoutHanded.numbered a.segments.slice) order order)
  let (page,last) ← value (bald_layout_assign_finish.pages.stated (over LayoutHanded.finished moved) 4096#u64 false false .X86_64)
  return [o.relro.toNat,o.lazy.val,a.relro.size.val,last.val.length,tls.isSome.toNat,tp.val,page.val] ++ final_.val.map (·.flags.val) ++ last.val.map (·.flags.val)

#guard placed == some [0,0,0,3,0,0,4096,6,3,4,5,6]
#guard (value (stack none [.Plain,.Plain])).any fun p => p.1.isSome && !p.2
#guard (value (stack none [.Plain,.Missing])).any fun p => p.1.isSome && p.2
#guard (value (stack none [.Missing,.Missing])).any fun p => p.1.isNone
#guard (value (stack (some false) [.Executable])).any fun p => p.1.isSome && !p.2
def interp : Step.Section :=
  { data with «name» := .from [46#u8,105#u8,110#u8,116#u8,101#u8,114#u8,112#u8] (by scalar_tac) }
#guard (interpreter (.from [interp] (by scalar_tac)) (some 0#u32)).isSome
#guard (interpreter (.from [{interp with size := 0#u64}] (by scalar_tac)) (some 0#u32)).isNone
#guard (value (bald_layout_default_addresses.options (link 4194304#u64 288#u64 true false true)
  (over DefaultCalls.given sections))).any fun o => o.any fun x => x.relro && x.lazy.val == 24
#guard (value (bald_layout_default_addresses.options (link 4194304#u64 288#u64 true false false)
  (over DefaultCalls.given (.from [{text with align := 8192#u64},data] (by scalar_tac))))).any Option.isNone

section
open Route bald_layout_assign_addresses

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
    arch := .X86_64, separate := .Loadable, headers_apart := true, ld_relro := false, relro_enabled := false
    join_loads := true }

theorem site_ok : Site site selected := by
  refine ⟨rfl,by simp [site,empty],rfl,rfl,rfl,rfl,rfl,rfl,rfl,settings.2.1.symm,rfl,?_,⟨false,rfl⟩,?_⟩
  · rfl
  · rw [settings.2.2.1]; rfl

/-- A planned link and a headerless image must decline this route.
On success the two distinct sections have increasing addresses. -/
def routed (planned headerless : Bool) : Option Bool := do
  let gs ← value (bald_layout_segments.default_segments (over grouped sections) order LayoutExample.grouping)
  let (r,ys,_,_) ← value (ordinary.route (σ := Unit) {site with headerless} planned
    (over wrap (over DefaultCalls.given sections)) (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back gs)) Route.nil)
  match r,ys.val with
  | some (.Ok a),[x,y] => some (a.relro_size == 0#u64 && a.segments.val.length == 3 && x.addr.val < y.addr.val)
  | none,_ => some false
  | _,_ => none

#guard routed false false == some true
#guard routed false true == some false
#guard routed true false == some false
#print axioms site_ok
end

#print axioms command
#print axioms input
#print axioms scansRun
#print axioms rejectsTls
#print axioms rejectsNote
end DriverAddressPass.Sample
