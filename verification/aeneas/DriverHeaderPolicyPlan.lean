import DriverHeaderPolicyFirst
import DriverHeaderPolicy

/-! Join load_headers to both translations used by DriverRoutePages.Plan.
No field of the writer or of the eventual ELF header is involved. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderPolicy
open LoadStage DriverRoutePages DriverAddressPass DriverAddressPass.Route
open SystemLink.Meaning
open bald_layout_assign_addresses (AddressInputs)
open bald_layout_builtin_reuse (load_headers)

def send (g : Seg.Segment) : Segment :=
  ⟨g.flags,g.first,g.last,g.vaddr,g.paddr,g.offset,g.filesz,g.memsz,g.align⟩

def takeSegment (g : Segment) : Seg.Segment :=
  ⟨g.flags,g.first,g.last,g.vaddr,g.paddr,g.offset,g.filesz,g.memsz,g.align⟩

def supply (s : Seg.Section) : DriverHeaderPolicy.Section :=
  ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,s.rank,
    s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩

def takeSection (s : DriverHeaderPolicy.Section) : Seg.Section :=
  ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,s.rank,
    s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩

scoped instance shipped : bald_layout_builtin_reuse.Foreign Unit where
  function0 := fun gs xs => bald_layout_segments.mapped_load_count
    (over takeSegment gs) (over takeSection xs)

def token : bald_layout_assign_addresses.bald_layout_control.OrderToken →
    bald_layout_builtin_reuse.bald_layout_control.OrderToken
  | .Group .Text => .Group .Text
  | .Group .Data => .Group .Data
  | .Group .Rodata => .Group .Rodata
  | .Group .Bss => .Group .Bss
  | .Section s => .Section s
  | .ElfHeader => .ElfHeader
  | .ProgramHeaders => .ProgramHeaders
  | .Addr a => .Addr a
  | .Align a => .Align a
  | .Symbol s => .Symbol s

def control (i : AddressInputs (σ := Unit)) : bald_layout_builtin_reuse.bald_layout_control.LayoutControl :=
  let c := i.control
  { xosegment := c.xosegment, gnu_rosegment := c.gnu_rosegment, lrodata_after_bss := c.lrodata_after_bss
    linker_version := c.linker_version, nmagic_relro := c.nmagic_relro, no_toc_sort := c.no_toc_sort
    no_multi_toc := c.no_multi_toc, section_order := DefaultCalls.vec token c.section_order
    section_align := c.section_align, physical_image_base := c.physical_image_base, filler := c.filler
    keep_text_section_prefix := c.keep_text_section_prefix
    separate_code := c.separate_code.map fun s => match s with
      | .Off => .Off | .Code => .Code | .Loadable => .Loadable
    max_page_size := c.max_page_size, rodata_segment := c.rodata_segment, ldata_segment := c.ldata_segment
    short_segment_starts := c.short_segment_starts, ld_lld := c.ld_lld, dot_addresses := c.dot_addresses }

/-- Predict the answer from the first section in *layout* order. -/
def apart (i : AddressInputs (σ := Unit)) (ss : List Step.Section) : Bool :=
  enabled (control i) && ss.head?.any (fun s => s.flags == 6#u64)

variable {ss : List Step.Section} {xs : Slice Step.Section}
  {i : AddressInputs (σ := Unit)} {p : Selection}
  {explicit : Option Bool} {ns : List bald_elf_stack_policy.Note}

theorem agrees (b : Batch xs i.order ss) {v : alloc.vec.Vec Seg.Segment} (groups : Groups ss v) :
    ∃ g, (over send v.slice).val[0]? = some g ∧ choice (control i) g = apart i ss := by
  obtain ⟨x,g,h,f,perm⟩ := first b groups
  refine ⟨send g,?_,?_⟩
  · simp [over,HeaderHandover.slice_val,f]
  · have d := b.ordered x (List.mem_of_getElem? h)
    unfold choice apart
    rw [List.head?_eq_getElem?,h]
    change (_ && (g.flags &&& 1#u32 != 0#u32)) = (_ && (x.flags == 6#u64))
    rw [perm,SectionLoads.perm,d.bits.2.1]
    rcases d.flags with a | a <;> simp [grouped,a]; rfl

/-- Replacing an arbitrary incoming bit with the computed choice requires
no new site conditions. The translated call returns that bit and the very
count consumed by Plan, with the usize-to-u64 conversion shown explicitly. -/
theorem planned (cmd : Command p explicit ns) (site : Site i p)
    (ro : i.rosegment = true) (xo : i.control.xosegment = false) (readable : i.execute_only = false)
    (b : Batch xs i.order ss) :
    let j := {i with headers_apart := apart i ss}
    Site j p ∧ ∃ v n o, Plan j p xs v n o ∧
      load_headers (over send v.slice) (over supply (over grouped xs)) i.order
        (i.section_start,control i,i.rosegment,true) (.X86_64,.Normal,false,false) i.base i.page =
        ok (j.headers_apart,UScalar.cast .U64 n) ∧
      n.val = runs ss ∧ 0 < n.val ∧ n.val ≤ xs.val.length := by
  let j := {i with headers_apart := apart i ss}
  have sj : Site j p := ⟨site.script,site.starts,site.rodata,site.ldata,site.gnu,site.normal,site.headers,
    site.arch,site.maxPage,site.page,site.separate,site.now,site.ld,site.enabled⟩
  obtain ⟨v,n,o,h,len,pos,few⟩ := plan cmd sj ro xo readable b
  obtain ⟨g,head,same⟩ := agrees b (groupedPlan (i := j) b sj ro xo readable cmd.page h)
  refine ⟨sj,v,n,o,h,?_,len,pos,few⟩
  rw [ro,ordinary (control i) i.section_start site.gnu site.rodata site.ldata site.starts _ _ _ _ _ g head,same]
  have mapped : bald_layout_builtin_reuse.bald_layout_segments.mapped_load_count
      (over send v.slice) (over supply (over grouped xs)) i.order (!apart i ss) = ok n := by
    change bald_layout_segments.mapped_load_count (over takeSegment (over send v.slice))
      (over takeSection (over supply (over grouped xs))) i.order (!apart i ss) = ok n
    rw [DefaultCalls.over_over (f := send) (g := takeSegment) (fun _ => rfl),
      DefaultCalls.over_over (f := supply) (g := takeSection) (fun _ => rfl)]
    exact h.mapped
  rw [mapped,bind_ok]

#print axioms agrees
#print axioms planned
end DriverHeaderPolicy
