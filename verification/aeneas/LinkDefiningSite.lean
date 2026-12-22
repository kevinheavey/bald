import LinkDefiningReader

/-! Select the input file and its real section in the shared table.
Only GF_STATIC_SIZE matters to the static GNU SIZE dispatch. Other
flag bits, including those on unresolved weak names, may vary. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Dispatch LinkReference.Dispatch.Sizes
open Relr.Elf Relr.Elf.Objects Direct.bald_input_types Direct.bald_resolve_types
namespace LinkReference.Defining
set_option maxHeartbeats 3600000
set_option maxRecDepth 16384

def StaticFlags (res : NativeTable) (flags : Slice Std.U8) :=
  ∀ (i : Nat) g, res.globals.val[i]? = some g →
    ∃ f, flags.val[i]? = some f ∧ f.val &&& 64 = 0

def plainFlags (res : NativeTable) : Slice Std.U8 :=
  .from (res.globals.val.map fun _ => 0#u8) (by simp)

theorem plain_flags (res : NativeTable) : StaticFlags res (plainFlags res) := by
  intro i g hit
  exact ⟨0#u8,by simp only [plainFlags,Slice.from_val,List.getElem?_map,hit,Option.map_some],by decide⟩

def fileId (j : Job) (idx : Nat) := Keys.narrow ((files j).idxOf idx)

def applyInput (ambient : Direct.ApplyInput) (fs : Slice ObjectFile) (res : NativeTable)
    (flags : Slice Std.U8) (j : Job) (idx : Nat) (sec : Section) : Direct.ApplyInput :=
  let file := fileId j idx
  { ambient with
    obj := fs.val[file.val]?.getD ambient.obj
    job := { ambient.job with «section» := ⟨file,Keys.narrow sec.index⟩ }
    resolution := res
    layout := { profile ambient.layout with
      arch := .X86_64
      files := fs
      global_flags := flags
      deletions := { ambient.layout.deletions with «map» := ⟨[]⟩ } } }

variable {r : Request} {j : Job} {p : Part} {idx : Nat} {b : ByteArray} {f : FileInfo}
    {sec : Section} {ms : List ByteArray} {seed : ObjectFile} {fs : Slice ObjectFile}
    {res : NativeTable} {ss : List Keys.Shard} {route : Router} {flags : Slice Std.U8}

theorem active_part (ready : prepare r = .ok j) (mem : p ∈ j.parts)
    (src : Origin ms p idx b f sec) : idx ∈ files j := by
  obtain ⟨_,_,plan,_⟩ := prepared ready
  have live : p.block ∈ kept j.source (oracle j.source.input) := by
    rw [← plan]
    exact List.mem_map_of_mem mem
  have selected := (List.mem_filter.mp (List.mem_filter.mp live).1).2
  exact List.mem_filterMap.mpr ⟨_,(of_decide_eq_true selected).1,by
    rw [physical_slot src,origin_index src]⟩

structure AtSection (ambient : Direct.ApplyInput) (fs : Slice ObjectFile) (res : NativeTable)
    (flags : Slice Std.U8) (seed : ObjectFile) (j : Job) (idx : Nat)
    (b : ByteArray) (f : FileInfo) (sec : Section) : Prop where
  selected : (files j)[(fileId j idx).val]? = some idx
  loaded : fs.val[(fileId j idx).val]? = some (projectFile seed b f)
  obj : (applyInput ambient fs res flags j idx sec).obj = projectFile seed b f
  file : (applyInput ambient fs res flags j idx sec).job.section.file = fileId j idx
  sectionIndex : (applyInput ambient fs res flags j idx sec).job.section.section.val = sec.index
  sectionHeader : (applyInput ambient fs res flags j idx sec).obj.sections.val[sec.index]? =
    some (header b sec)
  present : FilePresent (applyInput ambient fs res flags j idx sec)
  site : Dispatch.Sizes.Site (profile (applyInput ambient fs res flags j idx sec).layout)
    (projectFile seed b f) (Keys.narrow sec.index)

theorem Loaded.atSection (h : Loaded seed r j fs) (slots : Indexed ss route r j res.file_globals.slice)
    (ready : prepare r = .ok j) (fits : FitsFiles j) (mem : p ∈ j.parts)
    (archive : r.members = .ok ms) (src : Origin (r.regular ++ ms) p idx b f sec)
    (ambient : Direct.ApplyInput) (flags : Slice Std.U8) :
    AtSection ambient fs res flags seed j idx b f sec := by
  have pos : (files j)[(fileId j idx).val]? = some idx :=
    (identify (index := 0) fits (active_part ready mem src) (by decide)).2.2.1
  have entry := h.entry _ _ _ _ _ pos archive src.1 src.2.1
  obtain ⟨row,hit,_⟩ := slots.slot _ _ pos
  obtain ⟨small,atHeader,_⟩ := at_section src.2.1 src.2.2.1
  have obj : (applyInput ambient fs res flags j idx sec).obj = projectFile seed b f := by
    simp [applyInput,entry]
  refine ⟨pos,entry,obj,rfl,small,?_,⟨row,?_⟩,rfl,rfl,rfl,rfl,rfl,header b sec,?_⟩
  · rw [obj]; exact atHeader
  · rw [Keys.wide]; exact hit
  · rw [Keys.wide,small]; exact atHeader

end LinkReference.Defining
