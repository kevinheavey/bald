import DynSteps
import ForeignFields

/-! The assumptions of `DynDriver.named` and `DynSteps.tables` hold together, and `configure_dynamic_sections` succeeds: here is a PIE with a loader that calls one function of a library. The
functions that the translation leaves out return what they do for such a link. -/
open Aeneas Aeneas.Std Result
namespace DynDriverExample
open bald_layout_dyn bald_layout_dyn.bald_layout_dyn_sections
open PayloadSections LayoutSeats
open bald_layout_script_types (OutSecs)

/-- A world in which nothing of the parser's types is needed. -/
inductive World : Type
local instance : Foreign World := by constructor <;> exact Unit
local instance : Calls World := by
  constructor
  foreign_fn bald_aarch64_pauth_got.count => fun _ _ _ _ => ok 0#u64
  foreign_fn bald_got_types.GotTable.import_slot_count => fun _ _ => ok 0#usize
  foreign_fn bald_layout_dyn_copies.copied_object => fun _ _ => fail .undef
  foreign_fn bald_resolve_types.Resolution.lookup => fun _ _ => ok none
  foreign_fn bald_layout_dyn_init.InitFiniLayout.tag_count => fun _ => ok 0#u64
  foreign_fn bald_layout_dyn_init.configure_init_fini => fun _ _ _ _ _ => ok ⟨none,none,none,none,none⟩
  foreign_fn bald_layout_dyn_init.configure_dynamic_flags => fun _ _ _ _ flags flags_1 => ok (flags,flags_1)
  foreign_fn bald_script_sections.Sections.linker_file => fun _ => fail .undef
  foreign_fn bald_tlsdesc.move_descriptors => fun _ _ => fail .undef
  foreign_fn bald_tlsdesc.count => fun _ _ _ _ => ok 0#u64
  foreign_fn bald_layout_dyn_sections.reserves_got_plt => fun _ _ _ _ _ => ok false
  foreign_fn bald_layout_dyn_sections.copy_record_count => fun _ => ok 0#usize
  foreign_fn bald_layout_dyn_sections.refuse_unpaged_pie => fun _ _ _ => ok (.Ok ())
  foreign_fn bald_layout_dyn_sections.interpreter_discarded => fun _ => ok false
  foreign_fn bald_layout_dyn_sections.with_load_bias => fun metadata _ => ok (.Ok metadata)
  foreign_fn bald_reloc_scan.GF_INTERPOSABLE => ok 1#u8

/-- Something of a type that the driver only hands on. -/
macro "anything" : tactic => `(tactic| repeat' first
  | exact false | exact none | exact () | exact 0#u64 | exact 0#u32 | exact 0#usize | exact 0#u8 | exact alloc.vec.Vec.new _ | exact Slice.new _ | exact ⟨[]⟩ | exact "" | constructor!)

def resolution : bald_resolve_types.Resolution (σ := World) := by anything
def got : bald_got_types.GotTable := by anything
def iplt : bald_iplt_table.IpltTable := by anything
def loader : Str := toStr "/lib64/ld-linux-x86-64.so.2"
def nothing : OutSecs := ⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩

/-- One function of the library, with one symbol. -/
def metadata : bald_layout_types.DynamicMetadata (σ := World) where
  gnu_hidden_calls := none
  gnu_local_calls := alloc.vec.Vec.new _
  recovered_direct := none
  no_combreloc := false
  script_dso_definitions := alloc.vec.Vec.new _
  lld := false
  arch := .X86_64
  shared := false
  preemptible := .Sparse ⟨[]⟩
  plt_syms := .from [0#u32] (by simp; scalar_tac)
  plt_map := ⟨[(0#u32,0#u32)]⟩
  canonical_plts := .Sparse ⟨[]⟩
  glob_dat := alloc.vec.Vec.new _
  copies := alloc.vec.Vec.new _
  exports := alloc.vec.Vec.new _
  abs_imports := alloc.vec.Vec.new _
  dynsyms := .from [0#u32] (by simp; scalar_tac)
  sparc_registers := alloc.vec.Vec.new _
  unaligned_base := none
  dynsym_undef_overrides := ⟨[]⟩
  dynsym_hashes := alloc.vec.Vec.new _
  dynsym_map := .Sparse ⟨[]⟩
  dynstr := alloc.vec.Vec.new _
  dynsym_name_offs := alloc.vec.Vec.new _
  needed_off := alloc.vec.Vec.new _
  copy_aliases := alloc.vec.Vec.new _
  soname_off := none
  runpath_off := none
  legacy_rpath := false
  audit_off := none
  depaudit_off := none
  filter_offs := alloc.vec.Vec.new _
  auxiliary_offs := alloc.vec.Vec.new _
  gnu_hash_symoffset := 0#u32
  gnu_hash_nexports := 0#u32
  versym := alloc.vec.Vec.new _
  verneeds := alloc.vec.Vec.new _
  verdefs := alloc.vec.Vec.new _
  ppc64_multi_toc := false

def plan : DynamicSectionPlan (σ := World) where
  script := none
  files := Slice.new _
  global_flags := Slice.new _
  counts := ⟨3#u64,0#u64,0#u64,0#u64,(),none,false⟩
  ifunc := ⟨false,false⟩
  relr_ok := false
  relr_hint := 0#u64
  has_dsos := true
  interp_inputs := false

def policy : bald_layout_options.DynamicOptions (σ := World) := { (by anything : bald_layout_options.DynamicOptions (σ := World)) with hash_style := .Gnu }
def opts : bald_layout_dyn_options.DynamicOutputOptions (σ := World) :=
  ⟨policy,false,.X86_64,false,true,loader,false,false,false,false,false,false,false,false,false,false,none⟩

theorem more (a b : Std.Usize) (few : a.val + b.val < 1000) : ∃ c, core.num.checked_add_UScalar a b = some c ∧ c.val = a.val + b.val := by
  obtain ⟨c,run,-,v⟩ := Straight.plusSize a b (by scalar_tac)
  exact ⟨c,by simp [core.num.checked_add_UScalar,run,Option.ofResult],v⟩

/-- The first symbol is empty. -/
theorem count {o} (h : bald_layout_types.DynamicMetadata.checked_dynsym_len metadata = ok o) : ∃ c, o = some c ∧ c.val = 2 := by
  unfold bald_layout_types.DynamicMetadata.checked_dynsym_len at h
  obtain ⟨v,same,h⟩ := ParseRun.bind_ok.1 h
  cases ParseRun.same same
  obtain ⟨p,run,v_⟩ := more (alloc.vec.Vec.len (metadata.dynsyms)) (alloc.vec.Vec.len metadata.copy_aliases) (by simp [metadata])
  have one : p.val = 1 := by rw [v_]; simp [metadata]
  simp only [Usize.checked_add,run,lift,bind_ok] at h
  have go : core.option.Try.branch (some p) = ok (.Continue p) := rfl
  have last : core.slice.Slice.last (alloc.vec.Vec.deref metadata.sparc_registers) = ok none := by
    simp [core.slice.Slice.last,alloc.vec.Vec.deref,metadata]
  have base : metadata.unaligned_base = none := rfl
  simp only [go,last,base,bind_ok,core.option.Option.map_or] at h
  have same : core.cmp.impls.OrdUsize.max (core.cmp.impls.OrdUsize.max p 0#usize) 0#usize = p := by
    have big : ¬p.val < 0 := by omega
    simp [core.cmp.impls.OrdUsize.max,one]
  rw [same] at h
  obtain ⟨c,run',c_⟩ := more p 1#usize (by rw [one]; decide)
  rw [run'] at h
  exact ⟨c,(ParseRun.same h).symm,by rw [c_,one]; rfl⟩

theorem usual : DynDriver.Usual metadata nothing got iplt plan opts where
  mode := rfl
  names := by intro n i h; simp [bound,nothing] at h
  room := by simp [nothing]
  x86 := rfl
  small := fun needed m h => by
    obtain rfl : metadata = m := ParseRun.same (show ok (core.result.Result.Ok metadata) = ok (core.result.Result.Ok m) from h) |> core.result.Result.Ok.inj
    refine ⟨fun n h => ?_,by simp [metadata],by simp [metadata],by simp [metadata]⟩
    obtain ⟨o,counted,last⟩ := ParseRun.bind_ok.1 h
    obtain ⟨c,rfl,two⟩ := count counted
    obtain rfl : c = n := ParseRun.same last
    omega
  indirect := by simp [iplt]
  descriptors := fun n h => by
    obtain rfl : _ = n := ParseRun.same h
    simp

/-- The names of the sections that the driver hands on, with the access of the dynamic one, and all names in their order. -/
def run : Option (Option (List Nat) × Option (List Nat × Nat) × List (List Nat)) :=
  match (configure_dynamic_sections metadata nothing resolution got iplt plan opts).match with
  | .ok (.Ok (info,_),out,_) =>
    let called (s : bald_layout_merge_types.OutputSection) := s.«name».val.map (·.val)
    some (info.layout.interp_phdr.bind fun k => out.secs.val[k.val]?.map called,out.secs.val[info.layout.dynamic_sec.val]?.map fun s => (called s,s.flags.val &&& 7),out.secs.val.map called)
  | _ => none

private def text (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)
#guard run == some (some (text ".interp"),some (text ".dynamic",3),
  [".interp",".dynsym",".dynstr",".gnu.hash",".rela.dyn",".rela.plt",".plt",".got.plt",".dynamic"].map text)

/-- `DynSteps.tables` applies: the tables are a step from no sections at all. -/
theorem stepped : AllPaths.Every (configure_dynamic_sections metadata nothing resolution got iplt plan opts) fun out => ∀ info n, out.1 = .Ok (info,n) →
    SectionCourse.Step (DynSteps.secs nothing) (DynSteps.secs out.2.1) (fun _ => 0) (DynDriver.made.map DynSteps.bytes) :=
  DynSteps.tables usual fun _ _ s h => by simp [DynSteps.secs,nothing] at h

#print axioms usual
#print axioms stepped
end DynDriverExample
