import DriverPcWritable
import DriverPcDefaults
import DriverPcRelro

/-! The ordinary static PC pair from merge through program headers. -/
open Aeneas Aeneas.Std Result
namespace DriverPcPlaced
open LoadStage DriverPcWritable DriverAddressPass DriverAddressPass.Route
open LayoutFinished LayoutOrdinary LayoutStage
open LinkReference.Equivalence.DriverPositiveExample
open SystemLink.Stages (Setting)
open HeaderHandover (Layout)
open bald_layout_assign_addresses (AssignedAddresses)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {σ : Type} [bald_output_header_layout.Foreign σ]

theorem names : ∀ t ∈ ordered, DriverPcRelro.Ordinary t := by
  intro t m
  simp only [DriverPcWritable.ordered,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact ⟨rfl,by decide,by decide⟩

/-- The fields read by the header handover. Keep unrelated fields opaque.
The static options match site. The only post-assignment edits to the
vectors here are the order filter and the translated renumbering. -/
def finish (x : Layout (σ := σ)) (ys : Slice Step.Section) (after : Slice LoadBody.Id)
    (r : AssignedAddresses (σ := Unit)) (s : Scans) (last : Slice FinishPages.Segment)
    (protect : Bool) : Layout (σ := σ) :=
  {x with
    target := {x.target with arch := .X86_64, lld := false, output_machine := 62#u16}
    sections := {x.sections with outsecs := ⟨over output ys⟩, order := ⟨after⟩}
    script := {x.script with script_phdrs := none, script_writes := Route.nil}
    image := {x.image with
      segments := ⟨over exportSegment last⟩, base := r.headers_addr.getD 4194304#u64
      page := 4096#u64, file_data_end := r.file_data_end, phnum := r.adjusted_phnum.getD 4#u64
      spare_program_headers := r.unused_phdrs, stack_exec := false, gnu_stack := some 0#u64
      s390_pgste := false, openbsd_nobtcfi := false, openbsd_wxneeded := false
      phdr := false, load_align := 4096#u64, note_segs := Route.nil, paged := true, pie := false}
    synthetic := {x.synthetic with tls := none, tp_addr := s.pointer, interp_phdr := none, eh_hdr_sec := none}
    metadata := {x.metadata with gnu_property := none, sframe := none}
    dynamic := {x.dynamic with info := none, relro_addr := r.relro_addr, relro_offset := r.relro_offset
                               relro_size := if protect then r.relro_size else 0#u64}}

variable {before : Slice Step.Section} {ids : alloc.vec.Vec OrderCalls.Given.Id}
  {xs ys : Slice Step.Section} {after : Slice LoadBody.Id} {v : alloc.vec.Vec Seg.Segment}
  {n : Std.Usize} {o : bald_layout_default_addresses.Options} {a : bald_layout_default_addresses.Addresses}
  {s : Scans} {last : Slice FinishPages.Segment} {r : AssignedAddresses (σ := Unit)}

theorem copies {ss : List Step.Section} (x : Layout (σ := σ)) (protect : Bool)
    (p : Pass PC.program (site ids.slice) xs ys ss after v n o a s last)
    (c : OrdinaryRoute.Carried (site ids.slice) Route.nil (answer a) r) :
    let y := finish x ys after r s last protect
    Stores y xs ys none stackPair s a.relro protect ∧
    DriverRoutePages.Copies y last n true stackPair ∧
    y.image.base = a.base ∧ y.image.file_data_end = a.file ∧ y.image.phnum.val = 4 ∧
    y.image.spare_program_headers.val = 0 := by
  obtain ⟨_,tls,_,notes⟩ := p.calls.scan.emptyResults p.input p.flags
  have count : (r.adjusted_phnum.getD 4#u64).val = 4 := by rw [c.headers.1]; rfl
  have zero : r.unused_phdrs.val = 0 := by rw [c.headers.2]; rfl
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,c.relro.1,c.relro.2.1,?_,?_,?_,rfl⟩,
    ⟨?_,rfl,rfl,rfl,rfl,?_⟩,c.base,c.file,count,zero⟩
  · change (over output ys).val = _; simp [over]
  · simp only [finish,c.relro.2.2,answer]
  · rw [notes]; rfl
  · rw [tls]; rfl
  · change (over exportSegment last).val = _; simp [over]
  · simp only [finish,count,zero,p.count]; rfl

def Arranged (before : Slice Step.Section) (ids : alloc.vec.Vec OrderCalls.Given.Id)
    (xs : Slice Step.Section) : Prop :=
  bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks (over OrderCalls.given before)
    (LayoutExample.link false) 62#u16 false () = ok (ids,over OrderCalls.given xs)

/-- Recover the storage equation, independently of the order chosen for traversal. -/
theorem rankedStorage (ready : DefaultOrder.Inputs false before)
    (plain : ∀ t ∈ before.val, t.flags &&& 1024#u64 = 0#u64)
    (run : Arranged before ids xs) :
    xs.val = before.val.map (ranked false) := by
  obtain ⟨_,_,tests⟩ := RelroTests.tests false
  let traits : DefaultCalls.Rules :=
    { pages := ⟨4096#u64,4096#u64⟩, separate := .Loadable, relro := true, lazy := 0#u64,
      bss := none, word := 8#u64, apart := true }
  obtain ⟨_,out,_,eq,_,len,each,_⟩ :=
    DefaultOrder.arranged (σ := Unit) ⟨⟨_,rfl⟩⟩ (link := LayoutExample.link false) ⟨rfl,rfl,rfl,rfl,rfl⟩
      (traits := traits) rfl tests ready LayoutExample.ranks () ⟨_,rfl⟩ false
  have same := congrArg (fun t => over OrderCalls.taken t.2) (DefaultStage.inj (run.symm.trans eq))
  rw [DefaultCalls.over_over (fun _ => rfl),DefaultCalls.over_over (fun _ => rfl)] at same
  subst xs
  apply List.ext_getElem (by simp [len])
  intro k hk _
  have lt := hk
  rw [len] at lt
  obtain ⟨s,e,p⟩ := each _ _ (List.getElem?_eq_getElem lt)
  have free := plain _ (List.getElem_mem lt)
  rw [List.getElem_map,(List.getElem?_eq_some_iff.mp e).2,p.same,p.align.resolve_right (fun bad => bad free)]
  unfold ranked
  rw [← show s.rank.val = RankFits.ranking false before.val[k] from p.rank]
  simp

theorem storage (merge : before.val.Perm (hosts PC.program)) (run : Arranged before ids xs) :
    xs.val = before.val.map (ranked false) := by
  rw [concrete] at merge
  refine rankedStorage (inputs merge) ?_ run
  intro t m
  have h := merge.subset m
  simp at h
  rcases h with rfl|rfl|rfl <;> decide

theorem earlier {b : BaldStage.Addresses} (eq : xs.val = before.val.map (ranked false))
    (h : Sited (xs.val.map staged) b) : Sited (before.val.map staged) b := by
  apply h.earlier (by simp [eq])
  intro k t u e f
  rw [eq] at f
  simp only [List.getElem?_map,Option.map_eq_some_iff] at e f
  obtain ⟨v,mem,rfl⟩ := e
  rw [mem] at f
  simp at f
  subst u
  exact ⟨rfl,rfl,rfl,dvd_refl _⟩

scoped instance overlapModel : bald_layout_section_overlap.Foreign Unit where
  type0 := Std.U64
  type1 := Std.U64
  type2 := Unit
  type3 := LoadBody.Id
  type4 := bald_layout_builtin_step.bald_layout_merge_types.SectionOrigin
  type5 := Std.U8
  type6 := Std.U8
  type7 := Std.U8
  type8 := Unit

open bald_layout_section_overlap in
def overlapSection (t : Step.Section) :
    bald_layout_merge_types.OutputSection (σ := Unit) :=
  ⟨t.name,t.flags,t.sh_type,t.script_command,t.align,t.size,t.entsize,t.addr,t.lma,t.offset,t.rank,
    t.mbind_node,t.inputs,t.script_name_primary,t.backend_metadata,t.script_input_policy⟩

open bald_layout_section_overlap in
/-- No incremental reserve, execute-only adjustment or interpreter.
These calls precede the empty-section filter. Any successful overlap
check also keeps this very vector on x86-64. -/
def Unchanged (ys : Slice Step.Section) (order : Slice LoadBody.Id)
    (a : bald_layout_default_addresses.Addresses) (r : AssignedAddresses (σ := Unit))
    (y : Layout (σ := σ)) : Prop :=
  let gs := over LayoutHanded.mapped (over LayoutHanded.numbered a.segments.slice)
  bald_layout_segments.headers.has_phdr_header false false .Normal false = ok false ∧
  header_table gs (64#u64,288#u64) (false,false) (r.adjusted_phnum.getD 4#u64) =
    ok (y.image.phdr,y.image.phnum) ∧
  ∀ [Calls Unit],
    let out := over overlapSection ys
    make_room none (false,false) gs out order r.file_data_end = ok (y.image.file_data_end,gs,out) ∧
    ∀ diagnostics check result out', check_sections diagnostics out order (check,.X86_64)
      (false,false,false) none = ok (result,out') → out' = out

theorem unchanged (x : Layout (σ := σ)) (ys : Slice Step.Section) (order after : Slice LoadBody.Id)
    (a : bald_layout_default_addresses.Addresses) (r : AssignedAddresses (σ := Unit))
    (s : Scans) (last : Slice FinishPages.Segment) (protect : Bool) :
    Unchanged ys order a r (finish x ys after r s last protect) := by
  refine ⟨?_,?_,?_⟩
  · simp [bald_layout_section_overlap.bald_layout_segments.headers.has_phdr_header,
      bald_layout_section_overlap.bald_layout_segments.headers.has_interp_header]
  · simp [bald_layout_section_overlap.header_table,finish]
  · intro functions
    exact ⟨Addressed.room_kept _ _ _ _,fun _ _ _ _ h => Addressed.check_kept _ _ _ _ _ _ _ _ h⟩

/-- The actual ordinary callee, including its extracted defaults, and
the downstream header calls sharing its returned sections and file end. -/
def Delivered (x : Layout (σ := σ)) (seed : BaldStage.Addresses) (still protect : Bool)
    (before : Slice Step.Section) (ids : alloc.vec.Vec OrderCalls.Given.Id)
    (xs ys : Slice Step.Section) (after : Slice LoadBody.Id) (v : alloc.vec.Vec Seg.Segment)
    (n : Std.Usize) (o : bald_layout_default_addresses.Options) (a : bald_layout_default_addresses.Addresses)
    (s : Scans) (last : Slice FinishPages.Segment) (r : AssignedAddresses (σ := Unit)) : Prop :=
  let y := finish x ys after r s last protect
  let data := placedAt seed o ys a a.file.val
  (∃ rest w, @bald_layout_assign_addresses.ordinary.route Unit model (DriverPcDefaults.install calls) (site ids.slice) false
      (over wrap (over DefaultCalls.given xs)) (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back v))
      Route.nil = ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w)) ∧
  OrdinaryRoute.Carried (site ids.slice) Route.nil (answer a) r ∧
  r.block_bases = ⟨none,Route.nil,0#u64,Route.nil⟩ ∧
  r.script = ⟨Route.nil,⟨[]⟩,none,Route.nil,none,Route.nil,none,none⟩ ∧
  r.script_syms = ⟨[]⟩ ∧ r.script_sym_sections = ⟨[]⟩ ∧
  Unchanged ys ids.slice a r y ∧
  Stores y xs ys none stackPair s a.relro protect ∧ DriverRoutePages.Copies y last n true stackPair ∧
  y.sections.order.val = after.val ∧ y.image.base = a.base ∧ y.image.file_data_end.val = data.finish ∧
  64 + 56 * y.image.phnum.val = data.headers ∧ Sited (before.val.map staged) data ∧ Alone data ∧
  o.relro = true ∧ o.now = false ∧ o.lazy = 24#u64 ∧
  a.relro.address = 0#u64 ∧ a.relro.offset = 0#u64 ∧ a.relro.size = 0#u64 ∧
  (writer y none).relro = none ∧
  bald_output_header_layout.of y = ok (HeaderSections.passed y none) ∧
  ∃ rows, bald_output_program_headers.program_headers (writer y none) = ok (.Ok rows) ∧
    Passed (Setting.of PC.program still) o a.relro xs ys ids.slice (writer y none) data
      rows.val (image data s rows.val) []

theorem deliver {ss : List Step.Section} (x : Layout (σ := σ)) (seed : BaldStage.Addresses) (still protect : Bool)
    (len₀ : before.val.length = 3) (plain : ∀ t ∈ ss, DriverPcRelro.Ordinary t)
    (eq : xs.val = before.val.map (ranked false))
    (p : Pass PC.program (site ids.slice) xs ys ss after v n o a s last) :
    ∃ r, Delivered x seed still protect before ids xs ys after v n o a s last r := by
  obtain ⟨r,rest,w,run,c,blocks,script,syms,secs⟩ :=
    DriverPcDefaults.routed (site_ok _).site p.calls p.first Route.nil
  obtain ⟨store,copy,base,file,count,zero⟩ := copies x protect p c
  obtain ⟨_,le,_,_,sited,alone,_,_,safe⟩ := p.placed.coverage p.batch p.image p.group seed
  let data := placedAt seed o ys a a.file.val
  have located : Sited (before.val.map staged) data := by
    apply earlier eq
    refine ⟨sited.same,sited.aligned,sited.carried,sited.apart,?_,sited.segments,sited.order⟩
    intro k i z
    obtain ⟨lo,hi,free⟩ := sited.files k i z
    exact ⟨lo,lt_of_lt_of_le hi le,free⟩
  have alone' : Alone data :=
    ⟨alone.pages,fun g m h => le_trans (alone.extent g m h) le,alone.front,alone.level,alone.wide⟩
  have heads : 64 + 56 * (finish x ys after r s last protect).image.phnum.val = o.headers.val := by
    rw [count,p.reserve,p.count,p.apart]; rfl
  have clear : ∀ t ∈ xs.val, t.flags &&& bald_output_program_headers.bald_layout_mbind.FLAG = 0#u64 := by
    intro t m
    rw [bald_output_program_headers.bald_layout_mbind.FLAG]
    rcases (p.batch.rows t (p.batch.mem t m)).flags with f|f <;> rw [f] <;> decide
  have three : a.segments.val.length = 3 := by simpa using congrArg List.length p.shape
  have len : xs.val.length = 3 := by rw [eq,List.length_map,len₀]
  refine ⟨r,⟨rest,w,run⟩,c,blocks,script,syms,secs,unchanged x _ _ _ _ _ _ _ _,store,copy,rfl,base,congrArg UScalar.val file,
    heads,located,alone',?_⟩
  exact DriverPcRelro.pass (i := site ids.slice) p.input plain p.flags (p.batch.ready p.image) p.group
    p.calls (by change 0 < 288; decide) p.placed.low store rfl copy
    {seed with finish := a.file.val, headers := o.headers.val} still heads.le alone' clear
    (by rw [three,p.count,p.apart]; rfl) safe (by rw [p.count]; decide)
    (by rw [p.count,len]; decide) (by rw [len,zero]; decide)

open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverRouteEvidence.Witness (args stateOf j1)

/-- Any subset retained by drop_empty_sections works for this handover.
The filter changes traversal indices only. It never filters storage.
No equation for assignment, the first LOAD, or a successful caller is required. -/
theorem placed (x : Layout (σ := σ)) (seed : BaldStage.Addresses) (still protect : Bool)
    (merge : before.val.Perm (hosts PC.program)) (keep : LoadBody.Id → Bool) :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    ∃ ids xs ys after v n o a s last r,
      Arranged before ids xs ∧ xs.val = before.val.map (ranked false) ∧
      after.val = ids.slice.val.filter keep ∧
      Pass PC.program (site ids.slice) xs ys ordered after v n o a s last ∧
      Delivered x seed still protect before ids xs ys after v n o a s last r := by
  have perm := merge
  rw [concrete] at perm
  obtain ⟨ids,xs,run,row,whole⟩ := arrange (inputs perm) perm rfl rfl rfl rfl (by decide) (by decide)
  let after : Slice LoadBody.Id := .from (ids.slice.val.filter keep) (by
    have := List.length_filter_le keep ids.slice.val
    rw [row.length] at this
    change _ ≤ 3 at this
    scalar_tac)
  have filtered : after.val = ids.slice.val.filter keep := by simp [after]
  obtain ⟨ys,v,n,o,a,s,last,p⟩ := pc_address_pass (site_ok ids.slice)
    (x := ranked false code) (y := ranked false datum) (z := ranked false tail)
    (batch row whole) rfl rfl rfl (by decide) (by decide) after ⟨keep,filtered⟩
  have eq := storage merge (ids := ids) (xs := xs) run
  obtain ⟨r,done⟩ := deliver x seed still protect (by rw [merge.length_eq,concrete]; rfl) names eq p
  exact ⟨request.1,request.2.1,request.2.2.1,ids,xs,ys,after,v,n,o,a,s,last,r,run,eq,filtered,p,done⟩

#print axioms names
#print axioms copies
#print axioms rankedStorage
#print axioms storage
#print axioms earlier
#print axioms unchanged
#print axioms deliver
#print axioms placed
end DriverPcPlaced
