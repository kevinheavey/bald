import DrainedGroups
import RunForward

/-! Two files. In the first, the unwind record of the function in section 1 names section 2 and a symbol that the second file defines. In the second,
section 2 has SHF_LINK_ORDER and describes section 1. Two workers share the files. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_unwind bald_par RunForward
open bald_input_types (InputSectionId ObjectFile)
namespace DrainedGroupsExample

local instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
/-- `drain_pre` empties the worklist. -/
local instance : Calls Unit where
  function0 := by intros; exact fail .undef -- size_of
  function1 := by intros; exact fail .undef -- align_of
  function2 := by intros; exact fail .undef -- needs_drop
  function3 := by intros; exact fail .undef -- fmt
  function4 := by intros; exact fail .undef -- fmt
  function5 := by intros; exact fail .undef -- new
  function6 := by intros; exact fail .undef -- into_inner
  function7 := by intros; exact fail .undef -- store
  function8 := by intros; exact fail .undef -- ext_context
  function9 := by intros; exact fail .undef -- ext_context
  function10 := by intros; exact fail .undef -- decode_for
  function11 := by intros; exact fail .undef -- get
  function12 _ _ _ _ := ok (.new _)
  function13 _ _ _ _ := ok ()
  function14 _ _ := ok none
  function15 _ _ _ := ok ()
  function16 := by intros; exact fail .undef -- cast_slice
  function17 := fail .undef -- has_popcnt
  function18 _ := fail .undef
  function19 := by intros; exact fail .undef -- section_name
  function20 := ok
  function21 _ _ _ _ := fail .undef
  function22 _ _ _ := fail .undef
  function23 _ := fail .undef
  function24 := fail .undef -- current_num_threads
  function25 _ _ := fail .undef
  function26 _ _ := fail .undef
  function27 _ _ _ _ := ok none -- frame_run
  function28 _ _ := fail .undef
  function29 _ _ := fail .undef
  function30 := by intros; exact fail .undef -- record_gcpre
  function31 := by intros; exact fail .undef -- gcpre
  function32 := by intros; exact fail .undef -- read

abbrev symbol (section_ : Std.U16) : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,section_,0#u64,0#u64⟩
abbrev header (flags : Std.U64) (link : Std.U32) : bald_elf_abi.Shdr := ⟨0#u32,1#u32,flags,0#u64,0#u64,8#u64,link,0#u32,8#u64,0#u64⟩
abbrev slice {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (h.trans (by scalar_tac))
abbrev vec {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec α := .from l (h.trans (by scalar_tac))

abbrev first : ObjectFile :=
  ⟨toStr "",none,slice [],62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,slice [header 0#u64 0#u32,header 6#u64 0#u32,header 2#u64 0#u32],slice [],
    slice [symbol 0#u16,symbol 1#u16,symbol 2#u16,symbol 0#u16],slice [],slice [],3#usize,none,(),slice [],(),0#usize,slice [],slice [],
    Array.repeat 17#usize 0#u32,slice [],slice [],slice [],slice [],0#u64,(),0#u64,false,(),false,false,false,false,slice [],slice [],slice [],none⟩
abbrev second : ObjectFile := { first with
  sections := slice [header 0#u64 0#u32,header 6#u64 0#u32,header 130#u64 1#u32], symbols := slice [], first_global := 0#usize
  may_have_link_order := true, link_order_sections := slice [2#u32] }
abbrev files : Slice ObjectFile := slice [first,second]

/-- Symbol 1 is the function, 2 its table and 3 the global. -/
abbrev records : Slice Std.U32 := slice [1#u32,2#u32,2#u32,3#u32]
abbrev leads : Slice bald_gc_closure.GcTarget := slice [(4294967298#u64 : Std.U64)]
abbrev edges : bald_gc_edges.GcFileEdges := ⟨slice [],slice [0#u32,0#u32,0#u32,0#u32],slice []⟩
abbrev pre : bald_gc_pre.GcPre :=
  ⟨vec [edges,edges],vec [slice [8#u64],slice []],vec [slice [0#u32,1#u32],slice [0#u32]],vec [records,slice []],
    vec [⟨0#u32,(0#u32 : Std.U32),(4#u32 : Std.U32)⟩],vec [],vec [],vec []⟩
abbrev live : bald_gc_state.Live := ⟨vec [],vec [],vec []⟩
abbrev early : GcEarly := ⟨(),pre,live,vec [⟨0#u32,1#u32⟩],vec [leads,slice []],vec [vec [],vec []],⟨vec [],false⟩,slice [],vec []⟩
/-- Two workers, each with one file. -/
def two : Par := .mk (fun _ => .at 1 .whole .whole) (fun _ => 0) fun _ => .mk (fun _ => .at 1 .whole .whole) (fun _ => 0) fun _ => .alone

/-- The counter of a loop with a signed number goes up by one. -/
theorem counts {x : Std.I32} (few : 0 ≤ x.val ∧ x.val < 100) : core.iter.range.IScalarStep.forward_checked x 1#usize =
    ok (some (IScalar.ofIntCore (x.val+1) (by simp; omega))) := by
  unfold core.iter.range.IScalarStep.forward_checked
  rw [dite_eq_left (by simp [I32.max_eq]; omega)]
  rfl

theorem ranks : DenseRank.Ranked (slice [8#u64]).val (slice [0#u32,1#u32]).val := by
  rw [show (slice [8#u64]).val = [8#u64] from Slice.from_val _ _,show (slice [0#u32,1#u32]).val = [0#u32,1#u32] from Slice.from_val _ _]
  refine ⟨rfl,fun w n h => ?_⟩
  match w with
  | 0 => cases h; decide
  | 1 => cases h; decide
  | _+2 => cases h

/-- The global is the first symbol that has a slot. -/
theorem slot : bald_gc_pre.dense_idx (slice [8#u64]) (slice [0#u32,1#u32]) 3#usize = ok 0#u32 := by
  obtain ⟨i,run,_,is⟩ := DenseRank.index_exact _ _ ranks 3#usize (by simp) (by decide)
  rw [run]
  refine congrArg ok (UScalar.eq_of_val_eq (is.trans ?_))
  rw [show (slice [8#u64]).val = [8#u64] from Slice.from_val _ _]
  decide

theorem roomy {n : Nat} (few : n ≤ 100) : (n ≤ Std.Usize.max) = True := eq_true (few.trans (by scalar_tac))

theorem ran : ∃ out, gc_drain two early files = ok out := by
  refine ⟨?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [two,files,first,second,records,leads,edges,pre,live,early,slice,vec,header,symbol,counts,slot,roomy,U32.rMax,Items.all,Items.of,Runs.items,Cut.runs,Par.cut,Par.child,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,bald_elf_types.EM_ARM]
    rfl
theorem casts : ArmedRecords.Casts (σ := Unit) := fun ws ids run => by
  have : ok ws = ok ids := run
  rw [show ws = ids by simpa using this]

theorem is {α : Type} {l : List α} {h} : (Slice.from l h).val = l := Slice.from_val _ _
theorem is' {α : Type} {l : List α} {h} : (alloc.vec.Vec.from l h).val = l := Slice.from_val _ _

theorem held : DrainedGroups.Held pre (alloc.vec.Vec.deref early.targets) files 0 first (slice [8#u64]) leads records where
  is := by rw [is]; rfl
  bits := by rw [is']; rfl
  leads := by show (vec [leads,slice []]).val[0]? = _; rw [is']; rfl
  stream := by rw [is']; rfl
  rank := ⟨_,by rw [is']; rfl,ranks⟩
  room := by rw [is,is]; decide
  row i s h big := by
    rw [is] at h
    match i with
    | 0 | 1 | 2 | 3 => cases h; revert big; decide
    | _+4 => cases h
  few := by rw [is]; decide

abbrev order : ArmedFdeGroup := ⟨vec [⟨⟨1#u32,1#u32⟩,0#u32,1#u32⟩],vec [⟨1#u32,2#u32⟩]⟩

theorem own : link_order_group 1#usize second = ok (some order) := by
  set_option maxRecDepth 100000 in
  forward [first,second,slice,vec,header,symbol,roomy,U32.rMax,bald_elf_types.EM_ARM]

theorem follows : UnwindPass.Keeps order ⟨1#u32,1#u32⟩ ⟨1#u32,2#u32⟩ := by
  refine ⟨⟨⟨1#u32,1#u32⟩,0#u32,1#u32⟩,by rw [is']; exact List.mem_singleton.mpr rfl,rfl,?_⟩
  unfold UnwindPass.of
  rw [is']
  exact List.mem_singleton.mpr rfl

theorem named : (1#u32,[2#u32,3#u32]) ∈ ArmedRecords.parse ([1#u32,2#u32,2#u32,3#u32].slice 0 4) := by
  rw [show [1#u32,2#u32,2#u32,3#u32].slice 0 4 = [1#u32,2#u32,2#u32,3#u32] from rfl]
  unfold ArmedRecords.parse
  simp

/-- **The function keeps what its record names**, its table and the section of the second file, and section 1 of the second file keeps section 2. -/
theorem kept : ∃ out, gc_drain two early files = ok out ∧ out.fdes.start_stop = false ∧
    (∃ G ∈ out.fdes.groups.val, UnwindPass.Keeps G ⟨0#u32,1#u32⟩ ⟨0#u32,2#u32⟩ ∧ UnwindPass.Keeps G ⟨0#u32,1#u32⟩ ⟨1#u32,1#u32⟩) ∧
    ∃ G ∈ out.fdes.groups.val, UnwindPass.Keeps G ⟨1#u32,1#u32⟩ ⟨1#u32,2#u32⟩ := by
  obtain ⟨out,run⟩ := ran
  obtain ⟨worklist,fdes,rfl,armed,-⟩ := DrainedGroups.drained run
  obtain ⟨off,frames,orders,all,count,each_,own_⟩ := DrainedGroups.armed_groups casts armed
  rw [show early.pre.fde_groups.val = [⟨0#u32,(0#u32 : Std.U32),(4#u32 : Std.U32)⟩] from is'] at count each_
  obtain ⟨G,rfl⟩ := List.length_eq_one_iff.mp count
  have frame := each_ 0 _ G rfl rfl first (slice [8#u64]) leads records held
  refine ⟨_,run,off,⟨G,by simp [all],?_,?_⟩,order,?_,follows⟩
  · rw [frame.keeps,is,is,is]; exact ⟨_,named,rfl,2#u32,by simp,rfl⟩
  · rw [frame.keeps,is,is,is]; exact ⟨_,named,rfl,3#u32,by simp,rfl⟩
  · show order ∈ fdes.groups.val
    rw [all]
    exact List.mem_append_right _ ((own_ order).mpr ⟨1#usize,second,by rw [is]; rfl,own⟩)

#print axioms kept
end DrainedGroupsExample
