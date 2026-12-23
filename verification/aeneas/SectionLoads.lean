import LayoutSegments
import Straight

/-! How the sections of a default layout are grouped into LOADs, and what the final checks promise about their addresses. -/
open Aeneas Aeneas.Std Result
namespace SectionLoads
open bald_layout_segments
set_option linter.unusedSimpArgs false

abbrev Section := bald_layout_merge_types.OutputSection
abbrev Id := bald_layout_merge_types.OutputSectionId
abbrev Segment := bald_layout_placement.Segment

/-! ## Loops -/

/-- A loop that counts up to `n` keeps an invariant that each step keeps. -/
theorem run {α β : Type} (body : α → Result (ControlFlow α β)) (n : Nat) (I : Nat → α → Prop) (Q : β → Prop)
    (step : ∀ k a, I k a → (∃ b, body a = ok (.cont b) ∧ k < n ∧ I (k + 1) b) ∨ ∃ b, body a = ok (.done b) ∧ Q b) :
    ∀ (k : Nat) (a : α), I k a → ∃ b, loop body a = ok b ∧ Q b := by
  intro k
  induction h : n - k using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    intro a i
    rcases step k a i with ⟨b,run,lt,next⟩ | ⟨b,run,q⟩
    · obtain ⟨c,rest,q⟩ := ih (n - (k + 1)) (by omega) (k + 1) rfl b next
      exact ⟨c,by rw [loop.eq_def]; simp only [run,bind_ok]; exact rest,q⟩
    · exact ⟨b,by rw [loop.eq_def]; simp only [run,bind_ok],q⟩

theorem up (i : Std.Usize) (h : i.val + 1 ≤ Std.Usize.max) : ∃ j, i + 1#usize = ok j ∧ Std.Usize.wrapping_add i 1#usize = j ∧ j.val = i.val + 1 :=
  Straight.plusSize i 1#usize h

theorem read {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨y,run,eq⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v i lt)
  rw [alloc.vec.Vec.index_slice_index,run,eq,is]

theorem edit {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (x,v.set i) := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v i lt)
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine run.trans ?_
  rw [is]

/-! ## Sections in output order -/

/-- `ss` are the sections in the order of their file and memory positions. -/
def Ordered (outsecs : Slice Section) (order : Slice Id) (ss : List Section) : Prop :=
  order.val.map (fun id => outsecs.val[(UScalar.val (ty := .U32) id)]?) = ss.map some

theorem Ordered.length {outsecs order ss} (o : Ordered outsecs order ss) : order.val.length = ss.length := by
  simpa using congrArg List.length o

theorem Ordered.fits {outsecs order ss} (o : Ordered outsecs order ss) : ss.length ≤ Std.Usize.max := by
  rw [← o.length]; exact order.property

theorem Ordered.fetch {outsecs order ss} (o : Ordered outsecs order ss) (i : Std.Usize) {x : Section} (h : ss[i.val]? = some x) :
    ∃ id j, Slice.index_usize order i = ok id ∧ bald_layout_merge_types.OutputSectionId.index id = ok j ∧
      Slice.index_usize outsecs j = ok x := by
  have lt : i.val < ss.length := (List.getElem?_eq_some_iff.mp h).1
  have lt' : i.val < order.val.length := o.length ▸ lt
  obtain ⟨id,one,is⟩ := Straight.result (Slice.index_usize_spec order i lt')
  have at_ := congrArg (·[i.val]?) o
  simp only [List.getElem?_map,h,Option.map_some,List.getElem?_eq_getElem lt'] at at_
  have at_ : outsecs.val[(UScalar.val (ty := .U32) id)]? = some x := by rw [is]; simpa using at_
  have wide : (UScalar.cast .Usize (id : Std.U32)).val = UScalar.val (ty := .U32) id := by simp
  have lt'' : (UScalar.cast .Usize (id : Std.U32)).val < outsecs.val.length := by
    rw [wide]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨y,two,is'⟩ := Straight.result (Slice.index_usize_spec outsecs (UScalar.cast .Usize (id : Std.U32)) lt'')
  refine ⟨id,_,one,rfl,two.trans (congrArg ok ?_)⟩
  rw [is']
  have := (List.getElem?_eq_some_iff.mp at_).2
  simpa [wide] using this

/-! ## What a section asks for -/

def allocated (s : Section) : Bool := s.flags &&& 2#u64 != 0#u64
def writable (s : Section) : Bool := s.flags &&& 1#u64 != 0#u64
def threadLocal (s : Section) : Bool := s.flags &&& 1024#u64 != 0#u64
def zeroFill (s : Section) : Bool := s.sh_type = 8#u32
/-- `PF_R`, with `PF_W` and `PF_X` as the section's flags say. -/
def perm (s : Section) : Std.U32 :=
  let p := if writable s then 4#u32 ||| 2#u32 else 4#u32
  if s.flags &&& 4#u64 != 0#u64 then p ||| 1#u32 else p
/-- Zero-filled memory that the segment's file image ends before. -/
def zeroTail (s : Section) : Bool := zeroFill s && !threadLocal s
/-- The section owns memory in an ordinary mapping. -/
def owns (s : Section) : Bool := s.size != 0#u64 && !(zeroFill s && threadLocal s)

theorem consts : bald_elf_types.SHF_ALLOC = ok 2#u64 ∧ bald_elf_types.SHF_WRITE = ok 1#u64 ∧ bald_elf_types.SHF_EXECINSTR = ok 4#u64 ∧
    bald_elf_types.SHF_TLS = ok 1024#u64 ∧ bald_elf_types.PF_R = ok 4#u32 ∧ bald_elf_types.PF_W = ok 2#u32 ∧ bald_elf_types.PF_X = ok 1#u32 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (disch := decide) only [bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_WRITE,bald_elf_types.SHF_EXECINSTR,
      bald_elf_types.SHF_TLS,bald_elf_types.PF_R,bald_elf_types.PF_W,bald_elf_types.PF_X,Straight.shl] <;> rfl

theorem perm_exact (s : Section) : bald_layout_merge_types.OutputSection.perm_for s false = ok (perm s) := by
  obtain ⟨_,w,x,_,r',w',x'⟩ := consts
  unfold bald_layout_merge_types.OutputSection.perm_for bald_layout_merge_types.OutputSection.perm
    bald_layout_merge_types.segment_perm bald_layout_merge_types.LoadPermissions.bits perm writable
  simp only [w,x,r',w',x',bind_ok,lift]
  split <;> split <;> simp_all

theorem nobits_exact (s : Section) : bald_layout_merge_types.OutputSection.is_nobits s = ok (zeroFill s) := by
  simp [bald_layout_merge_types.OutputSection.is_nobits,zeroFill,bald_elf_types.SHT_NOBITS]

/-! ## Joining a LOAD -/

def shares (r : Grouping) (flags last : Std.U32) (s : Section) (p g : Std.U32) : Bool :=
  flags = p || (!r.lld && r.scriptless && flags &&& 2#u32 != 0#u32 && (p &&& 2#u32 != 0#u32 || zeroTail s)) ||
    (r.inserted && last = g) ||
    (!r.rosegment && (!r.xosegment || (last != 1#u32 && g != 1#u32)) && (last ||| g) &&& 2#u32 = 0#u32)

end SectionLoads
