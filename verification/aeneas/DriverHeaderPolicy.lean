import LayoutBuiltinReuse
import Straight

/-! The production decision before the driver adds its other program headers.
The count call is a parameter here and is instantiated by DriverHeaderPolicyPlan. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_reuse
namespace DriverHeaderPolicy
open bald_layout_control

abbrev Segment := bald_layout_placement.Segment
abbrev Section := bald_layout_merge_types.OutputSection

/-- With no segment addresses or section starts the test uses only PF_X
of the first LOAD. In particular later executable LOADs cannot change it. -/
theorem placement (c : LayoutControl) (starts : Slice (String × Std.U64))
    (ro : c.rodata_segment = none) (ld : c.ldata_segment = none) (empty : starts.val = [])
    (gs : Slice Segment) (xs : Slice Section) (order : Slice Std.U32)
    (base page : Std.U64) (g : Segment) (head : gs.val[0]? = some g) :
    bald_layout_builtin_segments.headers_apart gs xs order (starts,c,true,true) base page =
      ok (g.flags &&& 1#u32 != 0#u32) := by
  have cmp : ∃ b, core.cmp.PartialEq.ne.trait_default
      (core.cmp.PartialEqOption SeparateCode.Insts.CoreCmpPartialEqSeparateCode)
      c.separate_code (some .Off) = ok b := by
    rcases c.separate_code with _ | (_ | _ | _) <;>
      simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
        core.option.PartialEqOption.eq,SeparateCode.Insts.CoreCmpPartialEqSeparateCode.eq,
        Discriminant.read_discriminant,SeparateCode.read_discriminant]
  obtain ⟨b,test⟩ := cmp
  have addresses : bald_layout_user_placement.segment_addresses c gs xs order page b =
      ok (alloc.vec.Vec.new (Std.Usize × Std.U64 × Str)) := by
    unfold bald_layout_user_placement.segment_addresses
    rw [ro,ld]
    rfl
  have first : core.slice.Slice.first gs = ok (some g) := by
    simp [core.slice.Slice.first,List.head?_eq_getElem?,head]
  have x : bald_elf_types.PF_X = ok 1#u32 := by
    simp (disch := decide) only [bald_elf_types.PF_X,Straight.shl]
    rfl
  have no : alloc.vec.Vec.is_empty (alloc.vec.Vec.new (Std.Usize × Std.U64 × Str)) = ok true := by
    simp [alloc.vec.Vec.is_empty]
  unfold bald_layout_builtin_segments.headers_apart
  simp [test,addresses,no,empty,first,core.option.Option.is_some_and,
    bald_layout_builtin_segments.headers_apart.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared5SegmentBool.call_once,
    x,lift]

/-- Explicit no-separate-code suppresses separation unless GNU --rosegment
overrides it. The x86-64 default and both explicit separation modes agree. -/
def enabled (c : LayoutControl) : Bool :=
  c.gnu_rosegment || match c.separate_code with
    | some .Off => false
    | _ => true

def choice (c : LayoutControl) (g : Segment) : Bool :=
  enabled c && (g.flags &&& 1#u32 != 0#u32)

theorem ordinary {σ : Type} [Foreign σ] (c : LayoutControl) (starts : Slice (String × Std.U64))
    (gnu : c.ld_lld = false) (ro : c.rodata_segment = none) (ld : c.ldata_segment = none)
    (empty : starts.val = []) (gs : Slice Segment) (xs : Slice Section) (order : Slice Std.U32)
    (base page : Std.U64) (g : Segment) (head : gs.val[0]? = some g) :
    load_headers gs xs order (starts,c,true,true) (.X86_64,.Normal,false,false) base page =
      (do let n ← bald_layout_segments.mapped_load_count gs xs order (!choice c g)
          ok (choice c g,UScalar.cast .U64 n)) := by
  have mode : bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq .Normal .Normal = ok true := by
    simp [bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq]
  have off : c.headers_off_code .X86_64 = ok (enabled c) := by
    unfold LayoutControl.headers_off_code LayoutControl.script_separate_code enabled
    rw [gnu]
    cases c.gnu_rosegment <;> rcases c.separate_code with _ | (_ | _ | _) <;>
      simp [bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64]
  have apart := placement c starts ro ld empty gs xs order base page g head
  unfold load_headers choice
  cases h : enabled c <;> simp [mode,off,h,apart,lift]

#print axioms placement
#print axioms ordinary
end DriverHeaderPolicy
