import FrameBooked

/-! A layout for which the hypotheses of `FramePlt.owns` hold together: a program with `.plt` and `.plt.sec`, each with a record of Bald. The first has a header of its own, and the
second, as in most programs, uses one of the inputs'. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
namespace FramePltWitness

/-- A model whose `place` is the shipped function. -/
inductive Model
-- Which foreign types there are, and whether they have parameters, depends on the rest of the workspace.
set_option linter.unusedTactic false in
local instance : Foreign Model := by
  constructor
  all_goals intros
  all_goals exact Unit
def place_ (p : FramePlans.Plan) (base file address code : Std.U64) : Result (core.result.Result _root_.bald_output_apply_eh.bald_plt_unwind.x86.Placed anyhow.Error) := do
  let r ← _root_.bald_plt_unwind.x86.place (FramePlt.shipped p) base file address code
  match r with
  | core.result.Result.Ok r => ok (.Ok ⟨r.at,r.bytes,r.row⟩)
  | core.result.Result.Err _ => fail .panic

/-- A plan of the shipped function, with `next` behind it. -/
def back (next : Option FramePlans.Plan) : _root_.bald_plt_unwind.bald_plt_unwind_types.Plan → Result FramePlans.Plan
  | .mk none offset section_ span code_offset bytes len wide x64 big cie fde phase mask bias =>
    ok (.mk next offset section_ span code_offset bytes len wide x64 big cie fde phase mask (bias.map fun b => ⟨b.index⟩))
  | _ => fail .panic

theorem back_shipped {next : Option FramePlans.Plan} : ∀ {p q}, back next p = ok q → FramePlt.shipped q = p
  | .mk none _ _ _ _ _ _ _ _ _ _ _ _ _ bias, q, h => by
    obtain rfl := Result.ok_injective h
    cases bias <;> rfl
  | .mk (some _) .., q, h => by simp [back] at h

def describe_ (p : FramePlans.Plan) (cie : Option Std.U64) (e : _root_.bald_output_apply_eh.bald_plt_unwind.x86.Entries) :
    Result (core.result.Result Unit anyhow.Error × FramePlans.Plan) := do
  let (r,q) ← _root_.bald_plt_unwind.x86.describe (FramePlt.shipped p) cie ⟨e.split,e.header,e.ibt,e.bias⟩
  match r with
  | core.result.Result.Ok _ => do
    let q ← back p.next q
    ok (.Ok (),q)
  | core.result.Result.Err _ => fail .panic

local instance : Calls Model := by
  constructor
  all_goals first
    | exact place_
    | exact describe_
    | intros; exact fail .panic

theorem linked : FramePlt.Linked Model := ⟨fun p base file address code r ran => by
  show place_ p base file address code = _
  unfold place_
  rw [ran]; exact bind_ok _ _⟩

theorem linked_describe : FrameBooked.Linked Model := ⟨fun p q cie e ran => by
  have ran : describe_ p cie e = ok (.Ok (),q) := ran
  unfold describe_ at ran
  obtain ⟨⟨r,q'⟩,run,ran⟩ := FrameSections.unbind ran
  cases r with
  | Err => simp at ran
  | Ok u =>
    simp only [uncurry_apply_pair] at ran
    obtain ⟨z,is,ran⟩ := FrameSections.unbind ran
    simp only [ok.injEq,Prod.mk.injEq,true_and] at ran
    subst ran
    rw [run,back_shipped is]⟩

macro "blank_" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

abbrev Section_ := bald_layout_merge_types.OutputSection (σ := Model)
def empty : Section_ := by blank_
def frames : Section_ := { empty with offset := 0x2000#u64, addr := 0x402000#u64, size := 208#u64 }
def layout (first : Option FramePlans.Plan) : _root_.bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := Model) :=
  let l : _root_.bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := Model) := by blank_
  { l with
    outsecs := Slice.from [{ empty with addr := 0x401000#u64, size := 64#u64 },{ empty with addr := 0x401040#u64, size := 48#u64 },frames] (by simp; scalar_tac)
    eh := { l.eh with size := 184#u64, generated := first } }

theorem index_ {l : Slice Section_} {i : Std.U32} {s : Section_} (h : l.val[i.val]? = some s) :
    SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index l i = ok s := by
  have same : (UScalar.cast .Usize i).val = i.val := by simp
  unfold SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index bald_layout_merge_types.OutputSectionId.index
  rw [bind_ok]
  unfold Slice.index_usize
  simp [same,h]

def lazy : _root_.bald_plt_unwind.x86.Entries := { split := true, header := true, ibt := true, bias := false }
def bound : _root_.bald_plt_unwind.x86.Entries := { split := true, header := false, ibt := true, bias := false }

/-- `describe` makes a plan like this for any section with entries. -/
theorem plan (next : Option FramePlans.Plan) (offset : Std.U64) (small : offset.val ≤ 200) (section_ : Std.U32) (span : Std.U64) (cie : Option Std.U64) (before : ∀ c ∈ cie, c.val ≤ offset.val)
    (e : _root_.bald_plt_unwind.x86.Entries) (plain : e.bias = false) : ∃ (p : FramePlans.Plan) (len back : Std.U32), FramePlt.Ready p cie.isNone e len back ∧ p.next = next ∧
      p.offset = offset ∧ p.section = section_ ∧ p.span = span ∧ p.code_offset = 0#u64 := by
  let q : _root_.bald_plt_unwind.bald_plt_unwind_types.Plan := .mk none offset section_ span 0#u64 (Array.repeat 128#usize 0#u8) 0#u8 false true false offset 0#u8 0#u8 0#u8 none
  have short : offset.val+28 < 2^32 := by omega
  obtain ⟨a,len',start,mask,len,back,run,_⟩ := PltRecord.described q cie e rfl plain (by simp [q,Array.repeat]) short before
  obtain ⟨len,back,ready,_⟩ := FramePlt.describes (p := .mk next offset section_ span 0#u64 a len' false true false (cie.getD offset) start 0#u8 mask none) (q := q) rfl rfl rfl rfl plain
    (by simp [q,Array.repeat]) short before run
  exact ⟨_,len,back,ready,rfl,rfl,rfl,rfl,rfl⟩

/-- **The hypotheses of `FramePlt.owns` about the layout hold together** for `.plt` and `.plt.sec`. -/
theorem plt_witness : ∃ p q : FramePlans.Plan, let l := layout (some q)
    FramePlt.Linked Model ∧ FramePlans.Chain l.eh.generated [q,p] ∧ FramePlt.Stack 100 [q,p].reverse ∧ (∀ x ∈ [q,p], FramePlt.Attached l.eh frames l.outsecs x) ∧
      100+FramePlt.total_ [q,p] ≤ l.eh.size.val ∧ p.fde.val = 24 ∧ q.fde.val = 0 := by
  obtain ⟨p,len,back,ready,next,offset,section_,span,zero⟩ := plan none 100#u64 (by decide) 0#u32 64#u64 none (by simp) lazy rfl
  obtain ⟨q,len',back',ready',next',offset',section',span',zero'⟩ := plan (some p) 160#u64 (by decide) 1#u32 48#u64 (some 0#u64) (by simp) bound rfl
  have size : p.len.val = 60 := ready.size
  have size' : q.len.val = 20 := ready'.size
  have fde : p.fde.val = 24 := ready.start
  have fde' : q.fde.val = 0 := ready'.start
  have o : p.offset.val = 100 := by rw [offset]; rfl
  have o' : q.offset.val = 160 := by rw [offset']; rfl
  have s : p.span.val = 64 := by rw [span]; rfl
  have s' : q.span.val = 48 := by rw [span']; rfl
  have at_ : FrameSections.place frames = 0x2000 := rfl
  have addr : frames.addr.val = 0x402000 := rfl
  have base : (layout (some q)).eh.base.val = 0 := rfl
  have top := Std.Usize.max_def
  have files : 0x2000+0+200 ≤ Std.Usize.max := by scalar_tac
  refine ⟨p,q,linked,.next (by rw [next']; exact .next (by rw [next]; exact .done)),⟨o,by omega,trivial⟩,fun x m => ?_,by show 100+(q.len.val+(p.len.val+0)) ≤ 184; omega,fde,fde'⟩
  rcases List.mem_cons.mp m with rfl | m
  · refine ⟨⟨_,_,_,_,ready'⟩,0x401040#u64,⟨⟨_,by rw [section']; exact index_ (by simp [layout]; rfl),by rw [zero']; rfl⟩,by omega,by rw [at_,base]; omega,by rw [addr,base]; omega,?_⟩⟩
    rw [addr,base,o',fde']; decide
  · obtain rfl := List.mem_singleton.mp m
    refine ⟨⟨_,_,_,_,ready⟩,0x401000#u64,⟨⟨_,by rw [section_]; exact index_ (by simp [layout]; rfl),by rw [zero]; rfl⟩,by omega,by rw [at_,base]; omega,by rw [addr,base]; omega,?_⟩⟩
    rw [addr,base,o,fde]; decide

#print axioms linked_describe
#print axioms plt_witness
end FramePltWitness
