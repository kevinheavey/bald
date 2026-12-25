import CompareGaps
import PlanMeant
import PlanWhole

/-! **From a planned section to the check of the plan.** `PlanMeant` says that a planned section is meant for its piece of the new link, and `PlanWhole` that an
accepted plan leaves the file of a full link if each section is `Meant` for its piece. This joins them for one section.

`build_patch_file`, `compare_output` and `validate_patch_plan` are translated separately, so Lean has three copies of the same Rust types. `C.of…` and
`V.of…` go from the planner's to those of the comparison and of the check. -/
open Aeneas Aeneas.Std Result WindowGaps
open PatchedLink (Piece Steady)
namespace PlanFits

def each {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β := .from (v.val.map f) (by simp)
theorem in_each {α β : Type} {f : α → β} {v : alloc.vec.Vec α} {y : β} : y ∈ (each f v).val ↔ ∃ x ∈ v.val, f x = y := by simp [each]

namespace P
open bald_input_cache_patch_plan
abbrev View := bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowView
abbrev Copy := bald_input_cache_patch_plan.bald_input_patch_spans.GapCopy
abbrev Sec := bald_input_cache_patch_plan.bald_input_fingerprint.SecFp
abbrev Part := bald_input_cache_patch_plan.bald_input_cache_patch.OutputPatch
abbrev Move := bald_input_cache_patch_plan.bald_input_patch_relocs.RelocTransplant
end P

/-! To the types of the comparison. -/
namespace C
open bald_input_patch_compare
def ofWin (w : bald_input_cache_patch_plan.bald_input_patch_spans.PatchWindow) : bald_input_patch_spans.PatchWindow := ⟨w.start,w.end⟩
def ofView : P.View → bald_input_patch_spans.union.WindowView
  | .Explicit s => .Explicit (.from (s.val.map ofWin) (by simp))
  | .Regular r => .Regular ⟨r.first,r.stride,r.count⟩
def ofSpan (s : bald_input_cache_patch_plan.bald_input_fingerprint.FileSpan) : bald_input_fingerprint.FileSpan := ⟨s.offset,s.len⟩
def ofRela : bald_input_cache_patch_plan.bald_input_fingerprint.RelaRecords → bald_input_fingerprint.RelaRecords
  | .File s => .File (ofSpan s)
  | .Decoded v => .Decoded v
def ofCheck : bald_input_cache_patch_plan.bald_input_fingerprint.SectionCheck → bald_input_fingerprint.SectionCheck
  | .Hashed => .Hashed | .Output => .Output | .Ignored => .Ignored | .Aggregate => .Aggregate
def ofSec (s : P.Sec) : bald_input_fingerprint.SecFp :=
  ⟨s.sechash,s.winhash,s.eligible,s.pad,s.executable,ofSpan s.body,s.rela.map ofRela,s.alloc,s.relocated,ofCheck s.check⟩
def ofCopy (c : P.Copy) : bald_input_patch_spans.GapCopy := ⟨c.input_start,c.input_end,c.output_start⟩
def ofAnswer : bald_input_cache_patch_plan.bald_input_patch_compare.Comparison → Comparison
  | .Unchanged => .Unchanged | .Changed => .Changed | .Gaps v => .Gaps (each ofCopy v)
end C

/-! To the types of the check. -/
namespace V
open bald_output_patch_validate
def ofWin (w : bald_input_cache_patch_plan.bald_input_patch_spans.PatchWindow) : bald_input_patch_spans.PatchWindow := ⟨w.start,w.end⟩
def ofView : P.View → bald_input_patch_spans.union.WindowView
  | .Explicit s => .Explicit (.from (s.val.map ofWin) (by simp))
  | .Regular r => .Regular ⟨r.first,r.stride,r.count⟩
def ofUnion : bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowUnion → bald_input_patch_spans.union.WindowUnion
  | .Explicit v => .Explicit (each ofWin v)
  | .Regular r => .Regular ⟨r.first,r.stride,r.count⟩
  | .Empty => .Empty
def ofCopy (c : P.Copy) : bald_input_patch_spans.GapCopy := ⟨c.input_start,c.input_end,c.output_start⟩
def ofTarget : bald_input_cache_patch_plan.bald_input_cache_patch.FieldTarget → bald_input_cache_patch.FieldTarget
  | .Section => .Section | .SymbolName => .SymbolName
def ofField (w : bald_input_cache_patch_plan.bald_input_cache_patch.FieldWrite) : bald_input_cache_patch.FieldWrite :=
  ⟨w.output_offset,w.value,w.width,ofTarget w.target⟩
def ofScalar : bald_input_cache_patch_plan.bald_input_patch_relocs.width.ScalarWidth → bald_output_patch_validate.bald_input_patch_relocs.width.ScalarWidth
  | .B2 => .B2 | .B4 => .B4 | .B8 => .B8
def ofFixed : bald_input_cache_patch_plan.bald_input_patch_relocs.width.FixedWidth → bald_output_patch_validate.bald_input_patch_relocs.width.FixedWidth
  | .B1 => .B1 | .B2 => .B2 | .B4 => .B4 | .B8 => .B8
def ofReloc : bald_input_cache_patch_plan.bald_input_patch_relocs.PatchReloc → bald_output_patch_validate.bald_input_patch_relocs.PatchReloc
  | .Abs w => .Abs (ofScalar w) | .Pc w => .Pc (ofScalar w) | .Fixed w => .Fixed (ofFixed w) | .Branch26 b => .Branch26 b
def ofMove (t : P.Move) : bald_output_patch_validate.bald_input_patch_relocs.RelocTransplant := ⟨t.old_offset,t.new_offset,ofReloc t.reloc⟩
def ofMode : bald_input_cache_patch_plan.bald_input_cache_patch.PatchMode → bald_input_cache_patch.PatchMode
  | .Window w z => .Window (ofUnion w) z
  | .Gaps cs z => .Gaps (each ofCopy cs) z
  | .FieldWrites ws => .FieldWrites (each ofField ws)
  | .Resize new slot moves snap copy => .Resize new slot (each ofMove moves) snap copy
/-- The same part for the check. -/
def ofPart (o : P.Part) : PlanSections.Section := ⟨o.out_off,o.size,o.src_off,ofMode o.mode⟩
end V

/-- `carried v h … get get' …`: a view and its copy show the same windows, where `get` and the rest are the functions of the planner, and `get'` … the same ones of the
other translation. -/
local macro "carried" v:ident h:ident four:term:max of:ident ofWin:ident get:ident get':ident len:ident len':ident call:ident call':ident width:ident width':ident : tactic => `(tactic| (
  obtain ⟨⟨n,len,size⟩,all⟩ := $h
  cases $v:ident with
  | Explicit s =>
    refine ⟨⟨_,rfl,?_⟩,fun i => ?_⟩
    · cases ok_injective len
      simpa [$of:ident] using size
    · obtain ⟨o,run,is⟩ := all i
      refine ⟨o.map $ofWin,?_,by rw [← is,Option.map_map]; rfl⟩
      have same : o = s.val[i.val]? := by
        simp [$get:ident,core.slice.Slice.get,core.option.Option.copied] at run
        simp [← run]
      subst same
      simp [$of:ident,$get':ident,core.slice.Slice.get,core.option.Option.copied]
  | Regular r =>
    refine ⟨⟨n,?_,size⟩,fun i => ?_⟩
    · simp only [$of:ident,$len':ident,$four:term]
      simpa only [$len:ident] using len
    obtain ⟨o,run,is⟩ := all i
    refine ⟨o.map $ofWin,?_,by rw [← is,Option.map_map]; rfl⟩
    simp only [$get:ident] at run
    obtain ⟨a,ea,run⟩ := PlanSections.got run
    obtain ⟨b,eb,run⟩ := PlanSections.got run
    obtain ⟨c,ec,run⟩ := PlanSections.got run
    simp only [$of:ident,$get':ident,$four:term]
    rw [ea,bind_ok,eb,bind_ok,ec,bind_ok]
    by_cases h : i < c
    · simp only [h,decide_true,core.bool.Bool.then,ite_true,$call:ident,$width:ident] at run
      obtain ⟨x,ex,run⟩ := PlanSections.got run
      cases ok_injective run
      obtain ⟨y,ey,ex⟩ := PlanSections.got ex
      obtain ⟨z,ez,ex⟩ := PlanSections.got ex
      obtain ⟨w,ew,ex⟩ := PlanSections.got ex
      obtain ⟨e,ee,ex⟩ := PlanSections.got ex
      cases ok_injective ex
      have same : $call' (⟨r.first,r.stride,r.count⟩,i) () = ok ⟨z,e⟩ := by
        simp only [$call':ident,$width':ident,$four:term]
        refine (Straight.pass ey _).trans ((Straight.pass ez _).trans ((Straight.pass ew _).trans (Straight.pass ee _)))
      simp only [h,decide_true,core.bool.Bool.then,ite_true,same]
      exact Straight.pass rfl _
    · simp only [h,decide_false,core.bool.Bool.then,Bool.false_eq_true,ite_false] at run ⊢
      cases ok_injective run
      rfl))

private theorem four_c : bald_input_patch_compare.bald_input_patch_spans.union.FOUR_BYTE = bald_input_cache_patch_plan.bald_input_patch_spans.union.FOUR_BYTE := by
  unfold bald_input_patch_compare.bald_input_patch_spans.union.FOUR_BYTE bald_input_cache_patch_plan.bald_input_patch_spans.union.FOUR_BYTE; rfl
private theorem four_v : bald_output_patch_validate.bald_input_patch_spans.union.FOUR_BYTE = bald_input_cache_patch_plan.bald_input_patch_spans.union.FOUR_BYTE := by
  unfold bald_output_patch_validate.bald_input_patch_spans.union.FOUR_BYTE bald_input_cache_patch_plan.bald_input_patch_spans.union.FOUR_BYTE; rfl

theorem compared_windows {v : P.View} {l : Windows} (h : PlanMeant.Shows v l) : CompareGaps.Shows (C.ofView v) l := by
  carried v h (four_c) C.ofView C.ofWin
    bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowView.get bald_input_patch_compare.bald_input_patch_spans.union.WindowView.get
    bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowView.len bald_input_patch_compare.bald_input_patch_spans.union.WindowView.len
    bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowView.get.closure.Insts.CoreOpsFunctionFnOnceTuplePatchWindow.call_once
    bald_input_patch_compare.bald_input_patch_spans.union.WindowView.get.closure.Insts.CoreOpsFunctionFnOnceTuplePatchWindow.call_once
    bald_input_cache_patch_plan.bald_input_patch_spans.union.RegularWindows.width bald_input_patch_compare.bald_input_patch_spans.union.RegularWindows.width

theorem checked_windows {v : P.View} {l : Windows} (h : PlanMeant.Shows v l) : PlanSections.Shows (V.ofView v) l := by
  carried v h (four_v) V.ofView V.ofWin
    bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowView.get bald_output_patch_validate.bald_input_patch_spans.union.WindowView.get
    bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowView.len bald_output_patch_validate.bald_input_patch_spans.union.WindowView.len
    bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowView.get.closure.Insts.CoreOpsFunctionFnOnceTuplePatchWindow.call_once
    bald_output_patch_validate.bald_input_patch_spans.union.WindowView.get.closure.Insts.CoreOpsFunctionFnOnceTuplePatchWindow.call_once
    bald_input_cache_patch_plan.bald_input_patch_spans.union.RegularWindows.width bald_output_patch_validate.bald_input_patch_spans.union.RegularWindows.width

/-- The planner's form of an answer. -/
def answer : _root_.bald_input_patch_compare.Comparison → bald_input_cache_patch_plan.bald_input_patch_compare.Comparison
  | .Unchanged => .Unchanged | .Changed => .Changed
  | .Gaps v => .Gaps (each (fun c => ⟨c.input_start,c.input_end,c.output_start⟩) v)

theorem answered (x) : C.ofAnswer (answer x) = x := by
  cases x with
  | Gaps v =>
    simp only [answer,C.ofAnswer,bald_input_patch_compare.Comparison.Gaps.injEq]
    apply alloc.vec.Vec.ext; simp [each,C.ofCopy,Function.comp_def]
  | _ => rfl

open bald_input_cache_patch_plan (Foreign Calls)
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
private theorem byte {A : Type} {x y : List A} {a n k : Nat} (h : y = x.slice a (a + n)) (lt : k < n) : y[k]? = x[a + k]? := by
  subst h; simp only [List.slice]; grind

omit [Foreign σ] [Calls σ] in
private theorem gap_ends {len at_ : Nat} {l : Windows} (h : Ordered len at_ l) : ∀ g ∈ gaps len at_ l, g.2 ≤ len := by
  induction l generalizing at_ with
  | nil => intro g m; simp only [gaps] at m; split at m <;> simp_all
  | cons w l ih =>
    obtain ⟨_,b,c⟩ := h
    have := ordered_le c
    intro g m
    simp only [gaps] at m
    split at m
    · rcases List.mem_cons.mp m with rfl | m
      · change w.1 ≤ len; omega
      · exact ih c g m
    · exact ih c g m

/-- The function that the planner calls is the one that `CompareGaps` is about. -/
def Called : Prop := ∀ v sec (data : Slice Std.U8) place dels (output : Slice Std.U8) x,
  bald_input_cache_patch_plan.bald_input_patch_compare.compare_output (σ := σ) v sec data place dels output = ok x →
    bald_input_patch_compare.compare_output (C.ofView v) (C.ofSec sec) data place dels output = ok (C.ofAnswer x)

/-- **The comparison answers what `PlanMeant` takes as given.** The windows are in order, as the fingerprint makes them. -/
theorem compares {sec : P.Sec} {data output : Slice Std.U8} {l : Windows} {q : Piece Std.U8} (called : Called (σ := σ))
    (order : Ordered sec.body.len.val 0 l) (within : sec.body.offset.val + sec.body.len.val ≤ data.val.length)
    (bytes : q.bytes = (data.val.drop sec.body.offset.val).take sec.body.len.val) : PlanMeant.Compares (σ := σ) sec data output l q := by
  intro v place x shows run at_
  have len : q.bytes.length = sec.body.len.val := by rw [bytes,List.length_take,List.length_drop]; omega
  obtain ⟨c,run',spec⟩ := CompareGaps.compare_output_exact (C.ofView v) (C.ofSec sec) data place output l (compared_windows shows) order
    (within.trans data.property)
  obtain rfl := ok_injective (run'.symm.trans (called _ _ _ _ _ _ _ run))
  clear run run'
  rcases spec with ⟨_,no⟩ | ⟨input,out,⟨off,size,rfl,_,_,_,iv,ov⟩,is⟩
  · constructor
    · rintro rfl; cases no
    · rintro copies rfl; cases no
  have start := at_ off size rfl
  change input.val = data.val.slice sec.body.offset.val (sec.body.offset.val + sec.body.len.val) at iv
  change out.val = output.val.slice off.val (off.val + sec.body.len.val) at ov
  have new : ∀ k, k < sec.body.len.val → input.val[k]? = q.bytes[k]? := fun k lt => by
    rw [byte iv lt,bytes]; grind
  have old : ∀ k, k < sec.body.len.val → out.val[k]? = output.val[q.start + k]? := fun k lt => by rw [byte ov lt,start]
  have il : input.val.length = sec.body.len.val := by
    rw [iv]; simp only [List.slice]; grind
  have equal : ∀ g ∈ gaps sec.body.len.val 0 l, g ∉ CompareGaps.differing input out l → ∀ k, g.1 ≤ k → k < g.2 → input.val[k]? = out.val[k]? := by
    intro g m no
    have : ¬ CompareGaps.differs input out g = true := fun d => no (by unfold CompareGaps.differing; rw [il]; exact List.mem_filter.mpr ⟨m,d⟩)
    simp only [CompareGaps.differs,decide_eq_true_eq,not_not] at this
    exact (slice_eq _ _ _ _).mp this
  have stands : ∀ k, k < q.bytes.length → ¬ Inside l k → (∀ g ∈ CompareGaps.differing input out l, ¬ (g.1 ≤ k ∧ k < g.2)) → output.val[q.start + k]? = q.bytes[k]? := by
    intro k lt no none_
    rw [len] at lt
    obtain ⟨g,m,lo,hi⟩ := (gaps_exact order (Nat.zero_le k) lt).mpr no
    rw [← old k lt,← new k lt]
    exact (equal g m (fun d => none_ g d ⟨lo,hi⟩) k lo hi).symm
  constructor
  · rintro rfl
    have none_ : CompareGaps.differing input out l = [] := by
      by_contra some_
      rw [ite_eq_right some_] at is
      split at is <;> cases is
    exact fun k lt no => stands k lt no (by simp [none_])
  · rintro copies rfl
    have are : copies.val.map (fun c => (c.input_start.val,c.input_end.val,c.output_start.val)) = (CompareGaps.differing input out l).map CompareGaps.moved := by
      split at is
      · cases is
      · split at is
        · have := CompareGaps.Verdict.gaps.inj is
          rw [← this]; simp [each,CompareGaps.copy,C.ofCopy,Function.comp_def]
        · cases is
    refine ⟨fun c m => ?_,fun k lt no => ?_⟩
    · have : (c.input_start.val,c.input_end.val,c.output_start.val) ∈ (CompareGaps.differing input out l).map CompareGaps.moved := by
        rw [← are]; exact List.mem_map_of_mem m
      obtain ⟨g,mg,e⟩ := List.mem_map.mp this
      simp only [CompareGaps.moved,Prod.mk.injEq] at e
      refine ⟨e.2.2.symm.trans e.1,fun k lo hi => ?_⟩
      unfold CompareGaps.differing at mg
      rw [il] at mg
      have mg := (List.mem_filter.mp mg).1
      have within : Inside (gaps sec.body.len.val 0 l) k := ⟨g,mg,by omega,by omega⟩
      have lt : k < sec.body.len.val := by have := gap_ends order _ mg; omega
      exact (gaps_exact order (Nat.zero_le k) lt).mp within
    · refine stands k lt (fun h => no (.inl h)) fun g mg h => no (.inr ?_)
      have : CompareGaps.moved g ∈ copies.val.map fun c => (c.input_start.val,c.input_end.val,c.output_start.val) := by
        rw [are]; exact List.mem_map_of_mem mg
      obtain ⟨c,mc,e⟩ := List.mem_map.mp this
      simp only [CompareGaps.moved,Prod.mk.injEq] at e
      exact ⟨c,mc,by omega,by omega⟩

/-! ### A planned part, as the check sees it -/

variable {τ : Type} [bald_output_patch_validate.Foreign τ] [bald_output_patch_validate.Calls τ]
/-- A file as the bytes at its places. -/
def image (output : Slice Std.U8) : WriteOperation.Image := (output.val[·]?)

omit [Foreign σ] [Calls σ] in
theorem viewed {w : bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowUnion} {v}
    (h : bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowUnion.view w = ok v) :
    bald_output_patch_validate.bald_input_patch_spans.union.WindowUnion.view (V.ofUnion w) = ok (V.ofView v) := by
  cases w with
  | Explicit s =>
    simp only [bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowUnion.view,ok.injEq] at h
    subst h
    simp only [bald_output_patch_validate.bald_input_patch_spans.union.WindowUnion.view,V.ofUnion,V.ofView,ok.injEq]
    congr 1
    apply Slice.ext; simp [each,alloc.vec.Vec.deref]
  | Regular r =>
    simp only [bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowUnion.view,ok.injEq] at h
    subst h; rfl
  | Empty =>
    simp [bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowUnion.view,lift] at h
    subst h
    simp [bald_output_patch_validate.bald_input_patch_spans.union.WindowUnion.view,lift,V.ofUnion,V.ofView]
    apply Slice.ext; simp [Std.Array.empty,Array.to_slice]

omit [Foreign σ] [Calls σ] in
private theorem placed {sec : P.Sec} {data : Slice Std.U8} {o : P.Part} {q : Piece Std.U8} (h : PlanMeant.At sec data o q) (size : o.size.val = q.bytes.length) :
    PlanServes.At data (V.ofPart o) 0#u64 q := by
  obtain ⟨off,e,start⟩ := h.start
  refine ⟨fun off' e' => ?_,size,?_,by simp,h.room⟩
  · change o.out_off = some off' at e'
    rw [e] at e'; cases e'; exact start
  · change q.bytes = (data.val.drop o.src_off.val).take o.size.val
    rw [size,h.length]; exact h.bytes

omit [Foreign σ] [Calls σ] in
/-- **A part of the same size fits its piece.** -/
theorem kept_fits {sec : P.Sec} {data output map : Slice Std.U8} {o : P.Part} {p q : Piece Std.U8} {l : Windows} {first}
    (kept : PlanMeant.Kept sec data output o p q l) : PlanServes.Meant (image output) map data first (V.ofPart o) p q := by
  cases kept with
  | @window w v mode view shows at_ size steady =>
    exact .window (windows := V.ofUnion w) (by simp [V.ofPart,mode,V.ofMode]) (placed at_ size) (viewed view) (checked_windows shows) steady
  | @gaps copies mode at_ size steady same outside others =>
    refine .gaps (copies := each V.ofCopy copies) (Inside l) (by simp [V.ofPart,mode,V.ofMode]) (placed at_ size) steady ?_ ?_ ?_
    · intro c m; obtain ⟨d,n,rfl⟩ := in_each.mp m; exact same d n
    · intro c m; obtain ⟨d,n,rfl⟩ := in_each.mp m; exact outside d n
    · intro k lt no none_
      exact others k lt fun h => h.elim no fun ⟨c,m,h⟩ => none_ (V.ofCopy c) (in_each.mpr ⟨c,m,rfl⟩) h

/-- **What is assumed of the relocations of a resized section**, for the moves that `prepare_with_body` planned. Each byte that a relocation writes in the new
link belongs to one of them, and the check computes for it, from the old file, the value that the new link has there. -/
structure Values (map : Slice Std.U8) (first : bald_output_patch_validate.Originals) (moves : List P.Move) (q : Piece Std.U8) : Prop where
  values : ∀ t ∈ moves, ∀ (o : Std.Usize) (x : Slice Std.U8) (w : PlanServes.V.Write), o.val = q.start →
    bald_output_patch_validate.compile_transplant map first o (V.ofMove t) x = ok (.Ok w) →
    ∀ i, i < w.output.end.val - w.output.start.val → q.field (t.new_offset.val + i) = w.bytes.val[i]?
  covered : ∀ k, (q.field k).isSome → ∃ t ∈ moves, ∃ n, bald_output_patch_validate.bald_input_patch_relocs.PatchReloc.width (V.ofReloc t.reloc) = ok n ∧
    t.new_offset.val ≤ k ∧ k < t.new_offset.val + n.val

open bald_input_cache_patch_plan (bald_input_cache_fingerprint.PatchBlobView)
open PlanParts (Record Id)
variable {pb : Record} {fp : bald_input_cache_patch_plan.bald_input_fingerprint.Fingerprint} {data output map : Slice Std.U8} {i : Std.Usize} {s : Id} {sec : P.Sec}
  {w : bald_input_cache_patch_plan.bald_input_patch_spans.union.WindowUnion} {blob : Std.Usize} {incremental : Bool} {old : bald_input_cache_patch_plan.Previous}
  {seen : bald_input_cache_patch_plan.bald_input_patch_compare.Comparison} {kind : Option bald_input_cache_patch_plan.Table} {l : Windows} {p q : Piece Std.U8}

/-- What holds of a section that the plan leaves out: the condition of `PlanWhole.Fits` for pieces without an operation. -/
def Rests (m : WriteOperation.Image) (y : PlanWhole.Pair) : Prop :=
  y.2.start + y.2.bytes.length ≤ y.2.stop ∧ ∃ window, Steady y.1 y.2 window ∧ ∀ k, k < y.2.bytes.length → ¬ window k → m (y.2.start + k) = y.2.bytes[k]?

/-- **One section of a plan fits the new link.** `file` is the plan's file, whose input is `data`. A section that is left alone needs nothing. One that is
copied, at its old size or at another one, covers its piece as `PlanWhole` asks. So for sections of these kinds, `Fits` follows from what the record says of
the old link. -/
theorem section_fits {planned : bald_input_cache_patch_plan.Planned} {made} (file : PlanFiles.File (σ := τ))
    (own : ∀ d, bald_output_patch_validate.bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref file.data = ok d → d = data)
    (called : Called (σ := σ)) (r : PlanMeant.Recalls pb data output i s sec w old l p q) (order : Ordered sec.body.len.val 0 l)
    (asked : PlanStep.Asked pb fp data output i s sec w seen kind)
    (good : PlanStep.Planned.Good pb fp data output i s sec w blob incremental old seen kind made planned) :
    (planned = .Nothing → ¬ PlanVerdict.Flag old 128#u8 → old.check = .Hashed ∨ old.check = .Output → Rests (image output) (p,q)) ∧
    (planned = .Kept → ∃ part o, made = [part] ∧ part.output = some o ∧ PlanWhole.Covers (image output) map (file,V.ofPart o) [(p,q)]) ∧
    ∀ tail routes, planned = .Grown tail routes → ∃ part o new slot moves snap copy, made = [part] ∧ part.output = some o ∧ o.mode = .Resize new slot moves snap copy ∧
      bald_input_cache_patch_plan.bald_incremental_slots.checked_incremental_slot new = ok (some slot) ∧
      (q.start + slot.val = q.stop → Values map PlanWhole.none_ moves.val q → PlanWhole.Covers (image output) map (file,V.ofPart o) [(p,q)]) := by
  have answers := compares (σ := σ) (output := output) called order r.within r.bytes
  refine ⟨?_,?_,?_⟩
  · rintro rfl takes checked
    obtain ⟨window,steady,stands⟩ := PlanMeant.alone_stands r asked answers good.2 takes checked
    exact ⟨r.room,window,steady,stands⟩
  · rintro rfl
    obtain ⟨part,o,one,out,kept⟩ := PlanMeant.kept_meant r asked answers good
    refine ⟨part,o,one,out,.one ?_ fun d e => by rw [own d e]; exact kept_fits kept⟩
    have : ∃ off, o.out_off = some off := by cases kept with | window _ _ _ h => exact h.start.imp fun _ => (·.1) | gaps _ h => exact h.start.imp fun _ => (·.1)
    obtain ⟨off,e⟩ := this
    change o.out_off ≠ none; rw [e]; simp
  · rintro tail routes rfl
    obtain ⟨part,o,new,slot,moves,snap,copy,one,out,mode,here,size,slotted⟩ := PlanMeant.grown_meant r good
    refine ⟨part,o,new,slot,moves,snap,copy,one,out,mode,slotted,fun room values => .one ?_ fun d e => ?_⟩
    · obtain ⟨off,e,_⟩ := here.start
      change o.out_off ≠ none; rw [e]; simp
    rw [own d e]
    refine .resize (moves := each V.ofMove moves) (align := snap) (skip := copy) (by simp only [V.ofPart,mode,V.ofMode]) (fun off e => ?_) size ?_ room ?_ ?_
    · obtain ⟨off',e',start⟩ := here.start
      change o.out_off = some off at e
      rw [e'] at e; cases e; exact start
    · rw [size,here.length]; exact here.bytes
    · intro t m; obtain ⟨u,n,rfl⟩ := in_each.mp m; exact values.values u n
    · intro k some_
      obtain ⟨u,n,x⟩ := values.covered k some_
      exact ⟨V.ofMove u,in_each.mpr ⟨u,n,rfl⟩,x⟩

#print axioms compares
#print axioms section_fits

end PlanFits
