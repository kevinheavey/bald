import LinkDecisionControl
import LinkDecisionVector

/-! Inputs to the two projected loops. The translated length getter
distinguishes explicit and regular windows. Its result is also used
by the translated dispatcher. The scan contract covers unrelaxed
placements with both slices available. -/
namespace LinkPatch.Scan
open Aeneas Aeneas.Std Result Control_bald_input_patch_compare
open PatchPolicy.bald_input_patch_spans.union PatchPolicy.bald_input_fingerprint

def windows (count : Std.Usize) : WindowView → List Window
  | .Explicit ws => ws.val.map fun w => ⟨w.start.val,w.end.val⟩
  | .Regular r => (List.range count.val).map fun i =>
    let start := r.first.val + i*r.stride.val
    ⟨start,start + if r.count.val = count.val then 8 else 4⟩

theorem length {w : WindowView} {n} (read : WindowView.impl.len w = ok n) :
    (windows n w).length = n.val := by
  cases w with
  | Explicit ws =>
    simp only [WindowView.impl.len,Result.ok.injEq] at read
    subst n
    simp [windows]
  | Regular r => simp [windows]

structure Request where
  view : WindowView
  sec : SecFp
  data : Block
  region : Std.U64 × Std.U64
  prior : Block

def Request.available (p : Request) : Bool :=
  decide (p.region.2.val = p.sec.body.len.val ∧
    p.sec.body.offset.val+p.sec.body.len.val ≤ (octets p.data).length ∧
    p.region.1.val+p.sec.body.len.val ≤ (octets p.prior).length)

def Request.job (p : Request) (n : Std.Usize) : Job :=
  ⟨part p.data p.sec.body.offset.val p.sec.body.len.val,p.prior,p.region.1.val,windows n p.view⟩

def Request.source (p : Request) (n : Std.Usize) : Decision.Source :=
  ⟨(p.job n).copy,p.sec.executable⟩

def lookup (w : WindowView) (sec : SecFp) (data : Block)
    (region : PatchPolicy.Region) (prior : Block) : Result Job :=
  match region with
  | none => fail .panic
  | some loc =>
    let p := Request.mk w sec data loc prior
    if p.available then Std.bind (WindowView.impl.len w) fun n => ok (p.job n)
    else fail .panic

/-- Reject an unrecognized graph. Only the normal path after both
source and output lookups and without deletions is modeled. -/
@[instance_reducible] def scans : PatchPolicy.Scans where
  matchesOutput w sec data region deletions prior :=
    match deletions,Comparison.boolean fn_matches data_fn_matches with
    | none,some () => Std.bind (lookup w sec data region prior) fun j => probe j 0 j.windows
    | _,_ => fail .panic
  changedGaps w sec data region prior :=
    match Comparison.bounded fn_gaps data_fn_gaps with
    | none => fail .panic
    | some cap =>
      Std.bind (lookup w sec data region prior) fun j =>
        Std.bind (collect j cap [] (runs j 0 j.windows)) fun result =>
          match result with
          | none => ok none
          | some rs => pack rs

structure Ready (p : Request) (n : Std.Usize) : Prop where
  size : WindowView.impl.len p.view = ok n
  fits : p.available
  sorted : valid (p.job n).size 0 (p.job n).windows

variable {p : Request} {n : Std.Usize}

theorem Ready.lookup (r : Ready p n) :
    Scan.lookup p.view p.sec p.data (some p.region) p.prior = ok (p.job n) := by
  simp only [Scan.lookup,r.fits,↓reduceIte,r.size,bind_ok]

theorem Ready.room (r : Ready p n) : (p.job n).room := by
  obtain ⟨_,_,out⟩ := of_decide_eq_true r.fits
  simp only [Job.room,Request.job,Job.size,part_bytes,List.length_take]
  omega

def changes (j : Job) := dirty j (runs j 0 j.windows)

theorem Ready.boolean (r : Ready p n) :
    @PatchPolicy.bald_input_patch_compare.matches_output scans p.view p.sec p.data (some p.region) none p.prior =
      ok (changes (p.job n)).isEmpty := by
  unfold PatchPolicy.bald_input_patch_compare.matches_output scans
  simp only [Comparison.checks,r.lookup,bind_ok]
  exact Scan.boolean r.room r.sorted

theorem Ready.bounded (r : Ready p n) :
    @PatchPolicy.bald_input_patch_compare.changed_gaps scans p.view p.sec p.data (some p.region) p.prior =
      if (changes (p.job n)).length ≤ 8 then pack (changes (p.job n)) else ok none := by
  unfold PatchPolicy.bald_input_patch_compare.changed_gaps scans
  simp only [Comparison.capacity,r.lookup,bind_ok,
    Scan.bounded r.room (acc := []) (cap := 8) (by simp) (bounds r.sorted),
    List.length_nil,zero_add,List.nil_append,changes]
  by_cases h : (dirty (p.job n) (runs (p.job n) 0 (p.job n).windows)).length ≤ 8 <;>
    simp only [h,↓reduceIte]

theorem Ready.inside (r : Ready p n) : Scan.inside (p.job n) (changes (p.job n)) := by
  intro x mem
  exact bounds r.sorted x (List.mem_of_mem_filter mem)

end LinkPatch.Scan
