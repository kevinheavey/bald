import PatchedLink
import PlanLoop
import WindowGaps

/-! **What a planned section means for the new link.** `PlanStep` says what `build_patch_file` plans for one section. Here `p` is the section's piece in the
old full link and `q` its piece in the new one, at the same layout. `Recalls` lists what is assumed: that the record describes the old link, that the old file
is the old link's, and that equal hashes mean equal contents.

A section that is left alone has all its new bytes in the old file (`alone_stands`). A part of the same size has the place, the bytes and the windows of `q`
(`kept_meant`). A resized part has the place, the bytes and the room (`grown_meant`); the values of its relocations are not covered yet.

Left out: sections from which the link deletes code. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch WindowGaps
open bald_input_cache_patch_plan.bald_input_patch_compare (Comparison)
open PlanParts (Record Id Fresh)
open PatchedLink (Piece Steady)
namespace PlanMeant
variable {σ : Type} [Foreign σ] [Calls σ]

def num (w : bald_input_patch_spans.PatchWindow) : Nat × Nat := (w.start.val,w.end.val)

/-- The windows that a view gives, by index. -/
def Shows (v : bald_input_patch_spans.union.WindowView) (l : Windows) : Prop :=
  (∃ n, bald_input_patch_spans.union.WindowView.len v = ok n ∧ n.val = l.length) ∧
  ∀ i : Std.Usize, ∃ o, bald_input_patch_spans.union.WindowView.get v i = ok o ∧ o.map num = l[i.val]?

/-- Outside of `window`, the old file has the new bytes. -/
def Stands (output : Slice Std.U8) (q : Piece Std.U8) (window : Nat → Prop) : Prop :=
  ∀ k, k < q.bytes.length → ¬ window k → output.val[q.start + k]? = q.bytes[k]?

/-- **What is assumed** of section `s`, number `i`. The windows of its relocations are `l`. -/
structure Recalls (pb : Record) (data output : Slice Std.U8) (i : Std.Usize) (s : Id) (sec : Fresh) (w : bald_input_patch_spans.union.WindowUnion)
    (old : Previous) (l : Windows) (p q : Piece Std.U8) : Prop where
  /-- The layout is the old one. -/
  start : q.start = p.start
  stop : q.stop = p.stop
  room : q.start + q.bytes.length ≤ q.stop
  /-- A full link copies the section from the new input. -/
  bytes : q.bytes = (data.val.drop sec.body.offset.val).take sec.body.len.val
  within : sec.body.offset.val + sec.body.len.val ≤ data.val.length
  /-- The old link deleted nothing from the section, and the record has its place and its size. -/
  whole : PlanParts.deleted pb s = ok none
  place : ∀ off size, PlanStep.job pb s = ok (some (off,size)) → off.val = p.start ∧ size.val = p.bytes.length
  size : old.size.val = p.bytes.length
  /-- The old file is the old link's. -/
  file : ∀ k, k < p.bytes.length → output.val[p.start + k]? = (p.field k).or p.bytes[k]?
  /-- `l` are the windows that the fingerprint found, and relocations write only there. -/
  windows : ∃ v, bald_input_patch_spans.union.WindowUnion.view w = ok v ∧ Shows v l
  covers : ∀ k, (q.field k).isSome → Inside l k
  /-- **Equal hashes mean equal contents**: that of the windows for their places and the bytes in them. Relocations then leave the same there, since symbols keep
  their places at the old layout. The hash of a section is for all of its bytes. -/
  same_windows : sec.body.len.val = old.size.val → sec.winhash = old.winhash → q.field = p.field ∧ ∀ k, Inside l k → q.bytes[k]? = p.bytes[k]?
  same_bytes : sec.body.len.val = old.size.val → sec.sechash = old.sechash → q.bytes = p.bytes ∧ q.field = p.field

/-- **What `compare_output` answers**, for a section without deletions. `CompareGaps.compare_output_exact` proves it in the terms of its own catalog entry. -/
def Compares (sec : Fresh) (data output : Slice Std.U8) (l : Windows) (q : Piece Std.U8) : Prop :=
  ∀ v place x, Shows v l → bald_input_cache_patch_plan.bald_input_patch_compare.compare_output v sec data place none output = ok x →
    (∀ off size, place = some (off,size) → off.val = q.start) →
    (x = .Unchanged → Stands output q (Inside l)) ∧
    ∀ copies, x = .Gaps copies → (∀ c ∈ copies.val, c.output_start.val = c.input_start.val ∧ ∀ k, c.input_start.val ≤ k → k < c.input_end.val → ¬ Inside l k) ∧
      Stands output q fun k => Inside l k ∨ ∃ c ∈ copies.val, c.input_start.val ≤ k ∧ k < c.input_end.val

variable {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data output : Slice Std.U8} {i : Std.Usize} {s : Id} {sec : Fresh} {check}
  {w : bald_input_patch_spans.union.WindowUnion} {blob : Std.Usize} {incremental : Bool} {old : Previous} {seen : Comparison} {kind : Option Table}
  {l : Windows} {p q : Piece Std.U8}

omit [Calls σ] in
theorem Recalls.length (r : Recalls pb data output i s sec w old l p q) : q.bytes.length = sec.body.len.val := by
  rw [r.bytes,List.length_take,List.length_drop]; have := r.within; omega

omit [Calls σ] in
/-- A section with its old size and windows is `Steady`. -/
theorem Recalls.steady (r : Recalls pb data output i s sec w old l p q) (same : PlanVerdict.Windowed old sec) : Steady p q (Inside l) := by
  obtain ⟨field,bytes⟩ := r.same_windows same.1 same.2
  exact ⟨r.start,by rw [r.length,same.1,r.size],field,r.covers,fun k w _ => bytes k w⟩

/-- The comparison that the step made, for windows `l`. -/
private theorem compared (r : Recalls pb data output i s sec w old l p q) (asked : PlanStep.Asked pb fp data output i s sec w seen kind)
    (compares : Compares sec data output l q) (other : seen ≠ .Changed) :
    (seen = .Unchanged → Stands output q (Inside l)) ∧
    ∀ copies, seen = .Gaps copies → (∀ c ∈ copies.val, c.output_start.val = c.input_start.val ∧ ∀ k, c.input_start.val ≤ k → k < c.input_end.val → ¬ Inside l k) ∧
      Stands output q fun k => Inside l k ∨ ∃ c ∈ copies.val, c.input_start.val ≤ k ∧ k < c.input_end.val := by
  obtain ⟨view,place,dels,e1,e2,e3,run⟩ := asked.said.resolve_left other
  obtain ⟨v,ev,shows⟩ := r.windows
  obtain rfl := ok_injective (e1.symm.trans ev)
  obtain rfl := ok_injective (e3.symm.trans r.whole)
  exact compares _ _ _ shows run fun off size h => by subst h; rw [r.start]; exact (r.place off size e2).1

/-- **A section that is left alone** needs no write: what relocations write stays, and the old file has the other new bytes. Sections that one hash covers, that reach
no output, or that take no part in it as they are, have no piece here. -/
theorem alone_stands (r : Recalls pb data output i s sec w old l p q) (asked : PlanStep.Asked pb fp data output i s sec w seen kind)
    (compares : Compares sec data output l q) (alone : PlanVerdict.Alone old sec seen) (takes : ¬ PlanVerdict.Flag old 128#u8)
    (own : old.check = .Hashed ∨ old.check = .Output) : ∃ window, Steady p q window ∧ Stands output q window := by
  cases alone with
  | dropped flag => exact absurd flag takes
  | elsewhere check => rcases own with h | h <;> rw [h] at check <;> simp at check
  | hash _ size same =>
    obtain ⟨bytes,field⟩ := r.same_bytes size same
    refine ⟨fun k => (q.field k).isSome,⟨r.start,by rw [bytes],field,fun _ h => h,fun _ _ _ => by rw [bytes]⟩,fun k lt out => ?_⟩
    rw [r.start,r.file k (bytes ▸ lt),← field,bytes]
    cases h : q.field k with
    | none => rfl
    | some _ => simp [h] at out
  | output _ windows same =>
    exact ⟨_,r.steady windows,(compared r asked compares (by simp [same])).1 same⟩

/-- What a part says about the place and the bytes of its section is what the new link has there. -/
structure At (sec : Fresh) (data : Slice Std.U8) (o : OutputPatch) (q : Piece Std.U8) : Prop where
  start : ∃ off, o.out_off = some off ∧ off.val = q.start
  bytes : q.bytes = (data.val.drop o.src_off.val).take sec.body.len.val
  length : q.bytes.length = sec.body.len.val
  room : q.start + q.bytes.length ≤ q.stop

/-- **A part of the same size** copies the new bytes around the windows, or the gaps that differ. -/
inductive Kept (sec : Fresh) (data output : Slice Std.U8) (o : OutputPatch) (p q : Piece Std.U8) (l : Windows) : Prop
  | window {w v} (mode : o.mode = .Window w 0#u64) (view : bald_input_patch_spans.union.WindowUnion.view w = ok v) (shows : Shows v l)
      (at_ : At sec data o q) (size : o.size.val = q.bytes.length) (steady : Steady p q (Inside l))
  | gaps {copies} (mode : o.mode = .Gaps copies 0#u64) (at_ : At sec data o q) (size : o.size.val = q.bytes.length) (steady : Steady p q (Inside l))
      (same : ∀ c ∈ copies.val, c.output_start.val = c.input_start.val)
      (outside : ∀ c ∈ copies.val, ∀ k, c.input_start.val ≤ k → k < c.input_end.val → ¬ Inside l k)
      (others : Stands output q fun k => Inside l k ∨ ∃ c ∈ copies.val, c.input_start.val ≤ k ∧ k < c.input_end.val)

theorem kept_meant {made : List PatchSec} (r : Recalls pb data output i s sec w old l p q) (asked : PlanStep.Asked pb fp data output i s sec w seen kind)
    (compares : Compares sec data output l q) (good : PlanStep.Planned.Good pb fp data output i s sec w blob incremental old seen kind made .Kept) :
    ∃ part o, made = [part] ∧ part.output = some o ∧ Kept sec data output o p q l := by
  obtain ⟨part,off,size,how,o,rfl,placed,windowed,which,run,out,_⟩ := good
  obtain ⟨at_,src,h⟩ := PlanParts.restored_sound run
  refine ⟨part,o,rfl,out,?_⟩
  rcases h with ⟨_,wide,mode,_⟩ | ⟨dels,_,_,gone,_⟩
  swap
  · rw [r.whole] at gone; simp at gone
  have here : At sec data o q := ⟨⟨off,at_,by rw [r.start]; exact (r.place _ _ placed).1⟩,by rw [src]; exact r.bytes,r.length,r.room⟩
  have wide := wide.trans r.length.symm
  obtain ⟨v,view,shows⟩ := r.windows
  cases how with
  | Unchanged => exact .window mode view shows here wide (r.steady windowed)
  | Changed => exact .window mode view shows here wide (r.steady windowed)
  | Gaps copies =>
    have is : seen = .Gaps copies := by
      rcases which with h | ⟨_,h⟩
      · simp at h
      · exact h.symm
    obtain ⟨each,others⟩ := (compared r asked compares (by simp [is])).2 copies is
    exact .gaps mode here wide (r.steady windowed) (fun c m => (each c m).1) (fun c m => (each c m).2) others

/-- **A part of another size** has the new bytes for the old place. Both sizes have the slot `slot`. -/
theorem grown_meant {made : List PatchSec} {tail routes} (r : Recalls pb data output i s sec w old l p q)
    (good : PlanStep.Planned.Good pb fp data output i s sec w blob incremental old seen kind made (.Grown tail routes)) :
    ∃ part o new slot moves snap copy, made = [part] ∧ part.output = some o ∧ o.mode = .Resize new slot moves snap copy ∧ At sec data o q ∧
      new.val = q.bytes.length ∧ bald_incremental_slots.checked_incremental_slot new = ok (some slot) := by
  obtain ⟨part,off,size,g,rfl,placed,_,_,run,out,_⟩ := good
  obtain ⟨old_,slot,_,_,_,_,plan,_,copy,_,_,_,_,fits,_,_,_,_,snap,is,_⟩ := PlanParts.grown_sound run
  refine ⟨part,g.output,_,slot,plan.transplants,snap,copy,rfl,out,by rw [is],⟨⟨off,by rw [is],by rw [r.start]; exact (r.place _ _ placed).1⟩,by rw [is]; exact r.bytes,r.length,r.room⟩,?_,fits⟩
  rw [r.length]; simp

#print axioms alone_stands
#print axioms kept_meant
#print axioms grown_meant

end PlanMeant
