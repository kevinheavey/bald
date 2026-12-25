import PatchedFile
import PlanFiles

/-! **From a checked plan to the file of a full link.** `PlanFiles` says what `validate_patch_plan` accepts, and `PatchedFile` what
the operations do if each serves its piece. This joins them for one section: an operation that the check made serves the piece, if
the plan was meant for it (`Meant`). `Meant` is what `build_patch_file` owes, which is not proved.

The check and the writer are translated separately, so Lean has two copies of the same Rust types. `carry` goes from one to the other. -/
open Aeneas Aeneas.Std Result WindowGaps
open PatchedLink (Piece Steady)
open PatchedFile (Serves)
namespace PlanServes
set_option linter.unusedSimpArgs false

namespace V
abbrev Range := bald_output_patch_validate.ValidatedRange
abbrev Write := bald_output_patch_validate.ValidatedWrite
abbrev Copy := bald_output_patch_validate.ValidatedCopy
abbrev View := bald_output_patch_validate.bald_input_patch_spans.union.WindowView
abbrev Win := bald_output_patch_validate.bald_input_patch_spans.PatchWindow
end V
namespace W
abbrev Range := bald_output_patch_windows.bald_output_patch_validate.ValidatedRange
abbrev Write := bald_output_patch_windows.bald_output_patch_validate.ValidatedWrite
abbrev Copy := bald_output_patch_windows.bald_output_patch_validate.ValidatedCopy
abbrev View := bald_output_patch_windows.bald_input_patch_spans.union.WindowView
abbrev Win := bald_output_patch_windows.bald_input_patch_spans.PatchWindow
end W

variable {σ τ : Type} [bald_output_patch_validate.Foreign σ] [bald_output_patch_validate.Calls σ] [bald_output_patch_windows.Foreign τ]

def range (r : V.Range) : W.Range := ⟨r.start,r.end⟩
def write (w : V.Write) : W.Write := ⟨range w.output,w.bytes⟩
def copy (c : V.Copy) : W.Copy := ⟨range c.output,c.input⟩
def win (w : V.Win) : W.Win := ⟨w.start,w.end⟩
def each {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β := .from (v.val.map f) (by simp)
def view : V.View → W.View
  | .Explicit s => .Explicit (.from (s.val.map win) (by simp))
  | .Regular r => .Regular ⟨r.first,r.stride,r.count⟩

/-- The same operation for the writer. Landing pads are not looked at. -/
def carry (pads : bald_output_patch_validate.bald_code_rewrite.LandingPads (σ := σ) → bald_output_patch_windows.bald_code_rewrite.LandingPads (σ := τ)) :
    PlanSections.Op (σ := σ) → PatchedFile.Op (σ := τ)
  | .CodeRewrites r => .CodeRewrites (pads r)
  | .Window p => .Window ⟨range p.output,p.input,view p.windows,range p.slot⟩
  | .Gaps g => .Gaps ⟨range g.output,each copy g.copies,range g.slot⟩
  | .FieldWrite w => .FieldWrite (write w)
  | .Resize r => .Resize ⟨range r.output,r.input,range r.slot,each write r.writes⟩

private theorem in_each {α β : Type} {f : α → β} {v : alloc.vec.Vec α} {y : β} : y ∈ (each f v).val ↔ ∃ x ∈ v.val, f x = y := by simp [each]

private theorem four : bald_output_patch_windows.bald_input_patch_spans.union.FOUR_BYTE = bald_output_patch_validate.bald_input_patch_spans.union.FOUR_BYTE := by
  unfold bald_output_patch_windows.bald_input_patch_spans.union.FOUR_BYTE bald_output_patch_validate.bald_input_patch_spans.union.FOUR_BYTE; rfl

/-- Both copies of a view show the same windows. -/
theorem shows {v : V.View} {l : Windows} (h : PlanSections.Shows v l) : CopyWindow.Shows (view v) l := by
  obtain ⟨⟨n,len,size⟩,all⟩ := h
  cases v with
  | Explicit s =>
    refine ⟨⟨_,rfl,?_⟩,fun i => ?_⟩
    · obtain rfl := ok_injective len
      simpa [view] using size
    · obtain ⟨o,run,is⟩ := all i
      refine ⟨o.map win,?_,by rw [← is,Option.map_map]; rfl⟩
      have same : o = s.val[i.val]? := by
        simp [bald_output_patch_validate.bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied] at run
        simp [← run]
      subst same
      simp [view,bald_output_patch_windows.bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied]
  | Regular r =>
    refine ⟨⟨n,?_,size⟩,fun i => ?_⟩
    · simp only [view,bald_output_patch_windows.bald_input_patch_spans.union.WindowView.len,four]
      simpa only [bald_output_patch_validate.bald_input_patch_spans.union.WindowView.len] using len
    obtain ⟨o,run,is⟩ := all i
    refine ⟨o.map win,?_,by rw [← is,Option.map_map]; rfl⟩
    simp only [bald_output_patch_validate.bald_input_patch_spans.union.WindowView.get] at run
    obtain ⟨a,ea,run⟩ := PlanSections.got run
    obtain ⟨b,eb,run⟩ := PlanSections.got run
    obtain ⟨c,ec,run⟩ := PlanSections.got run
    simp only [view,bald_output_patch_windows.bald_input_patch_spans.union.WindowView.get,four]
    rw [ea,bind_ok,eb,bind_ok,ec,bind_ok]
    by_cases h : i < c
    · simp only [h,decide_true,core.bool.Bool.then,ite_true,bald_output_patch_validate.bald_input_patch_spans.union.WindowView.get.closure.Insts.CoreOpsFunctionFnOnceTuplePatchWindow.call_once,
        bald_output_patch_validate.bald_input_patch_spans.union.RegularWindows.width] at run
      obtain ⟨x,ex,run⟩ := PlanSections.got run
      obtain rfl := ok_injective run
      obtain ⟨y,ey,ex⟩ := PlanSections.got ex
      obtain ⟨z,ez,ex⟩ := PlanSections.got ex
      obtain ⟨w,ew,ex⟩ := PlanSections.got ex
      obtain ⟨e,ee,ex⟩ := PlanSections.got ex
      obtain rfl := ok_injective ex
      have same : bald_output_patch_windows.bald_input_patch_spans.union.WindowView.get.closure.Insts.CoreOpsFunctionFnOnceTuplePatchWindow.call_once
          (⟨r.first,r.stride,r.count⟩,i) () = ok ⟨z,e⟩ := by
        simp only [bald_output_patch_windows.bald_input_patch_spans.union.WindowView.get.closure.Insts.CoreOpsFunctionFnOnceTuplePatchWindow.call_once,
          bald_output_patch_windows.bald_input_patch_spans.union.RegularWindows.width,four]
        refine (Straight.pass ey _).trans ((Straight.pass ez _).trans ((Straight.pass ew _).trans (Straight.pass ee _)))
      simp only [h,decide_true,core.bool.Bool.then,ite_true,same]
      exact Straight.pass rfl _
    · simp only [h,decide_false,core.bool.Bool.then,Bool.false_eq_true,ite_false] at run ⊢
      obtain rfl := ok_injective run
      rfl

/-- What the plan says about the place and the bytes of a section is what the new link has there. The slot ends with the section. -/
structure At (data : Slice Std.U8) (s : PlanSections.Section) (zero_to : Std.U64) (q : Piece Std.U8) : Prop where
  start : ∀ off, s.out_off = some off → off.val = q.start
  size : s.size.val = q.bytes.length
  bytes : q.bytes = (data.val.drop s.src_off.val).take s.size.val
  tail : zero_to.val ≤ s.size.val
  room : q.start + q.bytes.length ≤ q.stop

/-- **What `build_patch_file` owes for one section** with an operation, in the old file `m`, for the piece `p` that becomes `q`. -/
inductive Meant (m : WriteOperation.Image) (map data : Slice Std.U8) (first : bald_output_patch_validate.Originals) (s : PlanSections.Section) (p q : Piece Std.U8) : Prop
  /-- Relocations write only inside of the windows, and the input has its old bytes there. -/
  | window {windows zero_to v l} (mode : s.mode = .Window windows zero_to) (at_ : At data s zero_to q)
      (view : bald_output_patch_validate.bald_input_patch_spans.union.WindowUnion.view windows = ok v) (shows : PlanSections.Shows v l)
      (steady : Steady p q (Inside l))
  /-- The parts lie outside of the windows, at the same offset in the input and in the output. The file has all other new bytes. -/
  | gaps {copies zero_to} (window : Nat → Prop) (mode : s.mode = .Gaps copies zero_to) (at_ : At data s zero_to q) (steady : Steady p q window)
      (same : ∀ c ∈ copies.val, c.output_start.val = c.input_start.val)
      (outside : ∀ c ∈ copies.val, ∀ k, c.input_start.val ≤ k → k < c.input_end.val → ¬ window k)
      (others : ∀ k, k < q.bytes.length → ¬ window k → (∀ c ∈ copies.val, ¬ (c.input_start.val ≤ k ∧ k < c.input_end.val)) → m (q.start + k) = q.bytes[k]?)
  /-- The section has another size in the same room. Each relocation is moved once, and the new link has the value there that
  `compile_transplant` makes. -/
  | resize {new slot moves align skip} (mode : s.mode = .Resize new slot moves align skip) (start : ∀ off, s.out_off = some off → off.val = q.start)
      (size : new.val = q.bytes.length) (bytes : q.bytes = (data.val.drop s.src_off.val).take new.val) (room : q.start + slot.val = q.stop)
      (values : ∀ t ∈ moves.val, ∀ (o : Std.Usize) (x : Slice Std.U8) (w : V.Write), o.val = q.start →
        bald_output_patch_validate.compile_transplant map first o t x = ok (.Ok w) →
        ∀ i, i < w.output.end.val - w.output.start.val → q.field (t.new_offset.val + i) = w.bytes.val[i]?)
      (covered : ∀ k, (q.field k).isSome → ∃ t ∈ moves.val, ∃ n, bald_output_patch_validate.bald_input_patch_relocs.PatchReloc.width t.reloc = ok n ∧
        t.new_offset.val ≤ k ∧ k < t.new_offset.val + n.val)

private theorem forall_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {y : β} (m : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at m
  | cons r _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,r⟩
    · obtain ⟨x,mx,r⟩ := ih m; exact ⟨x,List.mem_cons_of_mem _ mx,r⟩

private theorem forall_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {x : α} (m : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at m
  | cons r _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,r⟩
    · obtain ⟨y,my,r⟩ := ih m; exact ⟨y,List.mem_cons_of_mem _ my,r⟩

private theorem fits {room bytes source : Nat} {cs : List PlanSections.Gap} : ∀ {i p}, PlanSections.Fit room bytes source i p cs →
    ∀ c ∈ cs, c.input_start.val ≤ c.input_end.val ∧ c.output_start.val + (c.input_end.val - c.input_start.val) ≤ room ∧ source + c.input_end.val ≤ bytes := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro i p h d m
    obtain ⟨a,_,_,b,e,rest⟩ := h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨a,b,e⟩
    · exact ih rest d m

/-- If all writes that touch a byte agree on it, they leave that value. -/
private theorem agreed {ws : List W.Write} {j : Nat} {v : Option Std.U8}
    (say : ∀ w ∈ ws, w.output.start.val ≤ j → j < w.output.end.val → (WriteOperation.stored w)[j - w.output.start.val]? = v) :
    ∀ m : WriteOperation.Image, WriteOperation.written ws m j = if ∃ w ∈ ws, w.output.start.val ≤ j ∧ j < w.output.end.val then v else m j := by
  classical
  induction ws with
  | nil => intro m; simp [WriteOperation.written]
  | cons w ws ih =>
    intro m
    have step : WriteOperation.written (w :: ws) m = WriteOperation.written ws (WriteOperation.copied w.output.start.val w.output.end.val (WriteOperation.stored w) m) := rfl
    rw [step,ih fun d h => say d (List.mem_cons_of_mem _ h)]
    by_cases later : ∃ d ∈ ws, d.output.start.val ≤ j ∧ j < d.output.end.val
    · obtain ⟨d,h,x⟩ := later
      rw [ite_eq_left ⟨d,h,x⟩,ite_eq_left ⟨d,List.mem_cons_of_mem _ h,x⟩]
    · rw [ite_eq_right later]
      unfold WriteOperation.copied
      by_cases here : w.output.start.val ≤ j ∧ j < w.output.end.val
      · rw [ite_eq_left here,ite_eq_left ⟨w,List.mem_cons_self,here⟩]
        exact say w List.mem_cons_self here.1 here.2
      · rw [ite_eq_right here,ite_eq_right]
        rintro ⟨d,h,x⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact here x
        · exact later ⟨d,h,x⟩

private theorem narrow {r : PlanSections.Reloc} {n : Std.U8} (run : bald_output_patch_validate.bald_input_patch_relocs.PatchReloc.width r = ok n) : n.val ≤ 8 := by
  cases r with
  | Branch26 _ => obtain rfl := ok_injective run; decide
  | Abs w => cases w <;> (obtain rfl := ok_injective run; decide)
  | Pc w => cases w <;> (obtain rfl := ok_injective run; decide)
  | Fixed w => cases w <;> (obtain rfl := ok_injective run; decide)

/-- The output sections that give their code room are among those that the writer fills with instructions. -/
def Executable (map : Slice Std.U8) (sections : List (Std.Usize × Std.Usize)) : Prop :=
  ∀ ranges, bald_output_patch_validate.slotted_ranges (σ := σ) map = ok (.Ok ranges) → ∀ r ∈ ranges.val, ∃ c ∈ sections, c.1.val ≤ r.start.val ∧ r.end.val ≤ c.2.val

/-- **One section, from the check to the file.** The operation that the check made for a section serves its piece. A section that is not in the
output has none. -/
theorem section_serves {fill : WriteOperation.Filling} {sections : List (Std.Usize × Std.Usize)} {m : WriteOperation.Image} {map data : Slice Std.U8}
    {first : bald_output_patch_validate.Originals} {s : PlanSections.Section} {p q : Piece Std.U8} {ops places}
    (pads : bald_output_patch_validate.bald_code_rewrite.LandingPads (σ := σ) → bald_output_patch_windows.bald_code_rewrite.LandingPads (σ := τ))
    (plan : PlanSections.Planned (σ := σ) map first data s ops places) (meant : Meant m map data first s p q) (placed : s.out_off ≠ none)
    (executable : Executable (σ := σ) map sections) :
    ∃ op, ops = [op] ∧ Serves fill sections map.val.length m p q (some (carry pads op)) := by
  cases plan with
  | absent none_ => exact absurd none_ placed
  | @window windows zero_to off w mode at_ place bytes view ordered =>
    cases meant with
    | gaps _ mode' => rw [mode] at mode'; cases mode'
    | resize mode' => rw [mode] at mode'; cases mode'
    | @window _ _ v l mode' here view' sees steady =>
      rw [mode] at mode'; cases mode'
      obtain rfl := ok_injective (view.symm.trans view')
      have start := here.start off at_
      have size := here.size
      have tail := here.tail
      refine ⟨_,rfl,.window _ l steady (shows sees) (by rw [← size]; exact ordered l sees) ?_ ?_ ?_ ?_ here.room ?_⟩
      · exact place.start.trans start
      · exact place.stop.trans (by omega)
      · exact bytes.2.trans here.bytes.symm
      · have := place.upto; have := place.stop; change w.slot.end.val = w.output.end.val; omega
      · exact place.inside
  | @gaps copies zero_to off g mode at_ place fit made =>
    cases meant with
    | window mode' => rw [mode] at mode'; cases mode'
    | resize mode' => rw [mode] at mode'; cases mode'
    | @gaps _ _ window mode' here steady same outside others =>
      rw [mode] at mode'; cases mode'
      have start := here.start off at_
      have size := here.size
      have tail := here.tail
      have o1 := place.start
      have o2 := place.stop
      refine ⟨_,rfl,.gaps _ window steady ?_ ?_ here.room place.inside ?_ ?_⟩
      · exact o2.trans (by omega)
      · have := place.upto; change g.slot.end.val = g.output.end.val; omega
      · intro c listed
        obtain ⟨c,mc,rfl⟩ := in_each.mp listed
        obtain ⟨gap,mg,a,b,e⟩ := forall_left made mc
        obtain ⟨f1,f2,f3⟩ := fits fit gap mg
        have al := same gap mg
        have inside := place.inside
        refine ⟨⟨?_,?_,?_⟩,?_,?_,fun j lo hi => ⟨?_,?_⟩⟩ <;> dsimp only [copy,range] at *
        · omega
        · rw [e,List.length_take,List.length_drop]; omega
        · omega
        · omega
        · omega
        · exact outside gap mg _ (by omega) (by omega)
        · rw [e,here.bytes,List.getElem?_take_of_lt (by omega),List.getElem?_take_of_lt (by omega),List.getElem?_drop,List.getElem?_drop]
          congr 1; omega
      · intro k lt free no
        refine others k lt free fun c mc x => ?_
        obtain ⟨v,mv,a,b,_⟩ := forall_right made mc
        have al := same c mc
        refine no (copy v) (in_each.mpr ⟨v,mv,rfl⟩) ?_
        dsimp only [copy,range]; omega
  | @resize new slot moves align skip off r mode at_ small inside place room_ bytes fields =>
    cases meant with
    | window mode' => rw [mode] at mode'; cases mode'
    | gaps _ mode' => rw [mode] at mode'; cases mode'
    | @resize _ _ _ _ _ mode' start size new_bytes room values covered =>
      rw [mode] at mode'; cases mode'
      have start := start off at_
      obtain ⟨o1,o2,s1,s2⟩ := place
      have len : r.input.val.length = r.output.end.val - r.output.start.val := by
        rw [bytes.2,List.length_take,List.length_drop]; have := bytes.1; omega
      have moved := PlanSections.moved_sound (by omega) (by omega) len fields
      have moved : List.Forall₂ (PlanSections.Moved map first r.output r.slot r.input) moves.val r.writes.val := by simpa [alloc.vec.Vec.deref] using moved
      -- Where a write lies, and what it stores.
      have each_ : ∀ {t w}, t ∈ moves.val → PlanSections.Moved map first r.output r.slot r.input t w → ∃ n : Std.U8, n.val ≤ 8 ∧
          bald_output_patch_validate.bald_input_patch_relocs.PatchReloc.width t.reloc = ok n ∧ t.new_offset.val + n.val ≤ q.bytes.length ∧
          w.output.start.val = q.start + t.new_offset.val ∧ w.output.end.val = q.start + t.new_offset.val + n.val ∧
          ∀ i, i < n.val → q.field (t.new_offset.val + i) = w.bytes.val[i]? := by
        intro t w mt h
        obtain ⟨n,x,en,_,fit,_,run⟩ := h.made
        obtain ⟨n',_,_,_,_,_,en',_,_,_,ws,we,_⟩ := PlanSections.transplant_sound run
        obtain rfl := ok_injective (en.symm.trans en')
        refine ⟨n,narrow en,en,by omega,by omega,by omega,fun i lt => values t mt r.output.start x w (by omega) run i (by omega)⟩
      refine ⟨_,rfl,.resize _ ?_ ?_ ?_ ?_ (by omega) (by omega) ?_ ?_ ?_⟩
      · change r.output.start.val = _; omega
      · change r.output.end.val = _; omega
      · exact bytes.2.trans new_bytes.symm
      · change r.slot.end.val = _; omega
      · intro _
        obtain ⟨ranges,known,z,mz,lo,hi⟩ := room_
        obtain ⟨c,mc,a,b⟩ := executable ranges known z mz
        exact ⟨c,mc,by omega,by omega⟩
      · intro w listed
        obtain ⟨w,mw,rfl⟩ := in_each.mp listed
        obtain ⟨t,mt,h⟩ := forall_left moved mw
        obtain ⟨n,eight,_,fit,ws,we,_⟩ := each_ mt h
        refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> dsimp only [write,range] <;> omega
      · intro k lt
        have say : ∀ w ∈ (each write r.writes).val, w.output.start.val ≤ q.start + k → q.start + k < w.output.end.val →
            (WriteOperation.stored w)[q.start + k - w.output.start.val]? = q.field k := by
          intro w listed lo hi
          obtain ⟨w,mw,rfl⟩ := in_each.mp listed
          obtain ⟨t,mt,h⟩ := forall_left moved mw
          obtain ⟨n,_,_,_,ws,we,is⟩ := each_ mt h
          dsimp only [write,range] at lo hi
          have := is (k - t.new_offset.val) (by omega)
          rw [show t.new_offset.val + (k - t.new_offset.val) = k by omega] at this
          rw [this]
          unfold WriteOperation.stored
          dsimp only [write,range]
          rw [List.getElem?_take_of_lt (by omega)]
          congr 1; omega
        refine (agreed say _).trans ?_
        split
        · rfl
        · rename_i none_
          cases f : q.field k with
          | none => rfl
          | some x =>
            obtain ⟨t,mt,n,en,lo,hi⟩ := covered k (by rw [f]; rfl)
            obtain ⟨w,mw,h⟩ := forall_right moved mt
            obtain ⟨n',_,en',_,ws,we,_⟩ := each_ mt h
            obtain rfl := ok_injective (en.symm.trans en')
            exact absurd ⟨write w,in_each.mpr ⟨w,mw,rfl⟩,by dsimp only [write,range]; omega,by dsimp only [write,range]; omega⟩ none_
  | fields ws mode => cases meant with
    | window mode' => rw [mode] at mode'; cases mode'
    | gaps _ mode' => rw [mode] at mode'; cases mode'
    | resize mode' => rw [mode] at mode'; cases mode'

/-- **The sizes of symbols.** Each is a piece of its own, and the operation that the check made for its write serves it. -/
theorem fields_serve {fill : WriteOperation.Filling} {sections : List (Std.Usize × Std.Usize)} {m : WriteOperation.Image} {map data : Slice Std.U8}
    {first : bald_output_patch_validate.Originals} {s : PlanSections.Section} {ops places}
    (pads : bald_output_patch_validate.bald_code_rewrite.LandingPads (σ := σ) → bald_output_patch_windows.bald_code_rewrite.LandingPads (σ := τ))
    (plan : PlanSections.Planned (σ := σ) map first data s ops places) {writes} (mode : s.mode = .FieldWrites writes) :
    List.Forall₂ (fun w op => ∀ p q : Piece Std.U8, Steady p q (fun _ => False) → q.start = w.output_offset.val →
      q.bytes = (core.num.U64.to_le_bytes w.value).val.take w.width.val → q.start + q.bytes.length ≤ q.stop →
      Serves fill sections map.val.length m p q (some (carry pads op))) writes.val ops := by
  cases plan with
  | absent _ sized => exact absurd mode (sized _)
  | window _ mode' => rw [mode] at mode'; cases mode'
  | gaps _ mode' => rw [mode] at mode'; cases mode'
  | resize _ mode' => rw [mode] at mode'; cases mode'
  | fields ws mode' made =>
    rw [mode] at mode'; cases mode'
    refine List.forall₂_map_right_iff.mpr (made.imp fun w f h p q steady start bytes room => ?_)
    obtain ⟨⟨one,eight,inside⟩,a,b,same⟩ := h
    have all : (core.num.U64.to_le_bytes w.value).val.length = 8 := by simp
    have len : q.bytes.length = w.width.val := by rw [bytes,List.length_take]; omega
    refine .field _ steady ⟨?_,?_,?_⟩ ?_ ?_ room ?_ <;> try (dsimp only [write,range]; omega)
    unfold WriteOperation.stored
    dsimp only [write,range]
    rw [bytes,same]; congr 1; omega

#print axioms section_serves
#print axioms fields_serve

end PlanServes
