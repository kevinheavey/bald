import UnwindFrames
import UnwindFinish
import PartialLoop

/-! The records that Bald finds in an input's `__eh_frame`, before it leaves some out. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind
open LeFields (word)
open PartialLoop (bound)
open UnwindFinish (step_eq)
open UnwindFrames (next next_record next_zero next_end)
namespace UnwindSpans

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Span := prune.Span

/-- A record in plain numbers: where it starts and ends, and whether it is a CIE. -/
abbrev Plain := Nat × Nat × Bool
def plain (s : Span) : Plain := (s.start.val,s.end.val,s.is_cie)

/-- **The records of `d` from `i` on.** Words of zero between them, and zeros at the end, are no records. -/
inductive Tiles (d : List Std.U8) : Nat → List Plain → Prop
  | done {i} : d.length < i+4 → (∀ k, i ≤ k → (h : k < d.length) → d[k].val = 0) → Tiles d i []
  | zero {i rs} : i+4 ≤ d.length → word d i = 0 → Tiles d (i+4) rs → Tiles d i rs
  | record {i rs} : 4 < word d i → word d i < 0xfffffff0 → i+4+word d i ≤ d.length → Tiles d (i+4+word d i) rs →
    Tiles d i ((i,i+4+word d i,word d (i+4) == 0) :: rs)

/-- What is known of one record. -/
structure Sound (d : List Std.U8) (r : Plain) : Prop where
  long : r.1+8 < r.2.1
  fits : r.2.1 ≤ d.length
  length : r.2.1 = r.1+4+word d r.1
  small : word d r.1 < 0xfffffff0
  cie : r.2.2 = (word d (r.1+4) == 0)

theorem Tiles.sound {d : List Std.U8} {i : Nat} {rs : List Plain} (t : Tiles d i rs) : (∀ r ∈ rs, i ≤ r.1 ∧ Sound d r) ∧ rs.Pairwise fun a b => a.2.1 ≤ b.1 := by
  induction t with
  | done => simp
  | zero _ _ _ ih => exact ⟨fun r m => ⟨by have := (ih.1 r m).1; omega,(ih.1 r m).2⟩,ih.2⟩
  | record long small fits _ ih =>
    refine ⟨fun r m => ?_,List.pairwise_cons.mpr ⟨fun r m => (ih.1 r m).1,ih.2⟩⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨Nat.le_refl _,by simp only; omega,fits,rfl,small,rfl⟩
    · exact ⟨by have := (ih.1 r m).1; omega,(ih.1 r m).2⟩

theorem word_congr {l r : List Std.U8} {i : Nat} (h : ∀ j, i ≤ j → j < i+4 → l[j]? = r[j]?) : word l i = word r i := by
  unfold word
  congr 1
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take,List.getElem?_take]
  split
  · rw [List.getElem?_drop,List.getElem?_drop]; exact h _ (by omega) (by omega)
  · rfl

theorem zeros_tile {d : List Std.U8} (n : Nat) : ∀ i, d.length-i ≤ n → (∀ k, i ≤ k → (h : k < d.length) → d[k].val = 0) → Tiles d i [] := by
  induction n with
  | zero => exact fun i small zeros => .done (by omega) zeros
  | succ n ih =>
    intro i small zeros
    by_cases few : d.length < i+4
    · exact .done few zeros
    · refine .zero (by omega) ?_ (ih (i+4) (by omega) fun k h => zeros k (by omega))
      have : word d i = word (List.replicate (i+4) 0#u8) i := by
        refine word_congr fun j low high => ?_
        rw [List.getElem?_eq_getElem (by omega),List.getElem?_replicate,ite_eq_left (by omega)]
        exact congrArg some (UScalar.eq_of_val_eq (zeros j low (by omega)))
      rw [this]
      unfold word
      rw [List.drop_replicate,List.take_replicate,show min 4 (i+4-i) = 4 by omega]
      rfl

theorem loop_run {d : Slice Std.U8} {n : Nat} {rs : List Plain} (t : Tiles d.val n rs) : ∀ (i : Std.Usize) (v : alloc.vec.Vec Span), i.val = n → v.val.length ≤ n →
    ∃ o, prune.spans_loop v ⟨d,i,false,false⟩ = ok o ∧ match o with
      | none => v.val = [] ∧ rs = []
      | some w => w.val.map plain = v.val.map plain ++ rs ∧ w.val ≠ [] := by
  have cap := d.property
  induction t with
  | done few zeros =>
    rintro i v rfl _
    obtain ⟨r,step⟩ := next_end d i few zeros
    unfold prune.spans_loop
    cases e : v.val with
    | nil =>
      refine ⟨none,LoopRounds.last ?_,rfl,rfl⟩
      unfold prune.spans_loop.body
      simp only [step,bind_ok,bind_tc_ok,uncurry]
      simp [alloc.vec.Vec.is_empty,e]
    | cons a l =>
      refine ⟨some v,LoopRounds.last ?_,by rw [e]; simp,by simp [e]⟩
      unfold prune.spans_loop.body
      simp only [step,bind_ok,bind_tc_ok,uncurry]
      simp [alloc.vec.Vec.is_empty,e]
  | zero fit zero _ ih =>
    rintro i v rfl few
    obtain ⟨e,step,es⟩ := next_zero d i fit zero
    obtain ⟨o,run,is⟩ := ih e v es (by omega)
    refine ⟨o,?_,is⟩
    rw [← run]
    unfold prune.spans_loop
    refine LoopRounds.more ?_
    unfold prune.spans_loop.body
    simp only [step,bind_ok,bind_tc_ok,uncurry]
  | @record n rs long small fits _ ih =>
    rintro i v rfl few
    obtain ⟨e,at_,part,id,step,es,ats,ids,parts⟩ := next_record d i long small fits
    have ends : ∃ e' : Std.Usize, bald_eh_frame_read.Record.end ⟨i,part,id,.Dwarf32,at_⟩ = ok e' ∧ e' = e := by
      have len : part.val.length = 4+word d.val i.val := by rw [parts]; simp; omega
      obtain ⟨z,plus,wrap,zs⟩ := Straight.plusSize i (Slice.len part) (by change i.val+part.val.length ≤ _; omega)
      have zs : z.val = i.val+part.val.length := zs
      refine ⟨z,?_,UScalar.eq_of_val_eq (by omega)⟩
      unfold bald_eh_frame_read.Record.end
      simp only [plus,wrap,lift,bind_ok,bind_tc_ok]
    obtain ⟨e',ends,same⟩ := ends
    rw [same] at ends
    obtain ⟨w,push,ws⟩ := Straight.result (alloc.vec.Vec.push_spec v ⟨i,e,decide (id = 0#u64)⟩ (by scalar_tac))
    obtain ⟨o,run,is⟩ := ih e w es (by rw [ws]; simp; omega)
    refine ⟨o,?_,?_⟩
    · rw [← run]
      unfold prune.spans_loop
      refine LoopRounds.more ?_
      unfold prune.spans_loop.body
      simp only [step,bind_ok,bind_tc_ok,uncurry,bald_eh_frame_read.Record.impl.format,bald_eh_frame_read.Format.Insts.CoreCmpPartialEqFormat.eq,
        bald_eh_frame_read.Record.impl.offset,ends,bald_eh_frame_read.Record.is_cie,push,ite_true,decide_true,beq_self_eq_true]
    · have same : (decide (id = 0#u64)) = (word d.val (i.val+4) == 0) := by
        rw [← ids]
        by_cases z : id = 0#u64
        · subst z; simp
        · have : id.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
          simp [z,this]
      have added : w.val.map plain = v.val.map plain ++ [(i.val,i.val+4+word d.val i.val,word d.val (i.val+4) == 0)] := by
        rw [ws]; simp [plain,same,es]
      cases o with
      | none => exact absurd is.1 (by rw [ws]; simp)
      | some x => exact ⟨by rw [is.1,added]; simp,is.2⟩

/-- **Bald finds the records of a section.** -/
theorem spans_run {d : Slice Std.U8} {rs : List Plain} (t : Tiles d.val 0 rs) : ∃ o, prune.spans d = ok o ∧ match o with
    | none => rs = []
    | some v => v.val.map plain = rs ∧ v.val ≠ [] := by
  obtain ⟨o,run,is⟩ := loop_run t 0#usize (alloc.vec.Vec.new Span) rfl (by simp [alloc.vec.Vec.new])
  refine ⟨o,?_,?_⟩
  · rw [← run]
    unfold prune.spans bald_eh_frame_read.records
    simp only [step_eq,bind_ok]
  · cases o with
    | none => exact is.2
    | some v => exact ⟨by rw [is.1]; simp [alloc.vec.Vec.new],is.2⟩

#print axioms spans_run
end UnwindSpans
