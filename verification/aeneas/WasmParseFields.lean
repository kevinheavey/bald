import WasmParsePlace

/-! What one relocation adds to its chunk and to Bald's lists. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open WasmLink (Fixup)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

abbrev Span := core.ops.range.Range Std.Usize

/-- The types that need a table or a global offset table. -/
def tabled (kind : Nat) : Bool := [1,2,7,12,13,18,19,24].contains kind

/-- A function's code names a function with `ref.func` here. -/
def refers (code : Bool) (kind : Nat) (l : List Std.U8) (offset : Nat) : Bool :=
  code && kind == 0 && offset != 0 && (l[offset-1]?).any (·.val == 0xd2)

/-- What record number `n` does to the span of the records of its chunk. -/
inductive Grows (old : Span) (n : Nat) : Span → Bool → Prop
  | first {s} : ¬ old.start.val < old.end.val → s.start.val = n → s.end.val = n+1 → Grows old n s false
  | next {s} : old.start.val < old.end.val → old.end.val = n → s.start = old.start → s.end.val = n+1 → Grows old n s false
  | apart : old.start.val < old.end.val → old.end.val ≠ n → Grows old n old true

def flagged (yes : Bool) (c : Part) : Part :=
  if yes then { c with alignment_and_flags := c.alignment_and_flags ||| 128#u8 } else c

theorem table_flag (kind : Std.U8) :
    (match kind with
    | 1#uscalar => ok true
    | 2#uscalar => ok true
    | 7#uscalar => ok true
    | 12#uscalar => ok true
    | 13#uscalar => ok true
    | 18#uscalar => ok true
    | 19#uscalar => ok true
    | 24#uscalar => ok true
    | _ => ok false : Result Bool) = ok (tabled kind.val) := by
  split <;> first | rfl | skip
  rename_i a b c d e f g h
  have no (k : Nat) (ne : ¬ kind = ⟨BitVec.ofNat 8 k⟩) : ¬ kind.val = k := fun e => ne (literal e)
  have := no 1 a; have := no 2 b; have := no 7 c; have := no 12 d; have := no 13 e; have := no 18 f; have := no 19 g; have := no 24 h
  refine congrArg ok (Eq.symm ?_)
  rw [tabled,List.contains_eq_mem,decide_eq_false_iff_not]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem span_empty (s : Span) : core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize s =
    ok (decide (¬ s.start.val < s.end.val)) := by
  simp [core.ops.range.Range.is_empty,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]

theorem carried {α β : Type} {run run' : Result (α × β)} {Q : α → β → Prop} (h : ∃ x c, run = ok (x,c) ∧ Q x c) (e : run' = run) :
    ∃ x c, run' = ok (x,c) ∧ Q x c := e ▸ h

theorem field_added {c : Part} {code : Bool} {kind : Std.U8} {offset width n : Std.Usize} (fits : offset.val + width.val ≤ c.bytes.val.length)
    (pos : 0 < width.val) (room : n.val < Std.Usize.max) :
    ∃ x c', bald_wasm_input_relocs.input_relocs.add_field c code kind offset width n = ok (x,c') ∧
      if WasmLink.Parse.padded (bytes c.bytes.val) offset.val width.val then
        ∃ s a, x = .Ok ⟨refers code kind.val c.bytes.val offset.val,a⟩ ∧ c' = { flagged (tabled kind.val) c with relocs := s } ∧ Grows c.relocs n.val s a
      else x = .Err () := by
  have pad := padded_ok fits pos
  have flag : (if tabled kind.val then bald_wasm_object.object.ChunkMeta.require_table_or_got c.alignment_and_flags else ok c.alignment_and_flags) =
      ok (flagged (tabled kind.val) c).alignment_and_flags := by
    unfold flagged
    cases tabled kind.val
    · rfl
    · exact Straight.pass rfl _
  have ref : (if code then if kind = 0#u8 then if offset != 0#usize then do
        let i ← offset - 1#usize
        let i1 ← Slice.index_usize c.bytes i
        ok (decide (i1 = 210#u8))
      else ok false else ok false else ok false) = ok (refers code kind.val c.bytes.val offset.val) ∧
      (if code then if kind = 0#u8 then if offset != 0#usize then do
        let i ← lift (Std.Usize.wrapping_sub offset 1#usize)
        let i1 ← Slice.index_usize c.bytes i
        ok (decide (i1 = 210#u8))
      else ok false else ok false else ok false) = ok (refers code kind.val c.bytes.val offset.val) := by
    unfold refers
    cases code with
    | false => exact ⟨rfl,rfl⟩
    | true =>
      by_cases k : kind = 0#u8
      · have kv : kind.val = 0 := by rw [k]; rfl
        by_cases o : offset = 0#usize
        · subst o; simp [k]
        · have ov : ¬ offset.val = 0 := fun e => o (UScalar.eq_of_val_eq e)
          obtain ⟨i,sub,wsub,iv⟩ := Straight.minusSize offset 1#usize (by change 1 ≤ _; omega)
          have iv : i.val = offset.val - 1 := iv
          have small : offset.val - 1 < c.bytes.val.length := by omega
          have get : Slice.index_usize c.bytes i = ok c.bytes.val[offset.val-1] := by
            simp only [Slice.index_usize]
            rw [show c.bytes[i]? = some c.bytes.val[offset.val-1] by
              change c.bytes.val[i.val]? = _
              rw [iv,List.getElem?_eq_getElem small]]
          have test : decide (c.bytes.val[offset.val-1] = 210#u8) = (c.bytes.val[offset.val-1].val == 0xd2) := by
            refine Bool.eq_iff_iff.mpr ?_
            rw [decide_eq_true_eq,beq_iff_eq]
            exact ⟨fun h => by rw [h]; rfl,fun h => literal h⟩
          have right : (true && kind.val == 0 && offset.val != 0 && (c.bytes.val[offset.val-1]?).any (·.val == 0xd2)) =
              decide (c.bytes.val[offset.val-1] = 210#u8) := by
            rw [test,List.getElem?_eq_getElem small]; simp [kv,ov]
          rw [right]
          have go : (offset != 0#usize) = true := bne_iff_ne.mpr o
          exact ⟨(ite_eq_left rfl).trans ((ite_eq_left k).trans ((ite_eq_left go).trans ((Straight.pass sub _).trans ((Straight.pass get _).trans rfl)))),
            (ite_eq_left rfl).trans ((ite_eq_left k).trans ((ite_eq_left go).trans
              ((Straight.pass (congrArg ok wsub) _).trans ((Straight.pass get _).trans rfl))))⟩
      · have kv : ¬ kind.val = 0 := fun e => k (literal e)
        simp [k,kv]
  obtain ⟨m,add,wadd,mv⟩ := Straight.plusSize n 1#usize (by change _ + 1 ≤ _; omega)
  have mv : m.val = n.val + 1 := mv
  unfold bald_wasm_input_relocs.input_relocs.add_field
  refine carried ?_ (Straight.pass (table_flag kind) _)
  refine carried ?_ (Straight.pass flag _)
  first
    | refine carried ?_ (Straight.pass ref.1 _)
    | refine carried ?_ (Straight.pass ref.2 _)
  refine carried ?_ (Straight.pass pad _)
  refine carried ?_ (Straight.pass (not_ok _) _)
  cases WasmLink.Parse.padded (bytes c.bytes.val) offset.val width.val with
  | false =>
    refine carried ?_ (ite_eq_left rfl)
    refine carried ?_ (Straight.pass rfl _)
    exact ⟨_,_,Straight.pass rfl _,rfl⟩
  | true =>
    have same (s : Span) : ({ c with alignment_and_flags := (flagged (tabled kind.val) c).alignment_and_flags, relocs := s } : Part) =
        { flagged (tabled kind.val) c with relocs := s } := by unfold flagged; split <;> rfl
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    by_cases empty : c.relocs.start.val < c.relocs.end.val
    · by_cases last : c.relocs.end = n
      · refine ⟨_,_,?_,_,_,rfl,same _,.next (s := ⟨c.relocs.start,m⟩) empty (by rw [last]) rfl mv⟩
        refine (Straight.pass (span_empty _) _).trans ((ite_eq_right (by simp [empty])).trans ((ite_eq_left last).trans ?_))
        first
          | exact Straight.pass add _
          | exact Straight.pass (congrArg ok wadd) _
      · refine ⟨_,_,?_,_,_,rfl,same _,.apart empty (fun e => last (UScalar.eq_of_val_eq e))⟩
        exact (Straight.pass (span_empty _) _).trans ((ite_eq_right (by simp [empty])).trans (ite_eq_right last))
    · refine ⟨_,_,?_,_,_,rfl,same _,.first (s := ⟨n,m⟩) empty rfl mv⟩
      refine (Straight.pass (span_empty _) _).trans ((ite_eq_left (by simp [empty])).trans ?_)
      first
        | exact Straight.pass add _
        | exact Straight.pass (congrArg ok wadd) _

theorem runs_extended (runs : alloc.vec.Vec (Std.Usize × Span)) (chunk n : Std.Usize) (room : n.val < Std.Usize.max)
    (small : runs.val.length < Std.Usize.max) :
    ∃ w, bald_wasm_input_relocs.input_relocs.extend_runs runs chunk n = ok w ∧ w.val.length ≤ runs.val.length + 1 := by
  obtain ⟨i,add,wadd,iv⟩ := Straight.plusSize n 1#usize (by change _ + 1 ≤ _; omega)
  have push (r : alloc.vec.Vec (Std.Usize × Span)) (same : r.val.length = runs.val.length) :
      ∃ w, alloc.vec.Vec.push r (chunk,({ start := n, «end» := i } : Span)) = ok w ∧ w.val.length ≤ runs.val.length + 1 := by
    obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec r (chunk,({ start := n, «end» := i } : Span)) (by omega))
    exact ⟨w,run,by rw [is]; simp [same]⟩
  unfold bald_wasm_input_relocs.input_relocs.extend_runs
  cases last : runs.val.getLast? with
  | none =>
    obtain ⟨w,run,few⟩ := push runs rfl
    refine ⟨w,?_,few⟩
    refine (Straight.pass rfl _).trans ((Straight.pass (x := (none,_)) (congrArg (fun x => ok (x,_)) last) _).trans ?_)
    first
      | exact (Straight.pass add _).trans run
      | exact (Straight.pass (congrArg ok wadd) _).trans run
  | some p =>
    obtain ⟨key,range⟩ := p
    have len (x : Std.Usize × Span) : (runs.val.set (runs.val.length - 1) x).length = runs.val.length := List.length_set
    have cap (x : Std.Usize × Span) : (runs.val.set (runs.val.length - 1) x).length ≤ Std.Usize.max := by rw [len]; omega
    obtain ⟨w,run,few⟩ := push { slice := .from (runs.val.set (runs.val.length - 1) (key,range)) (cap _) } ((congrArg List.length (Slice.from_val _ _)).trans (len _))
    by_cases k : key = chunk
    · by_cases e : range.end = n
      · refine ⟨{ slice := .from (runs.val.set (runs.val.length - 1) (key,{ range with «end» := i })) (cap _) },?_,
          Nat.le_succ_of_le (Nat.le_of_eq ((congrArg List.length (Slice.from_val _ _)).trans (len _)))⟩
        refine (Straight.pass rfl _).trans ((Straight.pass (x := (some (key,range),_)) (congrArg (fun x => ok (x,_)) last) _).trans ?_)
        refine (ite_eq_left k).trans ((ite_eq_left e).trans ?_)
        subst e
        first
          | exact (Straight.pass add _).trans rfl
          | exact (Straight.pass (congrArg ok wadd) _).trans rfl
      · refine ⟨w,?_,few⟩
        refine (Straight.pass rfl _).trans ((Straight.pass (x := (some (key,range),_)) (congrArg (fun x => ok (x,_)) last) _).trans ?_)
        refine (ite_eq_left k).trans ((ite_eq_right e).trans ?_)
        first
          | exact (Straight.pass add _).trans run
          | exact (Straight.pass (congrArg ok wadd) _).trans run
    · refine ⟨w,?_,few⟩
      refine (Straight.pass rfl _).trans ((Straight.pass (x := (some (key,range),_)) (congrArg (fun x => ok (x,_)) last) _).trans ?_)
      refine (ite_eq_right k).trans ?_
      first
        | exact (Straight.pass add _).trans run
        | exact (Straight.pass (congrArg ok wadd) _).trans run

#print axioms field_added
#print axioms runs_extended
end WasmParse
