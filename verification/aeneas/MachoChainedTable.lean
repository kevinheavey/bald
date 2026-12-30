import MachoChained
import MachoChainWhole
import PartialLoop

/-! `write_table` in the translation of bald-macho-chained, which has types of its own for those of bald-macho-chain-encoding: it writes the table that
the proof about that crate is about. -/
open Aeneas Aeneas.Std Result ControlFlow
open PartialLoop (bound returns_any)
namespace MachoChainedTable
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

local notation "Row" => SharedTypes.bald_macho_chain_encoding.imports.ImportRow
local notation "Kind" => SharedTypes.bald_macho_chain_encoding.imports.ImportFormat
local notation "Span" => SharedTypes.bald_macho_chain_encoding.SegmentSpan

/-! The same values with the types of the other translation. -/
def row (r : Row) : bald_macho_chain_encoding.imports.ImportRow := ⟨r.ordinal,r.weak,r.name_offset,r.addend⟩
def kind : Kind → bald_macho_chain_encoding.imports.ImportFormat
  | .Plain => .Plain
  | .Addend => .Addend
  | .Wide => .Wide
def span (s : Span) : bald_macho_chain_encoding.SegmentSpan := ⟨s.offset,s.size,s.file_offset⟩

def every {α β : Type} (f : α → β) (s : Slice α) : Slice β := .from (s.val.map f) (by simp)

theorem every_val {α β : Type} (f : α → β) (s : Slice α) : (every f s).val = s.val.map f := Slice.from_val _ _

def walk {α β : Type} (f : α → β) (i : core.slice.iter.Iter α) : core.slice.iter.Iter β := ⟨every f i.slice,i.i⟩

theorem walk_next {α β : Type} (f : α → β) (i : core.slice.iter.Iter α) {o j} (h : core.slice.iter.IteratorSliceIter.next i = ok (o,j)) :
    core.slice.iter.IteratorSliceIter.next (walk f i) = ok (o.map f,walk f j) := by
  unfold core.slice.iter.IteratorSliceIter.next at h ⊢
  have len : (walk f i).slice.len = i.slice.len := by simp [walk,Slice.len,every_val]
  split at h
  · rename_i lt
    cases same h
    rw [dite_eq_left (by simpa [walk,every_val] using lt)]
    simp only [walk,Option.map_some,ok.injEq,Prod.mk.injEq,Option.some.injEq,and_true]
    show (every f i.slice).val[i.i]'_ = f (i.slice.val[i.i]'_)
    simp only [every_val,List.getElem_map]
    rfl
  · rename_i no_
    cases same h
    rw [dite_eq_right (by simpa [walk,every_val] using no_)]
    simp [walk]

/-- A loop that does the same with other types. -/
theorem carried {α β α' β' : Type} {body : α → Result (ControlFlow α β)} {body' : α' → Result (ControlFlow α' β')} (φ : α → α') (ψ : β → β')
    (step : ∀ x r, body x = ok r → body' (φ x) = ok (match r with | .cont y => .cont (φ y) | .done z => .done (ψ z))) {x : α} {y : β}
    (run : loop body x = ok y) : loop body' (φ x) = ok (ψ y) := by
  have unroll (z : α') : loop body' z = (body' z >>= fun r => match r with | .cont y => loop body' y | .done z => ok z) := by
    rw [loop.eq_def]
    exact congrArg (body' z >>= ·) (funext fun r => by cases r <;> rfl)
  refine returns_any (inv := fun z => loop body' (φ x) = loop body' (φ z)) (post := fun y => loop body' (φ x) = ok (ψ y)) ?_ rfl run
  intro z r here one
  have := unroll (φ z)
  rw [step z r one] at this
  cases r with
  | cont y => exact here.trans (by simpa using this)
  | done y => exact here.trans (by simpa using this)

theorem put_import_same {out r : alloc.vec.Vec Std.U8} {k : Kind} {x : Row} (run : bald_macho_chained.bald_macho_chain_encoding.imports.put_import out k x = ok r) :
    bald_macho_chain_encoding.imports.put_import out (kind k) (row x) = ok r := by
  rw [← run]; cases k <;> with_unfolding_all rfl

theorem put_imports_same {out r : alloc.vec.Vec Std.U8} {k : Kind} {xs : Slice Row} (run : bald_macho_chained.bald_macho_chain_encoding.table.put_imports out k xs = ok r) :
    bald_macho_chain_encoding.table.put_imports out (kind k) (every row xs) = ok r := by
  unfold bald_macho_chained.bald_macho_chain_encoding.table.put_imports at run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨xs,0⟩ = i := same at_
  unfold bald_macho_chained.bald_macho_chain_encoding.table.put_imports_loop at run
  unfold bald_macho_chain_encoding.table.put_imports
  refine (Straight.pass (x := (⟨every row xs,0⟩ : core.slice.iter.Iter _)) rfl _).trans ?_
  unfold bald_macho_chain_encoding.table.put_imports_loop
  refine carried (φ := fun x : _ × _ => (walk row x.1,x.2)) (ψ := id) ?_ (x := (⟨xs,0⟩,out)) run
  rintro ⟨i,o⟩ r run
  have run : bald_macho_chained.bald_macho_chain_encoding.table.put_imports_loop.body k i o = ok r := run
  show bald_macho_chain_encoding.table.put_imports_loop.body (kind k) (walk row i) o = _
  unfold bald_macho_chained.bald_macho_chain_encoding.table.put_imports_loop.body at run
  unfold bald_macho_chain_encoding.table.put_imports_loop.body
  obtain ⟨⟨x,j⟩,next,run⟩ := bound run
  rw [walk_next row i next]
  cases x with
  | none => cases same run; simp only [bind_ok,uncurry_apply_pair,Option.map_none]; rfl
  | some x =>
    obtain ⟨u,put,run⟩ := bound run
    cases same run
    simp only [bind_ok,uncurry_apply_pair,Option.map_some,put_import_same put]

theorem widen_same {k r : Kind} {xs : Slice Row} (run : bald_macho_chained.bald_macho_chain_encoding.imports.ImportFormat.widen k xs = ok r) :
    bald_macho_chain_encoding.imports.ImportFormat.widen (kind k) (every row xs) = ok (kind r) := by
  unfold bald_macho_chained.bald_macho_chain_encoding.imports.ImportFormat.widen at run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨xs,0⟩ = i := same at_
  unfold bald_macho_chained.bald_macho_chain_encoding.imports.ImportFormat.widen_loop at run
  unfold bald_macho_chain_encoding.imports.ImportFormat.widen
  refine (Straight.pass (x := (⟨every row xs,0⟩ : core.slice.iter.Iter _)) rfl _).trans ?_
  unfold bald_macho_chain_encoding.imports.ImportFormat.widen_loop
  refine carried (φ := fun x : _ × _ => (walk row x.1,kind x.2)) (ψ := kind) ?_ (x := (⟨xs,0⟩,k)) run
  rintro ⟨i,o⟩ r run
  have run : bald_macho_chained.bald_macho_chain_encoding.imports.ImportFormat.widen_loop.body i o = ok r := run
  show bald_macho_chain_encoding.imports.ImportFormat.widen_loop.body (walk row i) (kind o) = _
  unfold bald_macho_chained.bald_macho_chain_encoding.imports.ImportFormat.widen_loop.body at run
  unfold bald_macho_chain_encoding.imports.ImportFormat.widen_loop.body
  obtain ⟨⟨x,j⟩,next,run⟩ := bound run
  rw [walk_next row i next]
  cases x with
  | none => cases same run; simp only [bind_ok,uncurry_apply_pair,Option.map_none]
  | some x =>
    simp only [bind_ok,uncurry_apply_pair,Option.map_some] at run ⊢
    cases o with
    | Wide => cases same run; rfl
    | Plain =>
      simp only [kind,row] at run ⊢
      repeat (first
        | (split at run
           · rename_i h; refine (ite_eq_left h).trans ?_; cases same run; rfl
           rename_i h; refine (ite_eq_right h).trans ?_)
        | (obtain ⟨v,h,run⟩ := bound run; refine (Straight.pass h _).trans ?_; clear h))
      cases same run; rfl
    | Addend =>
      simp only [kind,row] at run ⊢
      repeat (first
        | (split at run
           · rename_i h; refine (ite_eq_left h).trans ?_; cases same run; rfl
           rename_i h; refine (ite_eq_right h).trans ?_)
        | (obtain ⟨v,h,run⟩ := bound run; refine (Straight.pass h _).trans ?_; clear h))
      cases same run; rfl

/-- Take a step that both runs begin with. -/
macro "along" run:ident : tactic => `(tactic| (
  obtain ⟨_,h,$run⟩ := bound $run
  refine (Straight.pass h _).trans ?_
  clear h))

theorem put_segment_same (records : alloc.vec.Vec Std.U8) (size format : Std.U16) (o : SharedTypes.bald_macho_chain_encoding.RuntimeOffset) (starts : Slice Std.U16) :
    bald_macho_chained.bald_macho_chain_encoding.table.put_segment records size format o starts = bald_macho_chain_encoding.table.put_segment records size format o starts := by
  with_unfolding_all rfl

theorem put_fields_same (out : alloc.vec.Vec Std.U8) (s : Slice Std.U32) :
    bald_macho_chained.bald_macho_chain_encoding.table.put_fields out s = bald_macho_chain_encoding.table.put_fields out s := by
  with_unfolding_all rfl

theorem segments_table_same {size format : Std.U16} {segs : Slice Span} {pages1 : Slice (alloc.vec.Vec Std.U16)} {r : alloc.vec.Vec Std.U8}
    (run : bald_macho_chained.bald_macho_chain_encoding.table.segments_table size format segs pages1 = ok r) :
    bald_macho_chain_encoding.table.segments_table size format (every span segs) pages1 = ok r := by
  unfold bald_macho_chained.bald_macho_chain_encoding.table.segments_table at run
  unfold bald_macho_chain_encoding.table.segments_table
  have len : Slice.len (every span segs) = Slice.len segs := UScalar.eq_of_val_eq (by simp [every_val])
  simp only [len] at run ⊢
  iterate 7 along run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨segs,0⟩ = i := same at_
  refine (Straight.pass (x := (⟨every span segs,0⟩ : core.slice.iter.Iter _)) rfl _).trans ?_
  have zipped {α β : Type} (i : core.slice.iter.Iter α) (s : Slice β) : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter α)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter β) i s = ok ⟨i,⟨s,0⟩⟩ := by
    simp [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [zipped] at run
  rw [zipped]
  simp only [bind_ok] at run ⊢
  obtain ⟨⟨a,b⟩,sweep,run⟩ := bound run
  refine (Straight.pass (x := (a,b)) ?_ _).trans run
  unfold bald_macho_chained.bald_macho_chain_encoding.table.segments_table_loop at sweep
  unfold bald_macho_chain_encoding.table.segments_table_loop
  refine carried (φ := fun x : core.iter.adapters.zip.Zip (core.slice.iter.Iter Span) (core.slice.iter.Iter (alloc.vec.Vec Std.U16)) × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 =>
    (core.iter.adapters.zip.Zip.mk (walk span x.1.fst) x.1.snd,x.2.1,x.2.2)) (ψ := id) ?_
    (x := (core.iter.adapters.zip.Zip.mk (core.slice.iter.Iter.mk segs 0) (core.slice.iter.Iter.mk pages1 0),_,_)) sweep
  clear run sweep
  rintro ⟨⟨i,q⟩,o,records⟩ r run
  have run : bald_macho_chained.bald_macho_chain_encoding.table.segments_table_loop.body size format _ ⟨i,q⟩ o records = ok r := run
  show bald_macho_chain_encoding.table.segments_table_loop.body size format _ ⟨walk span i,q⟩ o records = _
  unfold bald_macho_chained.bald_macho_chain_encoding.table.segments_table_loop.body at run
  unfold bald_macho_chain_encoding.table.segments_table_loop.body
  obtain ⟨⟨p,z⟩,next,run⟩ := bound run
  have next' : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter _)
      (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec Std.U16)) ⟨walk span i,q⟩ = ok (p.map (fun p => (span p.1,p.2)),⟨walk span z.fst,z.snd⟩) := by
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at next ⊢
    obtain ⟨⟨x,j⟩,one,next⟩ := bound next
    refine (Straight.pass (walk_next span i one) _).trans ?_
    cases x with
    | none => cases same next; rfl
    | some x =>
      obtain ⟨⟨y,j'⟩,two,next⟩ := bound next
      refine (Straight.pass two _).trans ?_
      cases y with
      | none => cases same next; rfl
      | some y => cases same next; rfl
  refine (Straight.pass next' _).trans ?_
  cases p with
  | none => cases same run; rfl
  | some p =>
    obtain ⟨x,starts⟩ := p
    simp only [Option.map_some,uncurry_apply_pair] at run ⊢
    iterate 5 along run
    split at run
    · rename_i h; rw [ite_eq_left h]; cases same run; rfl
    · rename_i h; rw [ite_eq_right h]
      obtain ⟨v,h,run⟩ := bound run
      rw [put_segment_same] at h
      refine (Straight.pass h _).trans ?_
      cases same run; rfl

theorem width_same (k : Kind) : bald_macho_chained.bald_macho_chain_encoding.imports.ImportFormat.width k = bald_macho_chain_encoding.imports.ImportFormat.width (kind k) := by
  cases k <;> with_unfolding_all rfl
theorem raw_same (k : Kind) : bald_macho_chained.bald_macho_chain_encoding.imports.ImportFormat.raw k = bald_macho_chain_encoding.imports.ImportFormat.raw (kind k) := by
  cases k <;> with_unfolding_all rfl

/-- **The table is the one that the other proof is about.** -/
theorem write_table_same {size format : Std.U16} {segs : Slice Span} {pages1 : Slice (alloc.vec.Vec Std.U16)} {rows : Slice Row} {names : Slice Std.U8}
    {out : Option (alloc.vec.Vec Std.U8)} (run : bald_macho_chained.bald_macho_chain_encoding.table.write_table size format segs pages1 rows names = ok out) :
    bald_macho_chain_encoding.table.write_table size format (every span segs) pages1 (every row rows) names = ok out := by
  unfold bald_macho_chained.bald_macho_chain_encoding.table.write_table at run
  unfold bald_macho_chain_encoding.table.write_table
  have len : Slice.len (every row rows) = Slice.len rows := UScalar.eq_of_val_eq (by simp [every_val])
  have head : bald_macho_chained.bald_macho_chain_encoding.table.HEADER = bald_macho_chain_encoding.table.HEADER := by with_unfolding_all rfl
  simp only [len,head] at run ⊢
  obtain ⟨k,h,run⟩ := bound run
  refine (Straight.pass (widen_same h) _).trans ?_
  obtain ⟨starts,h,run⟩ := bound run
  refine (Straight.pass (segments_table_same h) _).trans ?_
  simp only [width_same,raw_same,put_fields_same] at run
  iterate 6 along run
  split at run
  · rename_i h; rw [ite_eq_left h]; exact run
  · rename_i h; rw [ite_eq_right h]
    iterate 9 along run
    obtain ⟨o,h,run⟩ := bound run
    refine (Straight.pass (put_imports_same h) _).trans ?_
    exact run
#print axioms write_table_same

end MachoChainedTable
