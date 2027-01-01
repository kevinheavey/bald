import ElfReplaceUnwind
import RelativeWord

/-! The search table of unwind records after a patch. The rows of the code that went are gone, those of the new code are in
their places, and every other row is as it was. -/
open Aeneas Aeneas.Std Result bald_elf_replace_unwind
namespace FdeTable
open RelativeWord
set_option linter.unusedSimpArgs false

abbrev Row := Array Std.U8 8#usize

/-- The address that a stored displacement leads to. -/
def target (base : Nat) (b : List Std.U8) : Nat := (((base : Int) + number true b) % 2^64).toNat

/-- A row as a consumer reads it: where a function starts and where its record is. -/
def key (base : Nat) (row : Row) : Nat × Nat := (target base (row.val.take 4),target base ((row.val.drop 4).take 4))

def plain (p : Std.U64 × Std.U64) : Nat × Nat := (p.1.val,p.2.val)

theorem points_target {base t : Nat} {b : List Std.U8} (lt : t < 2^64) (h : Points base t b) : target base b = t := by
  have := h.2; unfold target; omega

theorem target_points {base t : Nat} {b : List Std.U8} (len : b.length = 4) (h : target base b = t) : Points base t b := by
  refine ⟨len,?_⟩; unfold target at h; omega

theorem signed (a : Array Std.U8 4#usize) : (core.num.I32.from_le_bytes a).val = number true a.val := by
  have len : a.val.length = 4 := a.property
  rw [number,ite_eq_left rfl,len,← Stub.little]
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 32).toInt = _
  rw [BitVec.toInt_eq_toNat_bmod]; simp

theorem eight (row : Row) : ∃ a b c d e f g h, row.val = [a,b,c,d,e,f,g,h] := by
  have len : row.val.length = 8 := row.property
  match row.val, len with
  | [a,b,c,d,e,f,g,h], _ => exact ⟨a,b,c,d,e,f,g,h,rfl⟩

theorem step_to (at_ : Std.U64) (d : Std.I32) :
    (U64.wrapping_add_signed at_ (core.convert.num.FromI64I32.from d)).val = (((at_.val : Int) + d.val) % 2^64).toNat := by
  have wide : (core.convert.num.FromI64I32.from d).val = d.val := BitVec.toInt_signExtend_of_le (by decide)
  change (BitVec.ofInt 64 (at_.val + (core.convert.num.FromI64I32.from d).val)).toNat = _
  rw [wide,BitVec.toNat_ofInt]; rfl

theorem byte_of (row : Row) (i : Std.Usize) {x : Std.U8} (h : row.val[i.val]? = some x) : Array.index_usize row i = ok x := by
  simp [Array.index_usize,h]

/-- An index into a row, for both kinds of addition. -/
theorem next (a b c : Std.Usize) (h : a.val + b.val = c.val) : a + b = ok c ∧ Std.Usize.wrapping_add a b = c := by
  obtain ⟨z,x,y,is⟩ := Straight.plusSize a b (by scalar_tac)
  obtain rfl : z = c := UScalar.eq_of_val_eq (is.trans h)
  exact ⟨x,y⟩

theorem address_ok (row : Row) (at_ : Std.U64) :
    ∃ a b, entry_address 0#usize row at_ = ok a ∧ entry_address 4#usize row at_ = ok b ∧ plain (a,b) = key at_.val row := by
  obtain ⟨a,b,c,d,e,f,g,h,is⟩ := eight row
  have n1 := next 0#usize 1#usize 1#usize rfl
  have n2 := next 0#usize 2#usize 2#usize rfl
  have n3 := next 0#usize 3#usize 3#usize rfl
  have m1 := next 4#usize 1#usize 5#usize rfl
  have m2 := next 4#usize 2#usize 6#usize rfl
  have m3 := next 4#usize 3#usize 7#usize rfl
  have r0 := byte_of row 0#usize (x := a) (by rw [is]; rfl)
  have r1 := byte_of row 1#usize (x := b) (by rw [is]; rfl)
  have r2 := byte_of row 2#usize (x := c) (by rw [is]; rfl)
  have r3 := byte_of row 3#usize (x := d) (by rw [is]; rfl)
  have r4 := byte_of row 4#usize (x := e) (by rw [is]; rfl)
  have r5 := byte_of row 5#usize (x := f) (by rw [is]; rfl)
  have r6 := byte_of row 6#usize (x := g) (by rw [is]; rfl)
  have r7 := byte_of row 7#usize (x := h) (by rw [is]; rfl)
  refine ⟨_,_,by simp only [entry_address,n1,n2,n3,r0,r1,r2,r3,lift,bind_ok]; rfl,
    by simp only [entry_address,m1,m2,m3,r4,r5,r6,r7,lift,bind_ok]; rfl,?_⟩
  simp only [plain,key,step_to,signed,target,is]; rfl

theorem encoded_ok (p : Std.U64 × Std.U64) (at_ : Std.U64) : ∃ o, encoded p at_ = ok o ∧ match o with
    | some row => key at_.val row = plain p
    | none => ∀ row, key at_.val row ≠ plain p := by
  obtain ⟨x,y⟩ := p
  have hx : x.val < 2^64 := x.bv.isLt
  have hy : y.val < 2^64 := y.bv.isLt
  rcases pointer at_ x with ⟨a,ra,pa⟩ | ⟨ra,no⟩
  · rcases pointer at_ y with ⟨b,rb,pb⟩ | ⟨rb,no⟩
    · obtain ⟨a0,a1,a2,a3,ia⟩ : ∃ a0 a1 a2 a3, (core.num.I32.to_le_bytes a).val = [a0,a1,a2,a3] := by
        match (core.num.I32.to_le_bytes a).val, pa.1 with
        | [p,q,r,s], _ => exact ⟨p,q,r,s,rfl⟩
      obtain ⟨b0,b1,b2,b3,ib⟩ : ∃ a0 a1 a2 a3, (core.num.I32.to_le_bytes b).val = [a0,a1,a2,a3] := by
        match (core.num.I32.to_le_bytes b).val, pb.1 with
        | [p,q,r,s], _ => exact ⟨p,q,r,s,rfl⟩
      have at4 (w : Array Std.U8 4#usize) (i : Std.Usize) {x : Std.U8} (h : w.val[i.val]? = some x) : Array.index_usize w i = ok x := by
        simp [Array.index_usize,h]
      have x0 := at4 (core.num.I32.to_le_bytes a) 0#usize (x := a0) (by rw [ia]; rfl)
      have x1 := at4 (core.num.I32.to_le_bytes a) 1#usize (x := a1) (by rw [ia]; rfl)
      have x2 := at4 (core.num.I32.to_le_bytes a) 2#usize (x := a2) (by rw [ia]; rfl)
      have x3 := at4 (core.num.I32.to_le_bytes a) 3#usize (x := a3) (by rw [ia]; rfl)
      have y0 := at4 (core.num.I32.to_le_bytes b) 0#usize (x := b0) (by rw [ib]; rfl)
      have y1 := at4 (core.num.I32.to_le_bytes b) 1#usize (x := b1) (by rw [ib]; rfl)
      have y2 := at4 (core.num.I32.to_le_bytes b) 2#usize (x := b2) (by rw [ib]; rfl)
      have y3 := at4 (core.num.I32.to_le_bytes b) 3#usize (x := b3) (by rw [ib]; rfl)
      refine ⟨some (Array.make 8#usize [a0,a1,a2,a3,b0,b1,b2,b3]),?_,?_⟩
      · simp only [encoded,uncurry,lift,bind_ok,ra,rb,core.result.Result.ok,core.option.Try.branch,x0,x1,x2,x3,y0,y1,y2,y3]
      · rw [ia] at pa; rw [ib] at pb
        exact Prod.ext (points_target hx pa) (points_target hy pb)
    · refine ⟨none,?_,?_⟩
      · simp only [encoded,uncurry,lift,bind_ok,ra,rb,core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual]
      · intro row h
        have len : row.val.length = 8 := row.property
        exact no _ (target_points (by simp [len]) (congrArg Prod.snd h))
  · refine ⟨none,?_,?_⟩
    · simp only [encoded,uncurry,lift,bind_ok,ra,core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual]
    · intro row h
      have len : row.val.length = 8 := row.property
      exact no _ (target_points (by simp [len]) (congrArg Prod.fst h))

/-- The order of the table: by function, then by record. -/
def Less (p q : Nat × Nat) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2
instance (p q) : Decidable (Less p q) := by unfold Less; infer_instance

theorem less_ok (p q : Std.U64 × Std.U64) :
    core.tuple.PartialOrdPair.lt core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 p q = ok (decide (Less (plain p) (plain q))) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  have first : core.cmp.PartialOrdU64.partial_cmp a c = ok (some (compare a.val c.val)) := by
    simp [core.cmp.PartialOrdU64,core.cmp.impls.PartialOrdU64.partial_cmp,liftFun2,lift]
  have second : core.cmp.PartialOrdU64.lt b d = ok (decide (b.val < d.val)) := by
    simp [core.cmp.PartialOrdU64,core.cmp.impls.PartialOrdU64.lt,liftFun2,lift]
  refine (Straight.pass first _).trans ?_
  rcases Nat.lt_trichotomy a.val c.val with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]; simp [Less,plain,h]
  · rw [Nat.compare_eq_eq.mpr h]; exact second.trans (by simp [Less,plain,h])
  · rw [Nat.compare_eq_gt.mpr h,decide_eq_false (by simp only [Less,plain]; omega)]; rfl

def flat (rows : List Row) : List Std.U8 := (rows.map (·.val)).flatten

/-- The rows of new records, in the same order. -/
def Encodes (base : Nat) : List (Std.U64 × Std.U64) → List Row → Prop := List.Forall₂ fun p row => key base row = plain p

/-- An address of the row is more than 2 GiB from the table. -/
def Far (base : Nat) (p : Std.U64 × Std.U64) : Prop := ∀ row, key base row ≠ plain p

theorem push_row (out : alloc.vec.Vec Std.U8) (row : Row) (room : out.val.length + 8 ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.to_slice row) = ok w ∧ w.val = out.val ++ row.val := by
  have len : row.val.length = 8 := row.property
  obtain ⟨w,run,is⟩ := grow out (Array.to_slice row) (by rw [slice_of]; omega)
  exact ⟨w,run,by rw [is,slice_of]⟩

theorem rest_ok (at_ : Std.U64) (added : Slice (Std.U64 × Std.U64)) (n i : Nat) (left : added.val.length - i = n) :
    ∀ out : alloc.vec.Vec Std.U8, out.val.length + 8 * n ≤ Std.Usize.max →
    ∃ out' o, merge_table_loop0_loop0 ⟨added,i⟩ at_ out = ok (out',o) ∧ match o with
      | none => ∃ new, Encodes at_.val (added.val.drop i) new ∧ out'.val = out.val ++ flat new
      | some x => x = .Err .Malformed ∧ ∃ p ∈ added.val.drop i, Far at_.val p := by
  induction n generalizing i with
  | zero =>
    intro out _
    have stop : core.slice.iter.IteratorSliceIter.next ⟨added,i⟩ = ok (none,⟨added,i⟩) :=
      dite_eq_right (show ¬i < added.val.length by omega)
    refine ⟨out,none,?_,[],by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil,by simp [flat]⟩
    rw [merge_table_loop0_loop0,loop.eq_1]
    simp only [merge_table_loop0_loop0.body,uncurry,stop,bind_ok]
  | succ n ih =>
    intro out room
    have lt : i < added.val.length := by omega
    have adv : core.slice.iter.IteratorSliceIter.next ⟨added,i⟩ = ok (some added.val[i],⟨added,i+1⟩) :=
      dite_eq_left (show i < added.val.length from lt)
    rw [List.drop_eq_getElem_cons lt]
    generalize added.val[i] = p at adv
    obtain ⟨o,run,is⟩ := encoded_ok p at_
    rw [merge_table_loop0_loop0,loop.eq_1]
    cases o with
    | none =>
      exact ⟨out,some (.Err .Malformed),by simp only [merge_table_loop0_loop0.body,uncurry,adv,bind_ok,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok],rfl,p,by simp,is⟩
    | some row =>
      obtain ⟨w,push,iw⟩ := push_row out row (by omega)
      have step : merge_table_loop0_loop0.body at_ ⟨added,i⟩ out = ok (.cont (⟨added,i+1⟩,w)) := by
        simp only [merge_table_loop0_loop0.body,uncurry,adv,bind_ok,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,lift,push]
      have len : row.val.length = 8 := row.property
      obtain ⟨out',o,run',is'⟩ := ih (i+1) (by omega) w (by rw [iw,List.length_append]; omega)
      refine ⟨out',o,by simp only [step,bind_ok]; exact run',?_⟩
      cases o with
      | none =>
        obtain ⟨new,e,io⟩ := is'
        exact ⟨row :: new,.cons is e,by rw [io,iw]; simp [flat]⟩
      | some x => exact ⟨is'.1,is'.2.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1,h.2⟩⟩

theorem before_ok (at_ : Std.U64) (added : Slice (Std.U64 × Std.U64)) (a b : Std.U64) (n : Nat) :
    ∀ (i : Std.Usize) (out : alloc.vec.Vec Std.U8), added.val.length - i.val = n → i.val ≤ added.val.length → out.val.length + 8 * n ≤ Std.Usize.max →
    ∃ out' q o, merge_table_loop0_loop1 added at_ out i a b = ok (out',q,o) ∧ match o with
      | none => q.val ≤ added.val.length ∧ ∃ ps new, added.val.drop i.val = ps ++ added.val.drop q.val ∧ Encodes at_.val ps new ∧ out'.val = out.val ++ flat new ∧
          (∀ p ∈ ps, Less (plain p) (plain (a,b))) ∧ (∀ p ∈ (added.val.drop q.val).head?, ¬Less (plain p) (plain (a,b)))
      | some x => x = .Err .Malformed ∧ ∃ p ∈ added.val.drop i.val, Far at_.val p := by
  induction n with
  | zero =>
    intro i out left le _
    have no : ¬i < Slice.len added := by rw [UScalar.lt_equiv]; simp; omega
    refine ⟨out,i,none,?_,le,[],[],by simp,.nil,by simp [flat],by simp,by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
    rw [merge_table_loop0_loop1,loop.eq_1]
    simp only [merge_table_loop0_loop1.body,uncurry,ite_eq_right no,bind_ok]
  | succ n ih =>
    intro i out left _ room
    have lt : i.val < added.val.length := by omega
    have yes : i < Slice.len added := by rw [UScalar.lt_equiv]; simpa using lt
    have get : Slice.index_usize added i = ok added.val[i.val] := by simp [Slice.index_usize,lt]; rfl
    have cons := List.drop_eq_getElem_cons lt
    generalize added.val[i.val] = p at get cons
    rw [merge_table_loop0_loop1,loop.eq_1]
    by_cases less : Less (plain p) (plain (a,b))
    · obtain ⟨o,run,is⟩ := encoded_ok p at_
      cases o with
      | none =>
        exact ⟨out,i,some (.Err .Malformed),by simp only [merge_table_loop0_loop1.body,uncurry,ite_eq_left yes,get,bind_ok,less_ok,less,decide_true,
          ite_true,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok],rfl,p,by rw [cons]; simp,is⟩
      | some row =>
        obtain ⟨w,push,iw⟩ := push_row out row (by omega)
        have most := added.property
        obtain ⟨j,j1,j2,jv⟩ := Straight.plusSize i 1#usize (by scalar_tac)
        replace jv : j.val = i.val + 1 := jv
        have step : merge_table_loop0_loop1.body added at_ a b out i = ok (.cont (w,j)) := by
          simp only [merge_table_loop0_loop1.body,uncurry,ite_eq_left yes,get,bind_ok,less_ok,less,decide_true,
            ite_true,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,lift,push,j1,j2]
        have len : row.val.length = 8 := row.property
        obtain ⟨out',q,o,run',is'⟩ := ih j w (by omega) (by omega) (by rw [iw,List.length_append]; omega)
        refine ⟨out',q,o,by simp only [step,bind_ok]; exact run',?_⟩
        rw [cons,← jv]
        cases o with
        | none =>
          obtain ⟨le',ps,new,split_,e,io,all,stop⟩ := is'
          exact ⟨le',p :: ps,row :: new,by rw [split_]; rfl,.cons is e,by rw [io,iw]; simp [flat],List.forall_mem_cons.mpr ⟨less,all⟩,stop⟩
        | some x => exact ⟨is'.1,is'.2.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1,h.2⟩⟩
    · refine ⟨out,i,none,?_,by omega,[],[],by simp,.nil,by simp [flat],by simp,by rw [cons]; simpa using less⟩
      simp only [merge_table_loop0_loop1.body,uncurry,ite_eq_left yes,get,bind_ok,less_ok,less,decide_false,Bool.false_eq_true,ite_false]

/-- The rows from number `i` on, without those that went. -/
def kept (gone : List Nat) : List Row → Nat → List Row
  | [],_ => []
  | row :: rest,i => if i ∈ gone then kept gone rest (i+1) else row :: kept gone rest (i+1)

/-- Rows in the order of the table. -/
def Ordered (keys : List (Nat × Nat)) : Prop := keys.Pairwise fun p q => ¬Less q p

theorem kept_sub (gone : List Nat) (l : List Row) (i : Nat) : (kept gone l i).Sublist l := by
  induction l generalizing i with
  | nil => exact .slnil
  | cons row l ih =>
    simp only [kept]
    split
    · exact (ih _).cons _
    · exact (ih _).cons_cons _

theorem encodes_mem {base : Nat} {ps : List (Std.U64 × Std.U64)} {new : List Row} (h : Encodes base ps new) :
    new.map (key base) = ps.map plain := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons,a,ih]

theorem flat_length (rows : List Row) : (flat rows).length = 8 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have : r.val.length = 8 := r.property
    simp only [flat,List.map_cons,List.flatten_cons,List.length_append,List.length_cons,this] at ih ⊢
    omega

/-- In order, none is less than a bound if the first is not. -/
theorem floor {r : Nat × Nat} : ∀ {l : List (Nat × Nat)}, Ordered l → (∀ p ∈ l.head?, ¬Less p r) → ∀ p ∈ l, ¬Less p r
  | [],_,_,_,m => by cases m
  | q :: l,o,h,p,m => by
    have first := h q rfl
    rcases List.mem_cons.mp m with rfl | m
    · exact first
    · have := (List.pairwise_cons.mp o).1 p m
      unfold Less at *; omega

/-- `went` of the rows that went are before row `i`. -/
def Passed (gone : List Nat) (went i : Nat) : Prop := (∀ g ∈ gone.take went, g < i) ∧ ∀ g ∈ gone.drop went, i ≤ g

theorem rows_ok (at_ : Std.U64) (added : Slice (Std.U64 × Std.U64)) (entries : Slice Row) (gone : Slice Std.Usize)
    (strict : (gone.val.map (·.val)).Pairwise (· < ·)) (n : Nat) :
    ∀ (i : Nat) (c went placed : Std.Usize) (out : alloc.vec.Vec Std.U8), entries.val.length - i = n → i ≤ entries.val.length → c.val = i →
    placed.val ≤ added.val.length → Passed (gone.val.map (·.val)) went.val i →
    out.val.length + 8 * n + 8 * (added.val.length - placed.val) ≤ Std.Usize.max →
    ∃ o out', merge_table_loop0 ⟨⟨entries,i⟩,c⟩ added at_ out gone went placed = ok (o,out') ∧ match o with
      | .Ok _ => ∃ rows new, Encodes at_.val (added.val.drop placed.val) new ∧ out'.val = out.val ++ flat rows ∧
          rows.Perm (kept (gone.val.map (·.val)) (entries.val.drop i) i ++ new) ∧
          (Ordered ((entries.val.drop i).map (key at_.val)) → Ordered ((added.val.drop placed.val).map plain) →
            Ordered (rows.map (key at_.val)))
      | .Err e => e = .Malformed ∧ ∃ p ∈ added.val.drop placed.val, Far at_.val p := by
  induction n with
  | zero =>
    intro i c went placed out left le cv pl _ room
    have stop : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Row) ⟨⟨entries,i⟩,c⟩ =
        ok (none,⟨⟨entries,i⟩,c⟩) := by
      have inner : (core.iter.traits.iterator.IteratorSliceIter Row).next ⟨entries,i⟩ = ok (none,⟨entries,i⟩) :=
        dite_eq_right (show ¬i < entries.val.length by omega)
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      exact Straight.pass inner _
    have tail : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Std.U64 × Std.U64)) added ⟨placed⟩ =
        ok (added.drop placed) := by
      simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,pl]
    have dv : (added.drop placed).val = added.val.drop placed.val := by simp
    obtain ⟨out',o,run,is⟩ := rest_ok at_ (added.drop placed) _ 0 rfl out (by rw [dv]; simp; omega)
    rw [dv,List.drop_zero] at is
    have into : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter (added.drop placed) =
      ok ⟨added.drop placed,0⟩ := rfl
    rw [merge_table_loop0,loop.eq_1]
    rw [List.drop_eq_nil_of_le (by omega : entries.val.length ≤ i)]
    cases o with
    | none =>
      obtain ⟨new,e,io⟩ := is
      refine ⟨.Ok (),out',by simp only [merge_table_loop0.body,uncurry,stop,bind_ok,tail,into,run],new,new,e,io,by simp [kept],?_⟩
      intro _ h; rw [encodes_mem e]; exact h
    | some x =>
      obtain ⟨rfl,is⟩ := is
      exact ⟨.Err .Malformed,out',by simp only [merge_table_loop0.body,uncurry,stop,bind_ok,tail,into,run],rfl,is⟩
  | succ n ih =>
    intro i c went placed out left _ cv pl passed room
    have lt : i < entries.val.length := by omega
    have most := entries.property
    obtain ⟨c',c1,c2,cv'⟩ := Straight.plusSize c 1#usize (by scalar_tac)
    replace cv' : c'.val = i + 1 := by rw [cv',cv]; rfl
    have adv : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Row) ⟨⟨entries,i⟩,c⟩ =
        ok (some (c,entries.val[i]),⟨⟨entries,i+1⟩,c'⟩) := by
      have inner : (core.iter.traits.iterator.IteratorSliceIter Row).next ⟨entries,i⟩ = ok (some entries.val[i],⟨entries,i+1⟩) :=
        dite_eq_left (show i < entries.val.length from lt)
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      refine (Straight.pass inner _).trans ?_
      simp [c1]
    have cons := List.drop_eq_getElem_cons lt
    generalize entries.val[i] = row at adv cons
    have len : row.val.length = 8 := row.property
    obtain ⟨a,b,ra,rb,ab⟩ := address_ok row at_
    obtain ⟨out1,q,o,run,is⟩ := before_ok at_ added a b _ placed out rfl pl (by omega)
    rw [ab] at is
    rw [merge_table_loop0,loop.eq_1,cons]
    cases o with
    | some x =>
      obtain ⟨rfl,is⟩ := is
      exact ⟨.Err .Malformed,out1,by simp only [merge_table_loop0.body,uncurry,adv,bind_ok,ra,rb,run],rfl,is⟩
    | none =>
      obtain ⟨qe,ps,new,split_,e,io,less,stop⟩ := is
      have few : new.length = ps.length := e.length_eq.symm
      have parts := congrArg List.length split_
      simp only [List.length_drop,List.length_append] at parts
      have size : out1.val.length = out.val.length + 8 * ps.length := by rw [io,List.length_append,flat_length,few]
      have order {rows2 new2 : List Row} (e2 : Encodes at_.val (added.val.drop q.val) new2)
          (perm : rows2.Perm (kept (gone.val.map (·.val)) (entries.val.drop (i+1)) (i+1) ++ new2))
          (oe : Ordered ((row :: entries.val.drop (i+1)).map (key at_.val))) (oa : Ordered ((added.val.drop placed.val).map plain)) :
          Ordered ((entries.val.drop (i+1)).map (key at_.val)) ∧ Ordered ((added.val.drop q.val).map plain) ∧
          Ordered (new.map (key at_.val)) ∧ (∀ a ∈ new.map (key at_.val), Less a (key at_.val row)) ∧
          ∀ b ∈ rows2.map (key at_.val), ¬Less b (key at_.val row) := by
        rw [split_,List.map_append] at oa
        obtain ⟨o1,o2,_⟩ := List.pairwise_append.mp oa
        obtain ⟨after,oe⟩ := List.pairwise_cons.mp oe
        refine ⟨oe,o2,by rw [encodes_mem e]; exact o1,by rw [encodes_mem e]; intro a m; obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m; exact less p mp,?_⟩
        intro b m
        rw [(perm.map _).mem_iff,List.map_append,encodes_mem e2] at m
        rcases List.mem_append.mp m with m | m
        · exact after b ((kept_sub ..).map _ |>.subset m)
        · refine floor o2 ?_ b m
          intro p h
          rw [List.head?_map] at h
          obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
          exact stop p hp
      have cross {a b r : Nat × Nat} (x : Less a r) (y : ¬Less b r) : ¬Less b a := by unfold Less at *; omega
      by_cases went_ : i ∈ gone.val.map (·.val)
      · have at_went : ∃ h : went.val < gone.val.length, gone.val[went.val].val = i := by
          rw [← List.take_append_drop went.val (gone.val.map (·.val))] at went_
          rcases List.mem_append.mp went_ with m | m
          · exact absurd (passed.1 i m) (Nat.lt_irrefl _)
          · obtain ⟨k,kl,is⟩ := List.mem_iff_getElem.mp m
            simp only [List.length_drop,List.length_map] at kl
            have h : went.val < gone.val.length := by omega
            refine ⟨h,?_⟩
            have low := passed.2 gone.val[went.val].val (by
              rw [← List.map_drop,List.drop_eq_getElem_cons h]; exact List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩)
            simp only [List.getElem_drop,List.getElem_map] at is
            rcases Nat.eq_zero_or_pos k with rfl | pos
            · simpa using is
            · have := List.pairwise_iff_getElem.mp strict went.val (went.val + k) (by simpa using h) (by simp; omega) (by omega)
              simp only [List.getElem_map] at this
              omega
        obtain ⟨gl,gv⟩ := at_went
        have yes : went < Slice.len gone := by rw [UScalar.lt_equiv]; simpa using gl
        have get : Slice.index_usize gone went = ok gone.val[went.val] := by simp [Slice.index_usize,gl]; rfl
        have same : gone.val[went.val] = c := UScalar.eq_of_val_eq (gv.trans cv.symm)
        rw [same] at get
        have cap := gone.property
        obtain ⟨w',w1,w2,wv⟩ := Straight.plusSize went 1#usize (by scalar_tac)
        replace wv : w'.val = went.val + 1 := wv
        have step : merge_table_loop0.body added at_ gone ⟨⟨entries,i⟩,c⟩ out went placed = ok (.cont (⟨⟨entries,i+1⟩,c'⟩,out1,w',q)) := by
          simp only [merge_table_loop0.body,uncurry,adv,bind_ok,ra,rb,run,ite_eq_left yes,get,ite_true,w1,w2,lift]
        have passed' : Passed (gone.val.map (·.val)) w'.val (i+1) := by
          have dc : (gone.val.map (·.val)).drop went.val = i :: (gone.val.map (·.val)).drop (went.val+1) := by
            rw [List.drop_eq_getElem_cons (by simpa using gl)]; simp [gv]
          rw [wv]
          refine ⟨fun g m => ?_,fun g m => ?_⟩
          · rw [List.take_succ_eq_append_getElem (by simpa using gl)] at m
            rcases List.mem_append.mp m with m | m
            · have := passed.1 g m; omega
            · simp only [List.getElem_map,gv,List.mem_singleton] at m; omega
          · have := strict.sublist (List.drop_sublist went.val _)
            rw [dc] at this
            exact (List.pairwise_cons.mp this).1 g m
        obtain ⟨o,out',run',is'⟩ := ih (i+1) c' w' q out1 (by omega) (by omega) cv' qe passed' (by omega)
        refine ⟨o,out',by simp only [step,bind_ok]; exact run',?_⟩
        cases o with
        | Err e => exact is'.imp_right fun ⟨p,h⟩ => ⟨p,by rw [split_]; exact List.mem_append_right _ h.1,h.2⟩
        | Ok u =>
          obtain ⟨rows2,new2,e2,io2,perm,sort⟩ := is'
          refine ⟨new ++ rows2,new ++ new2,by rw [split_]; exact List.rel_append e e2,by rw [io2,io]; simp [flat],?_,?_⟩
          · simp only [kept,went_,ite_true]
            refine (perm.append_left new).trans ?_
            rw [← List.append_assoc,← List.append_assoc]
            exact List.perm_append_comm.append_right _
          · intro oe oa
            obtain ⟨x1,x2,x3,x4,x5⟩ := order e2 perm oe oa
            rw [List.map_append]
            exact List.pairwise_append.mpr ⟨x3,sort x1 x2,fun a ha b hb => cross (x4 a ha) (x5 b hb)⟩
      · obtain ⟨out2,push,io'⟩ := push_row out1 row (by omega)
        have step : merge_table_loop0.body added at_ gone ⟨⟨entries,i⟩,c⟩ out went placed = ok (.cont (⟨⟨entries,i+1⟩,c'⟩,out2,went,q)) := by
          by_cases yes : went < Slice.len gone
          · have gl : went.val < gone.val.length := by rw [UScalar.lt_equiv] at yes; simpa using yes
            have get : Slice.index_usize gone went = ok gone.val[went.val] := by simp [Slice.index_usize,gl]
            have other : ¬gone.val[went.val] = c := fun h => went_ (List.mem_map.mpr ⟨_,List.getElem_mem gl,by rw [h,cv]⟩)
            simp only [merge_table_loop0.body,uncurry,adv,bind_ok,ra,rb,run,ite_eq_left yes,get,ite_eq_right other,lift,push]
          · simp only [merge_table_loop0.body,uncurry,adv,bind_ok,ra,rb,run,ite_eq_right yes,lift,push]
        have passed' : Passed (gone.val.map (·.val)) went.val (i+1) := by
          refine ⟨fun g m => ?_,fun g m => ?_⟩
          · have := passed.1 g m; omega
          · have := passed.2 g m
            have : g ≠ i := fun h => went_ (h ▸ List.mem_of_mem_drop m)
            omega
        have size2 : out2.val.length = out1.val.length + 8 := by rw [io',List.length_append,len]
        obtain ⟨o,out',run',is'⟩ := ih (i+1) c' went q out2 (by omega) (by omega) cv' qe passed' (by omega)
        refine ⟨o,out',by simp only [step,bind_ok]; exact run',?_⟩
        cases o with
        | Err e => exact is'.imp_right fun ⟨p,h⟩ => ⟨p,by rw [split_]; exact List.mem_append_right _ h.1,h.2⟩
        | Ok u =>
          obtain ⟨rows2,new2,e2,io2,perm,sort⟩ := is'
          refine ⟨new ++ row :: rows2,new ++ new2,by rw [split_]; exact List.rel_append e e2,by rw [io2,io',io]; simp [flat],?_,?_⟩
          · simp only [kept,went_,ite_false]
            refine ((perm.cons row).append_left new).trans ?_
            rw [← List.cons_append,← List.append_assoc,← List.append_assoc]
            exact List.perm_append_comm.append_right _
          · intro oe oa
            obtain ⟨x1,x2,x3,x4,x5⟩ := order e2 perm oe oa
            rw [List.map_append]
            refine List.pairwise_append.mpr ⟨x3,List.pairwise_cons.mpr ⟨x5,sort x1 x2⟩,fun a ha b hb => ?_⟩
            rcases List.mem_cons.mp hb with rfl | hb
            · have := x4 a ha; unfold Less at *; omega
            · exact cross (x4 a ha) (x5 b hb)

theorem kept_length (gone : List Nat) (once : gone.Nodup) (l : List Row) (i : Nat) (near : ∀ g ∈ gone, g < i + l.length) :
    (kept gone l i).length + gone.countP (fun g => decide (i ≤ g)) = l.length := by
  induction l generalizing i with
  | nil =>
    simp only [kept,List.length_nil,Nat.zero_add]
    exact List.countP_eq_zero.mpr fun g m => by have := near g m; simp at this ⊢; omega
  | cons row l ih =>
    have next := ih (i+1) (fun g m => by have := near g m; simp only [List.length_cons] at this; omega)
    have cut (g : List Nat) : g.countP (fun g => decide (i ≤ g)) = g.countP (fun g => decide (i+1 ≤ g)) + g.count i := by
      induction g with
      | nil => rfl
      | cons x g ih =>
        simp only [List.countP_cons,List.count_cons,ih,decide_eq_true_eq,beq_iff_eq]
        split <;> split <;> split <;> omega
    rw [cut]
    simp only [kept,List.length_cons]
    split
    · rename_i m; rw [List.count_eq_one_of_mem once m]; omega
    · rename_i m; rw [List.count_eq_zero_of_not_mem m,List.length_cons]; omega

/-- The rows that went, in order and once each. -/
structure Sound (r : Remaining) : Prop where
  strict : (r.gone.val.map (·.val)).Pairwise (· < ·)
  near : ∀ g ∈ r.gone.val, g.val < r.entries.val.length

/-- The table after a patch: the same prefix, the number of rows, then the rows that stay and the new ones in the order of
their functions. Without one, there are 2^32 rows or some address is too far from the table. -/
theorem merged_exact (front : Slice Std.U8) (r : Remaining) (sound : Sound r) (added : Slice (Std.U64 × Std.U64)) (at_ : Std.U64)
    (out : alloc.vec.Vec Std.U8)
    (room : out.val.length + front.val.length + 4 + 8 * (r.entries.val.length + added.val.length) ≤ Std.Usize.max) :
    ∃ o out', merge_table front r added at_ out = ok (o,out') ∧ match o with
      | .Ok _ => ∃ count rows new, out'.val = out.val ++ front.val ++ count ++ flat rows ∧
          count.length = 4 ∧ number false count = rows.length ∧ Encodes at_.val added.val new ∧
          rows.Perm (kept (r.gone.val.map (·.val)) r.entries.val 0 ++ new) ∧
          (Ordered (r.entries.val.map (key at_.val)) → Ordered (added.val.map plain) → Ordered (rows.map (key at_.val)))
      | .Err .DoesNotFit => 2^32 ≤ (kept (r.gone.val.map (·.val)) r.entries.val 0).length + added.val.length
      | .Err e => e = .Malformed ∧ ∃ p ∈ added.val, Far at_.val p := by
  obtain ⟨entries,gone⟩ := r
  obtain ⟨strict,near⟩ := sound
  simp only at strict near room ⊢
  have once : (gone.val.map (·.val)).Nodup := strict.imp fun h => Nat.ne_of_lt h
  have number_ := kept_length _ once entries.val 0 (by
    intro g m; obtain ⟨g,m',rfl⟩ := List.mem_map.mp m; have := near g m'; omega)
  have all : (gone.val.map (·.val)).countP (fun g => decide (0 ≤ g)) = gone.val.length := by
    rw [List.countP_eq_length.mpr (by simp)]; simp
  rw [all] at number_
  obtain ⟨a,a1,a2,av⟩ := Straight.minusSize (Slice.len entries) (Slice.len gone) (by simp; omega)
  replace av : a.val = entries.val.length - gone.val.length := by simpa using av
  obtain ⟨b,b1,b2,bv⟩ := Straight.plusSize a (Slice.len added) (by simp; omega)
  replace bv : b.val = a.val + added.val.length := by simpa using bv
  obtain ⟨out1,push,i1⟩ := grow out front (by omega)
  rcases counted b with ⟨y,conv,yv,_⟩ | ⟨conv,big⟩
  · obtain ⟨out2,push2,i2⟩ := grow out1 (LeFields.bytes y) (by
      rw [i1,List.length_append,show (LeFields.bytes y).val.length = 4 from LeFields.bytes_length y]; omega)
    have s2 : out2.val.length = out.val.length + front.val.length + 4 := by
      rw [i2,i1,List.length_append,List.length_append,show (LeFields.bytes y).val.length = 4 from LeFields.bytes_length y]
    obtain ⟨o,out',run,is⟩ := rows_ok at_ added entries gone strict _ 0 0#usize 0#usize 0#usize out2 rfl (Nat.zero_le _) rfl
      (Nat.zero_le _) ⟨by simp,by simp⟩ (by simp; omega)
    have wire : Array.to_slice (core.num.U32.to_le_bytes y) = LeFields.bytes y := rfl
    have iter : core.slice.Slice.iter entries = ok ⟨entries,0⟩ := rfl
    have count : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Row)
        ⟨entries,0⟩ = ok ⟨⟨entries,0⟩,0#usize⟩ := rfl
    refine ⟨o,out',by simp only [merge_table,Remaining.len,a1,a2,b1,b2,lift,bind_ok,push,conv,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,wire,push2,iter,count,run],?_⟩
    simp only [show (0#usize : Std.Usize).val = 0 from rfl,List.drop_zero] at is
    cases o with
    | Err e => obtain ⟨rfl,is⟩ := is; exact ⟨rfl,is⟩
    | Ok u =>
      obtain ⟨rows,new,e,io,perm,sort⟩ := is
      refine ⟨(LeFields.bytes y).val,rows,new,by rw [io,i2,i1],LeFields.bytes_length y,?_,e,perm,sort⟩
      rw [number,ite_eq_right (by decide),LeFields.bytes_value,yv,perm.length_eq,List.length_append,← e.length_eq]
      omega
  · refine ⟨.Err .DoesNotFit,out1,by simp only [merge_table,Remaining.len,a1,a2,b1,b2,lift,bind_ok,push,conv,core.result.Result.map_err,
      merge_table.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFailure.call_once,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok],by show 2^32 ≤ _; omega⟩

/-- Sorting the rows that went and dropping repeats leaves each of them once, in order. -/
theorem retirement_exact (entries : Slice Row) (gone : alloc.vec.Vec Std.Usize) (near : ∀ g ∈ gone.val, g.val < entries.val.length) :
    ∃ r back, Remaining.after_retirement entries gone = ok (r,back) ∧ r.entries = entries ∧ Sound r ∧
      ∀ g, g ∈ r.gone.val ↔ g ∈ gone.val := by
  obtain ⟨s,sort,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_unsigned.spec core.cmp.OrdUsize gone.slice)
  have : Std.Antisymm fun a b : Std.Usize => a.val ≤ b.val := ⟨fun a b x y => UScalar.eq_of_val_eq (Nat.le_antisymm x y)⟩
  obtain ⟨d,drop,is⟩ := Straight.result (alloc.vec.Vec.dedup_sorted core.cmp.PartialEqUsize
    (fun a b => by simp [core.cmp.PartialEqUsize,core.cmp.impls.PartialEqUsize.eq,liftFun2,lift]) (fun a b => a.val ≤ b.val) ⟨s⟩ order)
  have mem g : g ∈ d.val ↔ g ∈ gone.val := by rw [is,List.mem_dedup]; exact perm.mem_iff
  have strict : (d.val.map (·.val)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    have once : d.val.Nodup := is ▸ List.nodup_dedup _
    have up : d.val.Pairwise fun a b => a.val ≤ b.val := is ▸ order.sublist (List.dedup_sublist _)
    exact (up.and once).imp fun ⟨x,y⟩ => Nat.lt_of_le_of_ne x fun h => y (UScalar.eq_of_val_eq h)
  have run : Remaining.after_retirement entries gone = ok (⟨entries,alloc.vec.Vec.deref d⟩,d) := by
    have back : alloc.vec.Vec.deref_mut gone = (gone.slice,fun s => ⟨s⟩) := rfl
    by_cases none_ : d.val = []
    · have e : alloc.vec.Vec.is_empty d = ok true := by simp [alloc.vec.Vec.is_empty,none_]
      simp only [Remaining.after_retirement,back,lift,bind_ok,uncurry,sort,drop,e,ite_true]
    · have e : alloc.vec.Vec.is_empty d = ok false := by simp [alloc.vec.Vec.is_empty,none_]
      have pos : 0 < d.val.length := List.length_pos_iff.mpr none_
      obtain ⟨j,j1,j2,jv⟩ := Straight.minusSize (alloc.vec.Vec.len d) 1#usize (by simp; omega)
      replace jv : j.val = d.val.length - 1 := by simpa using jv
      have lt : j.val < d.val.length := by omega
      have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) d j = ok d.val[j.val] := by
        have there : d.slice.val[j.val]? = some d.val[j.val] := List.getElem?_eq_getElem lt
        simp [alloc.vec.Vec.index,core.slice.index.Slice.index,core.slice.index.Usize.index,Slice.index_usize,there]
      have fine : massert (d.val[j.val] < Slice.len entries) = ok () := Straight.holds _ (by
        rw [UScalar.lt_equiv]; simpa using near _ ((mem _).mp (List.getElem_mem lt)))
      simp only [Remaining.after_retirement,back,lift,bind_ok,uncurry,sort,drop,e,Bool.false_eq_true,ite_false,j1,j2,get,fine]
  have same : (alloc.vec.Vec.deref d).val = d.val := by simp [alloc.vec.Vec.deref]
  exact ⟨_,_,run,rfl,⟨by rw [same]; exact strict,fun g m => near g ((mem g).mp (same ▸ m))⟩,fun g => by rw [same]; exact mem g⟩

theorem cut_at (l : List Nat) (sorted : l.Pairwise (· ≤ ·)) (bound : Nat) :
    ∃ cut ≤ l.length, ∀ i (h : i < l.length), l[i] < bound ↔ i < cut := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons r l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    by_cases h : r < bound
    · obtain ⟨cut,le,at_⟩ := ih rest
      refine ⟨cut+1,by simp; omega,fun i hi => ?_⟩
      cases i with
      | zero => simp [h]
      | succ i => simpa using at_ i (by simpa using hi)
    · refine ⟨0,by simp,fun i hi => ?_⟩
      cases i with
      | zero => simp; omega
      | succ i =>
        have := first _ (List.getElem_mem (show i < l.length by simpa using hi))
        simp; omega

/-- The rows of the functions that start in a range of code are together. -/
theorem retired_exact (entries : Slice Row) (at_ start size : Std.U64)
    (sorted : Ordered (entries.val.map (key at_.val))) :
    ∃ r, retired_rows entries at_ start size = ok r ∧ r.start.val ≤ r.end.val ∧ r.end.val ≤ entries.val.length ∧
      ∀ i (h : i < entries.val.length), (r.start.val ≤ i ∧ i < r.end.val) ↔
        (start.val ≤ (key at_.val entries.val[i]).1 ∧ (key at_.val entries.val[i]).1 < start.val + size.val) := by
  have up : (entries.val.map fun r => (key at_.val r).1).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_map.mp sorted).imp fun {a b} h => by unfold Less at h; omega
  have most := entries.property
  have grows i j (hj : j < entries.val.length) (le : i ≤ j) : (key at_.val entries.val[i]).1 ≤ (key at_.val entries.val[j]).1 := by
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact Nat.le_refl _
    · have := List.pairwise_iff_getElem.mp up i j (by simp; omega) (by simpa using hj) lt
      rw [List.getElem_map,List.getElem_map] at this; exact this
  obtain ⟨cut,le,first⟩ := cut_at _ up start.val
  simp only [List.length_map,List.getElem_map] at le first
  have read (row : Row) : ∃ a, entry_address 0#usize row at_ = ok a ∧ a.val = (key at_.val row).1 := by
    obtain ⟨a,b,run,_,is⟩ := address_ok row at_
    exact ⟨a,run,congrArg Prod.fst is⟩
  obtain ⟨p,run,pv⟩ := Straight.result (core.slice.Slice.partition_point.spec
    retired_rows.closure.Insts.CoreOpsFunctionFnMutTupleShared3ArrayU88Bool entries (at_,start) cut le (fun i h => by
      obtain ⟨a,ra,av⟩ := read entries.val[i]
      simp only [retired_rows.closure.Insts.CoreOpsFunctionFnMutTupleShared3ArrayU88Bool.call_mut,uncurry,ra,bind_ok,UScalar.lt_equiv,av]
      rw [decide_eq_decide.mpr (first i h)]))
  have walk (n : Nat) : ∀ j : Std.Usize, entries.val.length - j.val = n → p.val ≤ j.val → j.val ≤ entries.val.length →
      ∃ q : Std.Usize, retired_rows_loop entries at_ start size j = ok q ∧ j.val ≤ q.val ∧ q.val ≤ entries.val.length ∧
        (∀ i (h : i < entries.val.length), j.val ≤ i → i < q.val → (key at_.val entries.val[i]).1 < start.val + size.val) ∧
        ∀ h : q.val < entries.val.length, start.val + size.val ≤ (key at_.val entries.val[q.val]).1 := by
    induction n with
    | zero =>
      intro j left _ jl
      have no : ¬j < Slice.len entries := by rw [UScalar.lt_equiv]; simp; omega
      refine ⟨j,?_,Nat.le_refl _,jl,fun i _ _ _ => by omega,fun h => by omega⟩
      rw [retired_rows_loop,loop.eq_1]
      simp only [retired_rows_loop.body,ite_eq_right no,bind_ok]
    | succ n ih =>
      intro j left lo _
      have lt : j.val < entries.val.length := by omega
      have yes : j < Slice.len entries := by rw [UScalar.lt_equiv]; simpa using lt
      have get : Slice.index_usize entries j = ok entries.val[j.val] := by simp [Slice.index_usize,lt]; rfl
      obtain ⟨a,ra,av⟩ := read entries.val[j.val]
      have above : start.val ≤ a.val := by
        have := (first j.val lt).not.mpr (by omega); omega
      have gap : (core.num.U64.wrapping_sub a start).val = a.val - start.val := by
        change (a.bv - start.bv).toNat = _
        rw [BitVec.toNat_sub]
        have x : a.bv.toNat = a.val := rfl
        have y : start.bv.toNat = start.val := rfl
        have := a.bv.isLt; have := start.bv.isLt
        rw [x,y]; omega
      rw [retired_rows_loop,loop.eq_1]
      by_cases near : a.val < start.val + size.val
      · have small : core.num.U64.wrapping_sub a start < size := by rw [UScalar.lt_equiv,gap]; omega
        obtain ⟨k,k1,k2,kv⟩ := Straight.plusSize j 1#usize (by scalar_tac)
        replace kv : k.val = j.val + 1 := kv
        have step : retired_rows_loop.body entries at_ start size j = ok (.cont k) := by
          simp only [retired_rows_loop.body,ite_eq_left yes,get,bind_ok,ra,lift,ite_eq_left small,k1,k2]
        obtain ⟨q,run,x,y,z,w⟩ := ih k (by omega) (by omega) (by omega)
        refine ⟨q,by simp only [step,bind_ok]; exact run,by omega,y,fun i h li hi => ?_,w⟩
        rcases Nat.eq_or_lt_of_le li with rfl | li
        · exact Nat.lt_of_le_of_lt av.ge near
        · exact z i h (by omega) hi
      · have big : ¬core.num.U64.wrapping_sub a start < size := by rw [UScalar.lt_equiv,gap]; omega
        refine ⟨j,by simp only [retired_rows_loop.body,ite_eq_left yes,get,bind_ok,ra,lift,ite_eq_right big],Nat.le_refl _,by omega,
          fun i _ _ _ => by omega,fun _ => (Nat.le_of_not_lt near).trans av.le⟩
  obtain ⟨q,run',x,y,z,w⟩ := walk _ p rfl (Nat.le_refl _) (by omega)
  refine ⟨⟨p,q⟩,by simp only [retired_rows,run,run',bind_ok],x,y,fun i h => ⟨fun ⟨a,b⟩ => ⟨?_,z i h a b⟩,fun ⟨a,b⟩ => ⟨?_,?_⟩⟩⟩
  · have := (first i h).not.mpr (by simp only at a; omega); omega
  · have := (first i h).not.mp (by omega); simp only; omega
  · by_contra c
    simp only at c
    have := w (by omega)
    have := grows q.val i h (by omega)
    omega

/-- Without the rows of some indices, those of the functions that are not in the code that went remain. -/
theorem kept_live (gone : List Nat) (stays : Row → Bool) (l : List Row) (i : Nat)
    (is : ∀ j (h : j < l.length), (i + j ∈ gone ↔ stays l[j] = false)) : kept gone l i = l.filter stays := by
  induction l generalizing i with
  | nil => rfl
  | cons row l ih =>
    have here := is 0 (by simp)
    have rest := ih (i+1) fun j h => by
      have := is (j+1) (by simpa using h)
      rw [List.getElem_cons_succ] at this
      rw [Nat.add_assoc,Nat.add_comm 1 j]; exact this
    simp only [Nat.add_zero,List.getElem_cons_zero] at here
    simp only [kept,here,rest,List.filter_cons]
    cases stays row <;> simp

#print axioms merged_exact
#print axioms retirement_exact
#print axioms retired_exact
#print axioms kept_live

end FdeTable
