import FrameComplete
import FrameThreadPlaces
import FrameHeaderReach
import FrameClaims

/-! What `write_eh_frame` leaves in the file is what the claim about unwinding asks for (`FrameClaims.Stored`). -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
open FrameSections (Image bytes place Room Sorted)
open FrameIndexed (Has)
namespace FrameStored
variable {σ : Type} [Foreign σ] [Calls σ]
variable {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]

/-- The writer calls two functions that are translated and proved in entries of their own. These are the same functions, apart from what they
record for incremental links. `c` is the context of the records in the types of the other translation. -/
structure Same (par : bald_par.Par) (here : bald_output_apply_eh.bald_output_eh_record.FragContext (σ := σ)) (c : _root_.bald_output_eh_record.FragContext (σ := τ)) : Prop where
  records : ∀ {header preserve old body rows}, (∃ slots, bald_output_apply_eh.bald_output_eh_record.runs.write_records par here header preserve old = ok (.Ok (rows,slots),body)) ↔
    ∃ slots, _root_.bald_output_eh_record.runs.write_records par c header preserve old = ok (.Ok (rows,slots),body)
  header : ∀ {out r base frames table count}, bald_output_apply_eh.bald_eh_frame_hdr.write (σ := σ) false false par out base frames table count = ok (.Ok (),r) ↔
    _root_.bald_eh_frame_hdr.write false false par out base frames table count = ok (.Ok (),r)
  size : c.layout.eh.size = here.layout.eh.size
  base : c.layout.eh.base = here.layout.eh.base
  addr : c.osec.addr = here.osec.addr

/-- What the writer asks of its sort by address. `FrameSorts` proves it. -/
structure Sorts (par : bald_par.Par) : Prop where
  sort : ∀ rows : alloc.vec.Vec (Std.U64 × Std.U64), rows.val.length ≤ 2^32 → ∃ sorted, bald_output_apply_eh.bald_bucket_sort.sort_by_position (σ := σ) (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64)
      (BuiltinCopy (Std.U64 × Std.U64)) write_eh_frame.closure_5.Insts.CoreOpsFunctionFnTupleShared6PairU64U64U64 par rows () = ok sorted ∧
    sorted.val.Perm rows.val ∧ sorted.val.Pairwise fun x y => x.1.val ≤ y.1.val

theorem scan_keeps : ∀ (rest : List (Std.U64 × Std.U64)) (x : Std.U64 × Std.U64), ((x :: rest).map (·.1.val)).Nodup →
    alloc.vec.Vec.dedup_by.scan keep_first.closure.Insts.CoreOpsFunctionFnMutPairMut1PairU64U64Mut2PairU64U64Bool () x rest = ok (x :: rest)
  | [], _, _ => rfl
  | y :: rest, x, distinct => by
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at distinct
    have rest_ := scan_keeps rest y (by simpa using distinct.2)
    have ne : ¬ y.1 = x.1 := fun h => distinct.1.1 (by rw [h])
    have call : core.ops.function.FnMut.call_mut keep_first.closure.Insts.CoreOpsFunctionFnMutPairMut1PairU64U64Mut2PairU64U64Bool () (y,x) = ok ((false,y,x),()) := by
      have : decide (y.1 = x.1) = false := by simpa using ne
      rw [← this]
      simp only [core.ops.function.FnMut.stateFirst]
      exact (Straight.pass rfl _).trans rfl
    rw [alloc.vec.Vec.dedup_by.scan]
    refine (Straight.pass call _).trans ?_
    simp only [Bool.false_eq_true,ite_false]
    exact (Straight.pass rest_ _).trans rfl

/-- Rows with different addresses all stay. -/
theorem keeps (rows : alloc.vec.Vec (Std.U64 × Std.U64)) (distinct : (rows.val.map (·.1.val)).Nodup) : keep_first rows = ok rows := by
  unfold keep_first
  cases rv : rows.val with
  | nil => simp [alloc.vec.Vec.dedup_by,rv]
  | cons x rest =>
    obtain ⟨out,run,ov⟩ := Straight.result (alloc.vec.Vec.dedup_by_eq _ rows () x rest _ rv (scan_keeps rest x (by rw [← rv]; exact distinct)))
    obtain rfl : out = rows := by
      cases out; cases rows; exact congrArg _ (Slice.ext _ _ (ov.trans rv.symm))
    exact run

/-- The table has all rows, by address. -/
theorem sorted {par : bald_par.Par} (sorts : Sorts (σ := σ) par) {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {rows table : alloc.vec.Vec (Std.U64 × Std.U64)}
    {is : List LinkObjects.Unwind.Row} (same : rows.val.map (fun t => (t.1.val,t.2.val)) = is.map fun r => (r.span.start,r.fde))
    (distinct : (is.map (·.span.start)).Nodup) (few : is.length ≤ 2^32) (order : Sorted par layout rows table) : FrameImage.Sorted is table.val := by
  obtain ⟨mid,run,rest⟩ := order
  have len : rows.val.length = is.length := by simpa using congrArg List.length same
  obtain ⟨mid',run',perm,by_⟩ := sorts.sort rows (len ▸ few)
  obtain rfl : mid = mid' := by simpa using run.symm.trans run'
  have starts : rows.val.map (·.1.val) = is.map (·.span.start) := by
    have := congrArg (List.map Prod.fst) same
    simpa [List.map_map,Function.comp_def] using this
  have one : table = mid := by
    split at rest
    · have := keeps mid (((perm.map _).nodup_iff).mpr (starts ▸ distinct))
      simpa using rest.symm.trans this
    · exact rest.symm
  subst one
  exact ⟨same ▸ perm.map _,by_⟩

/-- The sort and what follows it return such a table. -/
theorem sorts_all {par : bald_par.Par} (sorts : Sorts (σ := σ) par) {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {rows : alloc.vec.Vec (Std.U64 × Std.U64)}
    (distinct : (rows.val.map (·.1.val)).Nodup) (few : rows.val.length ≤ 2^32) : ∃ table, Sorted par layout rows table := by
  obtain ⟨mid,run,perm,_⟩ := sorts.sort rows few
  refine ⟨mid,mid,run,?_⟩
  split
  · exact keeps mid (((perm.map _).nodup_iff).mpr distinct)
  · rfl

/-- A file as the bytes that the claims read. -/
def IsFile (b : ByteArray) (l : List Std.U8) : Prop := ∀ (k : Nat) x, l[k]? = some x → Relr.Elf.bytes b k = x.val

private theorem after_four {x : Std.U64} (low : x.val+4 < 2^63) : (core.num.U64.wrapping_add x 4#u64).val = x.val+4 := by
  rw [core.num.U64.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- What layout has settled for one link. `c` is the same in the types of the translation that proves `write_records`. -/
structure Settled (par : bald_par.Par) (cache : bald_input_cache_state.CacheRecorder (σ := σ)) (out : Image) (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec hdr : bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) : Prop where
  room : Room out layout osec hdr
  /-- The link is not an incremental one. -/
  alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false
  same : Same par { files, layout, osec, recording := false } c
  sorts : Sorts (σ := σ) par
  linked : FrameRender.Linked τ
  shared : FrameThreads.Shared τ
  fixed : FrameWriter.Static c
  whole : FrameThreads.Whole c.layout.eh
  wants : FrameWriteRun.collects c = true
  first : layout.eh.base.val = 0
  short : layout.eh.fde_count.val < 2^32
  apart : place osec+layout.eh.size.val ≤ place hdr ∨ place hdr+(12+8*layout.eh.fde_count.val) ≤ place osec

/-- The collector passed on the records `ps`. -/
structure Sourced (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) (ps : List FrameImage.Piece) : Prop where
  places : c.layout.eh.frags.val.map (fun f => (f.out_off.val,f.len.val)) = (FrameImage.spots 0 ps).map (fun s => (s.1,s.2.size))
  sources : ∀ (i off : Nat) f p, c.layout.eh.frags.val[i]? = some f → (FrameImage.spots 0 ps)[i]? = some (off,p) → FrameWriteRun.Source c f p
  /-- Four bytes for the terminator follow the records. -/
  sum : layout.eh.size.val = (ps.map FrameImage.Piece.size).sum+4
  count : layout.eh.fde_count.val = (FrameImage.pieceRows osec.addr.val (FrameImage.spots 0 ps)).length

structure Link (par : bald_par.Par) (cache : bald_input_cache_state.CacheRecorder (σ := σ)) (out : Image) (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec hdr : bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) (ps : List FrameImage.Piece) : Prop extends
    Settled par cache out files layout osec hdr c, Sourced layout osec c ps

/-- No two functions start at the same address, and all addresses are small. This follows from the layout of the program. -/
structure Spread (frames hdr : Nat) (ps : List FrameImage.Piece) : Prop where
  distinct : ((FrameImage.pieceRows frames (FrameImage.spots 0 ps)).map (·.span.start)).Nodup
  low : ∀ r ∈ FrameClaims.needed frames hdr ps, r.dest < 2^63 ∧ r.base < 2^63

/-- **After `write_eh_frame`, the file has the records `ps`, and their index, sorted by address.** It returns an error if a distance in
them does not fit. -/
theorem stored {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out image : Image}
    {files : Slice (bald_input_types.ObjectFile (σ := σ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)}
    {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} {c : _root_.bald_output_eh_record.FragContext (σ := τ)} {ps : List FrameImage.Piece}
    (link : Link par cache out files layout osec hdr c ps) (spread : Spread osec.addr.val hdr.addr.val ps) {o e : _root_.bald_output_apply_types.bald_layout_merge_types.OutputSection}
    (isO : o.addr = osec.addr ∧ o.offset.val = place osec) (isE : e.addr = hdr.addr ∧ e.offset.val = place hdr ∧ e.size.val = 12+8*layout.eh.fde_count.val)
    (zero : ∀ i < layout.eh.size.val, (bytes out)[place osec+i]? = some 0#u8)
    (ran : write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) {b : ByteArray} (file : IsFile b (bytes image)) :
    FrameClaims.Stored o e ps b ∧ (∀ r ∈ FrameClaims.needed osec.addr.val hdr.addr.val ps, r.Fits) ∧ (bytes image).length = (bytes out).length ∧
      ∀ i, (i < place osec ∨ place osec+layout.eh.size.val ≤ i) → (i < place hdr ∨ place hdr+(12+8*layout.eh.fde_count.val) ≤ i) →
        (bytes image)[i]? = (bytes out)[i]? := by
  obtain ⟨⟨room,alone,same,sorts,linked,shared,fixed,whole,wants,first,short,apart⟩,⟨places,sources,sum,count⟩⟩ := link
  obtain ⟨distinct,low⟩ := spread
  obtain ⟨old,body,rows,table,slots,old',index,frames,n,len,had,wrote,order,frames_,n_,len',_,head,puts⟩ := FrameSections.placed room alone ran
  obtain ⟨slots',wrote⟩ := same.records.mp ⟨slots,wrote⟩
  have ctx : c.osec.addr.val+c.layout.eh.base.val = osec.addr.val := by rw [same.addr,same.base]; exact by simp [first]
  obtain ⟨r,body',run,size,_,good⟩ := FrameThreadPlaces.threads_exact linked shared par fixed whole rfl ps places sources true preserve old
    (by omega) (by rw [same.size]; exact len.symm)
  have := wrote.symm.trans run
  simp only [ok.injEq,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨placed,rowsAre,reaches,others⟩ := good _ _ rfl
  rw [ctx] at placed rowsAre reaches
  have order := sorted sorts (rowsAre rfl wants) distinct (by omega) order
  have many : table.val.length = layout.eh.fde_count.val := by
    have := order.1.length_eq
    simp only [List.length_map] at this
    omega
  have table_ : table.deref.val = table.val := alloc.vec.Vec.from_val _ _
  have head := same.header.mp head
  obtain ⟨back,near⟩ := FrameHeaderReach.reached (by rw [table_]; exact len') head
  obtain ⟨r,run',is⟩ := FrameHeader.written par old' hdr.addr frames table.deref n (by rw [table_]; exact len') back near
  obtain rfl : index = r := by simpa using head.symm.trans run'
  have full : index.val.length = 12+8*table.val.length := by
    rw [is,table_]; simp [FrameHeader.header]; omega
  have puts := puts (full.trans len'.symm)
  rw [first,Nat.add_zero] at puts
  have hfile := room.file.2
  have ffile := room.file.1
  have inside := room.inside
  obtain ⟨sameSize,inBody,inIndex,_,outside⟩ := FrameSections.holds (l := bytes out) (body := body.val) (index := index.val) (a := place osec) (h := place hdr)
    (n := 12+8*table.val.length) (tail := 8*(layout.eh.fde_count.val-table.val.length)) (by omega) (by omega) full (by omega)
  rw [← puts] at sameSize inBody inIndex outside
  have isFrames : frames = osec.addr := UScalar.eq_of_val_eq (by omega)
  refine ⟨?_,fun r hr => ?_,sameSize,fun i a b => outside i (by omega) (by omega)⟩
  rotate_left
  · have low_ := low r hr
    unfold FrameClaims.Distance.Fits
    rcases List.mem_cons.mp hr with rfl | hr
    · have base := after_four (x := hdr.addr) low_.2
      have := FrameHeaderReach.near_fits back (by rw [base,isFrames]; exact low_)
      rwa [base,isFrames] at this
    · obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨t,ht,is⟩ := List.mem_map.mp (order.1.mem_iff.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩))
      simp only [Prod.mk.injEq] at is
      obtain ⟨n1,n2⟩ := near t (by rw [table_]; exact ht)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl
      · obtain ⟨⟨off,p⟩,hs,row⟩ := List.mem_filterMap.mp hq
        have := reaches _ hs
        cases p with
        | cie _ => cases row
        | fde c origin live => cases row; exact this
      · have := FrameHeaderReach.near_fits n1 (by rw [is.1]; exact low_)
        rwa [is.1] at this
      · have := FrameHeaderReach.near_fits n2 (by rw [is.2]; exact low_)
        rwa [is.2] at this
  refine ⟨⟨body.val.take (ps.map FrameImage.Piece.size).sum,?_,by rw [List.length_take]; omega,?_⟩,⟨par,table.deref,n,old',index,?_,by rw [table_]; exact n_,by rw [table_]; exact len',?_,by omega,?_⟩⟩
  · rw [isO.1]; exact placed
  · intro i x hx
    rw [isO.2]
    refine file _ _ ?_
    have cut : (body.val.take (ps.map FrameImage.Piece.size).sum).length = (ps.map FrameImage.Piece.size).sum := by rw [List.length_take]; omega
    by_cases lt : i < (ps.map FrameImage.Piece.size).sum
    · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt] at hx
      exact inBody i x hx
    · rw [List.getElem?_append_right (by omega),cut] at hx
      have small := (List.getElem?_eq_some_iff.mp hx).1
      simp only [List.length_cons,List.length_nil] at small
      have : x = 0#u8 := by
        generalize i-(ps.map FrameImage.Piece.size).sum = k at hx small
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] at hx <;> simpa using hx.symm
      refine inBody i x ?_
      have was : old.val[i]? = some 0#u8 := by rw [had i (by omega),first,Nat.add_zero]; exact zero i (by omega)
      rcases others i (by omega) (by omega) with h | h
      · rw [h,was,this]
      · rw [h,this]
  · rw [isO.1,table_]; exact order
  · rw [isE.1,isO.1]
    rw [← isFrames]; exact head
  · intro i x hx
    rw [isE.2.1]
    exact file _ _ (inIndex i x hx)

/-- **Nothing but a distance that is too large stops `write_eh_frame`.** -/
theorem completed {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out : Image}
    {files : Slice (bald_input_types.ObjectFile (σ := σ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)}
    {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} {c : _root_.bald_output_eh_record.FragContext (σ := τ)} {ps : List FrameImage.Piece}
    (link : Link par cache out files layout osec hdr c ps) (spread : Spread osec.addr.val hdr.addr.val ps) (fits : ∀ r ∈ FrameClaims.needed osec.addr.val hdr.addr.val ps, r.Fits) :
    ∃ image, write_eh_frame par cache preserve out files layout = ok (.Ok (),image) := by
  obtain ⟨⟨room,alone,same,sorts,linked,shared,fixed,whole,wants,first,short,_⟩,⟨places,sources,sum,count⟩⟩ := link
  obtain ⟨distinct,low⟩ := spread
  have ctx : c.osec.addr.val+c.layout.eh.base.val = osec.addr.val := by rw [same.addr,same.base]; exact by simp [first]
  have row (q) (hq : q ∈ FrameImage.pieceRows osec.addr.val (FrameImage.spots 0 ps)) (r)
      (hr : r ∈ [(⟨q.span.start,q.fde+8⟩ : FrameClaims.Distance),⟨q.span.start,hdr.addr.val⟩,⟨q.fde,hdr.addr.val⟩]) : r.Fits :=
    fits r (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q,hq,hr⟩))
  refine FrameComplete.complete room alone fun old len => ?_
  obtain ⟨r,body,run,_,far,good⟩ := FrameThreadPlaces.threads_exact linked shared par fixed whole rfl ps places sources true preserve old
    (by omega) (by rw [same.size]; exact len.symm)
  cases r with
  | Err e =>
    obtain ⟨⟨off,p⟩,hs,no⟩ := far e rfl
    refine absurd ?_ no
    rw [ctx]
    cases p with
    | cie _ => trivial
    | fde c origin live =>
      have hq : (⟨live.span,osec.addr.val+off⟩ : LinkObjects.Unwind.Row) ∈ FrameImage.pieceRows osec.addr.val (FrameImage.spots 0 ps) := List.mem_filterMap.mpr ⟨_,hs,rfl⟩
      have := row _ hq ⟨live.span.start,osec.addr.val+off+8⟩ List.mem_cons_self
      exact this
  | Ok v =>
  obtain ⟨rows,slots'⟩ := v
  obtain ⟨_,rowsAre,_⟩ := good _ _ rfl
  rw [ctx] at rowsAre
  have rowsAre := rowsAre rfl wants
  obtain ⟨slots,wrote⟩ := same.records.mpr ⟨slots',run⟩
  have starts : rows.val.map (·.1.val) = (FrameImage.pieceRows osec.addr.val (FrameImage.spots 0 ps)).map (·.span.start) := by
    have := congrArg (List.map Prod.fst) rowsAre
    simpa [List.map_map,Function.comp_def] using this
  obtain ⟨table,made⟩ := sorts_all sorts (layout := layout) (rows := rows) (by rw [starts]; exact distinct) (by have := congrArg List.length rowsAre; simp only [List.length_map] at this; omega)
  have order := sorted sorts rowsAre distinct (by omega) made
  have many : table.val.length = layout.eh.fde_count.val := by
    have := order.1.length_eq
    simp only [List.length_map] at this
    omega
  have table_ : table.deref.val = table.val := alloc.vec.Vec.from_val _ _
  refine ⟨rows,slots,body,wrote,table,made,many.le,by scalar_tac,fun old frames n size isFrames isN => ?_⟩
  have isFrames : frames = osec.addr := UScalar.eq_of_val_eq (by omega)
  have near {x y : Std.U64} (h : FrameClaims.Distance.Fits ⟨x.val,y.val⟩) : FrameHeader.Near x y := by
    obtain ⟨v,h⟩ := h
    exact (FrameHeader.agrees x y v h).1
  obtain ⟨index,head,_⟩ := FrameHeader.written par old hdr.addr frames table.deref n (by rw [table_]; exact size)
    (near (by
      rw [after_four (x := hdr.addr) (low _ List.mem_cons_self).2,isFrames]
      exact fits _ List.mem_cons_self)) fun t ht => by
    rw [table_] at ht
    obtain ⟨q,hq,is⟩ := List.mem_map.mp (order.1.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩))
    simp only [Prod.mk.injEq] at is
    exact ⟨near (by rw [← is.1]; exact row q hq _ (by simp)),near (by rw [← is.2]; exact row q hq _ (by simp))⟩
  exact ⟨index,same.header.mpr head⟩

#print axioms keeps
#print axioms stored
#print axioms completed
end FrameStored
