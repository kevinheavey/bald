import FrameBody
import FramePlansDone

/-! `write_eh_frame` for a link that can have records for its PLT: nothing but a distance that is too large stops it, and this is what it leaves. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference
open bald_output_apply_eh
open FrameSections (Image bytes place Sorted)
namespace FrameFinishes
variable {σ : Type} [Foreign σ] [Calls σ] {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]

/-- The rows of the search table, as numbers: first those of the inputs' records, then those for the PLT. -/
def rows (frames : Nat) (ps : List FrameImage.Piece) (rs : List _root_.bald_output_apply_eh.bald_plt_unwind.x86.Placed) : List (Nat × Nat) :=
  ((FrameImage.pieceRows frames (FrameImage.spots 0 ps)).map fun r => (r.span.start,r.fde)) ++ rs.map fun r => (r.row.1.val,r.row.2.val)

/-- The records of the inputs, those for the PLT, and the search table in the file. -/
def left (out body : List Std.U8) (at_ hdr : Nat) (ws : List (FramePlans.Plan × _root_.bald_output_apply_eh.bald_plt_unwind.x86.Placed)) (index : List Std.U8) : List Std.U8 :=
  (ws.foldl (fun b x => b.setSlice! x.2.at.val (x.2.bytes.val.take x.1.len.val)) (out.setSlice! at_ body)).setSlice! hdr index

def values (l : List (Std.U64 × Std.U64)) : List (Nat × Nat) := l.map fun t => (t.1.val,t.2.val)

theorem finishes {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out : Image}
    {files : Slice (bald_input_types.ObjectFile (σ := σ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)}
    {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (given : FrameBody.Fits par cache out files layout osec hdr c) (fixed : FrameWriter.Static c) (collect : FrameWriteRun.collects c = true)
    {ps : List FrameImage.Piece} (places : c.layout.eh.frags.val.map (fun f => (f.out_off.val,f.len.val)) = (FrameImage.spots 0 ps).map (fun s => (s.1,s.2.size)))
    (sources : ∀ (i off : Nat) f p, c.layout.eh.frags.val[i]? = some f → (FrameImage.spots 0 ps)[i]? = some (off,p) → FrameWriteRun.Source c f p)
    (sum : (ps.map FrameImage.Piece.size).sum ≤ layout.eh.size.val) {qs : List FramePlans.Plan} (chain : FramePlans.Chain layout.eh.generated qs)
    {rs : List _root_.bald_output_apply_eh.bald_plt_unwind.x86.Placed}
    (plans : List.Forall₂ (fun p r => FramePlans.Places layout.eh osec layout.outsecs p r ∧ p.len.val ≤ 128 ∧ r.at.val+p.len.val ≤ (bytes out).length) qs rs)
    {frames : Std.U64} (at_ : frames.val = osec.addr.val+layout.eh.base.val)
    (distinct : ((rows frames.val ps rs).map (·.1)).Nodup) (count : (rows frames.val ps rs).length = layout.eh.fde_count.val) (short : layout.eh.fde_count.val < 2^32)
    (reaches : ∀ s ∈ FrameImage.spots 0 ps, FrameWriteRun.Reaches frames.val s.1 s.2) (low : hdr.addr.val+4 < 2^64)
    (start : ∃ v, Frames.relative frames.val (hdr.addr.val+4) = .ok v)
    (near : ∀ r ∈ rows frames.val ps rs, (∃ v, Frames.relative r.1 hdr.addr.val = .ok v) ∧ ∃ v, Frames.relative r.2 hdr.addr.val = .ok v) :
    ∃ (image : Image) (body : List Std.U8) (table : List (Std.U64 × Std.U64)) (n : Std.U32),
      write_eh_frame par cache preserve out files layout = ok (.Ok (),image) ∧ body.length = layout.eh.size.val ∧
      FrameImage.Placed frames.val 0 ps (body.take (ps.map FrameImage.Piece.size).sum) ∧
      ((∀ i < layout.eh.size.val, (bytes out)[place osec+layout.eh.base.val+i]? = some 0#u8) → ∀ k < layout.eh.size.val, (ps.map FrameImage.Piece.size).sum ≤ k → body[k]? = some 0#u8) ∧
      (values table).Perm (rows frames.val ps rs) ∧ table.Pairwise (fun a b => a.1.val < b.1.val) ∧ n.val = layout.eh.fde_count.val ∧
      bytes image = left (bytes out) body (place osec+layout.eh.base.val) (place hdr) (qs.zip rs) (FrameHeader.header hdr.addr frames n table) := by
  obtain ⟨room,alone,same,sorts,linked,shared,_,whole,apart⟩ := given
  have ctx : c.osec.addr.val+c.layout.eh.base.val = frames.val := by rw [same.addr,same.base]; exact at_.symm
  have after : (core.num.U64.wrapping_add hdr.addr 4#u64).val = hdr.addr.val+4 := by
    rw [core.num.U64.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have fits {x y : Std.U64} (h : ∃ v, Frames.relative x.val y.val = .ok v) : FrameHeader.Near x y := (FrameHeader.agrees x y _ h.choose_spec).1
  have few := congrArg List.length places
  simp only [List.length_map] at few
  -- What the calls give for any old contents of the section.
  have facts (old : Slice Std.U8) (len : old.val.length = layout.eh.size.val) : ∃ rows0 slots body,
      bald_output_apply_eh.bald_output_eh_record.runs.write_records par { files, layout, osec, recording := false } true preserve old = ok (.Ok (rows0,slots),body) ∧
      body.val.length = old.val.length ∧ FrameImage.Placed frames.val 0 ps (body.val.take (ps.map FrameImage.Piece.size).sum) ∧
      (∀ k < old.val.length, (ps.map FrameImage.Piece.size).sum ≤ k → FrameSplit.Kept old.val body.val k) ∧
      ∀ first : Image, (bytes first).length = (bytes out).length → ∃ mid all, bald_plt_unwind.write first layout.eh osec layout.outsecs rows0 = ok (.Ok (),mid,all) ∧
        (bytes mid).length = (bytes out).length ∧ bytes mid = (qs.zip rs).foldl (fun b x => b.setSlice! x.2.at.val (x.2.bytes.val.take x.1.len.val)) (bytes first) ∧
        ∃ table, Sorted par layout all table ∧ (values table.val).Perm (rows frames.val ps rs) ∧ table.val.Pairwise fun a b => a.1.val < b.1.val := by
    obtain ⟨r,body,run,size,far,good⟩ := FrameThreadPlaces.threads_exact linked shared par fixed whole rfl ps places sources true preserve old
      (by omega) (by rw [same.size]; exact len.symm)
    cases r with
    | Err e =>
      obtain ⟨s,ms,no⟩ := far e rfl
      rw [ctx] at no
      exact absurd (reaches s ms) no
    | Ok v =>
    obtain ⟨rows0,slots'⟩ := v
    obtain ⟨placed,rowsAre,_,others⟩ := good _ _ rfl
    rw [ctx] at placed rowsAre
    have rowsAre := rowsAre rfl collect
    obtain ⟨slots,wrote⟩ := same.records.mpr ⟨slots',run⟩
    have some_ : rows0.val.length+qs.length = layout.eh.fde_count.val := by
      have a := congrArg List.length rowsAre
      have b := count
      simp only [rows,List.length_append,List.length_map] at a b
      rw [plans.length_eq]; omega
    have top := Std.Usize.max_def
    refine ⟨rows0,slots,body,wrote,size,placed,others,fun first long_ => ?_⟩
    obtain ⟨mid,all,ran,rows_,put⟩ := FramePlansDone.plans_written chain (out := first) (rows := rows0) (rs := rs) (plans.imp fun _ _ h => ⟨h.1,h.2.1,by rw [long_]; exact h.2.2⟩) (by scalar_tac)
    have length_ : (bytes mid).length = (bytes out).length := by
      obtain ⟨_,_,_,_,wrote⟩ := FramePlans.plans ran
      exact (FramePlans.wrote_length wrote).trans long_
    have are : values all.val = rows frames.val ps rs := by
      unfold values rows
      rw [rows_,List.map_append,rowsAre,List.map_map]
      rfl
    have firsts : all.val.map (·.1.val) = (rows frames.val ps rs).map (·.1) := by rw [← are]; simp [values]
    obtain ⟨table,run_,perm,by_⟩ := sorts.sort all (by have := congrArg List.length are; simp only [values,List.length_map] at this; omega)
    have nodup : (table.val.map (·.1.val)).Nodup := ((perm.map _).nodup_iff).mpr (by rw [firsts]; exact distinct)
    refine ⟨mid,all,ran,length_,put,table,⟨table,run_,?_⟩,by rw [← are]; exact perm.map _,?_⟩
    · split
      · exact FrameStored.keeps table nodup
      · rfl
    · exact (by_.and (List.pairwise_map.mp nodup)).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  have index (table : alloc.vec.Vec (Std.U64 × Std.U64)) (perm : (values table.val).Perm (rows frames.val ps rs)) (old : Slice Std.U8) (n : Std.U32)
      (len : old.val.length = 12+8*table.val.length) (f : Std.U64) (isF : f.val = osec.addr.val+layout.eh.base.val) :
      ∃ r, bald_output_apply_eh.bald_eh_frame_hdr.write (σ := σ) false false par old hdr.addr f table.deref n = ok (.Ok (),r) ∧
        r.val = FrameHeader.header hdr.addr frames n table.val := by
    obtain rfl : f = frames := UScalar.eq_of_val_eq (isF.trans at_.symm)
    have table_ : table.deref.val = table.val := alloc.vec.Vec.from_val _ _
    obtain ⟨r,run,is⟩ := FrameHeader.written par old hdr.addr f table.deref n (by rw [table_]; exact len) (fits (by rw [after]; exact start)) fun t m => by
      rw [table_] at m
      have := near _ (perm.mem_iff.mp (List.mem_map_of_mem m))
      exact ⟨fits this.1,fits this.2⟩
    exact ⟨r,same.header.mpr run,by rw [is,table_]⟩
  have many {table : alloc.vec.Vec (Std.U64 × Std.U64)} (perm : (values table.val).Perm (rows frames.val ps rs)) : table.val.length = layout.eh.fde_count.val := by
    have := perm.length_eq
    simp only [values,List.length_map] at this
    omega
  obtain ⟨image,ran⟩ := FrameComplete.completes (preserve := preserve) (files := files) room alone fun old len => by
    obtain ⟨rows0,slots,body,wrote,_,_,_,rest⟩ := facts old len
    refine ⟨rows0,slots,body,wrote,fun first long_ => ?_⟩
    obtain ⟨mid,all,run,length_,_,table,sorted,perm,_⟩ := rest first long_
    refine ⟨mid,all,run,length_,table,sorted,(many perm).le,by have := many perm; scalar_tac,fun old f n size isF _ => ?_⟩
    obtain ⟨r,run,_⟩ := index table perm old n size f isF
    exact ⟨r,run⟩
  have keeps : ∀ {a b : Image} {r s}, bald_plt_unwind.write a layout.eh osec layout.outsecs r = ok (.Ok (),b,s) → (bytes b).length = (bytes a).length := by
    intro a b r s h
    obtain ⟨_,_,_,_,wrote⟩ := FramePlans.plans h
    exact FramePlans.wrote_length wrote
  obtain ⟨old,body,first,mid,rows0,all,table,slots,old',index_,f,n,len,had,wrote,put,run,sorted,isF,isN,len',_,head,puts⟩ := FrameSections.around room alone keeps ran
  obtain ⟨rows1,slots1,body1,wrote1,size,placed,others,rest⟩ := facts old len
  have := wrote.symm.trans wrote1
  simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at this
  obtain ⟨⟨rfl,_⟩,rfl⟩ := this
  obtain ⟨mid1,all1,run1,length_,folded,table1,sorted1,perm,strict⟩ := rest first (by rw [put]; simp)
  have := run.symm.trans run1
  simp only [ok.injEq,Prod.mk.injEq,true_and] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain rfl : table = table1 := by
    obtain ⟨a,ra,ta⟩ := sorted
    obtain ⟨b,rb,tb⟩ := sorted1
    obtain rfl := Result.ok_injective (ra.symm.trans rb)
    rcases room.table with e | e <;> rw [e] at ta tb
    · exact ta.symm.trans tb
    · exact Result.ok_injective (ta.symm.trans tb)
  obtain ⟨r,run2,is⟩ := index table perm old' n len' f isF
  have := head.symm.trans run2
  simp only [ok.injEq,Prod.mk.injEq,true_and] at this
  obtain rfl := this
  have full : index_.val.length = 12+8*table.val.length := by rw [is]; simp [FrameHeader.header]; omega
  refine ⟨image,body.val,table.val,n,ran,by omega,placed,fun zero k lt le => ?_,perm,strict,by rw [isN]; exact many perm,?_⟩
  · rcases others k (by omega) le with h | h
    · rw [h,had k lt]; exact zero k lt
    · exact h
  · rw [puts (full.trans len'.symm),many perm,Nat.sub_self,Nat.mul_zero,List.replicate_zero,folded,put,is]
    unfold left
    congr 1
    simp [List.setSlice!]

#print axioms finishes
end FrameFinishes
