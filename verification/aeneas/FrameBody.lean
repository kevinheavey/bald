import FrameStored
import FrameTable
import FrameWrittenRun

/-! What `write_eh_frame` leaves in the file for links of every kind: each record has the bytes that its own theorem says, the rest of the section is zero, and
the search table lists the records by address. [FrameStored](FrameStored.lean) says this for programs at a fixed address, in the words of the claim about them. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
open FrameSections (Image bytes place Room)
open FrameStored (IsFile Same Sorts)
open FrameThreads (Free)
open FrameWriteRun (collects spans)
open FrameWrittenRun (Shows)
namespace FrameBody
variable {σ : Type} [bald_output_apply_eh.Foreign σ] [bald_output_apply_eh.Calls σ]
variable {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]

abbrev Frag := _root_.bald_output_eh_record.bald_layout_script_types.Frag
abbrev Rows := List (Std.U64 × Std.U64)

/-- The rows as numbers. -/
def numbers (rows : Rows) : List SystemLink.Unwind.Row := rows.map fun r => (r.1.val,r.2.val)

/-- The distance fits if the writer accepted it. -/
theorem reaches {x base : Std.U64} (h : FrameHeader.Near x base) (low : x.val < 2^63 ∧ base.val < 2^63) : SystemLink.Unwind.Reaches x.val base.val := by
  obtain ⟨v,ok_⟩ := FrameHeaderReach.near_fits h low
  unfold LinkReference.Frames.relative at ok_
  cases fits : (decide (-2147483648 ≤ (x.val : Int)-base.val) && decide ((x.val : Int)-base.val < 2147483648)) with
  | false => simp only [fits,Relr.Elf.need] at ok_; cases ok_
  | true =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    exact fits

/-- The link as the writer gets it, whatever its kind. -/
structure Given (par : bald_par.Par) (cache : bald_input_cache_state.CacheRecorder (σ := σ)) (out : Image) (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec hdr : bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) : Prop where
  room : Room out layout osec hdr
  /-- The link is not an incremental one. -/
  alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false
  same : Same par { files, layout, osec, recording := false } c
  sorts : Sorts (σ := σ) par
  linked : FrameRender.Linked τ
  shared : FrameThreads.Shared τ
  plain : c.recording = false ∧ c.layout.arch = .X86_64
  whole : FrameThreads.Whole c.layout.eh
  apart : place osec+osec.size.val ≤ place hdr ∨ place hdr+(12+8*layout.eh.fde_count.val) ≤ place osec
  zero : ∀ i < layout.eh.size.val, (bytes out)[place osec+layout.eh.base.val+i]? = some 0#u8

/-- What each record is to be, and its rows in the table. -/
structure Asked (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (c : _root_.bald_output_eh_record.FragContext (σ := τ))
    (S : Frag → List Std.U8 → Prop) (new : Frag → Rows) (wrong : Frag → Prop) : Prop where
  shows_ : ∀ (part : Slice Frag) (i : Nat) f, part.val[i]? = some f → f ∈ c.layout.eh.frags.val → Shows c part (collects c) i f.len.val (S f) (new f) (wrong f)
  fits : FrameRuns.Fits layout.eh.size.val 0 (spans c.layout.eh.frags.deref)
  distinct : ((c.layout.eh.frags.val.flatMap new).map (·.1.val)).Nodup
  count : (c.layout.eh.frags.val.flatMap new).length = layout.eh.fde_count.val
  short : layout.eh.fde_count.val < 2^32

/-- **The section and its table after `write_eh_frame`.** The bytes of the file outside both stay. -/
theorem body_written {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out image : Image}
    {files : Slice (bald_input_types.ObjectFile (σ := σ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)}
    {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (given : Given par cache out files layout osec hdr c) {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {wrong : Frag → Prop} (asked : Asked layout c S new wrong)
    (low : osec.addr.val+layout.eh.base.val < 2^63 ∧ hdr.addr.val+4 < 2^63 ∧ ∀ r ∈ c.layout.eh.frags.val.flatMap new, r.1.val < 2^63 ∧ r.2.val < 2^63)
    (ran : write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) :
    ∃ (body : List Std.U8) (table : Rows), body.length = layout.eh.size.val ∧ (∀ i x, body[i]? = some x → (bytes image)[place osec+layout.eh.base.val+i]? = some x) ∧
      (∀ f ∈ c.layout.eh.frags.val, S f ((body.drop f.out_off.val).take f.len.val)) ∧ (∀ k < layout.eh.size.val, Free c.layout.eh.frags.val k → body[k]? = some 0#u8) ∧
      table.Perm (c.layout.eh.frags.val.flatMap new) ∧ table.Pairwise (fun a b => a.1.val < b.1.val) ∧
      (∀ b, IsFile b (bytes image) → SystemLink.Unwind.Tabled b (place hdr) hdr.addr.val (osec.addr.val+layout.eh.base.val) (numbers table)) ∧
      (bytes image).length = (bytes out).length ∧
      ∀ i, (i < place osec+layout.eh.base.val ∨ place osec+layout.eh.base.val+layout.eh.size.val ≤ i) → (i < place hdr ∨ place hdr+(12+8*layout.eh.fde_count.val) ≤ i) →
        (bytes image)[i]? = (bytes out)[i]? := by
  obtain ⟨room,alone,same,sorts,linked,shared,⟨quiet,arch⟩,whole,apart,zero⟩ := given
  obtain ⟨shows_,fits,distinct,count,short⟩ := asked
  obtain ⟨old,body,rows,table,slots,old',index,frames,n,len,had,wrote,order,frames_,n_,len',_,head,puts⟩ := FrameSections.placed room alone ran
  obtain ⟨slots',wrote⟩ := same.records.mp ⟨slots,wrote⟩
  have size : c.layout.eh.size.val = old.val.length := by rw [same.size]; exact len.symm
  obtain ⟨r,body',run,bl,_,good⟩ := FrameThreads.records_exact linked shared par quiet arch whole rfl shows_ true preserve old size (by rw [len]; exact fits)
  have := wrote.symm.trans run
  simp only [ok.injEq,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨rowsAre,records,others⟩ := good _ _ rfl
  replace rowsAre := rowsAre rfl
  -- The table.
  obtain ⟨mid,sorted_,rest⟩ := order
  obtain ⟨mid',sorted',perm,by_⟩ := sorts.sort rows (by rw [rowsAre]; omega)
  obtain rfl : mid = mid' := by simpa using sorted_.symm.trans sorted'
  have nodup : (mid.val.map (·.1.val)).Nodup := ((perm.map _).nodup_iff).mpr (rowsAre ▸ distinct)
  have one : table = mid := by
    split at rest
    · simpa using rest.symm.trans (FrameStored.keeps mid nodup)
    · exact rest.symm
  subst one
  have many : table.val.length = layout.eh.fde_count.val := by rw [perm.length_eq,rowsAre,count]
  have strict : table.val.Pairwise fun a b => a.1.val < b.1.val := by
    have apart_ := List.pairwise_map.mp nodup
    exact (by_.and apart_).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  have table_ : table.deref.val = table.val := alloc.vec.Vec.from_val _ _
  have head := same.header.mp head
  obtain ⟨back,near⟩ := FrameHeaderReach.reached (by rw [table_]; exact len') head
  have after : (core.num.U64.wrapping_add hdr.addr 4#u64).val = hdr.addr.val+4 := by
    rw [core.num.U64.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have rowLow : ∀ t ∈ table.val, t.1.val < 2^63 ∧ t.2.val < 2^63 := fun t m => low.2.2 t (rowsAre ▸ perm.mem_iff.mp m)
  obtain ⟨r,run',full,tabled⟩ := FrameTable.tabled par old' hdr.addr frames table.deref n (by rw [table_]; exact len') (by rw [table_]; exact n_) (by omega)
    (by have := reaches back ⟨by omega,by omega⟩; rwa [after] at this) (fun t m => by
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
      rw [table_] at mt
      obtain ⟨a,b⟩ := near t (by rw [table_]; exact mt)
      have := rowLow t mt
      exact ⟨reaches a ⟨this.1,by omega⟩,reaches b ⟨this.2,by omega⟩⟩)
  obtain rfl : index = r := by simpa using head.symm.trans run'
  rw [table_] at full
  have puts := puts (full.trans len'.symm)
  have hfile := room.file.2
  have ffile := room.file.1
  have inside := room.inside
  obtain ⟨sameSize,inBody,inIndex,_,outside⟩ := FrameSections.holds (l := bytes out) (body := body.val) (index := index.val) (a := place osec+layout.eh.base.val) (h := place hdr)
    (n := 12+8*table.val.length) (tail := 8*(layout.eh.fde_count.val-table.val.length)) (by omega) (by omega) full (by omega)
  rw [← puts] at sameSize inBody inIndex outside
  refine ⟨body.val,table.val,by omega,inBody,records,fun k lt free => ?_,rowsAre ▸ perm,strict,fun b file => ?_,sameSize,fun i a b => outside i (by omega) (by omega)⟩
  · rcases others k (by omega) free with h | h
    · rw [h,had k lt]; exact zero k lt
    · exact h
  · have := tabled b (place hdr) fun i x h => file _ _ (inIndex i x h)
    rw [frames_] at this
    have same_ : FrameTable.rows table.deref = numbers table.val := by unfold FrameTable.rows numbers; rw [table_]
    rwa [same_] at this

#print axioms body_written
end FrameBody
