import FrameCells
import FrameCollect
import FrameHeader
import FrameField

/-! The unwind sections: the `.eh_frame` and `.eh_frame_hdr` that Bald writes hold every cell that the
reference writes for the same live FDEs. `Wrote` and `Sorted` say what is assumed of the Rust around
the proved functions. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkObjects.Unwind LinkReference LinkReference.Frames FrameCells
open bald_eh_frame_collect.bald_layout_script_types (Frag)
namespace FrameImage

/-- The bytes `out`, which begin at file position `file`, hold these cells. -/
def Holds (out : List Std.U8) (file : Nat) (cells : List Cell) : Prop :=
  ∀ c ∈ cells, file ≤ c.pos ∧ c.pos-file+c.width ≤ out.length ∧
    Stub.unsigned ((out.drop (c.pos-file)).take c.width) = c.val

/-- `raw` is an input FDE for this range and these instructions. Its CIE pointer and address
are still those of the input. -/
structure Reads (raw : List Std.U8) (r : Live) : Prop where
  length : raw.length = 16+r.instructions.length
  size : LeFields.word raw 0 = 12+r.instructions.length
  span : LeFields.word raw 12 = r.span.size
  instructions : (raw.drop 16).map (·.val) = r.instructions

/-- What `write_run` leaves of the FDE at `off`, whose CIE is at `origin`: the input's bytes, but the CIE pointer that `cie_pointer`
gives and the value that `EhReloc::value` gives the relocation of its code address. -/
def Wrote (frames origin off : Nat) (r : Live) (out : List Std.U8) : Prop :=
  ∃ (raw : List Std.U8) (fde cie symbol place : Std.U64) (addend : Std.I64), Reads raw r ∧
    fde.val = frames+off ∧ cie.val = frames+origin ∧ place.val = frames+off+8 ∧
    (symbol.val : Int)+addend.val = r.span.start ∧
    ∀ (back : Std.U32) (pc : Std.U64), bald_output_eh_reloc.cie_pointer fde cie = ok (some back) →
      bald_output_eh_reloc.EhReloc.Pc32.value symbol addend place false = ok (some pc) →
      out = raw.take 4 ++ (LeFields.bytes back).val ++ (LeFields.bytes (UScalar.cast .U32 pc)).val ++ raw.drop 12

/-- The FDEs from `off` on, one after another. -/
def Records (frames origin : Nat) : Nat → List Live → List Std.U8 → Prop
  | _, [], out => out = []
  | off, r :: rs, out => ∃ a b, out = a ++ b ∧ Wrote frames origin off r a ∧ Records frames origin (off+(16+r.instructions.length)) rs b

/-- The CIEs from `off` on, each before its FDEs, without those that no FDE uses. -/
def Groups (frames : Nat) : Nat → List Group → List Std.U8 → Prop
  | _, [], out => out = []
  | off, g :: gs, out => if g.records.isEmpty then Groups frames off gs out else
      ∃ cie a b, out = cie ++ a ++ b ∧ cie.map (·.val) = g.cie ∧ Records frames off (off+cie.length) g.records a ∧
        Groups frames (off+cie.length+a.length) gs b

/-- What the header is made from: the address and record of each FDE, sorted by address. -/
def Sorted (rows : List Unwind.Row) (table : List (Std.U64 × Std.U64)) : Prop :=
  (table.map fun t => (t.1.val,t.2.val)).Perm (rows.map fun r => (r.span.start,r.fde)) ∧
    table.Pairwise fun x y => x.1.val ≤ y.1.val

theorem Holds.append {out : List Std.U8} {file : Nat} {a b : List Cell} (x : Holds out file a) (y : Holds out file b) :
    Holds out file (a ++ b) := fun c hc => (List.mem_append.mp hc).elim (x c) (y c)

/-- Cells keep their values when other bytes come before and after. -/
theorem Holds.within {out : List Std.U8} {file : Nat} {cells : List Cell} (front back : List Std.U8)
    (h : Holds out (file+front.length) cells) : Holds (front ++ out ++ back) file cells := by
  intro c hc
  obtain ⟨a,b,v⟩ := h c hc
  refine ⟨by omega,by simp only [List.length_append]; omega,?_⟩
  rw [← v]
  congr 1
  rw [List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,
    List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  congr 2
  omega

theorem holds_literal (out : List Std.U8) (file : Nat) : Holds out file (literalCells file (out.map (·.val))) := by
  intro c hc
  simp only [literalCells,List.indexed,List.indexedFrom,List.map_map,List.mem_map] at hc
  obtain ⟨⟨x,i⟩,hx,rfl⟩ := hc
  simp only [Function.comp,Prod.fst_swap,Prod.snd_swap]
  rw [List.mem_zipIdx_iff_getElem?] at hx
  simp only [List.getElem?_map,Option.map_eq_some_iff] at hx
  obtain ⟨b,hb,rfl⟩ := hx
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  refine ⟨by simp,by simp; omega,?_⟩
  rw [Nat.add_sub_cancel_left,List.drop_eq_getElem_cons lt,List.take_succ_cons,List.take_zero]
  rfl

/-- A cell whose bytes are known. -/
theorem holds_cell (front piece back : List Std.U8) (file pos width v : Nat) (at_ : pos = file+front.length)
    (size : piece.length = width) (is : Stub.unsigned piece = v) : Holds (front ++ piece ++ back) file [⟨pos,width,v⟩] := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  subst at_ size is
  refine ⟨by simp,by simp,?_⟩
  rw [Nat.add_sub_cancel_left,List.append_assoc,List.drop_left,List.take_left]

/-- One FDE holds the reference's cells for it. -/
theorem record_holds (frames file origin off : Nat) (r : Live) (out : List Std.U8) (wrote : Wrote frames origin off r out)
    (after : origin ≤ off)
    (room : frames+off+8 < 18446744073709551616) (short : off+4 < 4294967296)
    (reach : ∃ v, Frames.relative r.span.start (frames+off+8) = .ok v) :
    out.length = 16+r.instructions.length ∧ Holds out (file+off) (record frames file origin off r) := by
  obtain ⟨raw,fde,cie,symbol,place,addend,reads,isFde,isCie,isPlace,target,made⟩ := wrote
  obtain ⟨base,isBase⟩ : ∃ b : Std.U64, b.val = frames := ⟨⟨BitVec.ofNat 64 frames⟩,Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨back,run,isBack⟩ := FrameField.points_back fde cie base off origin (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,ok_⟩ := reach
  obtain ⟨o,ran,is⟩ := FrameField.agrees .Pc32 .signed true rfl symbol addend place
  have same : FrameField.expression true symbol addend place = (r.span.start : Int)-(frames+off+8 : Nat) := by
    simp only [FrameField.expression,ite_true]; omega
  rw [same] at is
  have near : LinkLayout.Form.signed.admit ((r.span.start : Int)-(frames+off+8 : Nat)) = true := by
    cases c : (decide (-2147483648 ≤ (r.span.start : Int)-(frames+off+8 : Nat)) &&
        decide ((r.span.start : Int)-(frames+off+8 : Nat) < 2147483648)) with
    | false => simp only [Frames.relative,c] at ok_; cases ok_
    | true =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at c
      simp only [LinkLayout.Form.admit,LinkLayout.signed64,LinkLayout.modulus]
      refine decide_eq_true ?_
      split <;> omega
  rw [ite_eq_left ⟨near,trivial⟩] at is
  match o, is with
  | some pc, is =>
    simp only [Option.map_some,Option.some.injEq] at is
    have out_ := made back pc run ran
    have small : pc.val < 4294967296 := by
      rw [is]
      simp only [LinkLayout.Form.bits,LinkLayout.Form.width]
      norm_num
      omega
    have low : (UScalar.cast .U32 pc : Std.U32).val = pc.val := by
      change (pc.bv.setWidth 32).toNat = pc.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt small
    have len := reads.length
    have tail : raw.drop 12 = (raw.drop 12).take 4 ++ raw.drop 16 := by
      have := List.take_append_drop 4 (raw.drop 12)
      rw [List.drop_drop] at this
      exact this.symm
    have four := LeFields.bytes_length back
    have four' := LeFields.bytes_length (UScalar.cast .U32 pc)
    have a : (raw.take 4).length = 4 := by simp; omega
    have b : ((raw.drop 12).take 4).length = 4 := by simp; omega
    have sizes : 16+r.instructions.length-4 = 12+r.instructions.length := by omega
    rw [tail] at out_
    refine ⟨by rw [out_]; simp only [List.length_append,a,b,four,four',List.length_drop]; omega,?_⟩
    rw [record,show ∀ a b c d : Cell, ∀ l, [a,b,c,d] ++ l = [a] ++ ([b] ++ ([c] ++ ([d] ++ l))) from fun _ _ _ _ _ => rfl]
    refine .append ?_ (.append ?_ (.append ?_ (.append ?_ ?_)))
    · rw [out_]
      simp only [List.append_assoc]
      exact holds_cell [] _ _ _ _ _ _ rfl a (by rw [sizes,← reads.size]; rfl)
    · rw [out_]
      simp only [List.append_assoc]
      rw [← List.append_assoc]
      exact holds_cell _ _ _ _ _ _ _ (by rw [a]) four (by rw [LeFields.bytes_value]; omega)
    · have := holds_cell (raw.take 4 ++ (LeFields.bytes back).val) (LeFields.bytes (UScalar.cast .U32 pc)).val
        ((raw.drop 12).take 4 ++ raw.drop 16) (file+off) (file+off+8) 4 _ (by simp only [List.length_append,a,four]) four'
        (by rw [LeFields.bytes_value,low,is])
      rw [out_]
      exact this
    · have := holds_cell (raw.take 4 ++ (LeFields.bytes back).val ++ (LeFields.bytes (UScalar.cast .U32 pc)).val)
        ((raw.drop 12).take 4) (raw.drop 16) (file+off) (file+off+12) 4 _ (by simp only [List.length_append,a,four,four']) b
        reads.span
      rw [out_,← List.append_assoc]
      exact this
    · rw [out_,← List.append_assoc,← reads.instructions]
      have := Holds.within (file := file+off) (raw.take 4 ++ (LeFields.bytes back).val ++
        (LeFields.bytes (UScalar.cast .U32 pc)).val ++ (raw.drop 12).take 4) [] (holds_literal (raw.drop 16) _)
      simp only [List.append_nil,List.length_append,a,b,four,four'] at this
      exact this

/-- All FDEs from `off` on. -/
theorem records_hold (frames file origin : Nat) : ∀ (rs : List Live) (off : Nat) (out : List Std.U8),
    Records frames origin off rs out → origin ≤ off → frames+off+out.length+8 < 18446744073709551616 → off+out.length+4 < 4294967296 →
    Reach frames off rs → stop off rs = off+out.length ∧ Holds out (file+off) (records frames file origin off rs)
  | [], off, out, h, _, _, _, _ => by
    cases (show out = [] from h)
    exact ⟨rfl,fun c hc => absurd hc (List.not_mem_nil)⟩
  | r :: rs, off, out, h, after, room, short, reach => by
    obtain ⟨a,b,rfl,wrote,rest⟩ := h
    simp only [List.length_append] at room short
    obtain ⟨len,x⟩ := record_holds frames file origin off r a wrote after (by omega) (by omega) reach.1
    obtain ⟨st,y⟩ := records_hold frames file origin rs _ b rest (by omega) (by omega) (by omega) reach.2
    refine ⟨by rw [stop,st,List.length_append]; omega,?_⟩
    rw [records]
    refine .append ?_ ?_
    · have := Holds.within (file := file+off) [] b x
      simpa using this
    · have := Holds.within (file := file+off) (out := b) a [] (by rw [len]; rw [Nat.add_assoc]; exact y)
      simpa using this

/-- All CIEs and FDEs from `off` on. -/
theorem groups_hold (frames file : Nat) : ∀ (gs : List Group) (off : Nat) (out : List Std.U8),
    Groups frames off gs out → frames+off+out.length+8 < 18446744073709551616 → off+out.length+4 < 4294967296 →
    GroupReach frames off gs → groupStop off gs = off+out.length ∧ Holds out (file+off) (groupCells frames file off gs)
  | [], off, out, h, _, _, _ => by
    cases (show out = [] from h)
    exact ⟨rfl,fun c hc => absurd hc List.not_mem_nil⟩
  | g :: gs, off, out, h, room, short, reach => by
    rw [Groups] at h
    rw [GroupReach] at reach
    rw [groupStop,groupCells]
    cases e : g.records.isEmpty with
    | true =>
      simp only [e,ite_true] at h reach ⊢
      exact groups_hold frames file gs off out h room short reach
    | false =>
      simp only [e,Bool.false_eq_true,ite_false] at h reach ⊢
      obtain ⟨cie,a,b,rfl,is,mine,rest⟩ := h
      simp only [List.length_append] at room short
      have len : g.cie.length = cie.length := by rw [← is,List.length_map]
      rw [len] at reach ⊢
      obtain ⟨st,x⟩ := records_hold frames file off g.records _ a mine (by omega) (by omega) (by omega) reach.1
      rw [st] at reach ⊢
      obtain ⟨st',y⟩ := groups_hold frames file gs _ b rest (by omega) (by omega) reach.2
      refine ⟨by rw [st']; simp only [List.length_append]; omega,.append (.append ?_ ?_) ?_⟩
      · rw [← is]
        have := Holds.within [] (a ++ b) (holds_literal cie (file+off+([] : List Std.U8).length))
        simpa only [List.nil_append,List.append_assoc,List.length_nil,Nat.add_zero] using this
      · exact Holds.within cie b (by rw [Nat.add_assoc]; exact x)
      · have := Holds.within (file := file+off) (out := b) (cie ++ a) [] (by
          rw [List.length_append,show file+off+(cie.length+a.length) = file+(off+cie.length+a.length) by omega]; exact y)
        simpa only [List.append_nil] using this

/-- The cells of the search table, from the words of each row. -/
theorem table_holds (hdr file : Nat) (out : List Std.U8) : ∀ (rows : List Unwind.Row) (i : Nat),
    (∀ k, (h : k < rows.length) → 16+8*(i+k)+4 ≤ out.length ∧
      LeFields.word out (12+8*(i+k)) = offset rows[k].span.start hdr ∧
      LeFields.word out (16+8*(i+k)) = offset rows[k].fde hdr) → Holds out file (table hdr file i rows)
  | [], _, _ => fun c hc => absurd hc List.not_mem_nil
  | r :: rs, i, h => by
    obtain ⟨room,a,b⟩ := h 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at room a b
    have rest := table_holds hdr file out rs (i+1) fun k hk => by
      have := h (k+1) (by simpa using hk)
      rw [show i+(k+1) = i+1+k by omega] at this
      simpa using this
    intro c hc
    rw [table,List.mem_cons,List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · refine ⟨by simp only; omega,by simp only; omega,?_⟩
      rw [show file+12+8*i-file = 12+8*i by omega]; exact a
    · refine ⟨by simp only; omega,by simp only; omega,?_⟩
      rw [show file+16+8*i-file = 16+8*i by omega]; exact b
    · exact rest c hc

/-- Two sorted arrangements of the same things are equal if no two have the same key. -/
theorem same_order {α : Type} (key : α → Nat) {l m : List α} (perm : l.Perm m) (sorted : l.Pairwise fun x y => key x ≤ key y)
    (strict : m.Pairwise fun x y => key x < key y) : l = m := by
  refine List.Perm.eq_of_pairwise (le := fun x y => key x ≤ key y) ?_ sorted (strict.imp Nat.le_of_lt) perm
  intro a b ha hb ab ba
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (perm.mem_iff.mp ha)
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hb
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · have := List.pairwise_iff_getElem.mp strict i j hi hj lt; omega
  · rfl
  · have := List.pairwise_iff_getElem.mp strict j i hj hi lt; omega

/-- A sorted table is the reference's index, since no two live ranges start together. -/
theorem same_index (rows : List Unwind.Row) (table : List (Std.U64 × Std.U64)) (sorted : Sorted rows table)
    (apart : (index rows).Pairwise Before) (full : ∀ r ∈ rows, 0 < r.span.size) :
    (table.map fun t => (t.1.val,t.2.val)) = (index rows).map fun r => (r.span.start,r.fde) := by
  have kept : (index rows).Perm rows := List.mergeSort_perm ..
  have perm := sorted.1.trans (kept.map fun r => (r.span.start,r.fde)).symm
  have strict : ∀ i j, (hi : i < (index rows).length) → (hj : j < (index rows).length) → i < j →
      (index rows)[i].span.start < (index rows)[j].span.start := by
    intro i j hi hj lt
    have b := List.pairwise_iff_getElem.mp apart i j hi hj lt
    have := full (index rows)[i] (kept.mem_iff.mp (List.getElem_mem hi))
    unfold Before at b
    omega
  exact same_order Prod.fst perm (List.pairwise_map.mpr sorted.2)
    (List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr strict))

theorem row_span (frames : Nat) : ∀ (rs : List Live) (off : Nat), ∀ r ∈ rows frames off rs, ∃ x ∈ rs, r.span = x.span
  | [], _, r, h => absurd h List.not_mem_nil
  | y :: rs, off, r, h => by
    rw [rows] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨y,by simp,rfl⟩
    · obtain ⟨x,hx,is⟩ := row_span frames rs _ r h
      exact ⟨x,List.mem_cons_of_mem _ hx,is⟩

theorem group_row (frames : Nat) : ∀ (gs : List Group) (off : Nat), ∀ r ∈ groupRows frames off gs,
    ∃ g ∈ gs, ∃ x ∈ g.records, r.span = x.span
  | [], _, r, h => absurd h List.not_mem_nil
  | g :: gs, off, r, h => by
    rw [groupRows] at h
    split at h
    · obtain ⟨g',a,b⟩ := group_row frames gs _ r h
      exact ⟨g',List.mem_cons_of_mem _ a,b⟩
    · rcases List.mem_append.mp h with h | h
      · exact ⟨g,by simp,row_span frames g.records _ r h⟩
      · obtain ⟨g',a,b⟩ := group_row frames gs _ r h
        exact ⟨g',List.mem_cons_of_mem _ a,b⟩

theorem rows_nonempty (frames : Nat) : ∀ (gs : List Group) (off : Nat), (∃ g ∈ gs, g.records ≠ []) → groupRows frames off gs ≠ []
  | [], _, h => by obtain ⟨g,h,_⟩ := h; exact absurd h List.not_mem_nil
  | g :: gs, off, h => by
    rw [groupRows]
    split
    · rename_i e
      obtain ⟨g',a,b⟩ := h
      rcases List.mem_cons.mp a with rfl | a
      · exact absurd (List.isEmpty_iff.mp e) b
      · exact rows_nonempty frames gs off ⟨g',a,b⟩
    · rename_i e
      cases c : g.records with
      | nil => rw [c] at e; exact absurd rfl e
      | cons r rs => simp [rows]

/-- The header for sorted rows whose ranges don't overlap. -/
theorem header_holds (par : bald_par.Par) (frames hdr : Std.U64) (rows : List Unwind.Row)
    (apart : (index rows).Pairwise Before) (full : ∀ r ∈ rows, 0 < r.span.size)
    (back : ∃ v, Frames.relative frames.val (hdr.val+4) = .ok v)
    (near : ∀ r ∈ index rows, (∃ v, Frames.relative r.span.start hdr.val = .ok v) ∧ ∃ v, Frames.relative r.fde hdr.val = .ok v)
    (low : hdr.val+4 < 2^64) (table : Slice (Std.U64 × Std.U64)) (count : Std.U32)
    (sorted : Sorted rows table.val) (counted : count.val = table.val.length)
    (out : Slice Std.U8) (size : out.val.length = 12+8*table.val.length) :
    ∃ r, bald_eh_frame_hdr.write false false par out hdr frames table count = ok (.Ok (),r) ∧
      ∀ at_, Holds r.val at_ (header frames.val hdr.val at_ (index rows)) := by
  have same := same_index rows table.val sorted apart full
  generalize index rows = idx at apart near same ⊢
  have len : table.val.length = idx.length := by simpa using congrArg List.length same
  have pair (i : Nat) (h : i < table.val.length) : table.val[i].1.val = (idx[i]'(by omega)).span.start ∧
      table.val[i].2.val = (idx[i]'(by omega)).fde := by
    have := List.getElem_of_eq same (i := i) (by simpa using h)
    simpa using this
  have value {x b : Nat} (h : ∃ v, Frames.relative x b = .ok v) : Frames.relative x b = .ok (offset x b) := by
    obtain ⟨v,h⟩ := h
    rw [h,relative_value h]
  obtain ⟨r,run,rlen,magic,isBack,isCount,words⟩ := FrameHeader.refers par out hdr frames table count size counted low
    (offset frames.val (hdr.val+4)) (value back)
    (fun i => if h : i < idx.length then offset idx[i].span.start hdr.val else 0)
    (fun i => if h : i < idx.length then offset idx[i].fde hdr.val else 0) (by
      intro i h
      obtain ⟨a,b⟩ := pair i h
      have := near _ (List.getElem_mem (by omega : i < idx.length))
      rw [a,b,dite_eq_left (by omega : i < idx.length),dite_eq_left (by omega : i < idx.length)]
      exact ⟨value this.1,value this.2⟩)
  refine ⟨r,run,fun at_ => ?_⟩
  refine .append (fun c hc => ?_) (table_holds hdr.val at_ r.val idx 0 fun k hk => ?_)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨by simp,by simp only; omega,by rw [Nat.sub_self]; exact magic⟩
    · exact ⟨by simp,by simp only; omega,by rw [Nat.add_sub_cancel_left]; exact isBack⟩
    · exact ⟨by simp,by simp only; omega,by rw [Nat.add_sub_cancel_left]; exact isCount.trans len⟩
  · have := words k (by omega)
    rw [dite_eq_left hk,dite_eq_left hk] at this
    rw [Nat.zero_add]
    exact ⟨by omega,this.1,this.2⟩

/-- **The unwind sections.** Take some CIEs with their live FDEs, whose ranges are not empty, and suppose the
reference encodes them at these addresses. Then Bald's header writer succeeds, and `.eh_frame` followed by
`.eh_frame_hdr` holds every cell of the reference: each CIE and FDE, the terminator and the sorted search table. -/
theorem image (par : bald_par.Par) (frames hdr : Std.U64) (file : Nat) (body : List Std.U8) (gs : List Group)
    (enc : Encoded) (encodes : encodeGroups frames.val file gs (some hdr.val) = .ok enc)
    (some_ : ∃ g ∈ gs, g.records ≠ []) (full : ∀ g ∈ gs, ∀ r ∈ g.records, 0 < r.span.size)
    (wrote : Groups frames.val 0 gs body)
    (room : frames.val+body.length+8 < 18446744073709551616) (short : body.length+4 < 4294967296)
    (low : hdr.val+4 < 2^64) (table : Slice (Std.U64 × Std.U64)) (count : Std.U32)
    (sorted : Sorted (groupRows frames.val 0 gs) table.val) (counted : count.val = table.val.length)
    (out : Slice Std.U8) (size : out.val.length = 12+8*table.val.length) :
    ∃ r, bald_eh_frame_hdr.write false false par out hdr frames table count = ok (.Ok (),r) ∧
      Holds (body ++ [0#u8,0#u8,0#u8,0#u8] ++ r.val) file enc.cells := by
  obtain ⟨cells,reach,apart,⟨back,toFrames⟩,near⟩ := encoded _ _ _ _ _ (rows_nonempty _ _ _ some_) encodes
  obtain ⟨st,held⟩ := groups_hold frames.val file gs 0 body wrote (by omega) (by omega) reach
  obtain ⟨r,run,head⟩ := header_holds par frames hdr (groupRows frames.val 0 gs).reverse apart (by
      intro r hr
      obtain ⟨g,hg,x,hx,is⟩ := group_row frames.val gs 0 r (List.mem_reverse.mp hr)
      rw [is]; exact full g hg x hx) ⟨back,toFrames⟩ near low table count
    ⟨sorted.1.trans ((List.reverse_perm _).symm.map _),sorted.2⟩ counted out size
  refine ⟨r,run,?_⟩
  have head := head (file+(body ++ [0#u8,0#u8,0#u8,0#u8]).length)
  have place : file+(body ++ [0#u8,0#u8,0#u8,0#u8]).length = file+(groupStop 0 gs+4) := by
    rw [st]; simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  rw [place] at head
  rw [cells]
  refine .append (.append ?_ ?_) ?_
  · have := Holds.within [] ([0#u8,0#u8,0#u8,0#u8] ++ r.val) (show Holds body (file+([] : List Std.U8).length) _ from held)
    simpa only [List.nil_append,List.append_assoc] using this
  · exact holds_cell body [0#u8,0#u8,0#u8,0#u8] r.val file _ 4 0 (by rw [st,Nat.zero_add]) rfl (by decide)
  · have := Holds.within (file := file) (body ++ [0#u8,0#u8,0#u8,0#u8]) [] (by rw [place]; exact head)
    simpa only [List.append_nil] using this

/-- One record of a section in any order. `origin` is where the CIE of an FDE is. -/
inductive Piece
  | cie (bytes : List Nat)
  | fde (cie : List Nat) (origin : Nat) (r : Live)

def Piece.size : Piece → Nat
  | .cie c => c.length
  | .fde _ _ r => 16+r.instructions.length

def Piece.cells (frames file off : Nat) : Piece → List Cell
  | .cie c => literalCells (file+off) c
  | .fde _ origin r => record frames file origin off r

/-- The records with their offsets, from `off` on. -/
def spots : Nat → List Piece → List (Nat × Piece)
  | _, [] => []
  | off, p :: ps => (off,p) :: spots (off+p.size) ps

def pieceCells (frames file : Nat) (ps : List (Nat × Piece)) : List Cell := ps.flatMap fun p => p.2.cells frames file p.1

def Piece.row (frames off : Nat) : Piece → Option Unwind.Row
  | .cie _ => none
  | .fde _ _ r => some ⟨r.span,frames+off⟩

def pieceRows (frames : Nat) (ps : List (Nat × Piece)) : List Unwind.Row := ps.filterMap fun p => p.2.row frames p.1

/-- The FDEs with the CIE that each belongs to. -/
def owned (ps : List Piece) : List (List Nat × Live) :=
  ps.filterMap fun | .cie _ => none | .fde c _ r => some (c,r)

/-- What `write_run` leaves of the records from `off` on. -/
def Placed (frames : Nat) : Nat → List Piece → List Std.U8 → Prop
  | _, [], out => out = []
  | off, p :: ps, out => ∃ a b, out = a ++ b ∧ Placed frames (off+p.size) ps b ∧
      match p with
      | .cie c => a.map (·.val) = c
      | .fde _ origin r => Wrote frames origin off r a

/-- Each FDE follows its CIE and reaches its code. -/
def Joined (frames : Nat) (ps : List (Nat × Piece)) : Prop := ∀ off c origin r, (off,Piece.fde c origin r) ∈ ps →
  (origin,Piece.cie c) ∈ ps ∧ origin ≤ off ∧ ∃ v, Frames.relative r.span.start (frames+off+8) = .ok v

theorem pieces_hold (frames file : Nat) : ∀ (ps : List Piece) (off : Nat) (out : List Std.U8), Placed frames off ps out →
    frames+off+out.length+8 < 18446744073709551616 → off+out.length+4 < 4294967296 →
    (∀ at_ c origin r, (at_,Piece.fde c origin r) ∈ spots off ps →
      origin ≤ at_ ∧ ∃ v, Frames.relative r.span.start (frames+at_+8) = .ok v) →
    Holds out (file+off) (pieceCells frames file (spots off ps))
  | [], off, out, _, _, _, _ => fun c hc => absurd hc (by simp [pieceCells,spots])
  | p :: ps, off, out, h, room, short, reach => by
    obtain ⟨a,b,rfl,rest,mine⟩ := h
    simp only [List.length_append] at room short
    have first : a.length = p.size ∧ Holds a (file+off) (p.cells frames file off) := by
      cases p with
      | cie c =>
        simp only at mine
        subst mine
        exact ⟨by simp [Piece.size],holds_literal a (file+off)⟩
      | fde c origin r =>
        obtain ⟨after,near⟩ := reach off c origin r (by simp [spots])
        exact record_holds frames file origin off r a mine after (by omega) (by omega) near
    have others := pieces_hold frames file ps _ b rest (by omega) (by omega) fun at_ c origin r h =>
      reach at_ c origin r (List.mem_cons_of_mem _ h)
    rw [spots,pieceCells,List.flatMap_cons]
    refine .append ?_ ?_
    · have := Holds.within (file := file+off) [] b first.2
      simpa using this
    · have := Holds.within (file := file+off) (out := b) a [] (by rw [first.1,Nat.add_assoc]; exact others)
      rw [List.append_nil] at this
      exact this

theorem owned_spans (frames : Nat) : ∀ (ps : List Piece) (off : Nat),
    (pieceRows frames (spots off ps)).map (·.span) = (owned ps).map (·.2.span)
  | [], _ => rfl
  | .cie c :: ps, off => by simpa [spots,pieceRows,owned,Piece.row] using owned_spans frames ps _
  | .fde c o r :: ps, off => by simpa [spots,pieceRows,owned,Piece.row] using owned_spans frames ps _

/-- The FDEs of the reference's groups with their CIEs. -/
def members (gs : List Group) : List (List Nat × Live) := gs.flatMap fun g => g.records.map fun r => (g.cie,r)

theorem rows_spans (frames : Nat) : ∀ (rs : List Live) (off : Nat), (rows frames off rs).map (·.span) = rs.map (·.span)
  | [], _ => rfl
  | r :: rs, off => by simpa [rows] using rows_spans frames rs _

theorem member_spans (frames : Nat) : ∀ (gs : List Group) (off : Nat),
    (groupRows frames off gs).map (·.span) = (members gs).map (·.2.span)
  | [], _ => rfl
  | g :: gs, off => by
    rw [groupRows]
    split
    · rename_i e
      rw [member_spans frames gs]
      simp [members,List.isEmpty_iff.mp e]
    · rw [List.map_append,rows_spans,member_spans frames gs]
      simp [members]

theorem index_sorted (rows : List Unwind.Row) : (index rows).Pairwise fun x y => x.span.start ≤ y.span.start := by
  have := List.pairwise_mergeSort (le := fun x y : Unwind.Row => decide (x.span.start ≤ y.span.start))
    (fun a b c x y => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) rows
  exact this.imp fun h => by simpa using h

/-- **The unwind sections in any order.** Bald keeps the order of the inputs, and an FDE may come long after
its CIE. If its records hold the FDEs that the reference encodes, each with the same CIE, then every CIE and
FDE is as the reference writes it for that place, and the search table lists the same ranges in the same order. -/
theorem image_in_any_order (par : bald_par.Par) (frames hdr : Std.U64) (file refBase refFile refHdr : Nat) (body : List Std.U8)
    (gs : List Group) (enc : Encoded) (encodes : encodeGroups refBase refFile gs (some refHdr) = .ok enc)
    (some_ : ∃ g ∈ gs, g.records ≠ []) (full : ∀ g ∈ gs, ∀ r ∈ g.records, 0 < r.span.size)
    (ps : List Piece) (same : (owned ps).Perm (members gs)) (joined : Joined frames.val (spots 0 ps))
    (wrote : Placed frames.val 0 ps body)
    (room : frames.val+body.length+8 < 18446744073709551616) (short : body.length+4 < 4294967296)
    (back : ∃ v, Frames.relative frames.val (hdr.val+4) = .ok v)
    (near : ∀ r ∈ pieceRows frames.val (spots 0 ps),
      (∃ v, Frames.relative r.span.start hdr.val = .ok v) ∧ ∃ v, Frames.relative r.fde hdr.val = .ok v)
    (low : hdr.val+4 < 2^64) (table : Slice (Std.U64 × Std.U64)) (count : Std.U32)
    (sorted : Sorted (pieceRows frames.val (spots 0 ps)) table.val) (counted : count.val = table.val.length)
    (out : Slice Std.U8) (size : out.val.length = 12+8*table.val.length) :
    ∃ r, bald_eh_frame_hdr.write false false par out hdr frames table count = ok (.Ok (),r) ∧
      Holds (body ++ [0#u8,0#u8,0#u8,0#u8] ++ r.val) file (pieceCells frames.val file (spots 0 ps) ++
        [⟨file+body.length,4,0⟩] ++ header frames.val hdr.val (file+(body.length+4)) (index (pieceRows frames.val (spots 0 ps)))) ∧
      (index (pieceRows frames.val (spots 0 ps))).map (·.span) = (index (groupRows refBase 0 gs).reverse).map (·.span) := by
  obtain ⟨_,_,apart,_,_⟩ := encoded _ _ _ _ _ (rows_nonempty _ _ _ some_) encodes
  have kept (rows : List Unwind.Row) : (index rows).Perm rows := List.mergeSort_perm ..
  have fullRef : ∀ r ∈ index (groupRows refBase 0 gs).reverse, 0 < r.span.size := by
    intro r hr
    obtain ⟨g,hg,x,hx,is⟩ := group_row refBase gs 0 r (List.mem_reverse.mp ((kept _).mem_iff.mp hr))
    rw [is]; exact full g hg x hx
  have spans : (index (pieceRows frames.val (spots 0 ps))).map (·.span) = (index (groupRows refBase 0 gs).reverse).map (·.span) := by
    refine same_order Span.start ?_ (List.pairwise_map.mpr (index_sorted _)) (List.pairwise_map.mpr ?_)
    · refine ((kept _).map _).trans (.trans ?_ (((kept _).trans (List.reverse_perm _)).map _).symm)
      rw [owned_spans,member_spans]
      exact same.map _
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
      have := List.pairwise_iff_getElem.mp apart i j hi hj lt
      have := fullRef _ (List.getElem_mem hi)
      unfold Before at *
      omega
  have apart' : (index (pieceRows frames.val (spots 0 ps))).Pairwise Before := by
    have (l : List Unwind.Row) : l.Pairwise Before ↔ (l.map (·.span)).Pairwise fun x y => x.start+x.size ≤ y.start := by
      rw [List.pairwise_map]; rfl
    rw [this,spans,← this]; exact apart
  obtain ⟨r,run,head⟩ := header_holds par frames hdr _ apart' (by
      intro r hr
      have : r.span ∈ (index (groupRows refBase 0 gs).reverse).map (·.span) := by
        rw [← spans]; exact List.mem_map_of_mem ((kept _).mem_iff.mpr hr)
      obtain ⟨x,hx,is⟩ := List.mem_map.mp this
      rw [← is]; exact fullRef x hx) back (fun r hr => near r ((kept _).mem_iff.mp hr)) low table count sorted counted out size
  have held := pieces_hold frames.val file ps 0 body wrote (by omega) (by omega) fun at_ c origin r h => (joined at_ c origin r h).2
  refine ⟨r,run,.append (.append ?_ ?_) ?_,spans⟩
  · have := Holds.within [] ([0#u8,0#u8,0#u8,0#u8] ++ r.val) (show Holds body (file+([] : List Std.U8).length) _ from held)
    simpa only [List.nil_append,List.append_assoc] using this
  · exact holds_cell body [0#u8,0#u8,0#u8,0#u8] r.val file _ 4 0 rfl rfl (by decide)
  · have := Holds.within (file := file) (body ++ [0#u8,0#u8,0#u8,0#u8]) [] (head _)
    simpa only [List.append_nil,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using this

/-- What a kept record stands for, given the bytes of each CIE and the meaning of each FDE. -/
def pieceOf (fs : List Frag) (bytes : Frag → List Nat) (live : Frag → Live) (f : Frag) : Piece :=
  match f.kind with
  | .Cie _ => .cie (bytes f)
  | .Fde c _ => match fs[c.val]? with
    | some g => .fde (bytes g) g.out_off.val (live f)
    | none => .cie (bytes f)

theorem spots_tight (piece : Frag → Piece) : ∀ (fs : List Frag) (at_ stop : Nat), FrameCollect.Tight at_ fs stop →
    (∀ f ∈ fs, (piece f).size = f.len.val) → spots at_ (fs.map piece) = fs.map fun f => (f.out_off.val,piece f)
  | [], _, _, _, _ => rfl
  | f :: fs, at_, stop, h, sizes => by
    rw [List.map_cons,spots,List.map_cons,h.1,sizes f (by simp),
      spots_tight piece fs _ stop h.2 fun g hg => sizes g (List.mem_cons_of_mem _ hg)]

/-- The collector's records are at the offsets and have the CIEs that `image_in_any_order` asks for. -/
theorem collected (p : bald_eh_frame_collect.Placed) (kept : FrameCollect.Kept p) (bytes : Frag → List Nat) (live : Frag → Live)
    (sizes : ∀ f ∈ p.frags.val, match f.kind with
      | .Cie _ => (bytes f).length = f.len.val
      | .Fde _ _ => 16+(live f).instructions.length = f.len.val)
    (frames : Nat) (reach : ∀ f ∈ p.frags.val, ∀ c e, f.kind = .Fde c e →
      ∃ v, Frames.relative (live f).span.start (frames+f.out_off.val+8) = .ok v) :
    let ps := p.frags.val.map (pieceOf p.frags.val bytes live)
    spots 0 ps = p.frags.val.map (fun f => (f.out_off.val,pieceOf p.frags.val bytes live f)) ∧ Joined frames (spots 0 ps) := by
  intro ps
  have at_ := spots_tight (pieceOf p.frags.val bytes live) p.frags.val 0 _ kept.tight (by
    intro f hf
    have size := sizes f hf
    obtain ⟨i,hi,is⟩ := List.getElem_of_mem hf
    unfold pieceOf
    cases k : f.kind with
    | Cie r => rw [k] at size; exact size
    | Fde c e =>
      rw [k] at size
      obtain ⟨_,g,found,_⟩ := kept.owners i f c e (by rw [← is]; exact List.getElem?_eq_getElem hi) k
      simp only [found]
      exact size)
  refine ⟨at_,?_⟩
  intro off c origin r h
  rw [at_] at h ⊢
  obtain ⟨f,hf,is⟩ := List.mem_map.mp h
  obtain ⟨i,hi,here⟩ := List.getElem_of_mem hf
  have here : p.frags.val[i]? = some f := by rw [← here]; exact List.getElem?_eq_getElem hi
  simp only [Prod.mk.injEq] at is
  obtain ⟨rfl,is⟩ := is
  unfold pieceOf at is
  cases k : f.kind with
  | Cie r => rw [k] at is; cases is
  | Fde id e =>
    obtain ⟨before,g,found,x,isCie⟩ := kept.owners i f id e here k
    simp only [k,found,Piece.fde.injEq] at is
    obtain ⟨rfl,rfl,rfl⟩ := is
    refine ⟨List.mem_map.mpr ⟨g,List.mem_of_getElem? found,by simp only [pieceOf,isCie]⟩,?_,reach f hf id e k⟩
    rw [kept.tight.offset id.val g found,kept.tight.offset i f here]
    obtain ⟨rest,more⟩ := (List.take_prefix_take_left (l := p.frags.val) (Nat.le_of_lt before)).map (·.len.val)
    rw [← more,List.sum_append]
    omega

#print axioms record_holds
#print axioms image
#print axioms image_in_any_order
#print axioms collected
end FrameImage
