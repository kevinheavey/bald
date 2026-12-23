import MachoSegmentWords
import MachoLinkWriteCommand

/-! A segment's load command and the records of its sections. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoOctets (octets)
open MachoWriteAt
open MachoSegmentWords
open bald_macho_commands
namespace MachoSegmentCommand
set_option linter.unusedSimpArgs false

theorem wordI (x : Std.I32) : octets (Array.to_slice (core.num.I32.to_le_bytes x)).val = le 4 x.bv.toNat := by
  have is : (Array.to_slice (core.num.I32.to_le_bytes x)).val = x.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp [Array.to_slice,core.num.I32.to_le_bytes]
  rw [is,octets,List.map_map]; exact MachoOctets.little 4 x.bv rfl

/-- The size of the command and its records. -/
def size (a : bald_macho_core.Arch) (sections : Nat) : Nat := if wide a then 72+80*sections else 56+68*sections

/-- The command up to its first record. -/
def head (a : bald_macho_core.Arch) (label : List UInt8) (s : bald_macho_types.SegmentCommand64) : List UInt8 :=
  le 4 (if wide a then 0x19 else 1) ++ le 4 (size a s.nsects.val) ++ label ++ word a s.vmaddr.val ++ word a s.vmsize.val ++ word a s.fileoff.val ++
    word a s.filesize.val ++ le 4 s.maxprot.bv.toNat ++ le 4 s.initprot.bv.toNat ++ le 4 s.nsects.val ++ le 4 s.flags.val

/-- Whether the numbers fit the architecture's word. -/
def HeadFits (a : bald_macho_core.Arch) (s : bald_macho_types.SegmentCommand64) : Prop :=
  s.vmaddr.val < 256^unit a ∧ s.vmsize.val < 256^unit a ∧ s.fileoff.val < 256^unit a ∧ s.filesize.val < 256^unit a

theorem size_exact (a : bald_macho_core.Arch) (n : Std.U32) (small : 72+80*n.val < 2^32) : ∃ r, bald_macho_core.Arch.segment_command_size a n = ok r ∧
    r.val = size a n.val := by
  unfold bald_macho_core.Arch.segment_command_size size
  rw [is_wide]
  simp only [bind_ok]
  cases wide a with
  | true =>
    obtain ⟨x,mul,wmul,x_⟩ := Straight.times32 80#u32 n (by change 80*_ ≤ _; scalar_tac)
    have x_ : x.val = 80*n.val := x_
    obtain ⟨y,add,wadd,y_⟩ := Straight.plus32 72#u32 x (by change 72+_ ≤ _; scalar_tac)
    have y_ : y.val = 72+x.val := y_
    exact ⟨y,by simp only [ite_true,mul,wmul,add,wadd,lift,bind_ok],by simp only [ite_true]; omega⟩
  | false =>
    obtain ⟨x,mul,wmul,x_⟩ := Straight.times32 68#u32 n (by change 68*_ ≤ _; scalar_tac)
    have x_ : x.val = 68*n.val := x_
    obtain ⟨y,add,wadd,y_⟩ := Straight.plus32 56#u32 x (by change 56+_ ≤ _; scalar_tac)
    have y_ : y.val = 56+x.val := y_
    exact ⟨y,by simp only [Bool.false_eq_true,ite_false,mul,wmul,add,wadd,lift,bind_ok],by simp only [Bool.false_eq_true,ite_false]; omega⟩

/-- Handing an error on. -/
private theorem handed (e : Refused) (out : Slice Std.U8) (off : Std.Usize) : (do
    let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame Refused) (.Err e)
    ok (r,out,off)) = ok (.Err e,out,off) :=
  Straight.pass (x := (.Err e : core.result.Result Unit Refused)) (Straight.pass (x := e) rfl _) _

theorem head_exact {out : Slice Std.U8} {off : Std.Usize} {pre tail : List UInt8} {n : Nat} (at_ : Room out off pre n tail) (a : bald_macho_core.Arch)
    (s : bald_macho_types.SegmentCommand64) (room : 40+4*unit a ≤ n) (small : 72+80*s.nsects.val < 2^32) :
    ∃ r out' off', put_segment out off a s = ok (r,out',off') ∧
      ((HeadFits a s ∧ r = .Ok () ∧ Room out' off' (pre ++ head a (octets (Array.to_slice s.segname).val) s) (n-(40+4*unit a)) tail) ∨
        (¬ HeadFits a s ∧ ∃ e, r = .Err e)) := by
  unfold put_segment
  rw [is_wide]
  obtain ⟨code,pick,code_⟩ : ∃ c : Std.U32, (if wide a then ok bald_macho_types.LC_SEGMENT_64 else ok bald_macho_types.LC_SEGMENT) = ok c ∧
      c.val = if wide a then 0x19 else 1 := by
    cases wide a
    · exact ⟨_,rfl,by simp [bald_macho_types.LC_SEGMENT]⟩
    · exact ⟨_,rfl,by simp [bald_macho_types.LC_SEGMENT_64]⟩
  obtain ⟨z,sized,z_⟩ := size_exact a s.nsects small
  obtain ⟨o1,f1,w1,at_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes code)) (word32 code) (by simp) (by omega : 4 ≤ n)
  obtain ⟨o2,f2,w2,at_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes z)) (word32 z) (by simp) (by omega : 4 ≤ _)
  obtain ⟨o3,f3,w3,at_⟩ := put_room at_ (Array.to_slice s.segname) rfl (by simp) (by omega : 16 ≤ _)
  simp only [bind_ok,pick,lift,w1,sized,w2,w3,uncurry]
  obtain ⟨r4,o4,f4,w4,⟨fit1,rfl,at_⟩ | ⟨no,e,rfl⟩⟩ := word_room at_ a s.vmaddr (toStr "segment address") (by omega)
  swap
  · simp only [w4,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_,_,_,handed e _ _,.inr ⟨fun h => no h.1,_,rfl⟩⟩
  obtain ⟨r5,o5,f5,w5,⟨fit2,rfl,at_⟩ | ⟨no,e,rfl⟩⟩ := word_room at_ a s.vmsize (toStr "segment size") (by omega)
  swap
  · simp only [w4,w5,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_,_,_,handed e _ _,.inr ⟨fun h => no h.2.1,_,rfl⟩⟩
  obtain ⟨r6,o6,f6,w6,⟨fit3,rfl,at_⟩ | ⟨no,e,rfl⟩⟩ := word_room at_ a s.fileoff (toStr "segment file offset") (by omega)
  swap
  · simp only [w4,w5,w6,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_,_,_,handed e _ _,.inr ⟨fun h => no h.2.2.1,_,rfl⟩⟩
  obtain ⟨r7,o7,f7,w7,⟨fit4,rfl,at_⟩ | ⟨no,e,rfl⟩⟩ := word_room at_ a s.filesize (toStr "segment file size") (by omega)
  swap
  · simp only [w4,w5,w6,w7,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_,_,_,handed e _ _,.inr ⟨fun h => no h.2.2.2,_,rfl⟩⟩
  obtain ⟨o8,f8,w8,at_⟩ := put_room at_ (Array.to_slice (core.num.I32.to_le_bytes s.maxprot)) (wordI _) (by simp) (by omega : 4 ≤ _)
  obtain ⟨o9,f9,w9,at_⟩ := put_room at_ (Array.to_slice (core.num.I32.to_le_bytes s.initprot)) (wordI _) (by simp) (by omega : 4 ≤ _)
  obtain ⟨o10,f10,w10,at_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes s.nsects)) (word32 _) (by simp) (by omega : 4 ≤ _)
  obtain ⟨o11,f11,w11,at_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes s.flags)) (word32 _) (by simp) (by omega : 4 ≤ _)
  refine ⟨.Ok (),o11,f11,?_,.inl ⟨⟨fit1,fit2,fit3,fit4⟩,rfl,?_⟩⟩
  · simp only [w4,w5,w6,w7,w8,w9,w10,w11,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · have left : n-4-4-16-unit a-unit a-unit a-unit a-4-4-4-4 = n-(40+4*unit a) := by omega
    rw [left,code_,z_] at at_
    simpa only [head,List.append_assoc] using at_

theorem wide_unit (a : bald_macho_core.Arch) : unit a = if wide a then 8 else 4 := rfl

/-- The size of a section's record. -/
def rowSize (a : bald_macho_core.Arch) : Nat := if wide a then 80 else 68

/-- A section's record. Its size leaves out the private tail, and a section without bytes in the file has no offset. -/
def row (a : bald_macho_core.Arch) (label segment : List UInt8) (s : bald_macho_core.OutSec) : List UInt8 :=
  label ++ segment ++ word a s.addr.val ++ word a (s.extent.size.val-s.extent.private_tail.val) ++ le 4 (if s.zerofill then 0 else s.offset.val) ++
    le 4 s.align_pow2.val ++ List.replicate 8 0 ++ le 4 s.flags.val ++ le 4 s.reserved1.val ++ le 4 s.reserved2.val ++
    (if wide a then List.replicate 4 0 else [])

def RowFits (a : bald_macho_core.Arch) (s : bald_macho_core.OutSec) : Prop :=
  s.addr.val < 256^unit a ∧ s.extent.size.val-s.extent.private_tail.val < 256^unit a

/-- The bytes of a section's names in their fields. -/
def Named (s : bald_macho_core.OutSec) (label segment : List UInt8) : Prop := ∃ x y a b,
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s.sectname = ok x ∧ alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s.segname = ok y ∧
  bald_macho_types.to_name16 x = ok a ∧ bald_macho_types.to_name16 y = ok b ∧ octets (Array.to_slice a).val = label ∧ octets (Array.to_slice b).val = segment

theorem row_exact {out : Slice Std.U8} {off : Std.Usize} {pre tail label segment : List UInt8} {n : Nat} (at_ : Room out off pre n tail)
    (a : bald_macho_core.Arch) (s : bald_macho_core.OutSec) (room : rowSize a ≤ n) (named : Named s label segment)
    (visible : s.extent.private_tail.val ≤ s.extent.size.val) : ∃ r out' off', put_section out off a s = ok (r,out',off') ∧
      ((RowFits a s ∧ r = .Ok () ∧ Room out' off' (pre ++ row a label segment s) (n-rowSize a) tail) ∨ (¬ RowFits a s ∧ ∃ e, r = .Err e)) := by
  obtain ⟨x,y,la,lb,d1,d2,n1,n2,rfl,rfl⟩ := named
  have shape : rowSize a = 32+2*unit a+28+(if wide a then 4 else 0) := by unfold rowSize unit; split <;> rfl
  obtain ⟨v,sub,wsub,v_⟩ := Straight.minus64 s.extent.size s.extent.private_tail visible
  have shown : bald_macho_core.SectionExtent.visible s.extent = ok v := by simp only [bald_macho_core.SectionExtent.visible,sub,wsub,lift]
  obtain ⟨z,pick,z_⟩ : ∃ z : Std.U32, (if s.zerofill then ok 0#u32 else ok s.offset) = ok z ∧ z.val = if s.zerofill then 0 else s.offset.val := by
    cases s.zerofill
    · exact ⟨_,rfl,rfl⟩
    · exact ⟨_,rfl,rfl⟩
  have none8 : octets (Array.to_slice (Array.repeat 8#usize 0#u8)).val = List.replicate 8 0 := by
    have : (Array.to_slice (Array.repeat 8#usize 0#u8)).val = List.replicate 8 0#u8 := by simp [Array.to_slice,Array.repeat]
    rw [this,octets,List.map_replicate]; rfl
  have none4 : octets (Array.to_slice (Array.repeat 4#usize 0#u8)).val = List.replicate 4 0 := by
    have : (Array.to_slice (Array.repeat 4#usize 0#u8)).val = List.replicate 4 0#u8 := by simp [Array.to_slice,Array.repeat]
    rw [this,octets,List.map_replicate]; rfl
  unfold put_section
  obtain ⟨o1,f1,w1,at_⟩ := put_room at_ (Array.to_slice la) rfl (by simp) (by omega : 16 ≤ n)
  obtain ⟨o2,f2,w2,at_⟩ := put_room at_ (Array.to_slice lb) rfl (by simp) (by omega : 16 ≤ _)
  simp only [d1,d2,n1,n2,bind_ok,lift,w1,w2,uncurry]
  obtain ⟨r3,o3,f3,w3,⟨fit1,rfl,at_⟩ | ⟨no,e,rfl⟩⟩ := word_room at_ a s.addr (toStr "section address") (by omega)
  swap
  · simp only [w3,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_,_,_,handed e _ _,.inr ⟨fun h => no h.1,_,rfl⟩⟩
  obtain ⟨r4,o4,f4,w4,⟨fit2,rfl,at_⟩ | ⟨no,e,rfl⟩⟩ := word_room at_ a v (toStr "section size") (by omega)
  swap
  · simp only [w3,w4,shown,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_,_,_,handed e _ _,.inr ⟨fun h => no (by rw [v_]; exact h.2),_,rfl⟩⟩
  obtain ⟨o5,f5,w5,at_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes z)) (word32 _) (by simp) (by omega : 4 ≤ _)
  obtain ⟨o6,f6,w6,at_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes s.align_pow2)) (word32 _) (by simp) (by omega : 4 ≤ _)
  obtain ⟨o7,f7,w7,at_⟩ := put_room at_ (Array.to_slice (Array.repeat 8#usize 0#u8)) none8 (by simp) (by omega : 8 ≤ _)
  obtain ⟨o8,f8,w8,at_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes s.flags)) (word32 _) (by simp) (by omega : 4 ≤ _)
  obtain ⟨o9,f9,w9,at_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes s.reserved1)) (word32 _) (by simp) (by omega : 4 ≤ _)
  obtain ⟨o10,f10,w10,at_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes s.reserved2)) (word32 _) (by simp) (by omega : 4 ≤ _)
  have fits : RowFits a s := ⟨fit1,by rw [← v_]; exact fit2⟩
  rw [z_,v_] at at_
  cases w : wide a with
  | true =>
    rw [w] at shape
    simp only [ite_true] at shape
    obtain ⟨o11,f11,w11,at_⟩ := put_room at_ (Array.to_slice (Array.repeat 4#usize 0#u8)) none4 (by simp) (by omega : 4 ≤ _)
    refine ⟨.Ok (),o11,f11,?_,.inl ⟨fits,rfl,?_⟩⟩
    · simp only [w3,w4,shown,pick,w5,w6,w7,w8,w9,w10,w11,is_wide,w,ite_true,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · have left : n-16-16-unit a-unit a-4-4-8-4-4-4-4 = n-rowSize a := by omega
      rw [left] at at_
      simpa only [row,w,ite_true,List.append_assoc] using at_
  | false =>
    rw [w] at shape
    simp only [Bool.false_eq_true,ite_false] at shape
    refine ⟨.Ok (),o10,f10,?_,.inl ⟨fits,rfl,?_⟩⟩
    · simp only [w3,w4,shown,pick,w5,w6,w7,w8,w9,w10,is_wide,w,Bool.false_eq_true,ite_false,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · have left : n-16-16-unit a-unit a-4-4-8-4-4-4 = n-rowSize a := by omega
      rw [left] at at_
      simpa only [row,w,Bool.false_eq_true,ite_false,List.append_nil,List.append_assoc] using at_

/-- A section with the bytes of its names. -/
abbrev Row := bald_macho_core.OutSec × List UInt8 × List UInt8

def rows (a : bald_macho_core.Arch) (l : List Row) : List UInt8 := l.flatMap fun t => row a t.2.1 t.2.2 t.1

/-- The sections that a segment lists, by their places among all sections. -/
def Listed (sections : List bald_macho_core.OutSec) (members : List Std.U32) (l : List Row) : Prop :=
  List.Forall₂ (fun m t => sections[m.val]? = some t.1 ∧ Named t.1 t.2.1 t.2.2 ∧ t.1.extent.private_tail.val ≤ t.1.extent.size.val) members l

private theorem rows_run (sections : Slice bald_macho_core.OutSec) (a : bald_macho_core.Arch) (members : Slice Std.U32) (tail : List UInt8) :
    ∀ (l : List Row) (k : Std.Usize) (out : Slice Std.U8) (off : Std.Usize) (pre : List UInt8) (n : Nat), Listed sections.val (members.val.drop k.val) l →
      rowSize a*l.length ≤ n → Room out off pre n tail → ∃ r out' off', put_segment_with_sects_loop out off sections a members k = ok (r,out',off') ∧
        (((∀ t ∈ l, RowFits a t.1) ∧ r = .Ok () ∧ Room out' off' (pre ++ rows a l) (n-rowSize a*l.length) tail) ∨
          (¬ (∀ t ∈ l, RowFits a t.1) ∧ ∃ e, r = .Err e)) := by
  have len : (Slice.len members).val = members.val.length := by simp
  have top : members.val.length ≤ Std.Usize.max := members.property
  intro l
  induction l with
  | nil =>
    intro k out off pre n listed _ at_
    have past : members.val.length ≤ k.val := List.drop_eq_nil_iff.mp (List.forall₂_nil_right_iff.mp listed)
    refine ⟨.Ok (),out,off,?_,.inl ⟨by simp,rfl,by simpa [rows] using at_⟩⟩
    unfold put_segment_with_sects_loop
    rw [loop.eq_def]
    simp only [put_segment_with_sects_loop.body,show ¬ k < Slice.len members from by change ¬ k.val < (Slice.len members).val; omega,ite_false,bind_ok]
  | cons t l ih =>
    intro k out off pre n listed room at_
    obtain ⟨m,ms,⟨found,named,visible⟩,rest,cut⟩ := List.forall₂_cons_right_iff.mp listed
    have h : k.val < members.val.length := by
      by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at cut; simp at cut
    rw [List.drop_eq_getElem_cons h] at cut
    obtain ⟨m_,ms_⟩ := List.cons.inj cut
    have inside : k < Slice.len members := by change k.val < (Slice.len members).val; omega
    obtain ⟨x,get,x_⟩ := Straight.result (Slice.index_usize_spec members k h)
    have x_ : x = m := x_.trans m_
    subst x_
    obtain ⟨j,add,wadd,j_⟩ := Straight.plusSize k 1#usize (by change _+1 ≤ _; omega)
    have j_ : j.val = k.val+1 := j_
    have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_macho_core.OutSec) sections (UScalar.cast .Usize x) = ok (some t.1) := by
      simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,found]
    have grow : rowSize a*(t :: l).length = rowSize a + rowSize a*l.length := by rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    rw [grow] at room ⊢
    obtain ⟨r1,o1,f1,w1,⟨fit,rfl,at1⟩ | ⟨no,e,rfl⟩⟩ := row_exact at_ a t.1 (by omega) named visible
    swap
    · refine ⟨.Err e,o1,f1,?_,.inr ⟨fun h => no (h t (List.mem_cons_self ..)),_,rfl⟩⟩
      unfold put_segment_with_sects_loop
      rw [loop.eq_def]
      have body : put_segment_with_sects_loop.body sections a members out off k = ok (.done (.Err e,o1,f1)) := by
        simp only [put_segment_with_sects_loop.body,inside,ite_true,get,bind_ok,bald_macho_ids.OutputSectionId.index,look,core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch,w1,uncurry]
        exact Straight.pass (x := (.Err e : core.result.Result Unit Refused)) (Straight.pass (x := e) rfl _) _
      exact (Straight.pass body _).trans rfl
    · obtain ⟨r,o2,f2,go,done_⟩ := ih j o1 f1 _ _ (by rw [j_,ms_]; exact rest) (by omega) at1
      refine ⟨r,o2,f2,?_,?_⟩
      · have body : put_segment_with_sects_loop.body sections a members out off k = ok (.cont (o1,f1,j)) := by
          simp only [put_segment_with_sects_loop.body,inside,ite_true,get,bind_ok,bald_macho_ids.OutputSectionId.index,look,core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch,w1,uncurry,add,wadd,lift]
        unfold put_segment_with_sects_loop at go ⊢
        rw [loop.eq_def]
        exact (Straight.pass body _).trans go
      · rcases done_ with ⟨fits,rfl,at2⟩ | ⟨no,e,rfl⟩
        · refine .inl ⟨?_,rfl,?_⟩
          · intro q m
            rcases List.mem_cons.mp m with rfl | m
            · exact fit
            · exact fits q m
          · rw [show n-rowSize a-rowSize a*l.length = n-(rowSize a+rowSize a*l.length) by omega] at at2
            simpa [rows,List.append_assoc] using at2
        · exact .inr ⟨fun h => no fun q m => h q (List.mem_cons_of_mem _ m),_,rfl⟩

/-- The numbers of the command that `put_segment_with_sects` writes. -/
def numbers (s : SegmentInputs) (label : Array Std.U8 16#usize) (size count : Std.U32) : bald_macho_types.SegmentCommand64 :=
  ⟨bald_macho_types.LC_SEGMENT_64,size,label,s.vmaddr,s.vmsize,s.fileoff,s.filesize,s.maxprot,s.initprot,count,s.flags⟩

/-- The command with the records of the listed sections. -/
def command (a : bald_macho_core.Arch) (label : List UInt8) (s : SegmentInputs) (l : List Row) : List UInt8 :=
  le 4 (if wide a then 0x19 else 1) ++ le 4 (size a l.length) ++ label ++ word a s.vmaddr.val ++ word a s.vmsize.val ++ word a s.fileoff.val ++
    word a s.filesize.val ++ le 4 s.maxprot.bv.toNat ++ le 4 s.initprot.bv.toNat ++ le 4 l.length ++ le 4 s.flags.val ++ rows a l

def Fits (a : bald_macho_core.Arch) (s : SegmentInputs) (l : List Row) : Prop :=
  s.vmaddr.val < 256^unit a ∧ s.vmsize.val < 256^unit a ∧ s.fileoff.val < 256^unit a ∧ s.filesize.val < 256^unit a ∧ ∀ t ∈ l, RowFits a t.1

/-- The command goes at the cursor and nothing else changes, or a number that needs a longer word is refused. -/
theorem segment_exact {out : Slice Std.U8} {off : Std.Usize} {pre tail : List UInt8} (sections : Slice bald_macho_core.OutSec) (a : bald_macho_core.Arch)
    (s : SegmentInputs) {l : List Row} {label : Array Std.U8 16#usize} (named : bald_macho_types.to_name16 s.name = ok label)
    (listed : Listed sections.val s.members.val l) (few : 72+80*l.length < 2^32) (at_ : Room out off pre (size a l.length) tail) :
    ∃ r out' off', put_segment_with_sects out off sections a s = ok (r,out',off') ∧
      ((Fits a s l ∧ r = .Ok () ∧ At out' off' (pre ++ command a (octets (Array.to_slice label).val) s l) tail) ∨ (¬ Fits a s l ∧ ∃ e, r = .Err e)) := by
  have count : s.members.val.length = l.length := listed.length_eq
  have len : (Slice.len s.members).val = l.length := by simp [count]
  have parts : size a l.length = 40+4*unit a + rowSize a*l.length := by unfold size unit rowSize; split <;> omega
  have most : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 4294967295 := by simp [core.num.U32.MAX]; rfl
  obtain ⟨p,sub,wsub,p_⟩ := Straight.minusSize (UScalar.cast .Usize core.num.U32.MAX) 72#usize (by rw [most]; decide)
  have p_ : p.val = 4294967223 := by rw [p_,most]; rfl
  obtain ⟨q,div,q_⟩ := Straight.result (Std.Usize.div_spec p (y := 80#usize) (by decide))
  have q_ : q.val = p.val/80 := q_
  have under : ¬ Slice.len s.members > q := by change ¬ q.val < (Slice.len s.members).val; omega
  have cast_ : (UScalar.cast .U32 (Slice.len s.members) : Std.U32).val = l.length := by
    rw [UScalar.cast_val_eq,len]; exact Nat.mod_eq_of_lt (by change _ < 2^32; omega)
  obtain ⟨x,mul,wmul,x_⟩ := Straight.times32 80#u32 (UScalar.cast .U32 (Slice.len s.members)) (by rw [cast_]; change 80*_ ≤ _; scalar_tac)
  have x_ : x.val = 80*l.length := by rw [x_,cast_]; rfl
  obtain ⟨y,add,wadd,y_⟩ := Straight.plus32 72#u32 x (by rw [x_]; change 72+_ ≤ _; scalar_tac)
  rw [parts] at at_
  let c := numbers s label y (UScalar.cast .U32 (Slice.len s.members))
  obtain ⟨r1,o1,f1,w1,h1⟩ := head_exact at_ a c (by omega) (by change 72+80*(UScalar.cast .U32 (Slice.len s.members) : Std.U32).val < 2^32; rw [cast_]; exact few)
  have front : put_segment_with_sects out off sections a s = (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | .Continue _ => put_segment_with_sects_loop o1 f1 sections a s.members 0#usize
      | .Break residual => do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame Refused) residual
        ok (r,o1,f1)) := by
    have w1 : put_segment out off a ⟨bald_macho_types.LC_SEGMENT_64,y,label,s.vmaddr,s.vmsize,s.fileoff,s.filesize,s.maxprot,s.initprot,
      UScalar.cast .U32 (Slice.len s.members),s.flags⟩ = ok (r1,o1,f1) := w1
    simp only [put_segment_with_sects,lift,bind_ok,sub,wsub,div,under,ite_false,mul,wmul,add,wadd,named,w1,uncurry]
    rfl
  rw [front]
  rcases h1 with ⟨⟨a1,a2,a3,a4⟩,rfl,at1⟩ | ⟨no,e,rfl⟩
  swap
  · exact ⟨.Err e,o1,f1,(Straight.pass rfl _).trans (handed e o1 f1),.inr ⟨fun h => no ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,_,rfl⟩⟩
  rw [Nat.add_sub_cancel_left] at at1
  obtain ⟨r,o2,f2,go,h2⟩ := rows_run sections a s.members tail l 0#usize o1 f1 _ _ (by simpa using listed) (Nat.le_refl _) at1
  refine ⟨r,o2,f2,(Straight.pass rfl _).trans go,?_⟩
  rcases h2 with ⟨fits,rfl,mid,none_,at2⟩ | ⟨no,e,rfl⟩
  · refine .inl ⟨⟨a1,a2,a3,a4,fits⟩,rfl,?_⟩
    rw [Nat.sub_self] at none_
    obtain rfl := List.eq_nil_of_length_eq_zero none_
    have headed : head a (octets (Array.to_slice label).val) c ++ rows a l = command a (octets (Array.to_slice label).val) s l := by
      rw [head,command]
      change le 4 _ ++ le 4 (size a (UScalar.cast .U32 (Slice.len s.members) : Std.U32).val) ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++
        le 4 (UScalar.cast .U32 (Slice.len s.members) : Std.U32).val ++ _ ++ _ = _
      rw [cast_]
      rfl
    change At o2 f2 (pre ++ head a (octets (Array.to_slice label).val) c ++ rows a l) ([] ++ tail) at at2
    rw [List.append_assoc,headed] at at2
    exact at2
  · exact .inr ⟨fun h => no h.2.2.2.2,_,rfl⟩

/-- The reference's record of a section, for the same numbers. -/
def Same (t : Row) (r : MachoLink.Write.SectionRecord) : Prop := MachoLink.Write.fixedName r.name = .ok t.2.1 ∧ MachoLink.Write.fixedName r.segment = .ok t.2.2 ∧
  r.address = t.1.addr.val ∧ r.size = t.1.extent.size.val-t.1.extent.private_tail.val ∧ r.offset = (if t.1.zerofill then 0 else t.1.offset.val) ∧
  r.align = t.1.align_pow2.val ∧ r.flags = t.1.flags.val ∧ r.reserved1 = t.1.reserved1.val ∧ r.reserved2 = t.1.reserved2.val

theorem row_reference (a : bald_macho_core.Arch) (w : wide a = true) {t : Row} {r : MachoLink.Write.SectionRecord} (same : Same t r) :
    MachoLink.Tables.record [(8,r.address),(8,r.size),(4,r.offset),(4,r.align),(4,0),(4,0),(4,r.flags),(4,r.reserved1),(4,r.reserved2),(4,0)] =
      .ok (fields [(8,r.address),(8,r.size),(4,r.offset),(4,r.align),(4,0),(4,0),(4,r.flags),(4,r.reserved1),(4,r.reserved2),(4,0)]) ∧
    t.2.1 ++ t.2.2 ++ fields [(8,r.address),(8,r.size),(4,r.offset),(4,r.align),(4,0),(4,0),(4,r.flags),(4,r.reserved1),(4,r.reserved2),(4,0)] =
      row a t.2.1 t.2.2 t.1 := by
  obtain ⟨-,-,s1,s2,s3,s4,s5,s6,s7⟩ := same
  constructor
  · apply fields_record
    have b1 := t.1.addr.hBounds
    have b2 := t.1.extent.size.hBounds
    have b3 := t.1.offset.hBounds
    have b4 := t.1.align_pow2.hBounds
    have b5 := t.1.flags.hBounds
    have b6 := t.1.reserved1.hBounds
    have b7 := t.1.reserved2.hBounds
    simp only [UScalarTy.numBits] at b1 b2 b3 b4 b5 b6 b7
    have b3' : r.offset < 2^32 := by rw [s3]; split <;> omega
    simp only [List.forall_mem_cons]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> simp only [Nat.reducePow] at * <;> omega
  · have z : (List.replicate 8 0 : List UInt8) = le 4 0 ++ le 4 0 := by decide
    have z4 : (List.replicate 4 0 : List UInt8) = le 4 0 := by decide
    simp only [row,word,w,ite_true,z,z4,s1,s2,s3,s4,s5,s6,s7,fields,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil]

/-- For a 64-bit architecture, these are the reference's bytes. -/
theorem segment_reference (a : bald_macho_core.Arch) (w : wide a = true) (s : SegmentInputs) (l : List Row) (label : List UInt8)
    (r : MachoLink.Write.SegmentRecord) (records : List MachoLink.Write.SectionRecord) (named : MachoLink.Write.fixedName r.name = .ok label)
    (long : label.length = 16) (longs : ∀ t ∈ l, t.2.1.length = 16 ∧ t.2.2.length = 16) (few : 72+80*l.length < 2^32)
    (same : r.address = s.vmaddr.val ∧ r.size = s.vmsize.val ∧ r.offset = s.fileoff.val ∧ r.stored = s.filesize.val ∧ r.maximum = s.maxprot.bv.toNat ∧
      r.protection = s.initprot.bv.toNat ∧ r.flags = s.flags.val) (rest : List.Forall₂ Same l records) :
    MachoLink.Write.segmentRecords r records = .ok (command a label s l) := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7⟩ := same
  have n_ : records.length = l.length := rest.length_eq.symm
  have heads : MachoLink.Tables.record [(8,r.address),(8,r.size),(8,r.offset),(8,r.stored),(4,r.maximum),(4,r.protection),(4,records.length),(4,r.flags)] =
      .ok (fields [(8,r.address),(8,r.size),(8,r.offset),(8,r.stored),(4,r.maximum),(4,r.protection),(4,records.length),(4,r.flags)]) := by
    apply fields_record
    have b1 := s.vmaddr.hBounds
    have b2 := s.vmsize.hBounds
    have b3 := s.fileoff.hBounds
    have b4 := s.filesize.hBounds
    have b5 := s.maxprot.bv.isLt
    have b6 := s.initprot.bv.isLt
    have b7 := s.flags.hBounds
    simp only [UScalarTy.numBits,IScalarTy.numBits] at b1 b2 b3 b4 b5 b6 b7
    simp only [List.forall_mem_cons]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> simp only [Nat.reducePow] at * <;> omega
  have listed : records.mapM (fun t => do
      return (← MachoLink.Write.fixedName t.name) ++ (← MachoLink.Write.fixedName t.segment) ++ (← MachoLink.Tables.record [(8,t.address),(8,t.size),
        (4,t.offset),(4,t.align),(4,0),(4,0),(4,t.flags),(4,t.reserved1),(4,t.reserved2),(4,0)])) =
      (.ok (l.map fun t => row a t.2.1 t.2.2 t.1) : CoreLink.Result _) := by
    clear heads n_ few longs
    induction rest with
    | nil => rfl
    | cons one _ more =>
      obtain ⟨g,h⟩ := row_reference a w one
      rw [List.mapM_cons,more,one.1,one.2.1,g]
      change (Except.ok _ : CoreLink.Result _) = _
      rw [List.map_cons,← h]
  have together : (l.map fun t => row a t.2.1 t.2.2 t.1).flatten = rows a l := by rw [rows,List.flatMap_def]
  have rowsLong : (rows a l).length = 80*l.length := by
    clear listed together heads n_ few rest
    induction l with
    | nil => rfl
    | cons t l ih =>
      have one : (row a t.2.1 t.2.2 t.1).length = 80 := by
        simp only [row,List.length_append,word_length,unit,w,ite_true,(longs t (List.mem_cons_self ..)).1,(longs t (List.mem_cons_self ..)).2,
          MachoLink.Tables.le_length,List.length_replicate]
      rw [rows,List.flatMap_cons,List.length_append,one,List.length_cons]
      have := ih fun x hx => longs x (List.mem_cons_of_mem _ hx)
      rw [rows] at this
      omega
  have bytes : label ++ fields [(8,r.address),(8,r.size),(8,r.offset),(8,r.stored),(4,r.maximum),(4,r.protection),(4,records.length),(4,r.flags)] ++
      rows a l = label ++ (word a s.vmaddr.val ++ (word a s.vmsize.val ++ (word a s.fileoff.val ++ (word a s.filesize.val ++ (le 4 s.maxprot.bv.toNat ++
        (le 4 s.initprot.bv.toNat ++ (le 4 l.length ++ (le 4 s.flags.val ++ rows a l)))))))) := by
    simp only [fields,List.flatMap_cons,List.flatMap_nil,word,w,ite_true,s1,s2,s3,s4,s5,s6,s7,n_,List.append_assoc,List.append_nil]
  have full : 8+(label ++ fields [(8,r.address),(8,r.size),(8,r.offset),(8,r.stored),(4,r.maximum),(4,r.protection),(4,records.length),(4,r.flags)] ++
      rows a l).length = size a l.length := by
    rw [bytes]
    simp only [List.length_append,word_length,unit,w,ite_true,MachoLink.Tables.le_length,long,rowsLong,size]
    omega
  have first : MachoLink.Tables.record [(4,0x19),(4,size a l.length)] = .ok (fields [(4,0x19),(4,size a l.length)]) := by
    apply fields_record
    simp only [List.forall_mem_cons,size,w,ite_true]
    refine ⟨by decide,?_,by simp⟩
    simp only [Nat.reducePow] at *; omega
  unfold MachoLink.Write.segmentRecords
  rw [heads,listed,named]
  change MachoLink.Write.command 0x19 (label ++ fields _ ++ (l.map fun t => row a t.2.1 t.2.2 t.1).flatten) = _
  unfold MachoLink.Write.command
  rw [together,full,first]
  change (Except.ok _ : CoreLink.Result _) = _
  rw [bytes]
  simp only [command,fields,List.flatMap_cons,List.flatMap_nil,w,ite_true,List.append_assoc,List.append_nil]

#print axioms segment_exact
#print axioms segment_reference
#print axioms row_exact
#print axioms head_exact

end MachoSegmentCommand
