import ParseRun
import InputParse
import LinkFields

/-! What a successful read of a slice, a record or a table of records says
about the bytes of the file. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)

theorem range_ok {d : Slice Std.U8} {off n stop : Std.Usize} (h : bald_binary_read.range_end d off n = ok (some stop)) :
    stop.val = off.val + n.val ∧ stop.val ≤ d.val.length := by
  unfold bald_binary_read.range_end at h
  obtain ⟨o,sum,h⟩ := bind_ok.mp h
  cases o with
  | none => simp [core.option.Option.filter] at h
  | some a =>
    simp only [core.option.Option.filter] at h
    obtain ⟨keep,test,h⟩ := bind_ok.mp h
    simp [bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once] at test h
    obtain ⟨yes,rfl⟩ := h
    have total := Usize.checked_add_bv_spec off n
    simp only [lift,ok.injEq] at sum
    rw [sum] at total
    simp at total
    subst test
    simp at yes
    exact ⟨total.2.1,by scalar_tac⟩

theorem range_none {d : Slice Std.U8} {off n : Std.Usize} (h : bald_binary_read.range_end d off n = ok none) :
    d.val.length < off.val + n.val := by
  unfold bald_binary_read.range_end at h
  peel h with o sum
  have total := Usize.checked_add_bv_spec off n
  simp only [lift,ok.injEq] at sum
  rw [sum] at total
  cases o with
  | none =>
    simp at total
    have := d.property
    scalar_tac
  | some a =>
    simp only [core.option.Option.filter] at h
    peel h with keep test
    simp [bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once] at test h
    simp at total
    subst test
    simp at h
    scalar_tac

theorem cut_ok {d s : Slice Std.U8} {a z : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,z⟩ = ok s) :
    a.val ≤ z.val ∧ z.val ≤ d.val.length ∧ s.val = field d.val a.val (z.val - a.val) := by
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i ok_
    rw [← same h]
    refine ⟨ok_.1,ok_.2,?_⟩
    simp [field,List.slice,List.take_drop]
  · exact (failed h).elim

theorem slice_ok {d s : Slice Std.U8} {off n : Std.Usize} (h : bald_binary_read.slice d off n = ok (some s)) :
    off.val + n.val ≤ d.val.length ∧ s.val = field d.val off.val n.val := by
  unfold bald_binary_read.slice at h
  obtain ⟨o,range,h⟩ := bind_ok.mp h
  obtain ⟨cf,go,h⟩ := bind_ok.mp h
  rcases tried.mp go with ⟨stop,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨t,cut,h⟩ := bind_ok.mp h
    obtain rfl := Option.some.inj (same h)
    obtain ⟨sum,le⟩ := range_ok range
    obtain ⟨_,_,same⟩ := cut_ok cut
    exact ⟨by omega,by rw [same,sum]; congr 1; omega⟩
  · simp [core.option.FromResidual.from_residual] at h

theorem slice_none {d : Slice Std.U8} {off n : Std.Usize} (h : bald_binary_read.slice d off n = ok none) :
    d.val.length < off.val + n.val := by
  unfold bald_binary_read.slice at h
  peel h with o range
  cases o with
  | none => exact range_none range
  | some z =>
    peel h with cf go
    obtain rfl : _ = cf := same go
    peel h with t cut
    simp at h

theorem slice64_ok {d s : Slice Std.U8} {off n : Std.U64} (h : bald_binary_read.slice_u64 d off n = ok (some s)) :
    off.val + n.val ≤ d.val.length ∧ s.val = field d.val off.val n.val := by
  unfold bald_binary_read.slice_u64 at h
  obtain ⟨r,first,h⟩ := bind_ok.mp h
  obtain ⟨o,keep,h⟩ := bind_ok.mp h
  obtain ⟨cf,go,h⟩ := bind_ok.mp h
  rcases tried.mp go with ⟨x,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨r1,second,h⟩ := bind_ok.mp h
    obtain ⟨o1,keep1,h⟩ := bind_ok.mp h
    obtain ⟨cf1,go1,h⟩ := bind_ok.mp h
    rcases tried.mp go1 with ⟨y,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases r <;> simp at keep
      cases r1 <;> simp at keep1
      subst keep keep1
      have := slice_ok h
      rwa [usize_ok first,usize_ok second] at this
    · simp [core.option.FromResidual.from_residual] at h
  · simp [core.option.FromResidual.from_residual] at h

theorem field_field (l : List Std.U8) (p N k n : Nat) (fits : k+n ≤ N) :
    field (field l p N) k n = field l (p+k) n := by
  simp only [field,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

/-- The record starts at this place of the file. -/
def At {N : Std.Usize} (d : Slice Std.U8) (p : Nat) (r : bald_binary_read.FixedRecord N) : Prop :=
  p + N.val ≤ d.val.length ∧ r.bytes.val = field d.val p N.val

theorem record_ok {N : Std.Usize} {d : Slice Std.U8} {off : Std.Usize} {r}
    (h : bald_binary_read.FixedRecord.at N d off = ok (some r)) : At d off.val r := by
  unfold bald_binary_read.FixedRecord.at at h
  peel h with o cut
  pick h with s e
  subst e
  obtain ⟨le,eq⟩ := slice_ok cut
  unfold bald_binary_read.FixedRecord.new at h
  peel h with x conv
  peel h with y keep
  pick h with a e
  subst e
  obtain rfl := Option.some.inj (same h)
  cases x <;> simp at keep
  subst keep
  refine ⟨le,?_⟩
  rw [← eq]
  simp only [core.array.TryFromSharedArraySlice.try_from] at conv
  split at conv
  · cases same conv
    simp
  · cases same conv

theorem record_none {N : Std.Usize} {d : Slice Std.U8} {off : Std.Usize}
    (h : bald_binary_read.FixedRecord.at N d off = ok none) : d.val.length < off.val + N.val := by
  unfold bald_binary_read.FixedRecord.at at h
  peel h with o cut
  cases o with
  | none => exact slice_none cut
  | some s =>
    peel h with cf go
    obtain rfl : _ = cf := same go
    obtain ⟨le,eq⟩ := slice_ok cut
    unfold bald_binary_read.FixedRecord.new at h
    have size : s.len = N := by
      have : s.val.length = N.val := by
        rw [eq]
        simp [field]
        omega
      scalar_tac
    simp [core.array.TryFromSharedArraySlice.try_from,size,core.option.Try.branch] at h

theorem byte_ok {N : Std.Usize} {d p} {r : bald_binary_read.FixedRecord N} (at_ : At d p r) {k v}
    (h : Array.index_usize r.bytes k = ok v) : k.val < N.val ∧ field d.val (p+k.val) 1 = [v] := by
  have lt : k.val < N.val := by
    by_contra no
    simp [Array.index_usize,no] at h
  obtain ⟨b,got,eq⟩ := Stub.at_byte r.bytes k lt
  rw [got] at h
  obtain rfl := same h
  rw [at_.2,field_field _ _ _ _ _ (by omega)] at eq
  exact ⟨lt,eq⟩

private theorem more (l : List Std.U8) (p n : Nat) (v : Std.U8) (first : field l p 1 = [v]) :
    field l p (n+1) = v :: field l (p+1) n := by
  simp only [field,← List.drop_drop] at first ⊢
  cases h : l.drop p with
  | nil => simp [h] at first
  | cons a t => simp [h] at first; simp [first]

theorem u8_ok {N : Std.Usize} {d p} {r : bald_binary_read.FixedRecord N} (at_ : At d p r) {k v}
    (h : bald_binary_read.FixedRecord.u8 k r = ok v) : v.val = number (bytes d.val) (p+k.val) 1 := by
  obtain ⟨lt,one⟩ := byte_ok at_ h
  rw [LinkFields.number_unsigned _ _ _ (by have := at_.1; omega),one]
  simp [unsigned]

theorem u16_ok {N : Std.Usize} {d p} {r : bald_binary_read.FixedRecord N} (at_ : At d p r) {k v}
    (h : bald_binary_read.FixedRecord.u16_le k r = ok v) : v.val = number (bytes d.val) (p+k.val) 2 := by
  unfold bald_binary_read.FixedRecord.u16_le at h
  obtain ⟨a,ha,h⟩ := bind_ok.mp h
  obtain ⟨i,hi,h⟩ := bind_ok.mp h
  obtain ⟨b,hb,h⟩ := bind_ok.mp h
  obtain rfl := same h
  obtain ⟨la,fa⟩ := byte_ok at_ ha
  obtain ⟨lb,fb⟩ := byte_ok at_ hb
  have vi : i.val = k.val+1 := by sum hi under N
  rw [vi] at lb fb
  rw [LinkFields.number_unsigned _ _ _ (by have := at_.1; omega),Stub.word16,more _ _ 1 _ fa,Nat.add_assoc,fb]
  rfl

private theorem four_ok {N : Std.Usize} {d p} {r : bald_binary_read.FixedRecord N} (at_ : At d p r) {k a}
    (h : bald_binary_read.FixedRecord.array4 k r = ok a) : k.val+4 ≤ N.val ∧ a.val = field d.val (p+k.val) 4 := by
  unfold bald_binary_read.FixedRecord.array4 at h
  obtain ⟨a,ha,h⟩ := bind_ok.mp h
  obtain ⟨i,hi,h⟩ := bind_ok.mp h
  obtain ⟨b,hb,h⟩ := bind_ok.mp h
  obtain ⟨j,hj,h⟩ := bind_ok.mp h
  obtain ⟨c,hc,h⟩ := bind_ok.mp h
  obtain ⟨l,hl,h⟩ := bind_ok.mp h
  obtain ⟨e,he,h⟩ := bind_ok.mp h
  obtain rfl := same h
  obtain ⟨la,fa⟩ := byte_ok at_ ha
  obtain ⟨lb,fb⟩ := byte_ok at_ hb
  obtain ⟨lc,fc⟩ := byte_ok at_ hc
  obtain ⟨le,fe⟩ := byte_ok at_ he
  have vi : i.val = k.val+1 := by sum hi under N
  rw [vi] at lb fb
  have vj : j.val = k.val+2 := by sum hj under N
  rw [vj] at lc fc
  have vl : l.val = k.val+3 := by sum hl under N
  rw [vl] at le fe
  refine ⟨by omega,?_⟩
  rw [more _ _ 3 _ fa,Nat.add_assoc,more _ _ 2 _ fb,Nat.add_assoc,more _ _ 1 _ fc,Nat.add_assoc,fe]
  rfl

theorem u32_ok {N : Std.Usize} {d p} {r : bald_binary_read.FixedRecord N} (at_ : At d p r) {k v}
    (h : bald_binary_read.FixedRecord.u32_le k r = ok v) : v.val = number (bytes d.val) (p+k.val) 4 := by
  unfold bald_binary_read.FixedRecord.u32_le at h
  obtain ⟨a,four,h⟩ := bind_ok.mp h
  obtain rfl := same h
  obtain ⟨le,eq⟩ := four_ok at_ four
  rw [LinkFields.number_unsigned _ _ _ (by have := at_.1; omega),Stub.word32,eq]

private theorem eight_ok {N : Std.Usize} {d p} {r : bald_binary_read.FixedRecord N} (at_ : At d p r) {k a}
    (h : bald_binary_read.FixedRecord.array8 k r = ok a) : k.val+8 ≤ N.val ∧ a.val = field d.val (p+k.val) 8 := by
  unfold bald_binary_read.FixedRecord.array8 at h
  obtain ⟨a0,h0,h⟩ := bind_ok.mp h
  obtain ⟨i1,s1,h⟩ := bind_ok.mp h
  obtain ⟨a1,h1,h⟩ := bind_ok.mp h
  obtain ⟨i2,s2,h⟩ := bind_ok.mp h
  obtain ⟨a2,h2,h⟩ := bind_ok.mp h
  obtain ⟨i3,s3,h⟩ := bind_ok.mp h
  obtain ⟨a3,h3,h⟩ := bind_ok.mp h
  obtain ⟨i4,s4,h⟩ := bind_ok.mp h
  obtain ⟨a4,h4,h⟩ := bind_ok.mp h
  obtain ⟨i5,s5,h⟩ := bind_ok.mp h
  obtain ⟨a5,h5,h⟩ := bind_ok.mp h
  obtain ⟨i6,s6,h⟩ := bind_ok.mp h
  obtain ⟨a6,h6,h⟩ := bind_ok.mp h
  obtain ⟨i7,s7,h⟩ := bind_ok.mp h
  obtain ⟨a7,h7,h⟩ := bind_ok.mp h
  obtain rfl := same h
  obtain ⟨l0,f0⟩ := byte_ok at_ h0
  obtain ⟨l1,f1⟩ := byte_ok at_ h1
  obtain ⟨l2,f2⟩ := byte_ok at_ h2
  obtain ⟨l3,f3⟩ := byte_ok at_ h3
  obtain ⟨l4,f4⟩ := byte_ok at_ h4
  obtain ⟨l5,f5⟩ := byte_ok at_ h5
  obtain ⟨l6,f6⟩ := byte_ok at_ h6
  obtain ⟨l7,f7⟩ := byte_ok at_ h7
  have v1 : i1.val = k.val+1 := by sum s1 under N
  rw [v1] at l1 f1
  have v2 : i2.val = k.val+2 := by sum s2 under N
  rw [v2] at l2 f2
  have v3 : i3.val = k.val+3 := by sum s3 under N
  rw [v3] at l3 f3
  have v4 : i4.val = k.val+4 := by sum s4 under N
  rw [v4] at l4 f4
  have v5 : i5.val = k.val+5 := by sum s5 under N
  rw [v5] at l5 f5
  have v6 : i6.val = k.val+6 := by sum s6 under N
  rw [v6] at l6 f6
  have v7 : i7.val = k.val+7 := by sum s7 under N
  rw [v7] at l7 f7
  refine ⟨by omega,?_⟩
  rw [more _ _ 7 _ f0,Nat.add_assoc,more _ _ 6 _ f1,Nat.add_assoc,more _ _ 5 _ f2,Nat.add_assoc,
    more _ _ 4 _ f3,Nat.add_assoc,more _ _ 3 _ f4,Nat.add_assoc,more _ _ 2 _ f5,Nat.add_assoc,
    more _ _ 1 _ f6,Nat.add_assoc,f7]
  rfl

theorem u64_ok {N : Std.Usize} {d p} {r : bald_binary_read.FixedRecord N} (at_ : At d p r) {k v}
    (h : bald_binary_read.FixedRecord.u64_le k r = ok v) : v.val = number (bytes d.val) (p+k.val) 8 := by
  unfold bald_binary_read.FixedRecord.u64_le at h
  obtain ⟨a,eight,h⟩ := bind_ok.mp h
  obtain rfl := same h
  obtain ⟨le,eq⟩ := eight_ok at_ eight
  rw [LinkFields.number_unsigned _ _ _ (by have := at_.1; omega),Stub.word64,eq]

end bald_input_parse
