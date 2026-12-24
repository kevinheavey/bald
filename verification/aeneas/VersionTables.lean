import OutputDynMeta
import LoopRounds
import PartialLoop
import LeFields
import RelrOctets
import DynWriter

/-! The three version tables of a full link. Each function fills its section with exactly the bytes that `DynWriter` lists for the
records: every count, link and name, and nothing else. The size that the first pass computes is the one that the second needs. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_meta
open PartialLoop (Gives)
open Relr (octets)
namespace VersionTables
set_option linter.unusedSimpArgs false

abbrev bytes (s : Slice Std.U8) : List Nat := s.val.map UScalar.val

theorem width (n v : Nat) : (octets n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ _ ih => simp [octets,ih]

/-- A section that starts with these bytes, with room for some more. -/
def At (t : Slice Std.U8) (done : List Nat) (room : Nat) : Prop := ∃ rest, bytes t = done ++ rest ∧ rest.length = room

theorem At.new {t : Slice Std.U8} {n : Nat} (h : t.val.length = n) : At t [] n := ⟨bytes t,rfl,by simp [bytes,h]⟩

theorem At.full {t : Slice Std.U8} {done : List Nat} (h : At t done 0) : bytes t = done := by
  obtain ⟨rest,is,no⟩ := h
  rw [is,List.length_eq_zero_iff.mp no,List.append_nil]

theorem At.size {t : Slice Std.U8} {done : List Nat} {room : Nat} (h : At t done room) : t.val.length = done.length+room := by
  obtain ⟨rest,is,no⟩ := h
  have := congrArg List.length is
  simpa [bytes,no] using this

/-- What replaces the next bytes. -/
theorem At.more {t r : Slice Std.U8} {done new : List Nat} {room : Nat} (h : At t done (new.length+room))
    (is : bytes r = (bytes t).take done.length ++ new ++ (bytes t).drop (done.length+new.length)) : At r (done ++ new) room := by
  obtain ⟨rest,eq,no⟩ := h
  refine ⟨rest.drop new.length,?_,by simp [no]⟩
  rw [is,eq]
  simp [List.drop_append]

/-- A part of the section goes to another function. -/
theorem part {t : Slice Std.U8} {done : List Nat} {n room : Nat} (h : At t done (n+room)) (i j : Std.Usize) (i_ : i.val = done.length)
    (j_ : j.val = i.val+n) : ∃ a back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) t
      {start := i, «end» := j} = ok (a,back) ∧ a.val.length = n ∧
      ∀ s new, bytes s = new → new.length = n → At (back s) (done ++ new) room := by
  have size := h.size
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i,j⟩ t (by change i.val ≤ j.val; omega) (by change j.val ≤ t.val.length; omega))
  have len : a.val.length = j.val-i.val := len
  refine ⟨a,back,cut,by omega,fun s new is long => At.more (long ▸ h) ?_⟩
  have sl : s.val.length = n := by rw [← long,← is]; simp [bytes]
  have fits : min s.val.length (t.val.length - i.val) = n := by omega
  rw [bytes,put,Slice.setSlice!_val]
  simp only [List.setSlice!,fits]
  change List.map _ (t.val.take i.val ++ s.val.take n ++ t.val.drop (i.val+n)) = _
  rw [List.take_of_length_le (l := s.val) (by omega),i_,long,← is]
  simp [bytes]

abbrev put16 := bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
  U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))
abbrev put32 := bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
  U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))

private theorem octets16 (x : Std.U16) : (core.num.U16.to_le_bytes x).val.map UScalar.val = octets 2 x.val := by
  rw [core.num.U16.to_le_bytes,Array.from_val,List.map_map]
  have h : x.bv.toLEBytes.length = 2 := by simp [BitVec.toLEBytes_length]
  have eq := Relr.Extracted.little x.bv 2 (by decide)
  rw [List.take_of_length_le (Nat.le_of_eq h)] at eq
  exact eq

private theorem stored {t data : Slice Std.U8} {done : List Nat} {n room : Nat} (h : At t done (n+room)) (k size : Std.Usize)
    (k_ : k.val = done.length) (size_ : size.val = n) (long : data.val.length = n) :
    ∃ m a back r, k + size = ok m ∧ Std.Usize.wrapping_add k size = m ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) t {start := k, «end» := m} = ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a data = ok data ∧ back data = r ∧ At r (done ++ bytes data) room := by
  have wide := t.property
  have := h.size
  obtain ⟨m,add,wadd,is⟩ := Straight.plusSize k size (by omega)
  obtain ⟨a,back,cut,len,put⟩ := part h k m k_ (by omega)
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a data (by
    change a.val.length = data.val.length; omega))
  subst same
  exact ⟨m,a,back,_,add,wadd,cut,copy,rfl,put _ _ rfl (by simpa [bytes] using long)⟩

theorem at16 {t : Slice Std.U8} {done : List Nat} {room : Nat} (h : At t done (2+room)) (k : Std.Usize) (v : Std.U16) (k_ : k.val = done.length) :
    ∃ r, put16 t k v = ok r ∧ At r (done ++ octets 2 v.val) room := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,put,is⟩ := stored (data := (core.num.U16.to_le_bytes v).to_slice) h k 2#usize k_ rfl (by simp [Array.to_slice])
  refine ⟨r,?_,by rw [← octets16]; simpa [bytes,Array.to_slice] using is⟩
  simp only [put16,bald_binary_read.endian.ByteOrder.put_at.default,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut]
  change (core.slice.Slice.copy_from_slice core.marker.CopyU8 a (core.num.U16.to_le_bytes v).to_slice >>= fun s => ok (back s)) = ok r
  rw [copy]
  simp only [bind_tc_ok,put]

theorem at32 {t : Slice Std.U8} {done : List Nat} {room : Nat} (h : At t done (4+room)) (k : Std.Usize) (v : Std.U32) (k_ : k.val = done.length) :
    ∃ r, put32 t k v = ok r ∧ At r (done ++ octets 4 v.val) room := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,put,is⟩ := stored (data := (core.num.U32.to_le_bytes v).to_slice) h k 4#usize k_ rfl (by simp [Array.to_slice])
  refine ⟨r,?_,by rw [← Relr.Extracted.octets32]; simpa [bytes,Array.to_slice] using is⟩
  simp only [put32,bald_binary_read.endian.ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut]
  change (core.slice.Slice.copy_from_slice core.marker.CopyU8 a (core.num.U32.to_le_bytes v).to_slice >>= fun s => ok (back s)) = ok r
  rw [copy]
  simp only [bind_tc_ok,put]

/-! # One record -/

theorem need_written (r : Slice Std.U8) (count : Std.U16) (file next : Std.U32) (size : r.val.length = 16) :
    ∃ t, write_need r count file next = ok t ∧
      bytes t = octets 2 1 ++ octets 2 count.val ++ octets 4 file.val ++ octets 4 16 ++ octets 4 next.val := by
  obtain ⟨a,p1,h⟩ := at16 (room := 14) (At.new size) 0#usize 1#u16 rfl
  obtain ⟨b,p2,h⟩ := at16 (room := 12) h 2#usize count (by simp [width])
  obtain ⟨c,p3,h⟩ := at32 (room := 8) h 4#usize file (by simp [width])
  obtain ⟨d,p4,h⟩ := at32 (room := 4) h 8#usize 16#u32 (by simp [width])
  obtain ⟨e,p5,h⟩ := at32 (room := 0) h 12#usize next (by simp [width])
  refine ⟨e,?_,h.full⟩
  simp only [write_need,p1,p2,p3,p4,p5,bind_ok]

theorem requirement_written (r : Slice Std.U8) (v : bald_layout_types.VersionRequirement) (next : Std.U32) (size : r.val.length = 16) :
    ∃ t, write_requirement r v next = ok t ∧
      bytes t = octets 4 v.hash.val ++ octets 2 v.flags.val ++ octets 2 v.index.val ++ octets 4 (UScalar.val (ty := .U32) v.name) ++ octets 4 next.val := by
  obtain ⟨a,p1,h⟩ := at32 (room := 12) (At.new size) 0#usize v.hash rfl
  obtain ⟨b,p2,h⟩ := at16 (room := 10) h 4#usize v.flags (by simp [width])
  obtain ⟨c,p3,h⟩ := at16 (room := 8) h 6#usize v.index (by simp [width])
  obtain ⟨d,p4,h⟩ := at32 (room := 4) h 8#usize v.name (by simp [width])
  obtain ⟨e,p5,h⟩ := at32 (room := 0) h 12#usize next (by simp [width])
  refine ⟨e,?_,h.full⟩
  simp only [write_requirement,bald_layout_types.DynStringOffset.get,p1,p2,p3,p4,p5,bind_ok]

theorem definition_written (r : Slice Std.U8) (v : bald_layout_types.VerDef) (count : Std.U16) (next : Std.U32) (size : r.val.length = 20) :
    ∃ t, write_definition r v count next = ok t ∧
      bytes t = octets 2 1 ++ octets 2 v.flags.val ++ octets 2 v.ndx.val ++ octets 2 count.val ++ octets 4 v.hash.val ++ octets 4 20 ++ octets 4 next.val := by
  obtain ⟨a,p1,h⟩ := at16 (room := 18) (At.new size) 0#usize 1#u16 rfl
  obtain ⟨b,p2,h⟩ := at16 (room := 16) h 2#usize v.flags (by simp [width])
  obtain ⟨c,p3,h⟩ := at16 (room := 14) h 4#usize v.ndx (by simp [width])
  obtain ⟨d,p4,h⟩ := at16 (room := 12) h 6#usize count (by simp [width])
  obtain ⟨e,p5,h⟩ := at32 (room := 8) h 8#usize v.hash (by simp [width])
  obtain ⟨f,p6,h⟩ := at32 (room := 4) h 12#usize 20#u32 (by simp [width])
  obtain ⟨g,p7,h⟩ := at32 (room := 0) h 16#usize next (by simp [width])
  refine ⟨g,?_,h.full⟩
  simp only [write_definition,p1,p2,p3,p4,p5,p6,p7,bind_ok]

theorem name_written (r : Slice Std.U8) (n next : Std.U32) (size : r.val.length = 8) :
    ∃ t, write_name r n next = ok t ∧ bytes t = octets 4 n.val ++ octets 4 next.val := by
  obtain ⟨a,p1,h⟩ := at32 (room := 4) (At.new size) 0#usize n rfl
  obtain ⟨b,p2,h⟩ := at32 (room := 0) h 4#usize next (by simp [width])
  refine ⟨b,?_,h.full⟩
  simp only [write_name,p1,p2,bind_ok]

/-! # The loops -/

open Relr.Dynamic (Writer.requirements Writer.names Writer.needs Writer.defs Writer.symbols)

abbrev offset (x : bald_layout_types.DynStringOffset) : Nat := UScalar.val (ty := .U32) x
def aux (v : bald_layout_types.VersionRequirement) : Relr.Dynamic.Writer.Aux := ⟨v.hash.val,v.flags.val,v.index.val,offset v.name⟩
def need (v : bald_layout_types.VerNeed) : Relr.Dynamic.Writer.VerNeed := ⟨offset v.soname_off,v.auxes.val.map aux⟩
def definition (v : bald_layout_types.VerDef) : Relr.Dynamic.Writer.VerDef :=
  ⟨v.ndx.val,v.flags.val,v.hash.val,offset v.name_off,v.parent_name_offsets.val.map offset⟩

private theorem next_item {α : Type} (s : Slice α) (n : Nat) (m : Std.Usize) (m_ : m.val = n) (x : α) (xs : List α) (rest : s.val.drop n = x :: xs) :
    ∃ m' : Std.Usize, m'.val = n+1 ∧ core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,n⟩,m⟩ =
      ok (some (m,x),⟨⟨s,n+1⟩,m'⟩) ∧ s.val.drop (n+1) = xs := by
  obtain ⟨is,then_,_⟩ := LoopRounds.item s n x xs rest
  have wide := s.property
  have lt : n < s.val.length := by
    by_contra no; rw [List.drop_eq_nil_of_le (by omega)] at rest; cases rest
  obtain ⟨m',a,b,v⟩ := Straight.plusSize m 1#usize (by simp; omega)
  refine ⟨m',by rw [v,m_]; rfl,?_,then_⟩
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,is,bind_ok,uncurry,a,b]

private theorem no_item {α : Type} (s : Slice α) (n : Nat) (m : Std.Usize) (rest : s.val.drop n = []) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,n⟩,m⟩ = ok (none,⟨⟨s,n⟩,m⟩) := by
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,LoopRounds.noItem s n rest,bind_ok,uncurry]

private theorem place {α : Type} {s : Slice α} {n : Nat} {x : α} {xs : List α} (rest : s.val.drop n = x :: xs) : s.val.length = n+1+xs.length := by
  have := congrArg List.length rest
  simp at this; omega

/-- The question whether this is the last one. -/
private theorem last_ {α : Type} {s : Slice α} {n : Nat} {x : α} {xs : List α} (rest : s.val.drop n = x :: xs) (i : Std.Usize) (i_ : i.val = n+1) :
    (i = Slice.len s) = (xs.isEmpty = true) := by
  have := place rest
  rw [UScalar.eq_equiv,Slice.len_val,i_]
  cases xs <;> simp at * <;> omega

theorem symbols_loop (s : Slice Std.U16) : ∀ (xs : List Std.U16) (n : Nat) (m : Std.Usize) (t : Slice Std.U8) (done : List Nat), m.val = n →
    s.val.drop n = xs → done.length = n*2 → At t done (xs.length*2) → ∃ r, write_symbol_versions_loop ⟨⟨s,n⟩,m⟩ t = ok r ∧
      bytes r = done ++ Writer.symbols (xs.map UScalar.val) := by
  intro xs
  induction xs with
  | nil =>
    intro n m t done m_ rest long at_
    refine ⟨t,?_,by rw [At.full (by simpa using at_)]; simp [Writer.symbols,Relr.serialize]⟩
    unfold write_symbol_versions_loop
    refine LoopRounds.last ?_
    simp only [write_symbol_versions_loop.body,no_item s n m rest,bind_ok,uncurry]
  | cons x xs ih =>
    intro n m t done m_ rest long at_
    obtain ⟨m',m_',is,then_⟩ := next_item s n m m_ x xs rest
    have wide := t.property
    have size := at_.size
    simp only [List.length_cons] at at_ size
    obtain ⟨i,a,b,v⟩ := Straight.timesSize m 2#usize (by simp; omega)
    obtain ⟨t',put,at_'⟩ := at16 (room := xs.length*2) (by rw [show 2+xs.length*2 = (xs.length+1)*2 by omega]; exact at_) i x (by rw [v,m_,long]; rfl)
    obtain ⟨r,run,eq⟩ := ih (n+1) m' t' _ m_' then_ (by simp [width,long]; omega) at_'
    refine ⟨r,?_,by rw [eq]; simp [Writer.symbols,Relr.serialize,Relr.order]⟩
    rw [← run]
    unfold write_symbol_versions_loop
    refine LoopRounds.more ?_
    simp only [write_symbol_versions_loop.body,is,bind_ok,uncurry,a,b,lift]
    rw [show bald_binary_read.endian.ByteOrder.put_at.default _ _ _ t i x = ok t' from put]
    simp only [bind_ok]

/-- `write_symbol_versions` writes the number of each symbol. -/
theorem symbols_written (t : Slice Std.U8) (s : Slice Std.U16) (size : t.val.length = s.val.length*2) :
    ∃ r, write_symbol_versions t s = ok r ∧ bytes r = Writer.symbols (s.val.map UScalar.val) := by
  obtain ⟨r,run,eq⟩ := symbols_loop s s.val 0 0#usize t [] rfl (by simp) rfl (At.new size)
  exact ⟨r,by simpa [write_symbol_versions,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using run,by simpa using eq⟩

theorem requirements_loop (s : Slice bald_layout_types.VersionRequirement) : ∀ (xs : List bald_layout_types.VersionRequirement) (n : Nat) (m : Std.Usize)
    (t : Slice Std.U8) (done : List Nat), m.val = n → s.val.drop n = xs → done.length = n*16 → At t done (xs.length*16) →
      ∃ r, write_requirements_loop ⟨⟨s,n⟩,m⟩ t s = ok r ∧ bytes r = done ++ Writer.requirements (xs.map aux) := by
  intro xs
  induction xs with
  | nil =>
    intro n m t done m_ rest long at_
    refine ⟨t,?_,by rw [At.full (by simpa using at_)]; simp [Writer.requirements]⟩
    unfold write_requirements_loop
    refine LoopRounds.last ?_
    simp only [write_requirements_loop.body,no_item s n m rest,bind_ok,uncurry]
  | cons x xs ih =>
    intro n m t done m_ rest long at_
    obtain ⟨m',m_',is,then_⟩ := next_item s n m m_ x xs rest
    have wide := t.property
    have size := at_.size
    simp only [List.length_cons] at at_ size
    obtain ⟨i1,a1,b1,v1⟩ := Straight.plusSize m 1#usize (by simp; omega)
    obtain ⟨i2,a2,b2,v2⟩ := Straight.timesSize m 16#usize (by simp; omega)
    have v2 : i2.val = done.length := by rw [v2,m_,long]; rfl
    obtain ⟨i3,a3,b3,v3⟩ := Straight.plusSize i2 16#usize (by rw [v2]; simp; omega)
    obtain ⟨p,back,cut,long_,put⟩ := part (n := 16) (room := xs.length*16) (by rw [show 16+xs.length*16 = (xs.length+1)*16 by omega]; exact at_) i2 i3 v2 v3
    let next : Std.U32 := if xs.isEmpty then 0#u32 else 16#u32
    obtain ⟨q,made,are⟩ := requirement_written p x next long_
    have at_' := put q _ are (by simp [width])
    obtain ⟨r,run,eq⟩ := ih (n+1) m' _ _ m_' then_ (by simp [width,long]; omega) at_'
    refine ⟨r,?_,?_⟩
    · rw [← run]
      unfold write_requirements_loop
      refine LoopRounds.more ?_
      simp only [write_requirements_loop.body,is,bind_ok,uncurry,a1,b1,a2,b2,a3,b3,lift,last_ rest i1 (by rw [v1,m_]; rfl)]
      have : (if xs.isEmpty = true then ok 0#u32 else ok 16#u32 : Result Std.U32) = ok next := by dsimp only [next]; split <;> rfl
      simp only [this,bind_ok,cut]
      simp only [uncurry,made,bind_ok]
    · rw [eq]
      have : next.val = if (xs.map aux).isEmpty then 0 else 16 := by dsimp only [next]; cases xs <;> rfl
      simp only [List.map_cons,Writer.requirements,← this,List.append_assoc]
      rfl

theorem requirements_written (t : Slice Std.U8) (s : Slice bald_layout_types.VersionRequirement) (size : t.val.length = s.val.length*16) :
    ∃ r, write_requirements t s = ok r ∧ bytes r = Writer.requirements (s.val.map aux) := by
  obtain ⟨r,run,eq⟩ := requirements_loop s s.val 0 0#usize t [] rfl (by simp) rfl (At.new size)
  exact ⟨r,by simpa [write_requirements,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using run,by simpa using eq⟩

theorem parents_loop (s : Slice bald_layout_types.DynStringOffset) : ∀ (xs : List bald_layout_types.DynStringOffset) (n : Nat) (m : Std.Usize)
    (t : Slice Std.U8) (done : List Nat), m.val = n → s.val.drop n = xs → done.length = n*8 → At t done (xs.length*8) →
      ∃ r, write_parents_loop ⟨⟨s,n⟩,m⟩ t s = ok r ∧ bytes r = done ++ Writer.names (xs.map offset) := by
  intro xs
  induction xs with
  | nil =>
    intro n m t done m_ rest long at_
    refine ⟨t,?_,by rw [At.full (by simpa using at_)]; simp [Writer.names]⟩
    unfold write_parents_loop
    refine LoopRounds.last ?_
    simp only [write_parents_loop.body,no_item s n m rest,bind_ok,uncurry]
  | cons x xs ih =>
    intro n m t done m_ rest long at_
    obtain ⟨m',m_',is,then_⟩ := next_item s n m m_ x xs rest
    have wide := t.property
    have size := at_.size
    simp only [List.length_cons] at at_ size
    obtain ⟨i1,a1,b1,v1⟩ := Straight.plusSize m 1#usize (by simp; omega)
    obtain ⟨i2,a2,b2,v2⟩ := Straight.timesSize m 8#usize (by simp; omega)
    have v2 : i2.val = done.length := by rw [v2,m_,long]; rfl
    obtain ⟨i3,a3,b3,v3⟩ := Straight.plusSize i2 8#usize (by rw [v2]; simp; omega)
    obtain ⟨p,back,cut,long_,put⟩ := part (n := 8) (room := xs.length*8) (by rw [show 8+xs.length*8 = (xs.length+1)*8 by omega]; exact at_) i2 i3 v2 v3
    let next : Std.U32 := if xs.isEmpty then 0#u32 else 8#u32
    obtain ⟨q,made,are⟩ := name_written p x next long_
    have at_' := put q _ are (by simp [width])
    obtain ⟨r,run,eq⟩ := ih (n+1) m' _ _ m_' then_ (by simp [width,long]; omega) at_'
    refine ⟨r,?_,?_⟩
    · rw [← run]
      unfold write_parents_loop
      refine LoopRounds.more ?_
      simp only [write_parents_loop.body,is,bind_ok,uncurry,a1,b1,a2,b2,a3,b3,lift,last_ rest i1 (by rw [v1,m_]; rfl),
        bald_layout_types.DynStringOffset.get]
      have : (if xs.isEmpty = true then ok 0#u32 else ok 8#u32 : Result Std.U32) = ok next := by dsimp only [next]; split <;> rfl
      simp only [this,bind_ok,cut]
      simp only [uncurry,made,bind_ok]
    · rw [eq]
      have : next.val = if (xs.map offset).isEmpty then 0 else 8 := by dsimp only [next]; cases xs <;> rfl
      simp only [List.map_cons,Writer.names,← this,List.append_assoc]

theorem parents_written (t : Slice Std.U8) (s : Slice bald_layout_types.DynStringOffset) (size : t.val.length = s.val.length*8) :
    ∃ r, write_parents t s = ok r ∧ bytes r = Writer.names (s.val.map offset) := by
  obtain ⟨r,run,eq⟩ := parents_loop s s.val 0 0#usize t [] rfl (by simp) rfl (At.new size)
  exact ⟨r,by simpa [write_parents,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using run,by simpa using eq⟩

/-! # Whole tables -/

def needs_room (l : List bald_layout_types.VerNeed) : Nat := (l.map fun v => 16+v.auxes.val.length*16).sum
def definitions_room (l : List bald_layout_types.VerDef) : Nat := (l.map fun v => 28+v.parent_name_offsets.val.length*8).sum

/-- The format counts the records of one library, and the names of one definition, with 16 bits. -/
def Countable (l : List bald_layout_types.VerNeed) : Prop := ∀ v ∈ l, v.auxes.val.length < 2^16
def CountableDefinitions (l : List bald_layout_types.VerDef) : Prop := ∀ v ∈ l, v.parent_name_offsets.val.length+1 < 2^16

private theorem narrow (x : Std.Usize) : (∃ y : Std.U16, U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x = ok (.Ok y) ∧ y.val = x.val ∧ x.val < 2^16) ∨
    U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x = ok (.Err ()) ∧ ¬ x.val < 2^16 := by
  unfold U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  by_cases h : x.val < 2^16
  · exact .inl ⟨_,by rw [dite_eq_left h],rfl,h⟩
  · exact .inr ⟨by rw [dite_eq_right h],h⟩

private theorem link (x : Std.Usize) (h : x.val < 2^32) : ∃ y : Std.U32, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x = ok (.Ok y) ∧ y.val = x.val := by
  obtain ⟨r,run,is,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec x)
  obtain ⟨y,rfl,eq⟩ := is (by scalar_tac)
  exact ⟨y,run,eq⟩

private theorem requirements_length (l : List Relr.Dynamic.Writer.Aux) : (Writer.requirements l).length = l.length*16 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Writer.requirements,List.length_append,List.length_cons,width,ih]; omega

private theorem names_length (l : List Nat) : (Writer.names l).length = l.length*8 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Writer.names,List.length_append,List.length_cons,width,ih]; omega

theorem needs_loop (s : Slice bald_layout_types.VerNeed) : ∀ (xs : List bald_layout_types.VerNeed) (n : Nat) (m : Std.Usize)
    (t : Slice Std.U8) (off : Std.Usize) (done : List Nat), m.val = n → s.val.drop n = xs → off.val = done.length → At t done (needs_room xs) →
      ∃ r t', write_needs_loop ⟨⟨s,n⟩,m⟩ t s off = ok (r,t') ∧
        (r = .Ok () ∧ Countable xs ∧ bytes t' = done ++ Writer.needs (xs.map need) ∨ (∃ e, r = .Err e) ∧ ¬ Countable xs) := by
  intro xs
  induction xs with
  | nil =>
    intro n m t off done m_ rest long at_
    refine ⟨.Ok (),t,?_,.inl ⟨rfl,(by intro v mem; cases mem),by rw [At.full (by simpa [needs_room] using at_)]; simp [Writer.needs]⟩⟩
    unfold write_needs_loop
    refine LoopRounds.last ?_
    simp only [write_needs_loop.body,no_item s n m rest,bind_ok,uncurry]
  | cons x xs ih =>
    intro n m t off done m_ rest long at_
    obtain ⟨m',m_',is,then_⟩ := next_item s n m m_ x xs rest
    have wide := t.property
    have size := at_.size
    have all_ := s.property
    have here := place rest
    simp only [needs_room,List.map_cons,List.sum_cons] at at_ size
    change At t done (16+x.auxes.val.length*16+needs_room xs) at at_
    change _ = _+(16+x.auxes.val.length*16+needs_room xs) at size
    have len_ : (alloc.vec.Vec.len x.auxes).val = x.auxes.val.length := by simp
    obtain ⟨i1,a1,b1,v1⟩ := Straight.timesSize (alloc.vec.Vec.len x.auxes) 16#usize (by rw [len_]; simp; omega)
    obtain ⟨size_,a2,b2,v2⟩ := Straight.plusSize 16#usize i1 (by rw [v1,len_]; simp; omega)
    have v2 : size_.val = 16+x.auxes.val.length*16 := by rw [v2,v1,len_]; rfl
    obtain ⟨i3,a3,b3,v3⟩ := Straight.plusSize m 1#usize (by simp; omega)
    rcases narrow (alloc.vec.Vec.len x.auxes) with ⟨count,short,count_,small⟩ | ⟨short,big⟩
    case inr =>
      refine ⟨.Err (),t,?_,.inr ⟨⟨_,rfl⟩,fun all => big (by rw [len_]; exact all x (by simp))⟩⟩
      unfold write_needs_loop
      refine LoopRounds.last ?_
      simp only [write_needs_loop.body,is,bind_ok,uncurry,a1,b1,a2,b2,lift,short,core.result.Result.map_err,
        write_needs.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
        write_needs.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,bald_error.implementation.integer_context,
        core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
    rw [len_] at count_ small
    let after : Std.Usize := if xs.isEmpty then 0#usize else size_
    have after_ : after.val = if xs.isEmpty then 0 else 16+x.auxes.val.length*16 := by dsimp only [after]; split <;> simp_all
    obtain ⟨next,linked,next_⟩ := link after (by rw [after_]; split <;> omega)
    obtain ⟨i5,a5,b5,v5⟩ := Straight.plusSize off 16#usize (by simp; omega)
    obtain ⟨p,back,cut,long_,put⟩ := part (n := 16) (room := x.auxes.val.length*16+needs_room xs) (by rw [← Nat.add_assoc]; exact at_) off i5 long v5
    obtain ⟨q,made,are⟩ := need_written p count x.soname_off next long_
    have at_1 := put q _ are (by simp [width])
    obtain ⟨i7,a7,b7,v7⟩ := Straight.plusSize off size_ (by rw [v2]; omega)
    obtain ⟨p',back',cut',long_',put'⟩ := part at_1 i5 i7 (by rw [v5,long]; simp [width]) (by rw [v7,v2,v5]; simp; omega)
    obtain ⟨q',made',are'⟩ := requirements_written p' x.auxes.deref (by rw [long_']; simp [alloc.vec.Vec.deref])
    have deref_ : x.auxes.deref.val = x.auxes.val := by simp [alloc.vec.Vec.deref]
    rw [deref_] at are'
    have at_2 := put' q' _ are' (by rw [requirements_length,List.length_map])
    obtain ⟨r,t',run,is_⟩ := ih (n+1) m' _ i7 _ m_' then_ (by rw [v7,v2,long]; simp [width,requirements_length]; omega) at_2
    refine ⟨r,t',?_,?_⟩
    · rw [← run]
      unfold write_needs_loop
      refine LoopRounds.more ?_
      have choose : (if xs.isEmpty = true then ok 0#usize else ok size_ : Result Std.Usize) = ok after := by dsimp only [after]; split <;> rfl
      simp only [write_needs_loop.body,is,bind_ok,uncurry,a1,b1,a2,b2,a3,b3,lift,short,core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch,last_ rest i3 (by rw [v3,m_]; rfl),choose,linked,a5,b5,cut,bald_layout_types.DynStringOffset.get]
      simp only [uncurry,made,bind_ok,a7,b7,cut']
      simp only [uncurry,made',bind_ok]
    · have countable : Countable (x :: xs) ↔ Countable xs := by
        simp only [Countable,List.forall_mem_cons]; exact and_iff_right small
      rw [countable]
      rcases is_ with ⟨a,b,eq⟩ | h
      · refine .inl ⟨a,b,?_⟩
        have next_ : next.val = if (xs.map need).isEmpty then 0 else 16+(Writer.requirements (x.auxes.val.map aux)).length := by
          rw [next_,after_,requirements_length,List.length_map]; cases xs <;> rfl
        rw [eq]
        simp only [List.map_cons,Writer.needs,need,← next_,List.append_assoc,List.length_map,count_]
      · exact .inr h

/-- `write_needs` either fills its section with the records of `.gnu.version_r`, or a library has more versions than the format can count. -/
theorem needs_written (t : Slice Std.U8) (s : Slice bald_layout_types.VerNeed) (size : t.val.length = needs_room s.val) :
    ∃ r t', write_needs t s = ok (r,t') ∧
      (r = .Ok () ∧ Countable s.val ∧ bytes t' = Writer.needs (s.val.map need) ∨ (∃ e, r = .Err e) ∧ ¬ Countable s.val) := by
  obtain ⟨r,t',run,eq⟩ := needs_loop s s.val 0 0#usize t 0#usize [] rfl (by simp) rfl (At.new size)
  exact ⟨r,t',by simpa [write_needs,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using run,by simpa using eq⟩

theorem definitions_loop (s : Slice bald_layout_types.VerDef) : ∀ (xs : List bald_layout_types.VerDef) (n : Nat) (m : Std.Usize)
    (t : Slice Std.U8) (off : Std.Usize) (done : List Nat), m.val = n → s.val.drop n = xs → off.val = done.length → At t done (definitions_room xs) →
      ∃ r t', write_definitions_loop ⟨⟨s,n⟩,m⟩ t s off = ok (r,t') ∧
        (r = .Ok () ∧ CountableDefinitions xs ∧ bytes t' = done ++ Writer.defs (xs.map definition) ∨ (∃ e, r = .Err e) ∧ ¬ CountableDefinitions xs) := by
  intro xs
  induction xs with
  | nil =>
    intro n m t off done m_ rest long at_
    refine ⟨.Ok (),t,?_,.inl ⟨rfl,(by intro v mem; cases mem),by rw [At.full (by simpa [definitions_room] using at_)]; simp [Writer.defs]⟩⟩
    unfold write_definitions_loop
    refine LoopRounds.last ?_
    simp only [write_definitions_loop.body,no_item s n m rest,bind_ok,uncurry]
  | cons x xs ih =>
    intro n m t off done m_ rest long at_
    obtain ⟨m',m_',is,then_⟩ := next_item s n m m_ x xs rest
    have wide := t.property
    have size := at_.size
    have all_ := s.property
    have here := place rest
    simp only [definitions_room,List.map_cons,List.sum_cons] at at_ size
    change At t done (28+x.parent_name_offsets.val.length*8+definitions_room xs) at at_
    change _ = _+(28+x.parent_name_offsets.val.length*8+definitions_room xs) at size
    have len_ : (alloc.vec.Vec.len x.parent_name_offsets).val = x.parent_name_offsets.val.length := by simp
    obtain ⟨i1,a1,b1,v1⟩ := Straight.timesSize (alloc.vec.Vec.len x.parent_name_offsets) 8#usize (by rw [len_]; simp; omega)
    obtain ⟨size_,a2,b2,v2⟩ := Straight.plusSize 28#usize i1 (by rw [v1,len_]; simp; omega)
    have v2 : size_.val = 28+x.parent_name_offsets.val.length*8 := by rw [v2,v1,len_]; rfl
    obtain ⟨names,a0,b0,v0⟩ := Straight.plusSize (alloc.vec.Vec.len x.parent_name_offsets) 1#usize (by rw [len_]; simp; omega)
    have v0 : names.val = x.parent_name_offsets.val.length+1 := by rw [v0,len_]; rfl
    obtain ⟨i3,a3,b3,v3⟩ := Straight.plusSize m 1#usize (by simp; omega)
    rcases narrow names with ⟨count,short,count_,small⟩ | ⟨short,big⟩
    case inr =>
      refine ⟨.Err (),t,?_,.inr ⟨⟨_,rfl⟩,fun all => big (by rw [v0]; exact all x (by simp))⟩⟩
      unfold write_definitions_loop
      refine LoopRounds.last ?_
      simp only [write_definitions_loop.body,is,bind_ok,uncurry,a1,b1,a2,b2,a0,b0,lift,short,core.result.Result.map_err,
        write_definitions.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
        write_definitions.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,bald_error.implementation.integer_context,
        core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
    rw [v0] at count_ small
    let after : Std.Usize := if xs.isEmpty then 0#usize else size_
    have after_ : after.val = if xs.isEmpty then 0 else 28+x.parent_name_offsets.val.length*8 := by dsimp only [after]; split <;> simp_all
    obtain ⟨next,linked,next_⟩ := link after (by rw [after_]; split <;> omega)
    obtain ⟨i6,a6,b6,v6⟩ := Straight.plusSize off 20#usize (by simp; omega)
    obtain ⟨p,back,cut,long_,put⟩ := part (n := 20) (room := 8+(x.parent_name_offsets.val.length*8+definitions_room xs))
      (by rw [show 20+(8+(x.parent_name_offsets.val.length*8+definitions_room xs)) = 28+x.parent_name_offsets.val.length*8+definitions_room xs by omega]; exact at_) off i6 long v6
    obtain ⟨q,made,are⟩ := definition_written p x count next long_
    have at_1 := put q _ are (by simp [width])
    obtain ⟨i7,a7,b7,v7⟩ := Straight.plusSize off 28#usize (by simp; omega)
    obtain ⟨p',back',cut',long_',put'⟩ := part at_1 i6 i7 (by rw [v6,long]; simp [width]) (by rw [v7,v6]; simp)
    let more : Std.U32 := if x.parent_name_offsets.val.isEmpty then 0#u32 else 8#u32
    obtain ⟨q',made',are'⟩ := name_written p' x.name_off more long_'
    have at_2 := put' q' _ are' (by simp [width])
    obtain ⟨i9,a9,b9,v9⟩ := Straight.plusSize off size_ (by rw [v2]; omega)
    obtain ⟨p2,back2,cut2,long2,put2⟩ := part at_2 i7 i9 (by rw [v7,long]; simp [width]) (by rw [v9,v2,v7]; simp; omega)
    obtain ⟨q2,made2,are2⟩ := parents_written p2 x.parent_name_offsets.deref (by rw [long2]; simp [alloc.vec.Vec.deref])
    have deref_ : x.parent_name_offsets.deref.val = x.parent_name_offsets.val := by simp [alloc.vec.Vec.deref]
    rw [deref_] at are2
    have at_3 := put2 q2 _ are2 (by rw [names_length,List.length_map])
    obtain ⟨r,t',run,is_⟩ := ih (n+1) m' _ i9 _ m_' then_ (by rw [v9,v2,long]; simp [width,names_length]; omega) at_3
    refine ⟨r,t',?_,?_⟩
    · rw [← run]
      unfold write_definitions_loop
      refine LoopRounds.more ?_
      have choose : (if xs.isEmpty = true then ok 0#usize else ok size_ : Result Std.Usize) = ok after := by dsimp only [after]; split <;> rfl
      have none_ : alloc.vec.Vec.is_empty x.parent_name_offsets = ok x.parent_name_offsets.val.isEmpty := by
        simp only [alloc.vec.Vec.is_empty,alloc.vec.Vec.length]
        exact congrArg ok (by rw [Bool.eq_iff_iff]; simp)
      have choose' : (if x.parent_name_offsets.val.isEmpty = true then ok (back q,0#u32) else ok (back q,8#u32) : Result (Slice Std.U8 × Std.U32)) = ok (back q,more) := by
        dsimp only [more]; split <;> rfl
      simp only [write_definitions_loop.body,is,bind_ok,uncurry,a1,b1,a2,b2,a0,b0,a3,b3,lift,short,core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch,last_ rest i3 (by rw [v3,m_]; rfl),choose,linked,a6,b6,cut,bald_layout_types.DynStringOffset.get]
      simp only [uncurry,made,none_,bind_ok,choose']
      simp only [uncurry,a7,b7,cut',bind_ok]
      simp only [uncurry,made',bind_ok,a9,b9,cut2]
      simp only [uncurry,made2,bind_ok]
    · have countable : CountableDefinitions (x :: xs) ↔ CountableDefinitions xs := by
        simp only [CountableDefinitions,List.forall_mem_cons]; exact and_iff_right small
      rw [countable]
      rcases is_ with ⟨a,b,eq⟩ | h
      · refine .inl ⟨a,b,?_⟩
        have more_ : more.val = if (x.parent_name_offsets.val.map offset).isEmpty then 0 else 8 := by
          dsimp only [more]; cases x.parent_name_offsets.val <;> rfl
        have next_ : next.val = if (xs.map definition).isEmpty then 0 else
            20+(Writer.names (offset x.name_off :: x.parent_name_offsets.val.map offset)).length := by
          rw [next_,after_,names_length,List.length_cons,List.length_map]
          cases xs
          · rfl
          · simp; omega
        simp only [Writer.names,← more_,List.append_assoc] at next_
        rw [eq]
        simp only [List.map_cons,Writer.defs,definition,← next_,Writer.names,← more_,List.append_assoc,List.length_cons,List.length_map,count_]
      · exact .inr h

/-- `write_definitions` either fills its section with the records of `.gnu.version_d`, or a version has more parents than the format can count. -/
theorem definitions_written (t : Slice Std.U8) (s : Slice bald_layout_types.VerDef) (size : t.val.length = definitions_room s.val) :
    ∃ r t', write_definitions t s = ok (r,t') ∧
      (r = .Ok () ∧ CountableDefinitions s.val ∧ bytes t' = Writer.defs (s.val.map definition) ∨ (∃ e, r = .Err e) ∧ ¬ CountableDefinitions s.val) := by
  obtain ⟨r,t',run,eq⟩ := definitions_loop s s.val 0 0#usize t 0#usize [] rfl (by simp) rfl (At.new size)
  exact ⟨r,t',by simpa [write_definitions,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using run,by simpa using eq⟩

/-! # The sizes -/

private theorem sum_ (x y : Std.Usize) : (∃ z, Std.Usize.checked_add x y = some z ∧ z.val = x.val+y.val) ∨
    Std.Usize.checked_add x y = none ∧ Std.Usize.max < x.val+y.val := by
  have := Std.Usize.checked_add_bv_spec x y
  cases h : Std.Usize.checked_add x y with
  | some z => rw [h] at this; exact .inl ⟨z,rfl,this.2.1⟩
  | none => rw [h] at this; exact .inr ⟨rfl,by simpa using this⟩

private theorem product (x y : Std.Usize) : (∃ z, Std.Usize.checked_mul x y = some z ∧ z.val = x.val*y.val) ∨
    Std.Usize.checked_mul x y = none ∧ Std.Usize.max < x.val*y.val := by
  have := Std.Usize.checked_mul_bv_spec x y
  cases h : Std.Usize.checked_mul x y with
  | some z => rw [h] at this; exact .inl ⟨z,rfl,this.2.1⟩
  | none => rw [h] at this; exact .inr ⟨rfl,by simpa using this⟩

/-- An error leaves the function. -/
local macro "fails" : tactic => `(tactic| (
  refine Gives.step fun r back => Gives.ret fun m eq => ?_
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
  rw [← back] at eq
  cases eq))

/-- `needs_size` returns the size that `needs_written` asks for, and only for tables that `write_needs` can fill. -/
theorem needs_sized (s : Slice bald_layout_types.VerNeed) : Gives (needs_size s) fun r => ∀ n, r = .Ok n → n.val = needs_room s.val ∧ Countable s.val := by
  unfold needs_size
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨s,0⟩ : core.slice.iter.Iter bald_layout_types.VerNeed) = it := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using start
  unfold needs_size_loop
  refine Gives.loops (fun q => ∃ n, q.1 = ⟨s,n⟩ ∧ q.2.val = needs_room (s.val.take n) ∧ Countable (s.val.take n)) ?_
    ⟨0,rfl,by simp [needs_room],by simp [Countable]⟩
  rintro ⟨it,total⟩ ⟨n,rfl,total_,small⟩
  dsimp only at total_ ⊢
  unfold needs_size_loop.body
  cases rest : s.val.drop n with
  | nil =>
    simp only [LoopRounds.noItem s n rest,bind_ok,uncurry]
    refine Gives.ret fun m eq => ?_
    cases eq
    rw [List.take_of_length_le (List.drop_eq_nil_iff.mp rest)] at total_ small
    exact ⟨total_,small⟩
  | cons x xs =>
    simp only [(LoopRounds.item s n x xs rest).1,bind_ok,uncurry]
    have len_ : (alloc.vec.Vec.len x.auxes).val = x.auxes.val.length := by simp
    have here : s.val[n]? = some x := by
      have := congrArg (·[0]?) rest
      simpa using this
    have grown : s.val.take (n+1) = s.val.take n ++ [x] := by rw [List.take_add_one,here]; rfl
    rcases narrow (alloc.vec.Vec.len x.auxes) with ⟨count,short,_,fits⟩ | ⟨short,_⟩
    case inr =>
      simp only [short,bind_ok,core.result.Result.map_err,needs_size.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
        needs_size.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,bald_error.implementation.integer_context,
        core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
      fails
    simp only [short,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift]
    rcases product (alloc.vec.Vec.len x.auxes) 16#usize with ⟨z,made,z_⟩ | ⟨made,_⟩
    case inr =>
      simp only [made,core.option.Option.and_then,core.option.Option.Insts.AnyhowContextTNever.context,bind_ok,bind_tc_ok]
      fails
    rcases sum_ z 16#usize with ⟨record,made',record_⟩ | ⟨made',_⟩
    case inr =>
      simp only [made,made',core.option.Option.and_then,needs_size.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize,
        needs_size.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
        core.option.Option.Insts.AnyhowContextTNever.context,bind_ok,bind_tc_ok]
      fails
    simp only [made,made',core.option.Option.and_then,needs_size.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize,
      needs_size.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
      core.option.Option.Insts.AnyhowContextTNever.context,bind_ok,bind_tc_ok]
    rw [len_] at z_ fits
    have record_ : record.val = 16+x.auxes.val.length*16 := by rw [record_,z_]; simp; omega
    obtain ⟨_,linked,_⟩ := link record (by omega)
    simp only [linked,bind_ok]
    rcases sum_ total record with ⟨next,made,next_⟩ | ⟨made,_⟩
    case inr => simp only [made,bind_ok]; fails
    simp only [made,bind_ok]
    refine Gives.ret ⟨n+1,rfl,?_,?_⟩
    · dsimp only; rw [next_,total_,record_,grown]; simp [needs_room]
    · rw [grown]; intro v mem
      rcases List.mem_append.mp mem with mem | mem
      · exact small v mem
      · obtain rfl : v = x := by simpa using mem
        exact fits

/-- `definitions_size` returns the size that `definitions_written` asks for. The parents of each definition are in memory. -/
theorem definitions_sized (s : Slice bald_layout_types.VerDef) (loaded : ∀ v ∈ s.val, 28+v.parent_name_offsets.val.length*8 ≤ Std.Usize.max) :
    Gives (definitions_size s) fun r => ∀ n, r = .Ok n → n.val = definitions_room s.val := by
  unfold definitions_size
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨s,0⟩ : core.slice.iter.Iter bald_layout_types.VerDef) = it := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using start
  unfold definitions_size_loop
  refine Gives.loops (fun q => ∃ n, q.1 = ⟨s,n⟩ ∧ q.2.val = definitions_room (s.val.take n)) ?_ ⟨0,rfl,by simp [definitions_room]⟩
  rintro ⟨it,total⟩ ⟨n,rfl,total_⟩
  dsimp only at total_ ⊢
  unfold definitions_size_loop.body
  cases rest : s.val.drop n with
  | nil =>
    simp only [LoopRounds.noItem s n rest,bind_ok,uncurry]
    refine Gives.ret fun m eq => ?_
    cases eq
    rw [List.take_of_length_le (List.drop_eq_nil_iff.mp rest)] at total_
    exact total_
  | cons x xs =>
    obtain ⟨is,_,mem⟩ := LoopRounds.item s n x xs rest
    have fits := loaded x mem
    have len_ : (alloc.vec.Vec.len x.parent_name_offsets).val = x.parent_name_offsets.val.length := by simp
    have here : s.val[n]? = some x := by
      have := congrArg (·[0]?) rest
      simpa using this
    have grown : s.val.take (n+1) = s.val.take n ++ [x] := by rw [List.take_add_one,here]; rfl
    obtain ⟨i1,a1,b1,v1⟩ := Straight.timesSize (alloc.vec.Vec.len x.parent_name_offsets) 8#usize (by rw [len_]; simp; omega)
    obtain ⟨i2,a2,b2,v2⟩ := Straight.plusSize 28#usize i1 (by rw [v1,len_]; simp; omega)
    have v2 : i2.val = 28+x.parent_name_offsets.val.length*8 := by rw [v2,v1,len_]; rfl
    simp only [is,bind_ok,uncurry,a1,b1,a2,b2,lift]
    rcases sum_ total i2 with ⟨next,made,next_⟩ | ⟨made,_⟩
    case inr =>
      simp only [made,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      fails
    simp only [made,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine Gives.ret ⟨n+1,rfl,?_⟩
    dsimp only; rw [next_,total_,v2,grown]; simp [definitions_room]

#print axioms symbols_written
#print axioms needs_written
#print axioms needs_sized
#print axioms definitions_written
#print axioms definitions_sized

end VersionTables
