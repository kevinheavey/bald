import EhField

/-! The search table of unwind records, `.eh_frame_hdr`. It has a row for every FDE with a nonempty range, and each stored
displacement leads back to its address, or there is no table. -/
open Aeneas Aeneas.Std Result bald_elf_replace_eh
namespace EhRows
open EhField RelativeWord
set_option linter.unusedSimpArgs false

/-- The start of a function in memory, for the encodings that can go in a table: relative to the field, or absolute. -/
def start (data : List Std.U8) (address : Nat) (fde : Fde) : Option Nat :=
  (field data fde.begin.val fde.encoding.val).bind fun v =>
    if fde.encoding.val / 16 = 1 then
      if address + fde.begin.val < 2^64 then some (((address + fde.begin.val : Nat) + v) % 2^64).toNat else none
    else if fde.encoding.val / 16 = 0 then some (v % 2^64).toNat else none

/-- The rows of the FDEs in order: where the function starts and where the FDE is. An empty range has no row. -/
def rows (data : List Std.U8) (address : Nat) : List Fde → Option (List (Nat × Nat))
  | [] => some []
  | fde :: rest => (field data fde.range.val fde.encoding.val).bind fun size =>
      if size = 0 then rows data address rest
      else (start data address fde).bind fun pc =>
        if address + fde.start.val < 2^64 then (rows data address rest).map ((pc,address + fde.start.val) :: ·) else none

theorem high (e : Std.U8) : (e &&& 240#u8).val = e.val / 16 * 16 := by
  have all : ∀ x : BitVec 8, (x &&& 240#8).toNat = x.toNat / 16 * 16 := by decide
  exact all e.bv

theorem near (x y : Std.U64) : (U64.checked_add x y = none ∧ ¬x.val + y.val < 2^64) ∨
    ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val ∧ x.val + y.val < 2^64 := by
  rcases Stub.add x y with ⟨h,a⟩ | ⟨z,h,a,b⟩
  · exact .inl ⟨h,by scalar_tac⟩
  · exact .inr ⟨z,h,a,by scalar_tac⟩

theorem start_ok (data : Slice Std.U8) (fde : Fde) (address : Std.U64) :
    ∃ o, initial_location data fde address = ok o ∧ o.map UScalar.val = start data.val address.val fde := by
  obtain ⟨o,run,is⟩ := read_ok data fde.begin fde.encoding
  unfold start
  rw [← is]
  cases o with
  | none => exact ⟨none,by simp [initial_location,run,core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
  | some v =>
    have cast : (UScalar.cast .U64 fde.begin : Std.U64).val = fde.begin.val := by simp
    have top := high fde.encoding
    unfold initial_location
    simp only [run,bind_ok,core.option.Try.branch,lift,Option.map_some,Option.bind_some]
    generalize fde.encoding &&& 240#u8 = k at top
    split
    · have one : fde.encoding.val / 16 = 1 := by change 16 = _ at top; omega
      simp only [one,ite_true]
      rcases near address (UScalar.cast .U64 fde.begin) with ⟨h,no⟩ | ⟨z,h,eq,lt⟩
      · rw [cast] at no
        exact ⟨none,by simp [h,core.option.FromResidual.from_residual],by simp; omega⟩
      · rw [cast] at eq lt
        refine ⟨some (U64.wrapping_add_signed z v),by simp only [h,bind_ok],?_⟩
        simp only [lt,ite_true,Option.map_some,Option.some.injEq]
        have := Stub.wraps z v
        rw [eq] at this
        omega
    · have zero : fde.encoding.val / 16 = 0 := by change 0 = _ at top; omega
      refine ⟨_,rfl,?_⟩
      simp [zero]
    · rename_i a b
      have a' : fde.encoding.val / 16 ≠ 1 := fun h => a (UScalar.eq_of_val_eq (top.trans (by rw [h]; rfl)))
      have b' : fde.encoding.val / 16 ≠ 0 := fun h => b (UScalar.eq_of_val_eq (top.trans (by rw [h]; rfl)))
      exact ⟨none,rfl,by simp [a',b']⟩

theorem range_ok (data : Slice Std.U8) (fde : Fde) :
    ∃ o, range_of data fde = ok o ∧ (o.map fun r => decide (r = 0#u64)) =
      (field data.val fde.range.val fde.encoding.val).map fun v => decide (v = 0) := by
  obtain ⟨o,run,is⟩ := read_ok data fde.range (fde.encoding &&& 15#u8)
  have same : field data.val fde.range.val (fde.encoding &&& 15#u8).val = field data.val fde.range.val fde.encoding.val := by
    rw [nibble]; simp [field,form]
  rw [← same,← is]
  cases o with
  | none => exact ⟨none,by simp [range_of,lift,run,core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
  | some v =>
    refine ⟨some (IScalar.hcast .U64 v),by simp only [range_of,lift,bind_ok,run,core.option.Try.branch],?_⟩
    simp only [Option.map_some,Option.some.injEq,decide_eq_decide]
    have lo := v.hmin; have hi := v.hmax
    have val : (IScalar.hcast .U64 v : Std.U64).val = (v.val % 2^64).toNat := by simp
    constructor
    · intro h
      have : (IScalar.hcast .U64 v : Std.U64).val = 0 := by rw [h]; rfl
      simp only [IScalarTy.I64_numBits_eq] at lo hi
      omega
    · intro h; apply UScalar.eq_of_val_eq; rw [val,h]; rfl

def plain (r : Std.U64 × Std.U64) : Nat × Nat := (r.1.val,r.2.val)

/-- The loop adds the rows of the FDEs that are left, or stops at one that cannot be read. -/
theorem collected (data : Slice Std.U8) (address : Std.U64) (fdes : Slice Fde) (n i : Nat) (left : fdes.val.length - i = n) :
    ∀ table : alloc.vec.Vec (Std.U64 × Std.U64), table.val.length + n ≤ Std.Usize.max →
    ∃ o out, append_header_entries_loop ⟨fdes,i⟩ address table data = ok (o,out) ∧
      match rows data.val address.val (fdes.val.drop i) with
      | some more => o = .Ok () ∧ out.val.map plain = table.val.map plain ++ more ∧ out.val.length ≤ table.val.length + n
      | none => o ≠ .Ok () := by
  induction n generalizing i with
  | zero =>
    intro table _
    have stop : core.slice.iter.IteratorSliceIter.next ⟨fdes,i⟩ = ok (none,⟨fdes,i⟩) :=
      dite_eq_right (show ¬i < fdes.val.length by omega)
    refine ⟨.Ok (),table,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp [rows]⟩
    rw [append_header_entries_loop,loop.eq_1]
    simp only [append_header_entries_loop.body,uncurry,stop,bind_ok]
  | succ n ih =>
    intro table room
    have lt : i < fdes.val.length := by omega
    have adv : core.slice.iter.IteratorSliceIter.next ⟨fdes,i⟩ = ok (some fdes.val[i],⟨fdes,i+1⟩) :=
      dite_eq_left (show i < fdes.val.length from lt)
    rw [List.drop_eq_getElem_cons lt]
    generalize fdes.val[i] = fde at adv
    obtain ⟨r,size,nonzero⟩ := range_ok data fde
    simp only [rows]
    cases f : field data.val fde.range.val fde.encoding.val with
    | none =>
      rw [f] at nonzero
      obtain rfl : r = none := by cases r <;> simp_all
      refine ⟨.Err .Malformed,table,?_,by simp⟩
      rw [append_header_entries_loop,loop.eq_1]
      simp only [append_header_entries_loop.body,uncurry,adv,bind_ok,size,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok]
    | some v =>
      rw [f] at nonzero
      obtain ⟨r,rfl⟩ : ∃ x, r = some x := by cases r <;> simp_all
      simp only [Option.map_some,Option.some.injEq,decide_eq_decide] at nonzero
      simp only [Option.bind_some]
      by_cases z : v = 0
      · have step : append_header_entries_loop.body address data ⟨fdes,i⟩ table = ok (.cont (⟨fdes,i+1⟩,table)) := by
          simp only [append_header_entries_loop.body,uncurry,adv,bind_ok,size,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,nonzero.mpr z,bne_self_eq_false,
            Bool.false_eq_true,ite_false]
        obtain ⟨o,out,run,is⟩ := ih (i+1) (by omega) table (by omega)
        refine ⟨o,out,?_,?_⟩
        · rw [append_header_entries_loop,loop.eq_1]; simp only [step,bind_ok]; exact run
        · simp only [z,ite_true]
          split at is
          · exact ⟨is.1,is.2.1,by omega⟩
          · exact is
      · simp only [z,ite_false]
        have keep := bne_iff_ne.mpr (mt nonzero.mp z)
        obtain ⟨p,first,at_⟩ := start_ok data fde address
        rw [← at_]
        cases p with
        | none =>
          refine ⟨.Err .Malformed,table,?_,by simp⟩
          rw [append_header_entries_loop,loop.eq_1]
          simp only [append_header_entries_loop.body,uncurry,adv,bind_ok,size,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,keep,ite_true,first,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok]
        | some pc =>
          have cast : (UScalar.cast .U64 fde.start : Std.U64).val = fde.start.val := by simp
          simp only [Option.map_some,Option.bind_some]
          rcases near address (UScalar.cast .U64 fde.start) with ⟨h,no⟩ | ⟨w,h,eq,ok_⟩
          · rw [cast] at no
            refine ⟨.Err .DoesNotFit,table,?_,by simp only [no,ite_false]; simp⟩
            rw [append_header_entries_loop,loop.eq_1]
            simp only [append_header_entries_loop.body,uncurry,adv,bind_ok,size,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,keep,ite_true,first,lift,h,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok]
          · rw [cast] at eq ok_
            obtain ⟨table',push,grown⟩ := Straight.result (alloc.vec.Vec.push_spec table (pc,w) (by scalar_tac))
            have step : append_header_entries_loop.body address data ⟨fdes,i⟩ table = ok (.cont (⟨fdes,i+1⟩,table')) := by
              simp only [append_header_entries_loop.body,uncurry,adv,bind_ok,size,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,keep,ite_true,first,lift,h,push]
            obtain ⟨o,out,run,is⟩ := ih (i+1) (by omega) table' (by rw [grown]; simp; omega)
            refine ⟨o,out,?_,?_⟩
            · rw [append_header_entries_loop,loop.eq_1]; simp only [step,bind_ok]; exact run
            · simp only [ok_,ite_true]
              cases more : rows data.val address.val (fdes.val.drop (i+1)) with
              | none => rw [more] at is; exact is
              | some l =>
                rw [more] at is
                simp only [Option.map_some]
                refine ⟨is.1,?_,?_⟩
                · rw [is.2.1,grown]; simp [plain,eq]
                · have := is.2.2; rw [grown] at this; simp at this; omega

/-- The rows of a table being rebuilt or updated, for any number of FDEs. -/
theorem rows_collected (frames : Frames) (address : Std.U64) (table : alloc.vec.Vec (Std.U64 × Std.U64))
    (room : table.val.length + frames.fdes.val.length ≤ Std.Usize.max) :
    ∃ o out, append_header_entries frames address table = ok (o,out) ∧
      match rows frames.data.val address.val frames.fdes.val with
      | some more => o = .Ok () ∧ out.val.map plain = table.val.map plain ++ more
      | none => o ≠ .Ok () := by
  obtain ⟨o,out,run,is⟩ := collected frames.data address frames.fdes.slice _ 0 rfl table (by simpa using (show table.val.length + frames.fdes.slice.val.length ≤ _ from room))
  refine ⟨o,out,?_,?_⟩
  · have into : alloc.vec.IntoIteratorSharedVec.into_iter frames.fdes = ok ⟨frames.fdes.slice,0⟩ := by
      simp only [alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter]
      exact congrArg (fun s => ok (⟨s,0⟩ : core.slice.iter.Iter Fde)) (Slice.ext _ _ (Slice.from_val _ _))
    simp only [append_header_entries,into,bind_ok]
    exact run
  · rw [List.drop_zero] at is
    change match rows frames.data.val address.val frames.fdes.slice.val with | some more => _ | none => _
    split at is
    · exact ⟨is.1,is.2.1⟩
    · exact is

/-- The rows as stored: each has the displacements from the start of the table to the function and to its FDE. -/
inductive Stands (address : Nat) : List (Nat × Nat) → List Std.U8 → Prop
  | nil : Stands address [] []
  | row {pc fde a b rest more} : Points address pc a → Points address fde b → Stands address more rest →
      Stands address ((pc,fde) :: more) (a ++ b ++ rest)

/-- No displacement of four bytes leads to the target. -/
def Far (base target : Nat) : Prop := ∀ b, ¬Points base target b

theorem encoded_rows (address : Std.U64) (table : Slice (Std.U64 × Std.U64)) (n i : Nat) (left : table.val.length - i = n) :
    ∀ out : alloc.vec.Vec Std.U8, out.val.length + 8 * n ≤ Std.Usize.max →
    ∃ o, encode_header_loop ⟨table,i⟩ address out = ok o ∧ match o with
      | some w => ∃ l, w.val = out.val ++ l ∧ Stands address.val ((table.val.drop i).map plain) l ∧ l.length = 8 * n
      | none => ∃ r ∈ table.val, Far address.val r.1.val ∨ Far address.val r.2.val := by
  induction n generalizing i with
  | zero =>
    intro out _
    have stop : core.slice.iter.IteratorSliceIter.next ⟨table,i⟩ = ok (none,⟨table,i⟩) :=
      dite_eq_right (show ¬i < table.val.length by omega)
    refine ⟨some out,?_,[],by simp,by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil,rfl⟩
    rw [encode_header_loop,loop.eq_1]
    simp only [encode_header_loop.body,uncurry,stop,bind_ok]
  | succ n ih =>
    intro out room
    have lt : i < table.val.length := by omega
    have adv : core.slice.iter.IteratorSliceIter.next ⟨table,i⟩ = ok (some table.val[i],⟨table,i+1⟩) :=
      dite_eq_left (show i < table.val.length from lt)
    have mem : table.val[i] ∈ table.val := List.getElem_mem lt
    rw [List.drop_eq_getElem_cons lt]
    generalize table.val[i] = r at adv mem
    obtain ⟨pc,fde⟩ := r
    rcases pointer address pc with ⟨x,first,px⟩ | ⟨first,far⟩
    · rcases pointer address fde with ⟨y,second,py⟩ | ⟨second,far⟩
      · have lx : (Array.to_slice (core.num.I32.to_le_bytes x)).val.length = 4 := (congrArg _ (slice_of _)).trans px.1
        have ly : (Array.to_slice (core.num.I32.to_le_bytes y)).val.length = 4 := (congrArg _ (slice_of _)).trans py.1
        obtain ⟨u,e1,g1⟩ := grow out (Array.to_slice (core.num.I32.to_le_bytes x)) (by omega)
        obtain ⟨w,e2,g2⟩ := grow u (Array.to_slice (core.num.I32.to_le_bytes y)) (by rw [g1,List.length_append]; omega)
        have step : encode_header_loop.body address ⟨table,i⟩ out = ok (.cont (⟨table,i+1⟩,w)) := by
          simp only [encode_header_loop.body,uncurry,adv,bind_ok,lift,first,second,core.result.Result.ok,core.option.Try.branch,e1,e2]
        obtain ⟨o,run,is⟩ := ih (i+1) (by omega) w (by rw [g2,g1]; simp only [List.length_append]; omega)
        refine ⟨o,?_,?_⟩
        · rw [encode_header_loop,loop.eq_1]; simp only [step,bind_ok]; exact run
        · cases o with
          | none => exact is
          | some z =>
            obtain ⟨l,eq,st,len⟩ := is
            rw [slice_of] at g1 g2
            refine ⟨_ ++ _ ++ l,by rw [eq,g2,g1]; simp only [List.append_assoc],.row px py st,?_⟩
            simp only [List.length_append]
            have := px.1; have := py.1; omega
      · refine ⟨none,?_,_,mem,.inr far⟩
        rw [encode_header_loop,loop.eq_1]
        simp only [encode_header_loop.body,uncurry,adv,bind_ok,lift,first,second,core.result.Result.ok,core.option.Try.branch,
          core.option.FromResidual.from_residual]
    · refine ⟨none,?_,_,mem,.inl far⟩
      rw [encode_header_loop,loop.eq_1]
      simp only [encode_header_loop.body,uncurry,adv,bind_ok,lift,first,core.result.Result.ok,core.option.Try.branch,
        core.option.FromResidual.from_residual]

/-- The table as a consumer reads it: version 1, a relative pointer to the frames, a count of four bytes, and rows relative to
the table. Without one, some address is out of reach. -/
theorem header_exact (table : Slice (Std.U64 × Std.U64)) (frames address : Std.U64)
    (room : 12 + table.val.length * 8 ≤ Std.Usize.max) :
    ∃ o, encode_header table frames address = ok o ∧ match o with
      | some w => ∃ p c l, w.val = [1#u8,0x1b#u8,3#u8,0x3b#u8] ++ p ++ c ++ l ∧ address.val + 4 < 2^64 ∧
          Points (address.val + 4) frames.val p ∧ c.length = 4 ∧ number false c = table.val.length ∧
          Stands address.val (table.val.map plain) l ∧ l.length = 8 * table.val.length
      | none => 2^64 ≤ address.val + 4 ∨ Far (address.val + 4) frames.val ∨ 2^32 ≤ table.val.length ∨
          ∃ r ∈ table.val, Far address.val r.1.val ∨ Far address.val r.2.val := by
  obtain ⟨size,a1,a1',v1⟩ := Straight.timesSize (Slice.len table) 8#usize (by simp; omega)
  obtain ⟨all,a2,a2',v2⟩ := Straight.plusSize 12#usize size (by rw [v1]; simpa using room)
  have empty : (alloc.vec.Vec.with_capacity Std.U8 all).val = [] := rfl
  obtain ⟨w1,e1,g1⟩ := grow (alloc.vec.Vec.with_capacity Std.U8 all) (Array.to_slice (Array.make 4#usize [1#u8,27#u8,3#u8,59#u8]))
    (by rw [empty]; simp [Array.to_slice,Array.make]; scalar_tac)
  replace g1 : w1.val = [1#u8,0x1b#u8,3#u8,0x3b#u8] := by rw [g1,empty]; simp [Array.to_slice,Array.make]
  rcases near address 4#u64 with ⟨h,no⟩ | ⟨z,h,eq,lt⟩
  · refine ⟨none,?_,.inl (by simpa using no)⟩
    simp only [encode_header,lift,bind_ok,a1,a1',a2,a2',e1,h,core.option.Try.branch,core.option.FromResidual.from_residual]
  replace eq : z.val = address.val + 4 := eq
  replace lt : address.val + 4 < 2^64 := lt
  rcases pointer z frames with ⟨x,to_,px⟩ | ⟨to_,far⟩
  · have lx : (Array.to_slice (core.num.I32.to_le_bytes x)).val.length = 4 := (congrArg _ (slice_of _)).trans px.1
    obtain ⟨w2,e2,g2⟩ := grow w1 (Array.to_slice (core.num.I32.to_le_bytes x)) (by rw [g1,lx]; simp; omega)
    have len : (Slice.len table).val = table.val.length := by simp
    rcases counted (Slice.len table) with ⟨y,c,vy,_⟩ | ⟨c,big⟩
    rotate_left
    · refine ⟨none,?_,.inr (.inr (.inl (len ▸ big)))⟩
      simp only [encode_header,lift,bind_ok,a1,a1',a2,a2',e1,h,core.option.Try.branch,to_,core.result.Result.ok,e2,c,
        core.option.FromResidual.from_residual]
    · rw [len] at vy
      have ly : (Array.to_slice (core.num.U32.to_le_bytes y)).val.length = 4 := by simp [Array.to_slice]
      obtain ⟨w3,e3,g3⟩ := grow w2 (Array.to_slice (core.num.U32.to_le_bytes y)) (by rw [g2,g1,List.length_append,lx,ly]; simp; omega)
      obtain ⟨o,run,is⟩ := encoded_rows address table _ 0 rfl w3 (by rw [g3,g2,g1]; simp only [List.length_append,lx,ly]; simp; omega)
      refine ⟨o,?_,?_⟩
      · have into : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter table = ok ⟨table,0⟩ := rfl
        simp only [encode_header,lift,bind_ok,a1,a1',a2,a2',e1,h,core.option.Try.branch,to_,core.result.Result.ok,e2,c,e3,into,run]
      · cases o with
        | none => exact .inr (.inr (.inr is))
        | some w =>
          obtain ⟨l,e,st,ll⟩ := is
          refine ⟨_,_,l,by rw [e,g3,g2,g1,slice_of,slice_of],lt,eq ▸ px,by simp,?_,by simpa using st,by simpa using ll⟩
          rw [number,ite_eq_right (by decide)]
          exact congrArg _ ((LeFields.value32 y).trans vy)
  · refine ⟨none,?_,.inr (.inl (eq ▸ far))⟩
    simp only [encode_header,lift,bind_ok,a1,a1',a2,a2',e1,h,core.option.Try.branch,to_,core.result.Result.ok,
      core.option.FromResidual.from_residual]

/-- An FDE keeps the distance from its second field back to its CIE. A CIE that is after it, or too far before, is refused. -/
theorem cie_pointer_exact (fde cie : Std.Usize) : ∃ o, cie_pointer fde cie = ok o ∧
    o.map UScalar.val = if cie.val ≤ fde.val ∧ fde.val + 4 - cie.val < 2^32 then some (fde.val + 4 - cie.val) else none := by
  have spec := Std.Usize.checked_sub_bv_spec fde cie
  unfold cie_pointer
  simp only [lift,bind_ok]
  cases h : Usize.checked_sub fde cie with
  | none =>
    rw [h] at spec
    exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],
      by rw [ite_eq_right (fun c => by have := c.1; simp only at spec; omega)]; rfl⟩
  | some d =>
    rw [h] at spec
    simp only at spec
    simp only [core.option.Try.branch,bind_ok]
    rcases counted d with ⟨y,run,eq,_⟩ | ⟨run,big⟩
    · have four := Std.U32.checked_add_bv_spec y 4#u32
      refine ⟨U32.checked_add y 4#u32,by simp only [run,bind_ok,core.result.Result.ok],?_⟩
      cases a : U32.checked_add y 4#u32 with
      | none =>
        rw [a] at four
        rw [ite_eq_right (fun c => by have := c.2; simp only at four; scalar_tac)]; rfl
      | some z =>
        rw [a] at four
        simp only at four
        have v : z.val = y.val + 4 := four.2.1
        have := four.1
        rw [ite_eq_left ⟨by omega,by scalar_tac⟩]
        simp only [Option.map_some,Option.some.injEq]; omega
    · exact ⟨none,by simp only [run,bind_ok,core.result.Result.ok,core.option.FromResidual.from_residual],
        by rw [ite_eq_right (fun c => by have := c.2; omega)]; rfl⟩

#print axioms cie_pointer_exact
#print axioms rows_collected
#print axioms header_exact

end EhRows
