import CoffNames

/-! A symbol of a section that its object doesn't have declares an empty one. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open Stub (field)
open LinkBytes (bytes)
open CoffRecords CoffSymbols CoffNames
namespace CoffDeclare
set_option linter.unusedSimpArgs false

/-- The flags that Bald gives such a section. -/
def flags (value : Std.U32) : Std.U32 :=
  ((if value = 0#u32 then bald_coff_types.IMAGE_SCN_CNT_INITIALIZED_DATA ||| bald_coff_types.IMAGE_SCN_MEM_READ ||| bald_coff_types.IMAGE_SCN_MEM_WRITE else value)
    ||| 3145728#u32) &&& ~~~ bald_coff_types.IMAGE_SCN_LNK_NRELOC_OVFL

/-- A header without contents. -/
structure Empty (s : bald_coff_types.SectionHeader) : Prop where
  extent : s.virtual_size.val = 0
  address : s.virtual_address.val = 0
  size : s.size_of_raw_data.val = 0
  data : s.pointer_to_raw_data.val = 0
  relocations : s.pointer_to_relocations.val = 0
  count : s.number_of_relocations.val = 0

theorem empty_exact (full : Slice Std.U8) (value : Std.U32) : ∃ s, bald_coff_types.SectionHeader.empty_declaration full value = ok s ∧ Empty s ∧
    s.name.val = full.val.take 8 ++ List.replicate (8-full.val.length) 0#u8 ∧ s.characteristics = flags value := by
  have eight : (core.cmp.impls.OrdUsize.min (Slice.len full) 8#usize).val = min full.val.length 8 := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> simp_all; omega
  generalize hm : core.cmp.impls.OrdUsize.min (Slice.len full) 8#usize = m at eight
  obtain ⟨a,ra,av⟩ := Stub.head full m (by omega)
  have z : (Array.repeat 8#usize 0#u8).to_slice.val = List.replicate 8 0#u8 := by simp [Array.repeat]
  have le : m.val ≤ (Array.repeat 8#usize 0#u8).to_slice.val.length := by rw [z,List.length_replicate]; omega
  have run : bald_coff_types.SectionHeader.empty_declaration full value = ok
      { «name» := Array.from_slice (Array.repeat 8#usize 0#u8) (.from (List.setSlice! (Array.repeat 8#usize 0#u8).to_slice.val 0 a.val) (by simp; scalar_tac)),
        virtual_size := 0#u32, virtual_address := 0#u32, size_of_raw_data := 0#u32, pointer_to_raw_data := 0#u32, pointer_to_relocations := 0#u32,
        pointer_to_line_numbers := 0#u32, number_of_relocations := 0#u16, number_of_line_numbers := 0#u16, characteristics := flags value } := by
    have take : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) full ⟨m⟩ = ok a := ra
    have same : (Slice.from ((Array.repeat 8#usize 0#u8).to_slice.val.slice 0 m.val) (by scalar_tac)).len = a.len := by
      apply UScalar.eq_of_val_eq
      simp [List.slice,av]; omega
    unfold bald_coff_types.SectionHeader.empty_declaration
    simp only [lift,hm,core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,le,take,core.slice.Slice.copy_from_slice,same,ite_true,bind_ok,bind_tc_ok,uncurry_apply_pair]
    by_cases z : value = 0#u32
    · simp [z,flags,bald_coff_types.SectionHeader.Insts.CoreDefaultDefault.default,core.default.DefaultArray.default]; exact ⟨rfl,rfl⟩
    · simp [z,flags,bald_coff_types.SectionHeader.Insts.CoreDefaultDefault.default,core.default.DefaultArray.default]; exact ⟨rfl,rfl⟩
  refine ⟨_,run,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
  have len : a.val.length = min full.val.length 8 := by rw [av,List.length_take]; omega
  have whole : (List.setSlice! (List.replicate 8 0#u8) 0 a.val) = full.val.take 8 ++ List.replicate (8-full.val.length) 0#u8 := by
    have : a.val = full.val.take 8 := by rw [av,eight]; simp [List.take_eq_take_iff,Nat.min_comm]
    simp only [List.setSlice!,this,List.length_replicate,List.length_take,List.take_zero,List.nil_append,List.drop_replicate]
    rw [List.take_of_length_le (by rw [List.length_take]; omega)]
    congr 2; omega
  rw [Array.from_slice_val _ _ (by simp)]
  simp only [Slice.from_val,z]
  exact whole

abbrev Sections := section_headers.SectionHeaders

/-- The headers, whether they are those of the file or a changed copy. -/
def Sections.list (c : Sections) : List bald_coff_types.SectionHeader :=
  match c with
  | .Borrowed s => s.val
  | .Owned v => v.val

theorem deref_ok (c : Sections) : ∃ s, section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref c = ok s ∧ s.val = c.list := by
  cases c with
  | Borrowed s => exact ⟨s,rfl,rfl⟩
  | Owned v => exact ⟨v.deref,rfl,by simp [Sections.list,alloc.vec.Vec.deref]⟩

theorem push_exact (c : Sections) (x : bald_coff_types.SectionHeader) (room : c.list.length+1 ≤ Std.Usize.max) :
    ∃ d, section_headers.SectionHeaders.push c x = ok d ∧ Sections.list d = c.list ++ [x] := by
  have grow (v : alloc.vec.Vec bald_coff_types.SectionHeader) (is : v.val = c.list) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = c.list ++ [x] := by
    obtain ⟨w,run,wv⟩ := Straight.result (alloc.vec.Vec.push_spec v x (by simp only [alloc.vec.Vec.length,is]; omega))
    exact ⟨w,run,by rw [wv,is]⟩
  unfold section_headers.SectionHeaders.push
  cases c with
  | Borrowed s =>
    obtain ⟨v,copy,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec bald_coff_types.SectionHeader.Insts.CoreCloneClone s fun _ _ => rfl)
    obtain ⟨w,run,wv⟩ := grow v (by rw [same]; rfl)
    exact ⟨.Owned w,by simp only [alloc.borrow.Cow.to_mut,Slice.Insts.AllocBorrowToOwnedVec,Slice.Insts.AllocBorrowToOwnedVec.to_owned,copy,run,
      bind_ok,bind_tc_ok,uncurry_apply_pair],wv⟩
  | Owned v =>
    obtain ⟨w,run,wv⟩ := grow v rfl
    exact ⟨.Owned w,by simp only [alloc.borrow.Cow.to_mut,run,bind_ok,bind_tc_ok,uncurry_apply_pair],wv⟩

/-! ### The same section in the Lean linker -/

/-- What the flags say about the alignment. -/
def alignOf (flags : Nat) : Option Nat :=
  if PeLink.hasFlag flags 8 then some 1 else if flags/2^20 % 16 = 0 then none else some (2^(flags/2^20 % 16-1))

private theorem mid_bits : ∀ k < 32, (0x00f00000#32).getLsbD k = decide (20 ≤ k ∧ k < 24) := by decide
private theorem other_bits : ∀ k < 32, (0xff0fffff#32).getLsbD k = !decide (20 ≤ k ∧ k < 24) := by decide

private theorem mid_part (b : BitVec 32) : b.toNat/2^20 % 16 * 2^20 = (b &&& 0x00f00000#32).toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.mul_comm,Nat.testBit_two_pow_mul,show 16 = 2^4 by rfl,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,BitVec.testBit_toNat,BitVec.testBit_toNat,
    BitVec.getLsbD_and]
  by_cases lt : k < 32
  · rw [mid_bits k lt]
    by_cases a : 20 ≤ k
    · by_cases c : k < 24
      · simp [a,c,show k-20 < 4 by omega,show k-20+20 = k by omega]
      · simp [a,c,show ¬ k-20 < 4 by omega]
    · simp [a]
  · rw [BitVec.getLsbD_of_ge b k (by omega)]
    simp only [Bool.false_and,Bool.and_eq_false_iff,decide_eq_false_iff_not]
    omega

theorem withoutAlign_bits (b : BitVec 32) : PeLink.withoutAlign b.toNat = (b &&& 0xff0fffff#32).toNat := by
  have sum : (b &&& 0xff0fffff#32) + (b &&& 0x00f00000#32) = b := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,mid_bits k hk,other_bits k hk]
      cases b.getLsbD k <;> cases decide (20 ≤ k ∧ k < 24) <;> rfl
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_and,mid_bits k hk,other_bits k hk,BitVec.getLsbD_zero]
      cases b.getLsbD k <;> cases decide (20 ≤ k ∧ k < 24) <;> rfl
  unfold PeLink.withoutAlign
  rw [mid_part,BitVec.eq_sub_iff_add_eq.mpr sum,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_and]; exact Nat.and_le_left)]

theorem flags_exact {row : PeLink.Row} {value : Std.U32} (is : value.val = row.value) :
    PeLink.withoutAlign (flags value).val = (PeLink.declared row).flags ∧ alignOf (flags value).val = (PeLink.declared row).align := by
  have named : flags value = ⟨((if value = 0#u32 then 0xc0000040#32 else value.bv) ||| 0x00300000#32) &&& 0xfeffffff#32⟩ := by
    unfold flags
    by_cases z : value = 0#u32 <;> simp only [z,ite_true,ite_false,bald_coff_types.IMAGE_SCN_CNT_INITIALIZED_DATA,bald_coff_types.IMAGE_SCN_MEM_READ,
      bald_coff_types.IMAGE_SCN_MEM_WRITE,bald_coff_types.IMAGE_SCN_LNK_NRELOC_OVFL] <;> rfl
  have zero : value = 0#u32 ↔ row.value = 0 := by rw [← is]; exact ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  have eight (b : BitVec 32) : PeLink.hasFlag (((b ||| 0x00300000#32) &&& 0xfeffffff#32).toNat) 8 = PeLink.hasFlag b.toNat 8 := by
    unfold PeLink.hasFlag
    have : ((b ||| 0x00300000#32) &&& 0xfeffffff#32) &&& 8#32 = b &&& 8#32 := by
      rw [BitVec.and_assoc,show 0xfeffffff#32 &&& 8#32 = 8#32 by decide]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have : ∀ k < 32, (8#32).getLsbD k = true → (0x00300000#32).getLsbD k = false := by decide
      simp only [BitVec.getLsbD_or,BitVec.getLsbD_and]
      cases c : (8#32).getLsbD k
      · simp
      · simp [this k hk c]
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_and,BitVec.toNat_and (x := b),show (8#32).toNat = 8 by rfl] at this
    rw [this]
  have code (b : BitVec 32) : ((b ||| 0x00300000#32) &&& 0xfeffffff#32).toNat/2^20 % 16 = b.toNat/2^20 % 16 ||| 3 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or,show 16 = 2^4 by rfl,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,
      BitVec.testBit_toNat,BitVec.testBit_toNat]
    by_cases lt : k < 4
    · have mask : ∀ k < 4, (0xfeffffff#32).getLsbD (k+20) = true ∧ (0x00300000#32).getLsbD (k+20) = Nat.testBit 3 k := by decide
      simp [lt,(mask k lt).1,(mask k lt).2]
    · have : Nat.testBit 3 k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2^4) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [lt,this]
  have rest (b : BitVec 32) : PeLink.withoutAlign ((b ||| 0x00300000#32) &&& 0xfeffffff#32).toNat = b.toNat &&& 0xfe0fffff := by
    have mask : ∀ k < 32, ((0x00300000#32).getLsbD k && ((0xfeffffff#32).getLsbD k && (0xff0fffff#32).getLsbD k)) = false ∧
        ((0xfeffffff#32).getLsbD k && (0xff0fffff#32).getLsbD k) = (0xfe0fffff#32).getLsbD k := by decide
    rw [withoutAlign_bits,show 0xfe0fffff = (0xfe0fffff#32).toNat by rfl,← BitVec.toNat_and]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    obtain ⟨m1,m2⟩ := mask k hk
    rw [m2] at m1
    simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,Bool.and_assoc,Bool.and_or_distrib_right,m1,m2,Bool.or_false]
  have pos (n : Nat) : ¬ (n ||| 3) = 0 := by
    intro z
    have := congrArg (Nat.testBit · 0) z
    simp [Nat.testBit_or] at this
  rw [named]
  change PeLink.withoutAlign (BitVec.toNat _) = _ ∧ alignOf (BitVec.toNat _) = _
  unfold alignOf PeLink.declared
  rw [rest,eight,code]
  simp only [pos,ite_false]
  by_cases z : value = 0#u32
  · rw [ite_eq_left z,zero.mp z]
    decide
  · have : value.bv.toNat = row.value := is
    rw [ite_eq_right z,this,ite_eq_right (by simpa using fun e => z (zero.mpr e))]
    refine ⟨rfl,?_⟩
    cases PeLink.hasFlag row.value 8 <;> rfl

/-- `s` is the section that the row declares. -/
structure Declared (row : PeLink.Row) (s : bald_coff_types.SectionHeader) : Prop where
  empty : Empty s
  title : text (cut s.name.val) = (PeLink.declared row).name
  flags : PeLink.withoutAlign s.characteristics.val = (PeLink.declared row).flags
  align : alignOf s.characteristics.val = (PeLink.declared row).align

private theorem cut_none (l : List Std.U8) : ∀ x ∈ cut l, x ≠ 0#u8 := by
  intro x h
  have := List.all_takeWhile (l := l) (p := (· != 0#u8))
  simpa using List.all_eq_true.mp this x h

theorem text_take (l : List Std.U8) (n : Nat) : text (l.take n) = String.ofList ((text l).toList.take n) := by
  unfold text CoreLink.spell CoreLink.ofLetters
  simp [bytes,List.map_take]

/-- **Bald adds the section that the Lean linker adds,** and puts the symbol at its start. -/
theorem declare_exact {data : Slice Std.U8} {h : PeLink.Header} {place : Nat} {row : PeLink.Row} {s : bald_coff_types.Symbol} {t : StringTable}
    (strings : Strings data h t) (d : Decoded data h place s) (read : PeLink.rowAt (bytes data.val) h place = .ok row) (fits : h.row place+8 ≤ data.val.length)
    (c : Sections) (room : c.list.length+1 < 2^31) :
    ∃ e n x, declare_section c s t.bytes = ok (.Ok (),e,{ s with value := 0#u32, section_number := n }) ∧ Sections.list e = c.list ++ [x] ∧
      n.val = c.list.length+1 ∧ Declared row x := by
  have r := row_exact d read
  obtain ⟨o,u,v,off,bound,ended,name_⟩ := title_exact strings d read fits declare_section.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeShared4SliceU8 t.bytes
    fun _ => rfl
  obtain ⟨x,made,empty,xn,xf⟩ := empty_exact v s.value
  have top : 2^31 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨e,pushed,ev⟩ := push_exact c x (by omega)
  obtain ⟨l,view,lv⟩ := deref_ok e
  have len : (Slice.len l).val = c.list.length+1 := by simp [lv,ev]
  refine ⟨e,UScalar.hcast .I32 (Slice.len l),x,?_,ev,?_,empty,?_,?_,?_⟩
  · have whole : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice Std.U8)) s.name_raw () = ok s.name_raw.to_slice := rfl
    unfold declare_section
    simp only [off,whole,bound,ended,made,pushed,view,I32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,len,room,ite_true,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
  · rw [UScalar.hcast_val_eq,len]
    simp only [IScalarTy.numBits]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  · have clean : ∀ y ∈ v.val, y ≠ 0#u8 := by
      obtain ⟨w,run,is⟩ := until_exact u
      rw [ended] at run
      have run : v = w := by simpa using run
      rw [run,is]; exact cut_none _
    have : cut x.name.val = v.val.take 8 := cut_split xn (fun y hy => clean y (List.mem_of_mem_take hy)) (by
      cases 8-v.val.length with
      | zero => exact .inl rfl
      | succ n => exact .inr rfl)
    rw [this,text_take]
    unfold PeLink.declared
    dsimp only
    rw [name_]
  · rw [xf]; exact (flags_exact r.value).1
  · rw [xf]; exact (flags_exact r.value).2

#print axioms empty_exact
#print axioms push_exact
#print axioms flags_exact
#print axioms withoutAlign_bits
#print axioms declare_exact
end CoffDeclare
