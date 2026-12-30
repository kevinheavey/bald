import CoffRecords

/-! The loop over an object's symbol table: Bald accepts each symbol that the Lean linker accepts, and goes on after its auxiliary records. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open Stub (field unsigned)
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords
namespace CoffSymbols
set_option linter.unusedSimpArgs false

private theorem cast_wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  have width : UScalarTy.U32.numBits ≤ UScalarTy.Usize.numBits := by have := System.Platform.numBits_eq; simp [UScalarTy.numBits]
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) width))

private theorem positive {x : Std.I32} (pos : 0 < x.val) : (IScalar.hcast .Usize x : Std.Usize).val = x.val.toNat := by
  have top : x.val < 2^31 := by have := x.hBounds; simp at this; omega
  rw [IScalar.hcast_val_eq]
  congr 1
  refine Int.emod_eq_of_lt (by omega) (Int.lt_of_lt_of_le top ?_)
  have := System.Platform.numBits_eq
  rcases this with e | e <;> simp [UScalarTy.numBits,e]

/-! ### Names -/

/-- Bald takes a name from the string table exactly if the first four of its eight bytes are zero. -/
theorem offset_exact {data : Slice Std.U8} {q : Nat} {s : bald_coff_types.Symbol} (is : s.name_raw.val = field data.val q 8) (room : q+8 ≤ data.val.length) :
    ∃ o, bald_coff_types.Symbol.long_name_offset s = ok o ∧
      o.map (·.val) = if number (bytes data.val) q 4 = 0 then some (number (bytes data.val) (q+4) 4) else none := by
  obtain ⟨h4,cut,hv⟩ := Stub.head s.name_raw.to_slice 4#usize (by have := s.name_raw.property; simp)
  have hv : h4.val = field data.val q 4 := by
    have : s.name_raw.to_slice.val = s.name_raw.val := by simp
    rw [hv,this,is]; simp [field,List.take_take]
  obtain ⟨a,b,c,d,four⟩ : ∃ a b c d, field data.val q 4 = [a,b,c,d] := by
    have : (field data.val q 4).length = 4 := by rw [field,List.length_take,List.length_drop]; omega
    match field data.val q 4, this with
    | [a,b,c,d], _ => exact ⟨a,b,c,d,rfl⟩
  have zero : (number (bytes data.val) q 4 = 0) ↔ (a = 0#u8 ∧ b = 0#u8 ∧ c = 0#u8 ∧ d = 0#u8) := by
    rw [LinkFields.number_unsigned _ _ _ (by omega),four]
    simp only [unsigned]
    have z (x : Std.U8) : x = 0#u8 ↔ x.val = 0 := ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
    rw [z,z,z,z]
    omega
  have same : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 h4 (Array.repeat 4#usize 0#u8) =
      ok (decide (number (bytes data.val) q 4 = 0)) := by
    unfold core.array.equality.SliceArray.eq
    rw [hv,four]
    have rep : (Array.repeat 4#usize 0#u8).val = [0#u8,0#u8,0#u8,0#u8] := by simp [Array.repeat]
    rw [rep]
    simp only [List.length_cons,List.length_nil,ite_true,List.zip_cons_cons,List.zip_nil_right,zero]
    by_cases ha : a = 0#u8 <;> by_cases hb : b = 0#u8 <;> by_cases hc : c = 0#u8 <;> by_cases hd : d = 0#u8 <;>
      simp [List.allM,List.anyM,core.cmp.PartialEqU8,ha,hb,hc,hd] <;> rfl
  have run : bald_coff_types.Symbol.long_name_offset s = core.bool.Bool.then
      bald_coff_types.Symbol.long_name_offset.closure.Insts.CoreOpsFunctionFnOnceTupleUsize (decide (number (bytes data.val) q 4 = 0)) s := by
    unfold bald_coff_types.Symbol.long_name_offset
    simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,cut,bind_ok,bind_tc_ok,same]
  rw [run]
  unfold core.bool.Bool.then
  by_cases long : number (bytes data.val) q 4 = 0
  · have is : s.name_raw.val = field data.val q (8#usize : Std.Usize).val := is
    obtain ⟨x4,r4,a4⟩ := byte s.name_raw is 4#usize (by decide)
    obtain ⟨x5,r5,a5⟩ := byte s.name_raw is 5#usize (by decide)
    obtain ⟨x6,r6,a6⟩ := byte s.name_raw is 6#usize (by decide)
    obtain ⟨x7,r7,a7⟩ := byte s.name_raw is 7#usize (by decide)
    simp only [UScalar.ofNatCore_val_eq] at a4 a5 a6 a7
    refine ⟨some (UScalar.cast .Usize (core.num.U32.from_le_bytes (Array.make 4#usize [x4,x5,x6,x7]))),?_,?_⟩
    · simp only [long,decide_true,ite_true,bald_coff_types.Symbol.long_name_offset.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once,r4,r5,r6,r7,lift,
        bind_ok,bind_tc_ok]
    · rw [ite_eq_left long,Option.map_some,cast_wide,number4 (q := q+4) a4 a5 a6 a7]
  · exact ⟨none,by simp [long],by rw [ite_eq_right long]; rfl⟩

/-- If the Lean linker finds a name in the string table, Bald's table has the same bytes, and the end of every such name. -/
def Strings (data : Slice Std.U8) (h : PeLink.Header) (t : StringTable) : Prop :=
  ∀ offset text, PeLink.longName (bytes data.val) h offset = .ok text → 4 ≤ offset ∧ (∃ n, t.last_nul = some n ∧ offset ≤ n.val) ∧
    t.bytes.val = field data.val (h.table+h.rows*h.width) (number (bytes data.val) (h.table+h.rows*h.width) 4)

/-- The table lies in the file. -/
def Window (data : Slice Std.U8) (t : StringTable) : Prop :=
  t.bytes.val = field data.val t.start.val t.bytes.val.length ∧ t.start.val+t.bytes.val.length ≤ data.val.length

private theorem check_ok {t : StringTable} {offset n : Std.Usize} (object kind : Str) (i : Std.Usize) (four : 4 ≤ offset.val) (last : t.last_nul = some n)
    (le : offset.val ≤ n.val) : StringTable.check t object offset kind i = ok (.Ok ()) := by
  have a : ¬ offset < 4#usize := by simp only [UScalar.lt_equiv,UScalar.ofNatCore_val_eq]; omega
  have b : ¬ offset > n := by simp only [gt_iff_lt,UScalar.lt_equiv]; omega
  unfold StringTable.check
  simp [a,last,core.option.Option.is_none_or,StringTable.check.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool,
    StringTable.check.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,b]

/-- What the Lean linker does for a name in the string table. -/
theorem long_read {data : Slice Std.U8} {h : PeLink.Header} {place : Nat} {row : PeLink.Row} (read : PeLink.rowAt (bytes data.val) h place = .ok row) :
    number (bytes data.val) (h.row place) 4 = 0 →
      PeLink.longName (bytes data.val) h (number (bytes data.val) (h.row place+4) 4) = .ok row.name := by
  intro zero
  unfold PeLink.rowAt at read
  obtain ⟨z,hz,read⟩ := CoreLink.bind_ok.mp read
  dsimp only at read
  have : z = 0 := (PeLink.field_ok hz).2.trans zero
  subst this
  simp only [beq_self_eq_true,ite_true] at read
  obtain ⟨o,ho,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨text,found,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  cases read
  rw [← (PeLink.field_ok ho).2]
  exact found

/-- **Bald accepts a symbol that the Lean linker accepts,** and the next one is after its auxiliary records. -/
theorem end_exact {data : Slice Std.U8} {h : PeLink.Header} {t : StringTable} {i nsec nsym : Std.Usize} {row : PeLink.Row} {s : bald_coff_types.Symbol}
    (text : Str) (strings : Strings data h t) (d : Decoded data h i.val s) (read : PeLink.rowAt (bytes data.val) h i.val = .ok row)
    (sections : nsec.val = h.sections) (rows : nsym.val = h.rows) (inside : row.sect ≤ h.sections) (room : i.val+row.aux < h.rows)
    (fits : h.row i.val+8 ≤ data.val.length) :
    ∃ v, symbol_end text t s i (nsec,nsym) = ok (.Ok v) ∧ v.val = i.val+1+row.aux := by
  have r := row_exact d read
  have aux : (UScalar.cast .Usize s.aux_count : Std.Usize).val = row.aux := by
    rw [UScalar.cast_val_eq,← r.aux]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le s.aux_count.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  have small : row.aux < 256 := by rw [← r.aux]; exact s.aux_count.bv.isLt
  obtain ⟨i2,p1,p2,iv⟩ := Straight.plusSize 1#usize (UScalar.cast .Usize s.aux_count) (by rw [aux]; scalar_tac)
  rw [aux] at iv
  simp only [UScalar.ofNatCore_val_eq] at iv
  obtain ⟨v,sum,vv⟩ : ∃ z : Std.Usize, Usize.checked_add i i2 = some z ∧ z.val = i.val+i2.val := by
    have spec := Usize.checked_add_bv_spec i i2
    cases e : Usize.checked_add i i2 with
    | none => rw [e] at spec; simp at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
  have fine : ¬ v > nsym := by simp only [gt_iff_lt,UScalar.lt_equiv]; omega
  obtain ⟨o,off,ov⟩ := offset_exact d.text fits
  have known : ∀ offset, o = some offset → StringTable.check t text offset (toStr "symbol") i = ok (.Ok ()) := by
    rintro offset rfl
    by_cases long : number (bytes data.val) (h.row i.val) 4 = 0
    · rw [ite_eq_left long,Option.map_some] at ov
      obtain ⟨four,⟨n,hn,le⟩,_⟩ := strings _ _ (long_read read long)
      rw [← Option.some.inj ov] at four le
      exact check_ok text (toStr "symbol") i four hn le
    · rw [ite_eq_right long] at ov; cases ov
  refine ⟨v,?_,by omega⟩
  unfold symbol_end
  have sect := r.sect
  by_cases pos : s.section_number > 0#i32
  · have : ¬ (IScalar.hcast .Usize s.section_number : Std.Usize) > nsec := by
      have p : 0 < s.section_number.val := by simpa using pos
      rw [gt_iff_lt,UScalar.lt_equiv,positive p]
      omega
    simp only [lift,bind_ok,bind_tc_ok,uncurry_apply_pair,pos,this,ite_true,ite_false,p1,p2,sum,core.option.Option.Insts.AnyhowContextTNever.context,
      core.result.Result.Insts.CoreOpsTry.branch,fine,off]
    cases o with
    | none => rfl
    | some offset => dsimp only; rw [known _ rfl]; simp
  · simp only [lift,bind_ok,bind_tc_ok,uncurry_apply_pair,pos,ite_true,ite_false,p1,p2,sum,core.option.Option.Insts.AnyhowContextTNever.context,
      core.result.Result.Insts.CoreOpsTry.branch,fine,off]
    cases o with
    | none => rfl
    | some offset => dsimp only; rw [known _ rfl]; simp

/-! ### What Bald notes on the way -/

/-- None of the lists is longer than `k`. -/
structure Short (x : Indexer) (k : Nat) : Prop where
  externals : x.externals.val.length ≤ k
  weaks : x.weaks.val.length ≤ k
  undefined : x.undefined.val.length ≤ k
  features : x.features.val.length ≤ k

private theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) {k : Nat} (short : v.val.length ≤ k) (room : k < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val.length ≤ k+1 := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))
  exact ⟨w,run,by rw [is]; simpa using short⟩

private theorem all_ok {α : Type} {f : α → Result Bool} (each : ∀ x, ∃ b, f x = ok b) : ∀ l : List α, ∃ b, List.allM f l = ok b
  | [] => ⟨true,rfl⟩
  | x :: l => by
    obtain ⟨b,run⟩ := each x
    obtain ⟨c,rest⟩ := all_ok each l
    rw [List.allM,run]
    cases b with
    | true => exact ⟨c,by simpa using rest⟩
    | false => exact ⟨false,by simp; rfl⟩

theorem index_ok {x : Indexer} {k : Nat} (short : Short x k) (room : k < Std.Usize.max) (at_ : Std.U32) {s : bald_coff_types.Symbol} {o}
    (off : bald_coff_types.Symbol.long_name_offset s = ok o) : ∃ y, Indexer.note x at_ s = ok y ∧ Short y (k+1) := by
  obtain ⟨b,eqs⟩ : ∃ b, core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.name_raw
      (Array.make 8#usize [64#u8, 102#u8, 101#u8, 97#u8, 116#u8, 46#u8, 48#u8, 48#u8]) = ok b := by
    unfold core.array.equality.PartialEqArray.eq
    split
    · exact all_ok (fun _ => ⟨_,by simp [core.cmp.PartialEqU8]; rfl⟩) _
    · exact ⟨_,rfl⟩
  obtain ⟨v1,p1,l1⟩ := push_ok x.externals ({ index := at_, value := s.value, section_number := s.section_number, sym_type := s.sym_type } : External) short.externals room
  obtain ⟨v2,p2,l2⟩ := push_ok x.undefined at_ short.undefined room
  obtain ⟨v3,p3,l3⟩ := push_ok x.weaks at_ short.weaks room
  obtain ⟨v4,p4,l4⟩ := push_ok x.features at_ short.features room
  have a := short.externals
  have c := short.weaks
  have d := short.undefined
  have e := short.features
  have apart : ¬ bald_coff_types.IMAGE_SYM_UNDEFINED = bald_coff_types.IMAGE_SYM_ABSOLUTE := by
    simp [bald_coff_types.IMAGE_SYM_UNDEFINED,bald_coff_types.IMAGE_SYM_ABSOLUTE]
  have apart' : ¬ bald_coff_types.IMAGE_SYM_ABSOLUTE = bald_coff_types.IMAGE_SYM_UNDEFINED := fun e => apart e.symm
  have other : ¬ bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL := by
    simp [bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL,bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL]
  have other' : ¬ bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL = bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL := fun e => other e.symm
  unfold Indexer.note
  by_cases c1 : s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL <;>
    by_cases c2 : s.section_number = bald_coff_types.IMAGE_SYM_UNDEFINED <;> by_cases c3 : s.value = 0#u32 <;>
    by_cases c4 : s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL <;> cases b <;>
    by_cases c5 : s.section_number = bald_coff_types.IMAGE_SYM_ABSOLUTE <;> cases o <;>
    (try simp only [c2,c3,c5] at p1) <;>
    simp only [c1,c2,c3,c4,c5,p1,p2,p3,p4,eqs,off,ite_true,ite_false,bind_ok,bind_tc_ok,uncurry_apply_pair,Bool.false_eq_true,core.option.Option.is_some,
      Option.isSome] <;>
    simp [p4,apart,apart',other,other'] <;>
    refine ⟨?_,?_,?_,?_⟩ <;> dsimp only <;> omega

#print axioms index_ok
#print axioms end_exact
#print axioms offset_exact
end CoffSymbols
