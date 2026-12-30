import CoffSymbols
import LinkFields
import PartialLoop
import PeLinkChain

/-! What Bald's index of an object's symbols lists: the external symbols, and which of them are undefined or weak. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
namespace CoffIndex

/-- An index in numbers. An external symbol has its row, value, section and type. -/
structure Says where
  externals : List (Nat × Nat × Int × Nat) := []
  weaks : List Nat := []
  undefined : List Nat := []
  common : Bool := false
  locals : Bool := false
  features : List Nat := []

/-- The bytes of a name can be those of `@feat.00`: they are, or it is in the string table. -/
def featured (raw : List Std.U8) : Bool := decide (raw = [64#u8,102#u8,101#u8,97#u8,116#u8,46#u8,48#u8,48#u8] ∨ Relr.Elf.number (LinkBytes.bytes raw) 0 4 = 0)

def external (e : External) : Nat × Nat × Int × Nat := (e.index.val,e.value.val,e.section_number.val,e.sym_type.val)
def view (x : Indexer) : Says := ⟨x.externals.val.map external,x.weaks.val.map (·.val),x.undefined.val.map (·.val),x.common,x.undefined_locals,x.features.val.map (·.val)⟩

/-- One more symbol of this storage class. -/
def Says.add (i : Says) (at_ storage : Nat) (sect : Int) (value type : Nat) (feature : Bool) : Says where
  externals := i.externals ++ if storage = 2 then [(at_,value,sect,type)] else []
  weaks := i.weaks ++ if storage = 105 then [at_] else []
  undefined := i.undefined ++ if storage = 2 ∧ sect = 0 ∧ value = 0 then [at_] else []
  common := i.common || decide (storage = 2 ∧ sect = 0 ∧ value ≠ 0)
  locals := i.locals || decide (storage ≠ 2 ∧ storage ≠ 105 ∧ storage ≠ 0 ∧ sect = 0)
  features := i.features ++ if sect = -1 ∧ feature then [at_] else []

private theorem array {n : Std.Usize} (a b : Std.Array Std.U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  have eq := core.slice.cmp.PartialEqSlice.eq_u8 a.to_slice b.to_slice
  simp only [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,
    Array.val_to_slice,Array.length_to_slice,ite_true] at eq ⊢
  rw [ite_eq_left (show a.length = b.length from a.property.trans b.property.symm)]
  refine eq.trans (congrArg ok ?_)
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
  exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

/-- **What one symbol adds to the index.** -/
theorem note_says {x y : Indexer} {at_ : Std.U32} {s : bald_coff_types.Symbol} (run : Indexer.note x at_ s = ok y) :
    view y = (view x).add at_.val s.storage_class.val s.section_number.val s.value.val s.sym_type.val (featured s.name_raw.val) := by
  have c2 : s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL ↔ s.storage_class.val = 2 := by
    rw [UScalar.eq_equiv]; simp [bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL]
  have c105 : s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL ↔ s.storage_class.val = 105 := by
    rw [UScalar.eq_equiv]; simp [bald_coff_types.IMAGE_SYM_CLASS_WEAK_EXTERNAL]
  have c0 : (s.storage_class != 0#u8) = decide (s.storage_class.val ≠ 0) := by
    by_cases h : s.storage_class = 0#u8
    · simp [h]
    · have : s.storage_class.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
      simp [h,this]
  have undef : s.section_number = bald_coff_types.IMAGE_SYM_UNDEFINED ↔ s.section_number.val = 0 := by
    rw [IScalar.eq_equiv]; simp [bald_coff_types.IMAGE_SYM_UNDEFINED]
  have zero : s.value = 0#u32 ↔ s.value.val = 0 := by rw [UScalar.eq_equiv]; simp
  unfold Indexer.note at run
  obtain ⟨⟨v,v1,v2,v3,b,b1⟩,first,run⟩ := PartialLoop.bound run
  -- The features come last and touch nothing else.
  have rest : view y = ⟨v.val.map external,v1.val.map (·.val),v2.val.map (·.val),b,b1,
      v3.val.map (·.val) ++ if s.section_number.val = -1 ∧ featured s.name_raw.val then [at_.val] else []⟩ := by
    simp only [uncurry_apply_pair] at run
    have absolute : s.section_number = bald_coff_types.IMAGE_SYM_ABSOLUTE ↔ s.section_number.val = -1 := by
      rw [IScalar.eq_equiv]; simp [bald_coff_types.IMAGE_SYM_ABSOLUTE]
    have len : s.name_raw.val.length = 8 := s.name_raw.property
    have raw : Stub.field s.name_raw.to_slice.val 0 8 = s.name_raw.val := by
      rw [Stub.field,List.drop_zero,Array.val_to_slice,List.take_of_length_le (Nat.le_of_eq len)]
    obtain ⟨o,off,ov⟩ := CoffSymbols.offset_exact (data := s.name_raw.to_slice) (q := 0) (s := s) raw.symm (by rw [Array.val_to_slice,len])
    rw [Array.val_to_slice] at ov
    by_cases yes : s.section_number.val = -1
    · rw [ite_eq_left (absolute.mpr yes),array,bind_ok] at run
      by_cases plain : s.name_raw.val = [64#u8,102#u8,101#u8,97#u8,116#u8,46#u8,48#u8,48#u8]
      · rw [ite_eq_left (by simpa using plain)] at run
        obtain ⟨w,push,run⟩ := PartialLoop.bound run
        have push := PartialLoop.pushed w push
        simp only [Result.ok.injEq] at run; subst run
        simp [view,push,yes,featured,plain]
      · rw [ite_eq_right (by simpa using plain),off,bind_ok] at run
        by_cases long : Relr.Elf.number (LinkBytes.bytes s.name_raw.val) 0 4 = 0
        · rw [ite_eq_left long] at ov
          cases o with
          | none => simp at ov
          | some n =>
          obtain ⟨w,push,run⟩ := PartialLoop.bound ((ite_eq_left rfl).symm.trans run)
          have push := PartialLoop.pushed w push
          simp only [Result.ok.injEq] at run; subst run
          simp [view,push,yes,featured,long]
        · rw [ite_eq_right long] at ov
          cases o with
          | some n => simp at ov
          | none =>
          simp only [core.option.Option.is_some,Option.isSome,Bool.false_eq_true,ite_false,Result.ok.injEq] at run; subst run
          simp [view,yes,featured,plain,long]
    · rw [ite_eq_right (fun h => yes (absolute.mp h))] at run
      simp only [Result.ok.injEq] at run; subst run
      simp [view,yes]
  rw [rest]
  by_cases ext : s.storage_class.val = 2
  · rw [ite_eq_left (c2.mpr ext)] at first
    obtain ⟨w,push,first⟩ := PartialLoop.bound first
    have push := PartialLoop.pushed w push
    obtain ⟨⟨u,c⟩,inner,first⟩ := PartialLoop.bound first
    simp only [uncurry_apply_pair,Result.ok.injEq,Prod.mk.injEq] at first
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := first
    by_cases none_ : s.section_number.val = 0
    · rw [ite_eq_left (undef.mpr none_)] at inner
      by_cases empty : s.value.val = 0
      · rw [ite_eq_left (zero.mpr empty)] at inner
        obtain ⟨u',push',inner⟩ := PartialLoop.bound inner
        have push' := PartialLoop.pushed u' push'
        simp only [Result.ok.injEq,Prod.mk.injEq] at inner
        obtain ⟨rfl,rfl⟩ := inner
        simp [Says.add,view,external,push,push',ext,none_,empty]
      · rw [ite_eq_right (fun h => empty (zero.mp h))] at inner
        simp only [Result.ok.injEq,Prod.mk.injEq] at inner
        obtain ⟨rfl,rfl⟩ := inner
        simp [Says.add,view,external,push,ext,none_,empty]
    · rw [ite_eq_right (fun h => none_ (undef.mp h))] at inner
      simp only [Result.ok.injEq,Prod.mk.injEq] at inner
      obtain ⟨rfl,rfl⟩ := inner
      simp [Says.add,view,external,push,ext,none_]
  · rw [ite_eq_right (fun h => ext (c2.mp h))] at first
    obtain ⟨⟨u,c⟩,inner,first⟩ := PartialLoop.bound first
    simp only [uncurry_apply_pair,Result.ok.injEq,Prod.mk.injEq] at first
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := first
    by_cases weak : s.storage_class.val = 105
    · rw [ite_eq_left (c105.mpr weak)] at inner
      obtain ⟨u',push',inner⟩ := PartialLoop.bound inner
      have push' := PartialLoop.pushed u' push'
      simp only [Result.ok.injEq,Prod.mk.injEq] at inner
      obtain ⟨rfl,rfl⟩ := inner
      simp [Says.add,view,push',weak]
    · rw [ite_eq_right (fun h => weak (c105.mp h))] at inner
      obtain ⟨d,here,inner⟩ := PartialLoop.bound inner
      simp only [Result.ok.injEq,Prod.mk.injEq] at inner
      obtain ⟨rfl,rfl⟩ := inner
      have here : d = decide (s.storage_class.val ≠ 0 ∧ s.section_number.val = 0) := by
        by_cases none_ : s.section_number.val = 0
        · rw [ite_eq_left (undef.mpr none_),Result.ok.injEq,c0] at here
          rw [← here]; simp [none_]
        · rw [ite_eq_right (fun h => none_ (undef.mp h)),Result.ok.injEq] at here
          rw [← here]; simp [none_]
      rw [here]
      simp [Says.add,view,ext,weak]

/-- The index of the rows of the Lean linker. A symbol that declares a section is not in it. -/
structure Lists (pick : Nat → Bool) (rows : List PeLink.Row) (i : Says) : Prop where
  externals : i.externals = (rows.filter (·.storage == 2)).map fun r => (r.place,r.value,r.sect,r.type)
  weaks : i.weaks = (rows.filter (·.storage == 105)).map (·.place)
  /-- Names that the object needs. -/
  undefined : i.undefined = (rows.filter fun r => r.storage == 2 && r.sect == 0 && r.value == 0).map (·.place)
  /-- Whether there is common storage. -/
  common : i.common = rows.any fun r => r.storage == 2 && r.sect == 0 && r.value != 0
  locals : i.locals = rows.any fun r => r.storage != 2 && r.storage != 105 && r.storage != 0 && r.sect == 0 && !r.declares
  /-- The absolute symbols that can be `@feat.00`. -/
  features : i.features = (rows.filter fun r => r.sect == -1 && pick r.place).map (·.place)

/-- One more row. `pick` says which names can be `@feat.00`. -/
def Says.row (pick : Nat → Bool) (i : Says) (r : PeLink.Row) : Says := if r.declares then i else i.add r.place r.storage r.sect r.value r.type (pick r.place)

theorem Lists.step {pick : Nat → Bool} {rows : List PeLink.Row} {i : Says} (l : Lists pick rows i) (r : PeLink.Row) : Lists pick (rows ++ [r]) (i.row pick r) := by
  obtain ⟨a,b,c,d,e,f⟩ := l
  unfold Says.row
  cases kind : r.declares with
  | true =>
    obtain ⟨st,se⟩ : r.storage = 104 ∧ r.sect = 0 := by simpa [PeLink.Row.declares] using kind
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp [a,b,c,d,e,f,st,se,kind]
  | false =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · by_cases h : r.storage = 2 <;> simp [Says.add,a,h]
    · by_cases h : r.storage = 105 <;> simp [Says.add,b,h]
    · by_cases h : r.storage = 2 <;> by_cases k : r.sect = 0 <;> by_cases m : r.value = 0 <;> simp [Says.add,c,h,k,m]
    · by_cases h : r.storage = 2 <;> by_cases k : r.sect = 0 <;> by_cases m : r.value = 0 <;> simp [Says.add,d,h,k,m]
    · by_cases h : r.storage = 2 <;> by_cases k : r.sect = 0 <;> by_cases m : r.storage = 105 <;> by_cases n : r.storage = 0 <;> simp [Says.add,e,h,k,m,n,kind]
    · by_cases h : r.sect = -1 <;> cases k : pick r.place <;> simp [Says.add,f,h,k]

theorem lists_all (pick : Nat → Bool) (rows : List PeLink.Row) : Lists pick rows (rows.foldl (Says.row pick) {}) := by
  have all : ∀ (more done_ : List PeLink.Row) (i : Says), Lists pick done_ i → Lists pick (done_ ++ more) (more.foldl (Says.row pick) i) := by
    intro more
    induction more with
    | nil => intro done_ i l; simpa using l
    | cons r more ih => intro done_ i l; simpa using ih _ _ (l.step r)
  simpa using all rows [] {} ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms note_says
end CoffIndex
