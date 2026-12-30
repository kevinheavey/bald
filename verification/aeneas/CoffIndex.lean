import CoffSymbols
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

def external (e : External) : Nat × Nat × Int × Nat := (e.index.val,e.value.val,e.section_number.val,e.sym_type.val)
def view (x : Indexer) : Says := ⟨x.externals.val.map external,x.weaks.val.map (·.val),x.undefined.val.map (·.val),x.common,x.undefined_locals⟩

/-- One more symbol of this storage class. -/
def Says.add (i : Says) (at_ storage : Nat) (sect : Int) (value type : Nat) : Says where
  externals := i.externals ++ if storage = 2 then [(at_,value,sect,type)] else []
  weaks := i.weaks ++ if storage = 105 then [at_] else []
  undefined := i.undefined ++ if storage = 2 ∧ sect = 0 ∧ value = 0 then [at_] else []
  common := i.common || decide (storage = 2 ∧ sect = 0 ∧ value ≠ 0)
  locals := i.locals || decide (storage ≠ 2 ∧ storage ≠ 105 ∧ storage ≠ 0 ∧ sect = 0)

/-- **What one symbol adds to the index.** -/
theorem note_says {x y : Indexer} {at_ : Std.U32} {s : bald_coff_types.Symbol} (run : Indexer.note x at_ s = ok y) :
    view y = (view x).add at_.val s.storage_class.val s.section_number.val s.value.val s.sym_type.val := by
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
  have rest : view y = ⟨v.val.map external,v1.val.map (·.val),v2.val.map (·.val),b,b1⟩ := by
    simp only [uncurry_apply_pair] at run
    obtain ⟨_,_,run⟩ := PartialLoop.bound run
    repeat' (split at run <;> try (obtain ⟨_,_,run⟩ := PartialLoop.bound run))
    all_goals (simp only [Result.ok.injEq] at run; subst run; rfl)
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

/-- The index of the rows of the Lean linker, if nothing declares a section. -/
structure Lists (rows : List PeLink.Row) (i : Says) : Prop where
  externals : i.externals = (rows.filter (·.storage == 2)).map fun r => (r.place,r.value,r.sect,r.type)
  weaks : i.weaks = (rows.filter (·.storage == 105)).map (·.place)
  /-- Names that the object needs. -/
  undefined : i.undefined = (rows.filter fun r => r.storage == 2 && r.sect == 0 && r.value == 0).map (·.place)
  /-- Whether there is common storage. -/
  common : i.common = rows.any fun r => r.storage == 2 && r.sect == 0 && r.value != 0
  locals : i.locals = rows.any fun r => r.storage != 2 && r.storage != 105 && r.storage != 0 && r.sect == 0 && !r.declares

def Says.row (i : Says) (r : PeLink.Row) : Says := if r.declares then i else i.add r.place r.storage r.sect r.value r.type

theorem lists_all (rows : List PeLink.Row) : Lists rows (rows.foldl Says.row {}) := by
  have step {rows : List PeLink.Row} {i : Says} (l : Lists rows i) (r : PeLink.Row) : Lists (rows ++ [r]) (i.row r) := by
    obtain ⟨a,b,c,d,e⟩ := l
    unfold Says.row
    cases kind : r.declares with
    | true =>
      obtain ⟨st,se⟩ : r.storage = 104 ∧ r.sect = 0 := by simpa [PeLink.Row.declares] using kind
      refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [a,b,c,d,e,st,se,kind]
    | false =>
      refine ⟨?_,?_,?_,?_,?_⟩
      · by_cases h : r.storage = 2 <;> simp [Says.add,a,h]
      · by_cases h : r.storage = 105 <;> simp [Says.add,b,h]
      · by_cases h : r.storage = 2 <;> by_cases k : r.sect = 0 <;> by_cases m : r.value = 0 <;> simp [Says.add,c,h,k,m]
      · by_cases h : r.storage = 2 <;> by_cases k : r.sect = 0 <;> by_cases m : r.value = 0 <;> simp [Says.add,d,h,k,m]
      · by_cases h : r.storage = 2 <;> by_cases k : r.sect = 0 <;> by_cases m : r.storage = 105 <;> by_cases n : r.storage = 0 <;> simp [Says.add,e,h,k,m,n,kind]
  have all : ∀ (more done_ : List PeLink.Row) (i : Says), Lists done_ i → Lists (done_ ++ more) (more.foldl Says.row i) := by
    intro more
    induction more with
    | nil => intro done_ i l; simpa using l
    | cons r more ih => intro done_ i l; simpa using ih _ _ (step l r)
  simpa using all rows [] {} ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms note_says
end CoffIndex
