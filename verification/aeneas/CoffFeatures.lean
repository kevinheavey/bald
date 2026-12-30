import CoffEach
import CoffSpelled
import CoffTable
import CoffTitles

/-! What `@feat.00` says of an object. -/
open Aeneas Aeneas.Std Result bald_coff
open LinkBytes (bytes)
open Relr.Elf (number)
open Stub (field)
open CoffRecords CoffNames CoffLoop CoffTable
namespace CoffFeatures

def title : List Std.U8 := [64#u8,102#u8,101#u8,97#u8,116#u8,46#u8,48#u8,48#u8]
private theorem title_text : text title = "@feat.00" := by decide +kernel

/-- The Lean linker takes the value of each such symbol, so the last one counts. -/
def next (v : Nat) (r : PeLink.Row) : Nat := if r.sect == -1 && r.name == "@feat.00" then r.value else v

/-- The index has every symbol with this name. -/
private theorem listed {data : Slice Std.U8} {h : PeLink.Header} {r : PeLink.Row} (read : PeLink.rowAt (bytes data.val) h r.place = .ok r) (fits : h.row r.place+8 ≤ data.val.length)
    (is : r.name = "@feat.00") : named data h r.place = true := by
  have len : (field data.val (h.row r.place) 8).length = 8 := by rw [field,List.length_take,List.length_drop]; omega
  unfold named CoffIndex.featured
  rw [decide_eq_true_iff]
  by_cases long : number (bytes data.val) (h.row r.place) 4 = 0
  · right
    refine Eq.trans ?_ long
    rw [LinkFields.number_unsigned _ _ _ (by omega),LinkFields.number_unsigned _ _ _ (by omega)]
    simp [field,List.take_take]
  · left
    have cut_ : cut (field data.val (h.row r.place) 8) = title := CoffTitles.text_inj ((short_name read long).symm.trans (is.trans title_text.symm))
    have whole := (List.takeWhile_sublist (l := field data.val (h.row r.place) 8) (· != 0#u8)).eq_of_length ((congrArg List.length cut_).trans len.symm)
    exact whole.symm.trans cut_

private theorem paired {P : Std.U32 → PeLink.Row → Prop} : ∀ {l : List Std.U32} {rs : List PeLink.Row}, l.map (·.val) = rs.map (·.place) →
    (∀ a, ∀ r ∈ rs, a.val = r.place → P a r) → List.Forall₂ P l rs
  | [], [], _, _ => .nil
  | a :: l, r :: rs, e, all => by
    simp only [List.map_cons,List.cons.injEq] at e
    exact .cons (all a r (List.mem_cons_self ..) e.1) (paired e.2 fun a r hr => all a r (List.mem_cons_of_mem _ hr))
  | [], _ :: _, e, _ => by simp at e
  | _ :: _, [], e, _ => by simp at e

/-- **Bald and the Lean linker find the same features.** `names` is what `symbol_name_exact` says. -/
theorem features_exact {data : Slice Std.U8} {h : PeLink.Header} {rows : List PeLink.Row} {obj : CoffObject} {si : bald_coff_index.SymbolIndex}
    (index : CoffObject.symbol_index obj = ok si) (lists : CoffIndex.Lists (named data h) rows (shown si))
    (reads : ∀ r ∈ rows, PeLink.rowAt (bytes data.val) h r.place = .ok r ∧ h.row r.place+8 ≤ data.val.length)
    (names : ∀ r ∈ rows, r.sect = -1 → ∀ i : Std.Usize, i.val = r.place → ∃ t v, bald_coff_index.symbols.Symbols.at obj.symbols i = ok t ∧ t.value.val = r.value ∧
      CoffObject.symbol_name obj t = ok v ∧ r.name = text v.val) :
    ∃ v, CoffObject.features obj = ok v ∧ v.val = rows.foldl next 0 := by
  have skip : rows.foldl next 0 = (rows.filter fun r => r.sect == -1 && named data h r.place).foldl next 0 := by
    rw [List.foldl_filter]
    refine List.foldl_ext _ _ _ fun v r hr => ?_
    split
    · rfl
    · rename_i no
      unfold next
      rw [ite_eq_right]
      intro yes
      simp only [Bool.and_eq_true,beq_iff_eq] at yes no
      exact no ⟨yes.1,listed (reads r hr).1 (reads r hr).2 yes.2⟩
  rw [skip]
  unfold CoffObject.features CoffObject.features_loop
  simp only [index,bind_ok,show SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global si.features = ok ⟨si.features,0⟩ from rfl]
  have items := lists.features
  have inside : ∀ r ∈ rows.filter fun r => r.sect == -1 && named data h r.place, r ∈ rows ∧ r.sect = -1 := by
    intro r hr
    have := List.mem_filter.mp hr
    exact ⟨this.1,by simpa using (Bool.and_eq_true_iff.mp this.2).1⟩
  generalize (rows.filter fun r => r.sect == -1 && named data h r.place) = found at items inside
  refine CoffEach.each_item (rel := fun (v : Std.U32) (w : Nat) => v.val = w) (g := next) (fun i v => do
      let t ← bald_coff_index.symbols.Symbols.at obj.symbols (UScalar.cast .Usize i)
      let s ← CoffObject.symbol_name obj t
      let b ← core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s (Array.make 8#usize [64#u8,102#u8,101#u8,97#u8,116#u8,46#u8,48#u8,48#u8])
      if b then ok t.value else ok v) (fun i v => ?_) (core.iter.traits.iterator.Iterator.Yields.ofSlice si.features 0) ?_ rfl
  · dsimp only
    unfold CoffObject.features_loop.body
    congr 1; funext r; obtain ⟨o,z⟩ := r
    cases o with
    | none => rfl
    | some a =>
      refine Eq.trans ?_ (Std.bind_assoc ..).symm
      simp only [lift,bind_ok,uncurry_apply_pair]
      congr 1; funext t
      refine Eq.trans ?_ (Std.bind_assoc ..).symm
      congr 1; funext s
      refine Eq.trans ?_ (Std.bind_assoc ..).symm
      congr 1; funext b
      cases b <;> simp
  · rw [List.drop_zero]
    refine paired items fun a r hr is v w same => ?_
    obtain ⟨mem,absolute⟩ := inside r hr
    have wide : (UScalar.cast .Usize a : Std.Usize).val = r.place := by
      rw [UScalar.cast_val_eq,← is]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
    obtain ⟨t,s,at_,value,run,spelled⟩ := names r mem absolute _ wide
    have named_ : r.name = "@feat.00" ↔ s.val = title := by
      rw [spelled]
      exact ⟨fun e => CoffTitles.text_inj (e.trans title_text.symm),fun e => by rw [e]; exact title_text⟩
    simp only [at_,run,CoffTitles.equals,bind_ok,next,absolute,beq_self_eq_true,Bool.true_and,beq_iff_eq,named_]
    by_cases yes : s.val = title
    · exact ⟨t.value,ite_eq_left (decide_eq_true yes),by rw [ite_eq_left yes]; exact value⟩
    · exact ⟨v,ite_eq_right (fun e => yes (of_decide_eq_true e)),by rw [ite_eq_right yes]; exact same⟩

#print axioms features_exact
end CoffFeatures
