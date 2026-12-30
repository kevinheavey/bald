import MachoInputBytes

/-! Names that end at the first NUL. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
namespace MachoInput

/-- The bytes before the first NUL. -/
def upto (l : List Std.U8) : List Std.U8 := l.takeWhile (· ≠ 0#u8)

theorem upto_cons (b : Std.U8) (l : List Std.U8) : upto (b :: l) = if b = 0#u8 then [] else b :: upto l := by
  unfold upto
  rw [List.takeWhile_cons]
  by_cases h : b = 0#u8
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h,ite_eq_left (by simpa using h)]

theorem byte_at (l : List Std.U8) (p : Nat) (h : p < l.length) : (bytes l).get! p = raw l[p] := by
  show (bytes l).data[p]! = _
  have size : p < (bytes l).data.size := by simpa using (show p < (bytes l).size by simpa using h)
  rw [getElem!_pos (bytes l).data p size]
  simp [bytes]

theorem raw_zero (b : Std.U8) : (raw b == 0) = decide (b = 0#u8) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    simpa [raw] using congrArg UInt8.toNat h
  · rintro rfl; rfl

/-- The Lean linker stops at the same byte. -/
theorem zero_found (l : List Std.U8) : ∀ (n p : Nat), p + n ≤ l.length → CoreLink.findZero (bytes l) p (p+n) = p + (upto (field l p n)).length := by
  intro n
  induction n with
  | zero => intro p _; rw [CoreLink.findZero]; simp [upto,field]
  | succ n ih =>
    intro p fits
    have cut : field l p (n+1) = l[p] :: field l (p+1) n := by
      simp only [field]
      rw [List.drop_eq_getElem_cons (by omega),List.take_succ_cons]
    rw [CoreLink.findZero,ite_eq_left (by omega),byte_at l p (by omega),raw_zero,cut]
    rw [upto_cons]
    by_cases zero : l[p] = 0#u8
    · simp only [zero,decide_true,ite_true,List.length_nil,Nat.add_zero]
    · have := ih (p+1) (by omega)
      rw [show p+1+n = p+(n+1) by omega] at this
      simp only [zero,decide_false,Bool.false_eq_true,ite_false,this,List.length_cons]
      omega

theorem upto_prefix (l : List Std.U8) : l.take (upto l).length = upto l :=
  List.prefix_iff_eq_take.mp (List.takeWhile_prefix _) |>.symm

theorem cut_name (l : List Std.U8) (p n : Nat) (fits : p + n ≤ l.length) :
    (bytes l).extract p (CoreLink.findZero (bytes l) p (p+n)) = bytes (upto (field l p n)) := by
  rw [zero_found l n p fits,LinkFields.bytes_extract]
  have short : (upto (field l p n)).length ≤ n := by
    have := (List.takeWhile_prefix (l := field l p n) (· ≠ 0#u8)).length_le
    rw [field_length fits] at this
    exact this
  have : ∀ k, k ≤ n → field l p k = (field l p n).take k := by
    intro k le
    simp only [field,List.take_take,Nat.min_eq_left le]
  rw [this _ short,upto_prefix]

/-- A name in a field of 16 bytes. -/
def named (l : List Std.U8) : String := CoreLink.spell (bytes (upto l))

theorem short_name (l : List Std.U8) (p : Nat) (fits : p + 16 ≤ l.length) : MachoLink.Read.shortName (bytes l) p = named (field l p 16) := by
  rw [MachoLink.Read.shortName,cut_name l p 16 fits,named]

/-! ## Segment and section names -/

open bald_macho_section_name

/-- The name that Bald has stored. -/
def nameOf (g : SectionName) : String := named g.val

private theorem upto_whole {b rest : List Std.U8} (none_ : 0#u8 ∉ b) (zeros : ∀ x ∈ rest, x = 0#u8) : upto (b ++ rest) = b := by
  induction b with
  | nil =>
    cases rest with
    | nil => rfl
    | cons x _ => rw [List.nil_append,upto_cons,ite_eq_left (zeros x (by simp))]
  | cons x b ih =>
    rw [List.cons_append,upto_cons,ite_eq_right (fun h => none_ (by simp [h])),ih fun h => none_ (by simp [h])]

theorem slice_byte {s : Slice Std.U8} {i : Std.Usize} {x} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i eq
    cases same h
    simpa using eq

/-- A name of Bald: the bytes `b`, then only zeros. -/
def Padded (b g : List Std.U8) : Prop := 0#u8 ∉ b ∧ ∃ rest, g = b ++ rest ∧ ∀ x ∈ rest, x = 0#u8

theorem Padded.upto {b g : List Std.U8} (h : Padded b g) : upto g = b := by
  obtain ⟨none_,rest,rfl,zeros⟩ := h
  exact upto_whole none_ zeros

theorem Padded.same {b g l : List Std.U8} (hg : Padded b g) (hl : Padded b l) (long : g.length = l.length) : g = l := by
  obtain ⟨_,r1,rfl,z1⟩ := hg
  obtain ⟨_,r2,rfl,z2⟩ := hl
  rw [List.eq_replicate_of_mem z1,List.eq_replicate_of_mem z2]
  simp only [List.length_append] at long
  rw [show r1.length = r2.length by omega]

private theorem copied {b : Slice Std.U8} : ∀ (n : Nat) (f : Std.Array Std.U8 16#usize) (i : Std.Usize) {g o}, b.val.length - i.val = n →
    f.val.take i.val = b.val.take i.val → (∀ x ∈ f.val.drop i.val, x = 0#u8) → 0#u8 ∉ b.val.take i.val →
    SectionName.new_loop b f i = ok (g,o) → (o = some none ∧ 0#u8 ∈ b.val) ∨ (o = none ∧ Padded b.val g.val) := by
  intro n
  induction n with
  | zero =>
    intro f i g o left same_ rest none_ h
    unfold SectionName.new_loop at h
    rw [loop] at h
    peel h with r step
    unfold SectionName.new_loop.body at step
    have past : ¬ i < Slice.len b := by
      intro lt
      have : i.val < b.val.length := by simpa using lt
      omega
    simp only [past,ite_false] at step
    cases same step
    cases same h
    refine .inr ⟨rfl,?_⟩
    have all : b.val.take i.val = b.val := List.take_of_length_le (by omega)
    rw [all] at same_ none_
    exact ⟨none_,f.val.drop i.val,by conv => lhs; rw [← List.take_append_drop i.val f.val,same_],rest⟩
  | succ n ih =>
    intro f i g o left same_ rest none_ h
    unfold SectionName.new_loop at h
    rw [loop] at h
    peel h with r step
    unfold SectionName.new_loop.body at step
    have lt : i.val < b.val.length := by omega
    simp only [show i < Slice.len b by simpa using lt,ite_true] at step
    peel step with x got
    have got := slice_byte got
    by_cases zero : x = 0#u8
    · simp only [zero,ite_true] at step
      cases same step
      cases same h
      exact .inl ⟨rfl,zero ▸ List.mem_of_getElem? got⟩
    · simp only [zero,ite_false] at step
      peel step with a put_
      obtain ⟨inside,is⟩ := update_ok put_
      peel step with j next
      have next : j.val = i.val + 1 := by
        have : j.val = i.val + (1#usize : Std.Usize).val := by sum next under b.len
        simpa using this
      cases same step
      have here : b.val[i.val] = x := (List.getElem?_eq_some_iff.mp got).2
      refine ih a j (by omega) ?_ ?_ ?_ h
      · rw [next,is,List.take_add_one,List.take_set_of_le (Nat.le_refl _),same_,List.take_add_one,got,List.getElem?_set_self inside]
      · rw [next,is,List.drop_set_of_lt (by omega)]
        intro y hy
        refine rest y ?_
        rw [List.drop_eq_getElem_cons inside]
        exact List.mem_cons_of_mem _ hy
      · rw [next,List.take_add_one,got]
        simp only [Option.toList_some,List.mem_append,List.mem_singleton,not_or]
        exact ⟨none_,fun h => zero h.symm⟩

/-- What `new` makes of a string. -/
theorem new_ok {b : Str} {bytes_ : Slice Std.U8} (seen : core.str.Str.as_bytes b = ok bytes_) (short : bytes_.val.length ≤ 16) (none_ : 0#u8 ∉ bytes_.val) {o} (h : SectionName.new b = ok o) :
    ∃ g, o = some g ∧ Padded bytes_.val g.val := by
  unfold SectionName.new at h
  rw [seen] at h
  simp only [Std.bind_ok] at h
  split at h
  · rename_i long
    have : bytes_.val.length > 16 := long
    omega
  · peel h with x run
    obtain ⟨g',o'⟩ := x
    have zeros : ∀ x ∈ (Std.Array.repeat 16#usize 0#u8).val.drop (0#usize : Std.Usize).val, x = 0#u8 := by
      intro x hx
      have := List.mem_of_mem_drop hx
      simpa [Std.Array.repeat] using this
    rcases copied _ _ 0#usize rfl (by simp) zeros (by simp) run with ⟨_,no⟩ | ⟨rfl,is⟩
    · exact absurd no none_
    · cases same h
      exact ⟨_,rfl,is⟩

theorem field_padded {f : Std.Array Std.U8 16#usize} {g : SectionName} (h : SectionName.from_field f = ok (some g)) : Padded (upto f.val) g.val := by
  have long : f.val.length = 16 := by simp
  unfold SectionName.from_field at h
  peel h with s is
  obtain rfl := same is
  peel h with it start
  cases same start
  rw [core.slice.iter.IteratorSliceIter.position_eq _ () (fun x => decide (x = 0#u8)) (fun x => rfl)] at h
  peel h with y split_
  obtain ⟨o,it⟩ := y
  peel h with stop is
  obtain rfl := same is
  -- The part before the first NUL.
  have here : f.val.take (core.option.Option.unwrap_or o 16#usize).val = upto f.val := by
    have : upto f.val = f.val.take (f.val.findIdx fun x => decide (x = 0#u8)) := by
      unfold upto
      rw [List.takeWhile_eq_take_findIdx_not]
      congr 2
      funext x
      by_cases h : x = 0#u8
      · rw [h]; rfl
      · have : ¬ x.val = 0 := fun v => h (UScalar.eq_of_val_eq v)
        simp [h]
    rw [this]
    split at split_
    · cases same split_
      simp [core.option.Option.unwrap_or]
    · rename_i none_
      cases same split_
      have none_ : 16 ≤ f.val.findIdx fun x => decide (x = 0#u8) := by
        have : ¬ (f.val.findIdx fun x => decide (x = 0#u8)) < f.val.length := by simpa [Array.to_slice] using none_
        omega
      rw [List.take_of_length_le (by simp [core.option.Option.unwrap_or]),List.take_of_length_le (by omega)]
  peel h with s1 cut
  have cut : s1.val = upto f.val := by
    rw [← here]
    simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
    split at cut
    all_goals first
      | exact (failed cut).elim
      | (cases same cut; simp [List.slice])
  peel h with r valid
  unfold core.str.converts.from_utf8 at valid
  have valid := same valid
  subst valid
  split at h
  case isFalse =>
    simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual] at h
  simp only [core.result.Result.ok,core.option.Try.branch,Std.bind_ok] at h
  unfold SectionName.new core.str.Str.as_bytes at h
  simp only [Std.bind_ok] at h
  split at h
  · cases same h
  · peel h with x run
    obtain ⟨g',o'⟩ := x
    have zeros : ∀ x ∈ (Std.Array.repeat 16#usize 0#u8).val.drop (0#usize : Std.Usize).val, x = 0#u8 := by
      intro x hx
      have := List.mem_of_mem_drop hx
      simpa [Std.Array.repeat] using this
    rcases copied _ _ 0#usize rfl (by simp) zeros (by simp) run with ⟨rfl,_⟩ | ⟨rfl,is⟩
    · cases same h
    · cases same h
      rw [← cut]; exact is

theorem field_name {f : Std.Array Std.U8 16#usize} {g : SectionName} (h : SectionName.from_field f = ok (some g)) : upto g.val = upto f.val := (field_padded h).upto

theorem name_kept {f : Std.Array Std.U8 16#usize} {g : SectionName} (h : SectionName.from_field f = ok (some g)) : nameOf g = named f.val := by
  rw [nameOf,named,field_name h,named]

#print axioms name_kept

end MachoInput
