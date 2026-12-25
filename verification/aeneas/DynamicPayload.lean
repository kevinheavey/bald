import OutputDynSymbols
import DynSymbolsCopy
import PartialLoop

/-! What `write_symbol_payloads` leaves in the file, for 64-bit files: the path of the loader, the strings and the rows, each in its range and nothing
elsewhere. [DynSymbolsCopy](DynSymbolsCopy.lean) proves that the copy on many threads is a copy. That the bytes of the rows are the C layout of `Sym` is an assumption about
`bytemuck`. -/
open Aeneas Aeneas.Std Result bald_output_dyn_symbols
open PartialLoop (Gives)
namespace DynamicPayload
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false

abbrev Place := core.ops.range.Range Std.Usize
abbrev Bytes := List Std.U8

/-- Writing at an index changes the bytes of this range and nothing else. `view` gives the bytes of the file. -/
def Writes {T : Type} (inst : core.ops.index.IndexMut T Place (Slice Std.U8)) (view : T → Bytes) : Prop :=
  ∀ (t : T) (r : Place) s back, inst.index_mut t r = ok (s,back) →
    r.start.val ≤ r.end.val ∧ r.end.val ≤ (view t).length ∧ s.val.length = r.end.val-r.start.val ∧
      ∀ s' : Slice Std.U8, s'.val.length = s.val.length → view (back s') = (view t).take r.start.val ++ s'.val ++ (view t).drop r.end.val

/-- A slice is such a file, so the assumption can be met. -/
theorem slices : Writes (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (·.val) := by
  intro t r s back cut
  have cut : core.slice.index.SliceIndexRangeUsizeSlice.index_mut r t = ok (s,back) := cut
  have fits : r.start.val ≤ r.end.val ∧ r.end.val ≤ t.val.length := by
    by_contra no
    simp [core.slice.index.SliceIndexRangeUsizeSlice.index_mut,show ¬ (r.start.val ≤ r.end.val ∧ r.end.val ≤ t.val.length) from no] at cut
  obtain ⟨⟨a,b⟩,run,_,len,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec r t fits.1 fits.2)
  rw [cut] at run
  obtain ⟨rfl,rfl⟩ : s = a ∧ back = b := by simpa using run
  have len : s.val.length = r.end.val-r.start.val := len
  refine ⟨fits.1,fits.2,len,fun s' same => ?_⟩
  dsimp only
  rw [put,Slice.setSlice!_val]
  have : min s'.val.length (t.val.length - r.start.val) = s'.val.length := by omega
  simp only [List.setSlice!,this,List.take_length]
  rw [show r.start.val+s'.val.length = r.end.val by omega]

def Copies {C : Type} (inst : CopyTable C) (c : C) : Prop :=
  ∀ d s r, inst.copy c d s = ok r → d.val.length = s.val.length → r.val = s.val

/-- What the full link uses is a copy. -/
theorem parallel (par : bald_par.Par) : Copies bald_par.Par.Insts.Bald_output_dyn_symbolsCopyTable par := by
  intro d s r run same
  have run : par_copy par d s = ok r := run
  rw [DynSymbolsCopy.copied par d s same] at run
  obtain rfl : s = r := by simpa using run
  rfl

/-- The file after a payload went to its range. An empty range stands for a section without bytes in the file. -/
def after (r : Place) (data file : Bytes) : Bytes := if r.start.val < r.end.val then file.take r.start.val ++ data ++ file.drop r.end.val else file

theorem after_some {r : Place} {data file : Bytes} (some_ : r.start.val < r.end.val) : after r data file = file.take r.start.val ++ data ++ file.drop r.end.val :=
  ite_eq_left some_

theorem after_none {r : Place} {data file : Bytes} (none_ : ¬ r.start.val < r.end.val) : after r data file = file := ite_eq_right none_

private theorem same_ok {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- The range has the size of the payload, and is in the file. -/
def Fits (r : Place) (data file : Bytes) : Prop := r.start.val < r.end.val → r.end.val = r.start.val+data.length ∧ r.end.val ≤ file.length

theorem length_after {r : Place} {data file : Bytes} (fits : Fits r data file) : (after r data file).length = file.length := by
  unfold after
  split
  · have := fits (by assumption); simp; omega
  · rfl

/-- The payload is there. -/
theorem inside {r : Place} {data file : Bytes} (fits : Fits r data file) (some_ : r.start.val < r.end.val) (i : Nat) (lt : i < data.length) :
    (after r data file)[r.start.val+i]? = data[i]? := by
  have := fits some_
  unfold after
  rw [ite_eq_left some_,List.append_assoc,List.getElem?_append_right (by simp),List.getElem?_append_left (by simp; omega)]
  congr 1; simp; omega

/-- Other bytes stay. -/
theorem outside {r : Place} {data file : Bytes} (fits : Fits r data file) (i : Nat) (out : i < r.start.val ∨ r.end.val ≤ i) :
    (after r data file)[i]? = file[i]? := by
  unfold after
  split
  · have := fits (by assumption)
    rcases out with lt | le
    · rw [List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt lt]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega
  · rfl

private theorem empty_ (r : Place) : core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize r = ok (!decide (r.start.val < r.end.val)) := by
  simp [core.ops.range.Range.is_empty,core.cmp.impls.PartialOrdUsize.lt]

variable {T C : Type} (inst : core.ops.index.IndexMut T Place (Slice Std.U8)) (view : T → Bytes) (copier : CopyTable C) (c : C)

/-- One table. -/
theorem table (writes : Writes inst view) (copies : Copies copier c) (out : T) (r : Place) (data : Slice Std.U8) (size : r.start.val < r.end.val → r.end.val = r.start.val+data.val.length)
    (some_ : r.start.val < r.end.val) : Gives (do let (s,back) ← inst.index_mut out r; let s1 ← copier.copy c s data; ok (back s1)) fun t =>
      Fits r data.val (view out) ∧ view t = after r data.val (view out) := by
  refine Gives.step fun x cut => ?_
  obtain ⟨s,back⟩ := x
  obtain ⟨a,b,len,put⟩ := writes _ _ _ _ cut
  have := size some_
  refine Gives.step fun s1 ran => Gives.ret ?_
  have is := copies _ _ _ ran (by omega)
  refine ⟨fun _ => ⟨this,b⟩,?_⟩
  rw [put s1 (by rw [is]; omega),is,after_some some_]

/-- The path of the loader and where it goes. -/
def path (interp : Option (Place × Str)) (file : Bytes) : Bytes := match interp with
  | none => file
  | some (r,text) => after r text.val file

/-- If the function succeeds, the file has the three payloads, and nothing else has changed. -/
theorem copied_all (writes : Writes inst view) (copies : Copies copier c) (out : T) (interp : Option (Place × Str)) (strings symbols : Place × Slice Std.U8)
    (loader : ∀ r t, interp = some (r,t) → r.start.val < r.end.val → r.end.val = r.start.val+t.val.length)
    (size : strings.1.start.val < strings.1.end.val → strings.1.end.val = strings.1.start.val+strings.2.val.length) :
    Gives (copy_payloads inst copier out interp strings symbols c) fun r => r.1 = .Ok () →
      (∀ p t, interp = some (p,t) → Fits p t.val (view out)) ∧ Fits strings.1 strings.2.val (view out) ∧ Fits symbols.1 symbols.2.val (view out) ∧
        view r.2 = after symbols.1 symbols.2.val (after strings.1 strings.2.val (path interp (view out))) := by
  obtain ⟨sr,ss⟩ := strings
  obtain ⟨yr,ys⟩ := symbols
  dsimp only at size ⊢
  -- The path comes first, then the strings.
  have first : Gives (match interp with
      | none => ok out
      | some p2 => do
        let (range,text) := p2
        if (!decide (range.start.val < range.end.val)) = true then ok out else
          let (s,back) ← inst.index_mut out range
          let s1 ← core.str.Str.as_bytes text
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          ok (back s2)) fun t => (∀ p t, interp = some (p,t) → Fits p t.val (view out)) ∧ view t = path interp (view out) := by
    cases interp with
    | none => exact Gives.ret ⟨by simp,rfl⟩
    | some both =>
      obtain ⟨r,text⟩ := both
      simp only [empty_,bind_ok,bind_tc_ok,uncurry,path]
      by_cases some_ : r.start.val < r.end.val
      · simp only [some_,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
        refine Gives.step fun x cut => ?_
        obtain ⟨s,back⟩ := x
        obtain ⟨a,b,len,put⟩ := writes _ _ _ _ cut
        have := loader r text rfl some_
        refine Gives.step fun s0 same => ?_
        obtain rfl : text = s0 := same_ok same
        refine Gives.step fun s1 ran => Gives.ret ?_
        obtain rfl : text = s1 := by
          simp only [core.slice.Slice.copy_from_slice] at ran
          split at ran
          · exact same_ok ran
          · simp at ran
        refine ⟨fun p t eq => by cases eq; exact fun _ => ⟨this,b⟩,?_⟩
        rw [put text (by omega),after_some some_]
      · simp only [some_,decide_false,Bool.not_false,ite_true]
        exact Gives.ret ⟨fun p t eq => by cases eq; exact fun yes => absurd yes some_,by rw [after_none some_]⟩
  have second (t : T) (long : (view t).length = (view out).length) : Gives (do
      if (!decide (sr.start.val < sr.end.val)) = true then ok t else
        let (s,back) ← inst.index_mut t sr
        let s1 ← copier.copy c s ss
        ok (back s1)) fun t' => Fits sr ss.val (view out) ∧ view t' = after sr ss.val (view t) := by
    by_cases some_ : sr.start.val < sr.end.val
    · simp only [some_,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
      refine Gives.imp (table inst view copier c writes copies t sr ss size some_) fun t' h => ⟨fun yes => ?_,h.2⟩
      have := h.1 yes; exact ⟨this.1,by omega⟩
    · simp only [some_,decide_false,Bool.not_false,ite_true]
      exact Gives.ret ⟨fun yes => absurd yes some_,by rw [after_none some_]⟩
  have long (t : T) (h : (∀ p t, interp = some (p,t) → Fits p t.val (view out)) ∧ view t = path interp (view out)) : (view t).length = (view out).length := by
    rw [h.2]
    cases interp with
    | none => rfl
    | some both => exact length_after (h.1 _ _ rfl)
  unfold copy_payloads
  simp only [uncurry,empty_,bind_ok,bind_tc_ok]
  by_cases some_ : yr.start.val < yr.end.val
  · simp only [some_,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
    obtain ⟨n,count,count',n_⟩ := Straight.minusSize yr.end yr.start (by omega)
    simp only [lift,count,count',bind_ok,bind_tc_ok]
    split
    · refine Gives.step fun e _ => Gives.ret fun no => ?_
      cases no
    rename_i same
    refine Gives.step fun t1 ran1 => ?_
    have h1 := first t1 ran1
    have l1 := long t1 h1
    refine Gives.step fun t2 ran2 => ?_
    have h2 := second t1 l1 t2 ran2
    have l2 : (view t2).length = (view out).length := by rw [h2.2,length_after (fun yes => by have := h2.1 yes; exact ⟨this.1,by omega⟩),l1]
    have rows : yr.end.val = yr.start.val+ys.val.length := by
      have : ys.val.length = n.val := by simpa using same
      omega
    refine Gives.step fun x cut => ?_
    obtain ⟨s,back⟩ := x
    obtain ⟨a,b,len,put⟩ := writes _ _ _ _ cut
    refine Gives.step fun s1 ran => Gives.ret fun _ => ?_
    have is := copies _ _ _ ran (by omega)
    refine ⟨h1.1,h2.1,fun _ => ⟨rows,by omega⟩,?_⟩
    dsimp only
    rw [put s1 (by rw [is]; omega),is,h2.2,h1.2,after_some some_]
  · simp only [some_,decide_false,Bool.not_false,ite_true]
    refine Gives.step fun t1 ran1 => ?_
    have h1 := first t1 ran1
    refine Gives.step fun t2 ran2 => ?_
    have h2 := second t1 (long t1 h1) t2 ran2
    refine Gives.ret fun _ => ⟨h1.1,h2.1,fun yes => absurd yes some_,?_⟩
    dsimp only
    rw [h2.2,h1.2,after_none some_]

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The bytes of a 64-bit file's symbols, as C lays them out. -/
def Casts (bytes : List bald_elf_abi.Sym → Bytes) : Prop := ∀ (s : Slice bald_elf_abi.Sym) r,
  bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_elf_abi.Sym.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U8.Insts.BytemuckPodPod) s = ok r → r.val = bytes s.val

/-- What `write_symbol_payloads` leaves in an x86-64 file. The hypotheses about sizes come from `ranged`. -/
theorem stored (bytes : List bald_elf_abi.Sym → Bytes) (casts : Casts (σ := σ) bytes) (writes : Writes inst view) (copies : Copies copier c) (out : T)
    (interp : Option (Place × Str)) (strings : Place × Slice Std.U8) (symbols : Place × Slice bald_elf_abi.Sym)
    (loader : ∀ r t, interp = some (r,t) → r.start.val < r.end.val → r.end.val = r.start.val+t.val.length)
    (size : strings.1.start.val < strings.1.end.val → strings.1.end.val = strings.1.start.val+strings.2.val.length) :
    Gives (write_symbol_payloads (σ := σ) inst copier out .X86_64 interp strings symbols c) fun r => r.1 = .Ok () →
      (∀ p t, interp = some (p,t) → Fits p t.val (view out)) ∧ Fits strings.1 strings.2.val (view out) ∧ Fits symbols.1 (bytes symbols.2.val) (view out) ∧
        view r.2 = after symbols.1 (bytes symbols.2.val) (after strings.1 strings.2.val (path interp (view out))) := by
  have wide : bald_elf_types.Arch.is_32bit .X86_64 = ok false := by
    simp [bald_elf_types.Arch.is_32bit]
  unfold write_symbol_payloads
  simp only [uncurry,wide,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  refine Gives.step fun data cast => ?_
  rw [← casts _ _ cast]
  exact copied_all inst view copier c writes copies out interp strings (symbols.1,data) loader size

/-- An error is no range. -/
local macro "fails" : tactic => `(tactic| (
  intro r back m eq
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
  rw [← back] at eq
  cases eq))

private theorem size_ (x : Std.U64) : Gives (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x) fun r => ∀ y, r = .Ok y → y.val = x.val := by
  intro r run y eq
  obtain ⟨r',run',is,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec x)
  obtain rfl : r = r' := by rw [run] at run'; simpa using run'
  subst eq
  by_cases small : x.val ≤ Std.Usize.max
  · obtain ⟨z,eq,z_⟩ := is small
    cases eq; exact z_
  · cases no (by omega)

/-- The range for a payload: the start of its section, with the size of the payload. The payload fits the section and the file. A section without bytes in the file
gets an empty range. -/
theorem ranged (file : Std.Usize) (sections : Slice bald_layout_merge_types.OutputSection) (id : bald_layout_merge_types.OutputSectionId)
    (payload : Std.Usize) (label : Str) : Gives (validate_payload_range file sections id payload label) fun r => ∀ p, r = .Ok p →
      ∃ (i : Std.Usize) (s : bald_layout_merge_types.OutputSection), bald_layout_merge_types.OutputSectionId.index id = ok i ∧ sections.val[i.val]? = some s ∧
        (bald_layout_merge_types.OutputSection.is_nobits s = ok true ∧ p.start.val = 0 ∧ p.end.val = 0 ∨
          bald_layout_merge_types.OutputSection.is_nobits s = ok false ∧ payload.val ≤ s.size.val ∧ p.start.val = UScalar.val (ty := .U64) s.offset ∧
            p.end.val = p.start.val+payload.val ∧ p.end.val ≤ file.val) := by
  unfold validate_payload_range
  refine Gives.step fun i index => Gives.step fun found got => ?_
  have found_ : found = sections.val[i.val]? := by simpa [core.slice.Slice.get] using got.symm
  cases found with
  | none =>
    simp only [core.option.Option.Insts.Bald_errorInternalErrorExt.with_internal_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    fails
  | some s =>
  simp only [core.option.Option.Insts.Bald_errorInternalErrorExt.with_internal_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
  refine Gives.step fun empty is => ?_
  split
  · rename_i yes
    refine Gives.ret fun p eq => ?_
    cases eq
    exact ⟨i,s,index,found_.symm,.inl ⟨by rw [is,yes],rfl,rfl⟩⟩
  rename_i no
  have none_ : empty = false := by simpa using no
  have wide : (UScalar.cast .U64 payload : Std.U64).val = payload.val := by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le payload.hBounds (Nat.pow_le_pow_right (by decide) ?_))
    have := UScalarTy.Usize_numBits_eq
    rw [this]; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  simp only [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,core.result.Result.map_err,bind_ok,bind_tc_ok]
  split
  · repeat refine Gives.step fun _ _ => ?_
    exact Gives.ret fun _ eq => by cases eq
  rename_i enough
  have enough : ¬ (UScalar.cast .U64 payload : Std.U64).val > s.size.val := by simpa using enough
  refine Gives.step fun place at_ => ?_
  have at_ := size_ _ _ at_
  cases place with
  | Err e =>
    simp only
    refine Gives.step fun r mapped => ?_
    obtain ⟨_,_,mapped⟩ := PartialLoop.bound mapped
    obtain rfl : core.result.Result.Err _ = r := by simpa using mapped
    simp only [bind_ok,bind_tc_ok]
    fails
  | Ok place =>
  simp only [bind_ok,bind_tc_ok,lift]
  have sum := Std.Usize.checked_add_bv_spec place payload
  cases added : Std.Usize.checked_add place payload with
  | none =>
    simp only [core.option.Option.Insts.AnyhowContextTNever.with_context,bind_ok,bind_tc_ok]
    fails
  | some last =>
  rw [added] at sum
  simp only [core.option.Option.Insts.AnyhowContextTNever.with_context,bind_ok,bind_tc_ok]
  split
  · repeat refine Gives.step fun _ _ => ?_
    exact Gives.ret fun _ eq => by cases eq
  rename_i inside
  have inside : ¬ last.val > file.val := by simpa using inside
  refine Gives.ret fun p eq => ?_
  cases eq
  have := sum.2.1
  exact ⟨i,s,index,found_.symm,.inr ⟨by rw [is,none_],by omega,at_ place rfl,this,by dsimp only; omega⟩⟩

#print axioms copied_all
#print axioms stored
#print axioms ranged
#print axioms slices
#print axioms parallel
end DynamicPayload
