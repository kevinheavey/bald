import LibraryNotes
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! The scan of `.eh_frame` looks at sixteen relocations at a time, and skips them if none can ask for anything. -/
namespace Scan.Loop
open Scan.Forms Scan.Static bald_reloc_scan_loop bald_reloc_records
open core.iter.traits.iterator
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A fold over a finite iterator, whose callback keeps its state. -/
theorem fold_yields {I T F B : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs)
    (fn : core.ops.function.FnMut F (B × T) B) (f : F) (step : B → T → B) (call : ∀ b, ∀ x ∈ xs, fn.call_mut f (b,x) = ok (step b x,f)) (b : B) :
    Iterator.fold.default it fn i b f = ok (xs.foldl step b) := by
  unfold Iterator.fold.default
  induction h generalizing b with
  | nil stop => exact LoopRounds.last (by simp only [stop,uncurry,bind_ok,bind_tc_ok]; rfl)
  | @cons s t x xs next _ ih =>
    refine (LoopRounds.more (y := (t,step b x,f)) ?_).trans (ih (fun b y m => call b y (List.mem_cons_of_mem _ m)) _)
    simp only [next,call b x List.mem_cons_self,uncurry,bind_ok,bind_tc_ok]

/-- The scan may skip a relocation of `.eh_frame`: it names a local symbol, needs no slot, and is no address that GNU mode leaves to the loader. -/
def Skipped (cx : FileCx) (r : bald_elf_abi.Rela) : Prop :=
  (row r).symbol < cx.obj.first_global.val ∧ (row r).code ≠ 9 ∧ ¬(cx.common.pic = true ∧ cx.common.lld = false ∧ (row r).code = 1)

/-- The largest symbol, and whether a relocation needs a closer look for its type. -/
def looked (cx : FileCx) (acc : Std.U32 × Bool) (r : bald_elf_abi.Rela) : Std.U32 × Bool :=
  (core.cmp.impls.OrdU32.max acc.1 ⟨BitVec.ofNat 32 (row r).symbol⟩,
    acc.2 || (decide ((row r).code = 9) || (cx.common.pic && !cx.common.lld && decide ((row r).code = 1))))

theorem looked_exact (cx : FileCx) (acc : Std.U32 × Bool) (r : bald_elf_abi.Rela) :
    bald_reloc_scan_eh_x86_64.batch_asks.closure.Insts.CoreOpsFunctionFnMutPairPairU32BoolRelaPairU32Bool.call_mut cx.common (acc,r) = ok (looked cx acc r,cx.common) := by
  obtain ⟨u,ru,vu⟩ := symbol r
  obtain ⟨t,rt,vt⟩ := code r
  have same : u = ⟨BitVec.ofNat 32 (row r).symbol⟩ := UScalar.eq_of_val_eq (by
    rw [← vu]; change _ = (BitVec.ofNat 32 u.val).toNat
    rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by have := u.hBounds; exact this)).symm)
  have is (n : Std.U32) : decide (t = n) = decide ((row r).code = n.val) := by
    rw [← vt]; exact decide_eq_decide.mpr ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
  obtain ⟨largest,got⟩ := acc
  have load : (if t = bald_elf_types.R_X86_64_GOTPCREL then ok true else if cx.common.pic = true then if cx.common.lld = true then ok false
      else ok (decide (t = bald_elf_types.R_X86_64_64)) else ok false : Result Bool) =
        ok (decide ((row r).code = 9) || (cx.common.pic && !cx.common.lld && decide ((row r).code = 1))) := by
    have a := is bald_elf_types.R_X86_64_GOTPCREL
    have b := is bald_elf_types.R_X86_64_64
    simp only [bald_elf_types.R_X86_64_GOTPCREL,bald_elf_types.R_X86_64_64] at a b ⊢
    rw [b]
    change _ = decide ((row r).code = 9) at a
    change _ = _
    by_cases h : t = 9#u32
    · have : (row r).code = 9 := by rw [← vt,h]; rfl
      simp [h,this]
    · have : ¬(row r).code = 9 := fun e => h (UScalar.eq_of_val_eq (vt.trans e))
      simp only [h,this,ite_false,decide_false,Bool.false_or]
      cases cx.common.pic <;> cases cx.common.lld <;> simp
  unfold bald_reloc_scan_eh_x86_64.batch_asks.closure.Insts.CoreOpsFunctionFnMutPairPairU32BoolRelaPairU32Bool.call_mut
  simp only [ru,rt,lift,uncurry,bind_ok,bind_tc_ok,load,looked,same]

theorem looked_all (cx : FileCx) (small : cx.obj.first_global.val < 2^32) : ∀ (l : List bald_elf_abi.Rela) (acc : Std.U32 × Bool),
    (l.foldl (looked cx) acc).1.val < cx.obj.first_global.val → (l.foldl (looked cx) acc).2 = false →
      acc.1.val < cx.obj.first_global.val ∧ acc.2 = false ∧ ∀ r ∈ l, Skipped cx r
  | [],acc,a,b => ⟨a,b,by simp⟩
  | r :: l,acc,a,b => by
    obtain ⟨low,none_,rest⟩ := looked_all cx small l _ a b
    simp only [looked,Bool.or_eq_false_iff,decide_eq_false_iff_not] at low none_
    have most : (core.cmp.impls.OrdU32.max acc.1 ⟨BitVec.ofNat 32 (row r).symbol⟩ : Std.U32).val = max acc.1.val (row r).symbol := by
      have v : (⟨BitVec.ofNat 32 (row r).symbol⟩ : Std.U32).val = (row r).symbol := by
        change (BitVec.ofNat 32 _).toNat = _
        rw [BitVec.toNat_ofNat]
        obtain ⟨u,_,vu⟩ := symbol r
        exact Nat.mod_eq_of_lt (by rw [← vu]; exact u.hBounds)
      simp only [core.cmp.impls.OrdU32.max]
      split <;> rename_i h <;> simp only [UScalar.lt_equiv,v] at h ⊢ <;> omega
    rw [most] at low
    refine ⟨by omega,none_.1,fun x m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨by omega,none_.2.1,?_⟩
      rintro ⟨p,q,c⟩
      simp [p,q,c] at none_
    · exact rest x m

/-- A run of the relocations of a table, as the iterator gives them. -/
theorem run_of (rows : Relocations) (a b : Std.Usize) (order : a.val ≤ b.val) (fits : b.val ≤ count rows) : ∃ part, ∃ it, ∃ l : List bald_elf_abi.Rela,
    Relocations.slice (core.slice.index.SliceIndexRangeUsizeSlice _) (core.slice.index.SliceIndexRangeUsizeSlice _) rows ⟨a,b⟩ = ok part ∧
      Relocations.iter part = ok it ∧
        (∀ {B F : Type} (fn : core.ops.function.FnMut F (B × bald_elf_abi.Rela) B) (f : F) (step : B → bald_elf_abi.Rela → B),
          (∀ b, ∀ x ∈ l, fn.call_mut f (b,x) = ok (step b x,f)) → ∀ b, iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.fold fn it b f = ok (l.foldl step b)) ∧
        ∀ (i : Std.Usize) r, a.val ≤ i.val → i.val < b.val → Relocations.get rows i = ok (some r) → r ∈ l := by
  have cut {α : Type} (s : Slice α) (h : b.val ≤ s.val.length) : ∃ p, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a,b⟩ = ok (some p) ∧
      p.val = s.val.slice a.val b.val := ⟨_,ite_eq_left ⟨order,h⟩,by simp⟩
  have there {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (low : a.val ≤ i.val) (high : i.val < b.val) (at_ : s.val[i.val]? = some x) :
      x ∈ s.val.slice a.val b.val := by
    rw [List.slice,List.mem_iff_getElem?]
    refine ⟨i.val - a.val,?_⟩
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,show a.val + (i.val - a.val) = i.val by omega]
    exact at_
  cases rows with
  | Full rows =>
    obtain ⟨p,rp,vp⟩ := cut rows fits
    have start : Relocations.iter (.Full p) = ok (.Full ⟨p,0⟩) := by simp [Relocations.iter,core.slice.Slice.iter]
    refine ⟨.Full p,.Full ⟨p,0⟩,p.val,?_,start,?_,?_⟩
    · simp only [Relocations.slice,Relocations.get_range,rp,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,Relocations.Full.constructor]
    · intro B F fn f step call b
      have all := (Iterator.Yields.ofSlice p 0).copied bald_elf_abi.Rela.Insts.CoreMarkerCopy
      simp only [iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.fold,Iterator.copied.default,bind_ok,bind_tc_ok]
      exact fold_yields (by simpa using all) fn f step call b
    · intro i r low high got
      have got : (do let o ← (ok rows.val[i.val]? : Result (Option bald_elf_abi.Rela)); core.option.Option.copied bald_elf_abi.Rela.Insts.CoreMarkerCopy o) = ok (some r) := got
      simp only [bind_ok,bind_tc_ok,core.option.Option.copied,ok.injEq] at got
      rw [vp]
      exact there low high got
  | Compact rows =>
    obtain ⟨p,rp,vp⟩ := cut rows fits
    let g : CompactRela → bald_elf_abi.Rela := fun c => (decoded c).choose
    have dec (c) : bald_reloc_records.CompactRela.decode c = ok (g c) := (decoded c).choose_spec
    have start : Relocations.iter (.Compact p) = ok (.Compact ⟨p,0⟩) := by simp [Relocations.iter,core.slice.Slice.iter]
    refine ⟨.Compact p,.Compact ⟨p,0⟩,p.val.map g,?_,start,?_,?_⟩
    · simp only [Relocations.slice,Relocations.get_range,rp,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,Relocations.Compact.constructor]
    · intro B F fn f step call b
      have all := (Iterator.Yields.ofSlice p 0).map (iter.IteratorIterRela.fold.closure.Insts.CoreOpsFunctionFnMutTupleShared1CompactRelaRela fn) () g
        (fun x _ => by
          change iter.IteratorIterRela.fold.closure.Insts.CoreOpsFunctionFnMutTupleShared1CompactRelaRela.call_mut fn () x = _
          simp only [iter.IteratorIterRela.fold.closure.Insts.CoreOpsFunctionFnMutTupleShared1CompactRelaRela.call_mut,dec,bind_ok,bind_tc_ok])
      simp only [iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.fold,Iterator.map.default,bind_ok,bind_tc_ok]
      exact fold_yields (by simpa using all) fn f step call b
    · intro i r low high got
      have here : i.val < rows.val.length := by change b.val ≤ rows.val.length at fits; omega
      have at_ : rows.val[i.val]? = some rows.val[i.val] := List.getElem?_eq_getElem here
      have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice CompactRela) rows i = ok (some rows.val[i.val]) := by rw [← at_]; rfl
      simp only [Relocations.get,read,bind_ok,bind_tc_ok,core.option.Option.map,
        Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once,dec,ok.injEq,Option.some.injEq] at got
      rw [vp,← got]
      exact List.mem_map_of_mem (there low high at_)

/-- **The batches.** If the scan skips a batch, each of its relocations may be skipped. -/
theorem batch_skipped (cx : FileCx) (small : cx.obj.first_global.val < 2^32) (rows : Relocations) (a b : Std.Usize) (order : a.val ≤ b.val) (fits : b.val ≤ count rows) :
    ∃ asks, bald_reloc_scan_eh_x86_64.batch_asks cx rows a b = ok asks ∧
      (asks = false → ∀ (i : Std.Usize) r, a.val ≤ i.val → i.val < b.val → Relocations.get rows i = ok (some r) → Skipped cx r) := by
  obtain ⟨part,it,l,cut,start,fold,all⟩ := run_of rows a b order fits
  have run := fold bald_reloc_scan_eh_x86_64.batch_asks.closure.Insts.CoreOpsFunctionFnMutPairPairU32BoolRelaPairU32Bool cx.common (looked cx)
    (fun b x _ => looked_exact cx b x) (0#u32,false)
  have cast : (UScalar.cast .U32 cx.obj.first_global : Std.U32).val = cx.obj.first_global.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  unfold bald_reloc_scan_eh_x86_64.batch_asks
  simp only [cut,start,run,uncurry,lift,bind_ok,bind_tc_ok]
  split
  · exact ⟨true,rfl,by simp⟩
  · rename_i low
    refine ⟨_,rfl,fun none_ i r lo hi here => ?_⟩
    exact (looked_all cx small l _ (by simp only [ge_iff_le,UScalar.le_equiv,cast] at low; omega) none_).2.2 r (all i r lo hi here)

#print axioms batch_skipped
end Scan.Loop
