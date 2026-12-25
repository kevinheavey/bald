import EhNotes
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! Which addresses in `.eh_frame` GNU mode turns into distances. The scan reads the fields that the writer changes only once, for the first relocation that needs them. -/
namespace Scan.Loop
open Scan.Forms Scan.Static bald_reloc_scan_loop bald_reloc_records
open bald_eh_frame_policy (ConvertedFields)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A search in a list whose numbers grow says whether the number is there. -/
theorem search_found (s : Slice Std.U64) (sorted : s.val.Pairwise (fun a b => a.val < b.val)) (x : Std.U64) :
    ∃ r, core.slice.Slice.binary_search core.cmp.OrdU64 s x = ok r ∧ core.result.Result.is_ok r = ok (decide (x ∈ s.val)) := by
  let lo := s.val.findIdx fun y => decide (x.val ≤ y.val)
  have most : lo ≤ s.val.length := List.findIdx_le_length
  have before (i : Nat) (hi : i < s.val.length) (lt : i < lo) : s.val[i].val < x.val := by
    have := List.not_of_lt_findIdx lt
    simpa using this
  have at_ (h : lo < s.val.length) : x.val ≤ s.val[lo].val := by
    have : (fun y : Std.U64 => decide (x.val ≤ y.val)) s.val[lo] = true := List.findIdx_getElem (w := h)
    simpa using this
  have after (i : Nat) (hi : i < s.val.length) (gt : lo < i) : x.val < s.val[i].val := by
    have := List.pairwise_iff_getElem.mp sorted lo i (by omega) hi gt
    have := at_ (by omega)
    omega
  let hi := if x ∈ s.val then lo + 1 else lo
  have here (h : x ∈ s.val) : ∃ l : lo < s.val.length, s.val[lo] = x := by
    obtain ⟨j,hj,same⟩ := List.mem_iff_getElem.mp h
    have low : ¬j < lo := fun lt => by have := before j hj lt; rw [same] at this; omega
    have high : ¬lo < j := fun gt => by have := after j hj gt; rw [same] at this; omega
    obtain rfl : j = lo := by omega
    exact ⟨hj,same⟩
  have within : hi ≤ s.val.length := by
    simp only [hi]; split
    · rename_i h; obtain ⟨l,_⟩ := here h; omega
    · exact most
  have above : lo ≤ hi := by simp only [hi]; split <;> omega
  have order : core.slice.Slice.binary_search_by.ordered (core.slice.Slice.binary_search.compare core.cmp.OrdU64) s x lo hi := by
    intro i h
    have call : (core.slice.Slice.binary_search.compare core.cmp.OrdU64).call_mut x s.val[i] = ok (compare s.val[i].val x.val,x) := by
      simp [core.slice.Slice.binary_search.compare,core.cmp.OrdU64,core.cmp.impls.OrdU64.cmp]
    rw [call]
    congr 2
    by_cases lt : i < lo
    · rw [ite_eq_left lt]; exact Nat.compare_eq_lt.mpr (before i h lt)
    rw [ite_eq_right lt]
    by_cases mem : i < hi
    · rw [ite_eq_left mem]
      simp only [hi] at mem
      split at mem
      · rename_i there
        obtain ⟨_,same⟩ := here there
        obtain rfl : i = lo := by omega
        rw [same]; exact Nat.compare_eq_eq.mpr rfl
      · omega
    · rw [ite_eq_right mem]
      refine Nat.compare_eq_gt.mpr ?_
      simp only [hi] at mem
      split at mem
      · exact after i h (by omega)
      · rename_i none_
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp lt) with gt | rfl
        · exact after i h gt
        · have := at_ h
          have : x.val ≠ s.val[lo].val := fun e => none_ (by rw [show x = s.val[lo] from UScalar.eq_of_val_eq e]; exact List.getElem_mem h)
          omega
  refine ⟨_,core.slice.Slice.binary_search_by.eq _ s x lo hi above within order,?_⟩
  by_cases h : x ∈ s.val
  · simp [core.slice.Slice.binary_search_by.answer,hi,h,core.result.Result.is_ok]
  · simp [core.slice.Slice.binary_search_by.answer,hi,h,core.result.Result.is_ok]

/-- The symbol has a definition in a section of an object file, which only then can be a distance away. -/
def Defined (cx : FileCx) (l : Slice bald_input_types.GlobalId) (r : bald_elf_abi.Rela) (d : Bool) : Prop :=
  if (row r).symbol < cx.obj.first_global.val then ∃ o, (∀ n : Std.Usize, n.val = (row r).symbol → bald_input_types.ObjectFile.sym_real_section cx.obj n = ok o) ∧ d = o.isSome
  else ∃ g x, l.val[(row r).symbol - cx.obj.first_global.val]? = some g ∧ cx.common.resolution.globals.val[g.val]? = some x ∧
    d = match x.def with | .Section _ => true | _ => false

/-- **The addresses that become distances** are those with a definition in a section, in a field that the writer changes. -/
theorem contains_exact (cx : FileCx) (machine : cx.obj.e_machine.val = 62) (wide : cx.obj.elf32 = false) (shndx : Std.Usize) (bytes : Slice Std.U8) (text : bald_input_types.ObjectFile.section_bytes cx.obj shndx = ok (.Ok bytes))
    (F : alloc.vec.Vec Std.U64) (fields : bald_eh_frame_rewrite.fields bytes .Bits64 cx.obj.big_endian = ok (.Ok F)) (sorted : F.val.Pairwise (fun a b => a.val < b.val))
    (l : Slice bald_input_types.GlobalId) (s : ConvertedFields) (good : s.section = shndx ∧ (s.fields = none ∨ s.fields = some F)) (r : bald_elf_abi.Rela) (one : (row r).code = 1) (d : Bool) (def_ : Defined cx l r d) :
    ∃ s', ConvertedFields.contains s cx.obj r cx.common.resolution l = ok (.Ok (d && decide (r.r_offset ∈ F.val)),s') ∧ s'.section = shndx ∧ (s'.fields = none ∨ s'.fields = some F) := by
  obtain ⟨u,ru,vu⟩ := symbol r
  obtain ⟨t,rt,vt⟩ := code r
  obtain rfl : t = 1#u32 := UScalar.eq_of_val_eq (vt.trans one)
  obtain ⟨place,known⟩ := good
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row r).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  have same : (alloc.vec.Vec.deref F).val = F.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨answer,search,is⟩ := search_found (alloc.vec.Vec.deref F) (by rw [same]; exact sorted) r.r_offset
  rw [same] at is
  have abs : bald_eh_frame_policy.absolute_cfi cx.obj.e_machine 1#u32 = ok true := by
    rw [show cx.obj.e_machine = 62#u16 from UScalar.eq_of_val_eq machine]
    exact (rfl : _ = ok (decide ((1#u32 : Std.U32) = bald_elf_types.R_X86_64_64))).trans (by simp [bald_elf_types.R_X86_64_64])
  unfold ConvertedFields.contains
  simp only [wide,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,rt,abs,ite_true,ru,lift]
  refine ⟨if d = true then { s with fields := some F } else s,?_,by split <;> exact place,by split <;> simp [known]⟩
  have finish {m : Result Bool} (found : m = ok d) : (do
      let defined ← m
      if defined = true then (do
        if core.option.Option.is_none s.fields = true then (do
          let r1 ← bald_input_types.ObjectFile.section_bytes cx.obj s.section
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val => do
            let aw ← bald_eh_frame_rewrite.AddressWidth.from_elf32 false
            let r1 ← bald_eh_frame_rewrite.fields val aw cx.obj.big_endian
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 => do
              let o ← core.option.Option.as_ref (some val1)
              let v ← core.option.Option.unwrap o
              let r2 ← core.slice.Slice.binary_search core.cmp.OrdU64 (alloc.vec.Vec.deref v) r.r_offset
              let b1 ← core.result.Result.is_ok r2
              ok (core.result.Result.Ok b1,{ s with fields := some val1 })
            | core.ops.control_flow.ControlFlow.Break residual => do
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Bool (core.convert.FromSame anyhow.Error) residual
              ok (r2,s)
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Bool (core.convert.FromSame anyhow.Error) residual
            ok (r2,s))
        else (do
          let o ← core.option.Option.as_ref s.fields
          let v ← core.option.Option.unwrap o
          let r1 ← core.slice.Slice.binary_search core.cmp.OrdU64 (alloc.vec.Vec.deref v) r.r_offset
          let b1 ← core.result.Result.is_ok r1
          ok (core.result.Result.Ok b1,s)))
      else ok (core.result.Result.Ok false,s) : Result (core.result.Result Bool anyhow.Error × ConvertedFields)) =
        ok (.Ok (d && decide (r.r_offset ∈ F.val)),if d = true then { s with fields := some F } else s) := by
    subst found
    cases d
    · simp
    · rcases known with h | h
      · simp only [h,core.option.Option.is_none,Option.isNone,place,text,bald_eh_frame_rewrite.AddressWidth.from_elf32,fields,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.as_ref,
          core.option.Option.unwrap,Result.ofOption,search,is,bind_ok,bind_tc_ok,ite_true,Bool.false_eq_true,ite_false,Bool.true_and]
      · simp only [h,core.option.Option.is_none,Option.isNone,core.option.Option.as_ref,core.option.Option.unwrap,Result.ofOption,search,is,bind_ok,bind_tc_ok,ite_true,Bool.false_eq_true,ite_false,Bool.true_and]
        rw [← h]
  unfold Defined at def_
  by_cases low : (row r).symbol < cx.obj.first_global.val
  · rw [ite_eq_left low] at def_
    obtain ⟨o,read,rfl⟩ := def_
    have low : (UScalar.cast .Usize u : Std.Usize) < cx.obj.first_global := by rw [UScalar.lt_equiv,cast]; exact low
    exact finish (by simp only [low,ite_true,read _ cast,bind_ok,bind_tc_ok,core.option.Option.is_some])
  · rw [ite_eq_right low] at def_
    obtain ⟨g,x,rg,rx,rfl⟩ := def_
    obtain ⟨j,sub,sub',vj⟩ := Straight.minusSize (UScalar.cast .Usize u : Std.Usize) cx.obj.first_global (by rw [cast]; omega)
    rw [cast] at vj
    have high : ¬(UScalar.cast .Usize u : Std.Usize) < cx.obj.first_global := by rw [UScalar.lt_equiv,cast]; exact low
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId) l j = ok (some g) := by rw [← rg,← vj]; rfl
    have small : (UScalar.cast .Usize g : Std.Usize).val = g.val := same_index g
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) cx.common.resolution.globals (UScalar.cast .Usize g) = ok x := by
      simp [alloc.vec.Vec.index_usize,small,rx]
    refine finish ?_
    simp only [high,ite_false,sub,sub',lift,get,bind_ok,bind_tc_ok,core.option.Option.is_some_and,ConvertedFields.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared6GlobalIdBool.call_once,
      bald_input_types.GlobalId.index,read]
    cases x.def <;> rfl

/-- So the scan finds out what `Facts` says, if it finds the right dropped records. -/
theorem facts_of {cx : FileCx} {shndx : Std.Usize} {rows : Relocations} {places : bald_layout_placement.ScanTargets} {ranges : alloc.vec.Vec (core.ops.range.Range Std.U64)} {all : Bool}
    (live : cx.common.lld = true → bald_reloc_scan_eh_x86_64.dropped.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeU64.call_once (cx,shndx,rows) () = ok ranges)
    (apart : ranges.val.Pairwise (fun a b => a.end.val ≤ b.start.val)) (forward : ∀ x ∈ ranges.val, x.start.val ≤ x.end.val)
    (records : cx.common.lld = false → bald_reloc_scan_eh_x86_64.all_dropped cx shndx rows places = ok all)
    (machine : cx.obj.e_machine.val = 62) (wide : cx.obj.elf32 = false) (bytes : Slice Std.U8) (text : bald_input_types.ObjectFile.section_bytes cx.obj shndx = ok (.Ok bytes))
    (F : alloc.vec.Vec Std.U64) (fields : bald_eh_frame_rewrite.fields bytes .Bits64 cx.obj.big_endian = ok (.Ok F)) (sorted : F.val.Pairwise (fun a b => a.val < b.val))
    (l : Slice bald_input_types.GlobalId) (own : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_input_types.GlobalId)) cx.common.resolution.file_globals
      (UScalar.cast .Usize cx.file) = ok l) (defined : bald_elf_abi.Rela → Bool)
    (defs : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → (row r).code = 1 → Defined cx l r (defined r)) :
    Facts cx shndx rows places ranges all (fun r => defined r && decide (r.r_offset ∈ F.val)) (fun s => s.section = shndx ∧ (s.fields = none ∨ s.fields = some F)) where
  live := live
  sorted := apart
  forward := forward
  records := records
  start := ⟨⟨shndx,none⟩,rfl,rfl,.inl rfl⟩
  own := ⟨l,own,fun s good i r here one => contains_exact cx machine wide shndx bytes text F fields sorted l s good r one _ (defs i r here one)⟩

#print axioms contains_exact
end Scan.Loop
