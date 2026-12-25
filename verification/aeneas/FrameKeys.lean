import FrameSource

/-! The key by which `bald-eh-frame` compares two CIEs (`Source::key`), for a CIE with any relocations, such as that of a personality routine:
its bytes, and for each relocation its place, its type, its target and its addend. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame
open bald_reloc_records (Relocations)
namespace FrameKeys
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The iterator still has these rows. -/
def Yields : bald_reloc_records.iter.Iter → List bald_elf_abi.Rela → Prop
  | .Full i, l => i.slice.val.drop i.i = l
  | .Compact i, l => (i.slice.val.drop i.i).map FrameSource.full = l

private theorem slice_next {T : Type} (i : core.slice.iter.Iter T) : ∃ i', core.slice.iter.IteratorSliceIter.next i = ok ((i.slice.val.drop i.i).head?,i') ∧
    i'.slice.val.drop i'.i = (i.slice.val.drop i.i).tail := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : i.i < i.slice.val.length
  · have h' : i.i < i.slice.len.val := by simpa using h
    simp only [h',↓reduceDIte]
    refine ⟨_,congrArg (fun x => ok (x,_)) ?_,?_⟩
    · rw [List.head?_drop,List.getElem?_eq_getElem h]; rfl
    · simp [List.tail_drop]
  · have h' : ¬i.i < i.slice.len.val := by simpa using h
    simp only [h',↓reduceDIte]
    have : i.slice.val.drop i.i = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨i,by simp [this],by simp [this]⟩

theorem next_exact {it : bald_reloc_records.iter.Iter} {l : List bald_elf_abi.Rela} (h : Yields it l) :
    ∃ it', bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next it = ok (l.head?,it') ∧ Yields it' l.tail := by
  cases it with
  | Full i =>
    obtain ⟨i',run,rest⟩ := slice_next i
    obtain rfl := h
    exact ⟨.Full i',by simp only [bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next,run,bind_ok,uncurry_apply_pair,core.option.Option.copied],rest⟩
  | Compact i =>
    obtain ⟨i',run,rest⟩ := slice_next i
    obtain rfl := h
    refine ⟨.Compact i',?_,by simp only [Yields,rest,List.map_tail]⟩
    simp only [bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next,run,bind_ok,uncurry_apply_pair,List.head?_map]
    cases (i.slice.val.drop i.i).head? with
    | none => simp only [core.option.Option.map,bind_ok,Option.map]
    | some c =>
      simp only [core.option.Option.map,bald_reloc_records.iter.IteratorIterRela.next.closure.Insts.CoreOpsFunctionFnOnceTupleShared2CompactRelaRela.call_once,
        FrameSource.full_is,bind_tc_ok,bind_ok,Option.map]

/-- A table has only one list of rows. -/
theorem one_list {t : Relocations} {xs ys : List bald_elf_abi.Rela} (a : FrameSource.Table t xs) (b : FrameSource.Table t ys) (_ : xs.length < 2^31) : xs = ys := by
  obtain ⟨n,count,n_is⟩ := a.count
  obtain ⟨m,count',m_is⟩ := b.count
  rw [count] at count'
  simp only [ok.injEq] at count'
  subst count'
  refine List.ext_getElem? fun i => ?_
  by_cases low : i < xs.length
  · have x := a.get (UScalar.ofNatCore (ty := .Usize) i (by scalar_tac))
    have y := b.get (UScalar.ofNatCore (ty := .Usize) i (by scalar_tac))
    rw [x] at y
    simpa using y
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- The rows from `x` to before `y`. -/
theorem slice_exact {t : Relocations} {rs : List bald_elf_abi.Rela} (table : FrameSource.Table t rs) (small : rs.length < 2^31) {x y : Std.Usize}
    (order : x.val ≤ y.val) (upto : y.val ≤ rs.length) : ∃ r it, t.slice (core.slice.index.SliceIndexRangeUsizeSlice bald_elf_abi.Rela)
      (core.slice.index.SliceIndexRangeUsizeSlice bald_reloc_records.CompactRela) ⟨x,y⟩ = ok r ∧
      Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter r = ok it ∧ Yields it ((rs.drop x.val).take (y.val-x.val)) := by
  obtain ⟨n,count,n_is⟩ := table.count
  have cut {T : Type} (s : Slice T) (long : y.val ≤ s.val.length) : ∃ c, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨x,y⟩ = ok (some c) ∧
      c.val = (s.val.drop x.val).take (y.val-x.val) := by
    refine ⟨.from (s.val.slice x.val y.val) (by have := s.property; simp [List.slice]; omega),?_,by simp [List.slice]⟩
    have a : x ≤ y := order
    simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,a,long]
  cases t with
  | Full rows =>
    obtain rfl := one_list table (FrameSource.full_table rows) small
    obtain ⟨c,got,is⟩ := cut rows (by simpa using upto)
    refine ⟨.Full c,.Full ⟨c,0⟩,?_,?_,by simp [Yields,is]⟩
    · unfold Relocations.slice Relocations.get_range
      simp only [got,bind_ok,bind_tc_ok,core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,Relocations.Full.constructor,core.option.Option.expect,Result.ofOption]
    · simp only [Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter,Relocations.iter,core.slice.Slice.iter,bind_ok]
  | Compact rows =>
    obtain rfl := one_list table (FrameSource.compact_table rows) small
    obtain ⟨c,got,is⟩ := cut rows (by simpa using upto)
    refine ⟨.Compact c,.Compact ⟨c,0⟩,?_,?_,by simp [Yields,is]⟩
    · unfold Relocations.slice Relocations.get_range
      simp only [got,bind_ok,bind_tc_ok,core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,Relocations.Compact.constructor,core.option.Option.expect,Result.ofOption]
    · simp only [Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter,Relocations.iter,core.slice.Slice.iter,bind_ok]

/-- What a key says about a relocation of a CIE that starts at `start`. -/
def Loc (s : Source (σ := σ)) (start : Nat) (r : bald_elf_abi.Rela) (x : Std.U64 × bald_got_key.GotTarget × Std.I64) : Prop :=
  x.1.val = (r.r_offset.val-start)*2^32+r.r_info.val%2^32 ∧
    (∃ n : Std.U32, n.val = r.r_info.val/2^32 ∧ resolve_target s.file s.obj s.resolution n = ok (.Ok x.2.1)) ∧ x.2.2 = r.r_addend

/-- A key for the CIE from `a` to `b` of the section `s` with the relocations `rs`. -/
structure Keys (s : Source (σ := σ)) (a b : Nat) (rs : List bald_elf_abi.Rela) (k : CieKey) : Prop where
  bytes : k.bytes.val = (s.data.val.drop a).take (b-a)
  plain : k.opaque = none
  relocs : List.Forall₂ (Loc s a) rs k.relocs.val

/-- The symbol of this relocation is in the table of its file. -/
def Resolves (s : Source (σ := σ)) (r : bald_elf_abi.Rela) : Prop :=
  ∀ n : Std.U32, n.val = r.r_info.val/2^32 → ∃ t, resolve_target s.file s.obj s.resolution n = ok (.Ok t)

private theorem place (hi lo : Std.U32) : ∃ v : Std.U64, ((core.convert.num.FromU64U32.from hi) <<< 32#i32 = ok v ∧
    Std.U64.wrapping_shl (core.convert.num.FromU64U32.from hi) (IScalar.hcast .U32 32#i32) = v) ∧
    (v ||| core.convert.num.FromU64U32.from lo).val = hi.val*2^32+lo.val := by
  refine ⟨_,⟨Straight.shl _ 32#i32 (by decide),Straight.shlU64 _ 32#i32 (by decide)⟩,?_⟩
  have h : hi.val < 2^32 := hi.hBounds
  have l : lo.val < 2^32 := lo.hBounds
  have wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
  rw [UScalar.val_or]
  have up : (⟨(core.convert.num.FromU64U32.from hi).bv <<< (32#i32 : Std.I32).toNat⟩ : Std.U64).val = hi.val <<< 32 := by
    change ((core.convert.num.FromU64U32.from hi).bv <<< 32).toNat = _
    rw [BitVec.toNat_shiftLeft]
    change (core.convert.num.FromU64U32.from hi).val <<< 32 % 2^64 = _
    rw [wide,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  rw [up,wide,Nat.shiftLeft_eq,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt l]

theorem loop_exact (s : Source (σ := σ)) {start stop : Std.Usize} (order : start.val ≤ stop.val) (upto : stop.val ≤ s.data.val.length) :
    ∀ (l : List bald_elf_abi.Rela) (it : bald_reloc_records.iter.Iter) (relocs : alloc.vec.Vec (Std.U64 × bald_got_key.GotTarget × Std.I64)),
      Yields it l → relocs.val.length+l.length < 2^31 →
      (∀ r ∈ l, start.val ≤ r.r_offset.val ∧ r.r_offset.val-start.val < 2^32 ∧ Resolves s r) →
      ∃ k more, Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key_loop s it s.file start stop relocs = ok (.Ok k) ∧
        k.bytes.val = (s.data.val.drop start.val).take (stop.val-start.val) ∧ k.opaque = none ∧ k.relocs.val = relocs.val ++ more ∧ List.Forall₂ (Loc s start.val) l more := by
  intro l
  induction l with
  | nil =>
    intro it relocs yields _ _
    obtain ⟨it',next,_⟩ := next_exact yields
    obtain ⟨b,cut,bytes⟩ : ∃ b : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s.data ⟨start,stop⟩ = ok b ∧
        b.val = (s.data.val.drop start.val).take (stop.val-start.val) := by
      obtain ⟨b,run,is,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨start,stop⟩ s.data (by simpa using order) (by simpa using upto))
      exact ⟨b,run,by simpa [List.slice] using is⟩
    refine ⟨⟨b,none,relocs⟩,[],LoopRounds.last ?_,bytes,rfl,by simp,.nil⟩
    simp only [Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key_loop.body,next,List.head?_nil,bind_ok,uncurry_apply_pair,cut]
  | cons r l ih =>
    intro it relocs yields few all
    obtain ⟨it',next,yields'⟩ := next_exact yields
    obtain ⟨low,near,resolves⟩ := all r List.mem_cons_self
    obtain ⟨n,sym,n_is⟩ : ∃ n, r.sym = ok n ∧ n.val = r.r_info.val/2^32 := FrameParsed.sym_exact (FrameSource.row r)
    obtain ⟨ty,kind,ty_is⟩ : ∃ n, r.rtype = ok n ∧ n.val = r.r_info.val%2^32 := FrameParsed.kind_exact (FrameSource.row r)
    obtain ⟨t,target⟩ := resolves n n_is
    have wide : (UScalar.cast .U64 start : Std.U64).val = start.val := by simp
    obtain ⟨d,sub,d_is⟩ : ∃ d, U64.checked_sub r.r_offset (UScalar.cast .U64 start) = some d ∧ d.val = r.r_offset.val-start.val := by
      have spec := Std.U64.checked_sub_bv_spec r.r_offset (UScalar.cast .U64 start)
      cases h : U64.checked_sub r.r_offset (UScalar.cast .U64 start) with
      | none => rw [h] at spec; simp only [wide] at spec; omega
      | some d => rw [h] at spec; exact ⟨d,rfl,by have := spec.2.1; rw [wide] at this; omega⟩
    obtain ⟨into,hi_is⟩ := FrameParse.thin64 (v := d) (by omega)
    obtain ⟨v,shift,loc⟩ := place (UScalar.cast .U32 d) ty
    obtain ⟨relocs',push,rs⟩ := FrameParse.pushed relocs (v ||| core.convert.num.FromU64U32.from ty,t,r.r_addend) (by simp at few; omega)
    have grown : relocs'.val.length = relocs.val.length+1 := by rw [rs]; simp
    obtain ⟨k,more,run,bytes,plain,kept,rest⟩ := ih it' relocs' yields' (by simp at few; omega) fun r m => all r (List.mem_cons_of_mem _ m)
    refine ⟨k,(v ||| core.convert.num.FromU64U32.from ty,t,r.r_addend) :: more,(LoopRounds.more ?_).trans run,bytes,plain,by rw [kept,rs]; simp,
      .cons ⟨by rw [loc,hi_is,d_is,ty_is],⟨n,n_is,target⟩,rfl⟩ rest⟩
    simp only [Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key_loop.body,next,List.head?_cons,bind_ok,uncurry_apply_pair,sym,target,
      core.result.Result.Insts.CoreOpsTry.branch,U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,core.result.Result.map_err,lift,sub,core.option.Option.and_then,
      InputSourceCieKey.key.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32.call_once,into,core.result.Result.ok,core.option.Option.ok_or_else,shift,kind,push]

/-- **`Source::key` of a CIE**, whose relocations have the rows from `x` to before `y`. -/
theorem key_exact {s : Source (σ := σ)} {rs : List bald_elf_abi.Rela} (table : FrameSource.Table s.relas rs) (small : rs.length < 2^31) {start stop x y : Std.Usize}
    (order : start.val ≤ stop.val) (upto : stop.val ≤ s.data.val.length) (rows : x.val ≤ y.val) (rows' : y.val ≤ rs.length)
    (all : ∀ r ∈ (rs.drop x.val).take (y.val-x.val), start.val ≤ r.r_offset.val ∧ r.r_offset.val-start.val < 2^32 ∧ Resolves s r) :
    ∃ k, Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key s start stop x y = ok (.Ok k) ∧ Keys s start.val stop.val ((rs.drop x.val).take (y.val-x.val)) k := by
  obtain ⟨r,it,cut,made,yields⟩ := slice_exact table small rows rows'
  obtain ⟨k,more,run,bytes,plain,kept,each⟩ := loop_exact s order upto _ it (.new _) yields (by simp; omega) all
  refine ⟨k,?_,bytes,plain,by rw [kept]; simpa using each⟩
  simp only [Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key,cut,made,bind_ok,run]

#print axioms key_exact
end FrameKeys
