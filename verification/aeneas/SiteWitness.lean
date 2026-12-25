import SiteReturns
import SiteExample
import LocalTargets
import DroppedTargets
import ThreadTargets
/-! The steps return for `SiteExample` and leave out some of its words. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_inputs AllPaths SiteExample
set_option linter.unusedSimpArgs false
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DroppedSites
open bald_input_types (ObjectFile SectionRelocationId)

private theorem sym_ (n : Std.U64) (m : Std.U32) (h : n.val / 2 ^ 32 = m.val) : bald_elf_abi.Rela.sym (row n) = ok m := by
  have shift : n >>> 32#i32 = ok ⟨n.bv >>> 32⟩ := Straight.shr n 32#i32 (by decide)
  have value_ : (⟨n.bv >>> 32⟩ : Std.U64).val = n.val / 2^32 := by
    change (n.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨u,run,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec ⟨n.bv >>> 32⟩)
  obtain ⟨u,rfl,is⟩ := fits (by rw [value_,h]; have := m.hBounds; scalar_tac)
  have : u = m := UScalar.eq_of_val_eq (by rw [is,value_,h])
  subst this
  simp only [bald_elf_abi.Rela.sym,row,shift,Straight.shrU64 _ 32#i32 (by decide),show (32#i32).toNat = 32 from rfl,core.result.Result.expect,lift,Std.bind_ok,Std.bind_tc_ok,run]

private theorem named_ (i : Std.U32) (n : Std.U64) (m : Std.U32) (h : n.val / 2 ^ 32 = m.val) (at_ : rows.val[i.val]? = some (row n)) : named file (site i) = ok (some (UScalar.cast .Usize m)) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) rows (UScalar.cast .Usize i) = ok (some (row n)) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,at_]
  simp [named,site,SectionRelocationId.impl.section,SectionRelocationId.impl.relocation,bald_input_types.SectionId.index,bald_input_types.RelocationId.index,ObjectFile.relas_for,
    ForeignCalls.function0,bald_reloc_records.Relocations.at,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,ofOption,sym_ n m h]

/-- The five words name the symbols 1 to 5. -/
private theorem five (P : SectionRelocationId → Prop) (h : ∀ i m : Std.U32, m.val = i.val + 1 → m.val ≤ 5 → named file (site i) = ok (some (UScalar.cast .Usize m)) → P (site i)) : ∀ s ∈ sites.val, P s := by
  intro s m
  simp only [sites,alloc.vec.Vec.from_val,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact h _ 1#u32 (by simp) (by simp) (named_ _ 0x100000001#u64 _ (by simp) (by simp [rows]))
  · exact h _ 2#u32 (by simp) (by simp) (named_ _ 0x200000001#u64 _ (by simp) (by simp [rows]))
  · exact h _ 3#u32 (by simp) (by simp) (named_ _ 0x300000001#u64 _ (by simp) (by simp [rows]))
  · exact h _ 4#u32 (by simp) (by simp) (named_ _ 0x400000001#u64 _ (by simp) (by simp [rows]))
  · exact h _ 5#u32 (by simp) (by simp) (named_ _ 0x500000001#u64 _ (by simp) (by simp [rows]))

/-- The section of each symbol. -/
private theorem section_ : ∀ m : Std.Usize, m.val < 6 → ObjectFile.sym_real_section file m =
    ok (if m.val = 1 then some 1#u32 else if m.val = 2 ∨ m.val = 4 then some 2#u32 else if m.val = 3 then some 3#u32 else none) := by
  intro m small
  have a : bald_elf_types.SHN_UNDEF = 0#u16 := by unfold bald_elf_types.SHN_UNDEF; rfl
  have b : bald_elf_types.SHN_LORESERVE = 65280#u16 := by unfold bald_elf_types.SHN_LORESERVE; rfl
  have c : bald_elf_types.SHN_XINDEX = 65535#u16 := by unfold bald_elf_types.SHN_XINDEX; rfl
  have one : (UScalar.cast .U32 (1#u16 : Std.U16) : Std.U32) = 1#u32 := UScalar.eq_of_val_eq (by simp)
  have two : (UScalar.cast .U32 (2#u16 : Std.U16) : Std.U32) = 2#u32 := UScalar.eq_of_val_eq (by simp)
  have three : (UScalar.cast .U32 (3#u16 : Std.U16) : Std.U32) = 3#u32 := UScalar.eq_of_val_eq (by simp)
  have : m.val = 0 ∨ m.val = 1 ∨ m.val = 2 ∨ m.val = 3 ∨ m.val = 4 ∨ m.val = 5 := by omega
  rcases this with h | h | h | h | h | h <;>
    simp [ObjectFile.sym_real_section,file,Slice.index_usize,h,symbol,a,b,c,lift,one,two,three,bald_input_types.SectionId.from_u32]

/-- What the first step asks of each symbol. -/
private theorem local_ (m : Std.Usize) (small : m.val < 6) :
    eligibility.retain_local_targets.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut (file,places,folded,0#u32) m = ok (decide (m.val ≠ 1),(file,places,folded,0#u32)) := by
  have low : file.first_global = 3#usize := rfl
  have none_ : bald_layout_placement.DROPPED = 0#u32 := by unfold bald_layout_placement.DROPPED bald_layout_placement.PlacementTarget.DROPPED; rfl
  unfold eligibility.retain_local_targets.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
  have : m.val = 0 ∨ m.val = 1 ∨ m.val = 2 ∨ m.val = 3 ∨ m.val = 4 ∨ m.val = 5 := by omega
  show (if m >= file.first_global then _ else _) = _
  simp only [low,section_ m small,bind_ok]
  rcases this with h | h | h | h | h | h <;>
    simp [h,core.option.Option.is_none_or,eligibility.retain_local_targets.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once,bald_input_types.SectionId.index,Slice.index_usize,places,
      gone,here,none_,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget,
      bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,bald_input_types.InputSectionId.new,bald_folded_sections.FoldedSections.contains,folded] <;> rfl

private theorem near (s : SectionRelocationId) (m : s ∈ sites.val) : UScalar.cast .Usize s.section ≠ core.num.Usize.MAX := by
  have two : (UScalar.cast .Usize s.section).val = 2 := by
    simp only [sites,alloc.vec.Vec.from_val,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> simp [site]
  have big : (core.num.Usize.MAX).val ≠ 2 := by scalar_tac
  intro no
  rw [no] at two
  exact big two

/-- What a step leaves of the example, if its test says `keeps`. -/
private theorem left_ {T : Type} {inst : core.ops.function.FnMut T Std.Usize Bool} {k : T} {keeps : Nat → Bool} (call : ∀ m : Std.Usize, m.val < 6 → inst.call_mut k m = ok (keeps m.val,k)) :
    (∃ l, bald_reloc_recovery.excluded.retain_by_symbol inst file sites k = ok (.Ok (),l,k)) ∧
      sites.val.filter (passes inst k file) = [(site 0#u32,1),(site 1#u32,2),(site 2#u32,3),(site 3#u32,4),(site 4#u32,5)].filterMap fun p => if keeps p.2 then some p.1 else none := by
  refine ⟨kept_returns inst file sites k (five _ fun _ m _ five_ e => ⟨_,_,e,call _ (by simp; omega)⟩) near,?_⟩
  have one (i m : Std.U32) (n : Std.U64) (h : n.val / 2 ^ 32 = m.val) (at_ : rows.val[i.val]? = some (row n)) (small : m.val < 6) : passes inst k file (site i) = keeps m.val := by
    have := call (UScalar.cast .Usize m) (by simpa using small)
    simp [passes,named_ i n m h at_,this]
  have a := one 0#u32 1#u32 0x100000001#u64 (by simp) (by simp [rows]) (by simp)
  have b := one 1#u32 2#u32 0x200000001#u64 (by simp) (by simp [rows]) (by simp)
  have c := one 2#u32 3#u32 0x300000001#u64 (by simp) (by simp [rows]) (by simp)
  have d := one 3#u32 4#u32 0x400000001#u64 (by simp) (by simp [rows]) (by simp)
  have e := one 4#u32 5#u32 0x500000001#u64 (by simp) (by simp [rows]) (by simp)
  simp only [show (1#u32 : Std.U32).val = 1 from rfl,show (2#u32 : Std.U32).val = 2 from rfl,show (3#u32 : Std.U32).val = 3 from rfl,show (4#u32 : Std.U32).val = 4 from rfl,
    show (5#u32 : Std.U32).val = 5 from rfl] at a b c d e
  simp only [sites,alloc.vec.Vec.from_val,List.filter_cons,List.filter_nil,a,b,c,d,e,List.filterMap_cons,List.filterMap_nil]
  cases keeps 1 <;> cases keeps 2 <;> cases keeps 3 <;> cases keeps 4 <;> cases keeps 5 <;> rfl

/-- **The first step** leaves out the word that names the symbol of the dropped section. -/
theorem locals_hold : ∃ l, eligibility.retain_local_targets file places 0#u32 folded sites = ok (.Ok (),l) ∧ l.val = [site 1#u32,site 2#u32,site 3#u32,site 4#u32] := by
  obtain ⟨⟨l,run⟩,is⟩ := left_ (inst := eligibility.retain_local_targets.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool) (k := (file,places,folded,0#u32)) (keeps := fun m => decide (m ≠ 1)) local_
  refine ⟨l,?_,?_⟩
  · have a : alloc.vec.Vec.is_empty sites = ok false := by simp [alloc.vec.Vec.is_empty,sites]
    have b : core.slice.Slice.is_empty file.lazy_relas = ok true := by simp [core.slice.Slice.is_empty,file,bare]
    have c : ∃ q : Std.Usize, alloc.vec.Vec.len sites / 4#usize = ok q ∧ ¬ file.first_global ≤ q := by
      obtain ⟨q,e,is⟩ := Straight.result (Std.Usize.div_spec (x := alloc.vec.Vec.len sites) (y := 4#usize) (by simp))
      refine ⟨q,e,?_⟩
      simp [sites] at is
      simp [file]; scalar_tac
    obtain ⟨q,c1,c2⟩ := c
    unfold eligibility.retain_local_targets
    simp only [a,b,c1,bind_ok,Bool.false_eq_true,ite_false,ite_true]
    rw [ite_eq_right c2,run]
    simp only [bind_ok,uncurry]
  · rw [(kept _ file sites _ (fun n => (lost_ places folded 0#u32 file n).imp fun _ h => h.1) _ run rfl).is,is]
    rfl

/-- What the second step asks of each symbol. -/
private theorem excluded_ (m : Std.Usize) (small : m.val < 6) :
    bald_reloc_recovery.excluded.retain.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut (file,names,0#u32,true,files,.from [places] (by simp; scalar_tac)) m =
      ok (decide (m.val ≠ 3),(file,names,0#u32,true,files,.from [places] (by simp; scalar_tac))) := by
  have low : file.first_global = 3#usize := rfl
  have none_ : bald_layout_placement.DROPPED = 0#u32 := by unfold bald_layout_placement.DROPPED bald_layout_placement.PlacementTarget.DROPPED; rfl
  have flag : bald_elf_types.SHF_EXCLUDE = 0x80000000#u64 := by unfold bald_elf_types.SHF_EXCLUDE; rfl
  have yes : (0x80000002#u64 : Std.U64) &&& 0x80000000#u64 ≠ 0#u64 := by decide
  have no : (0x403#u64 : Std.U64) &&& 0x80000000#u64 = 0#u64 := by decide
  have row_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_input_types.GlobalId)) names.file_globals (UScalar.cast .Usize (0#u32 : Std.U32)) =
      ok (.from [0#u32,1#u32,2#u32] (by simp; scalar_tac)) := by simp [names,alloc.vec.Vec.index_usize]
  unfold bald_reloc_recovery.excluded.retain.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
  show (if m < file.first_global then _ else _) = _
  by_cases lower : m < file.first_global
  · rw [ite_eq_left lower]
    have : m.val ≠ 3 := by rw [low] at lower; scalar_tac
    simp [this]; rfl
  rw [ite_eq_right lower]
  obtain ⟨q,e,e',is⟩ := Straight.minusSize m file.first_global (by scalar_tac)
  have : m.val = 3 ∨ m.val = 4 ∨ m.val = 5 := by rw [low] at lower; scalar_tac
  simp only [bald_input_types.FileId.index,row_,e,e',lift,bind_ok]
  have low' : file.first_global.val = 3 := rfl
  rw [low'] at is
  have sec := section_ m small
  have at_ : Slice.index_usize files (UScalar.cast .Usize (0#u32 : Std.U32)) = ok file := by simp [Slice.index_usize,files]
  have places_ : Slice.index_usize (.from [places] (by simp; scalar_tac) : Slice (Slice bald_layout_placement.Placement)) (UScalar.cast .Usize (0#u32 : Std.U32)) = ok places := by simp [Slice.index_usize]
  have four : ObjectFile.sym_real_section file (UScalar.cast .Usize (4#u32 : Std.U32)) = ok (some 2#u32) := by rw [section_ _ (by simp)]; simp
  have three : ObjectFile.sym_real_section file (UScalar.cast .Usize (3#u32 : Std.U32)) = ok (some 3#u32) := by rw [section_ _ (by simp)]; simp
  have outs : ∀ (n : Std.Usize) (sec : Std.U32) (b : Bool), ObjectFile.sym_real_section file n = ok (some sec) → (b = true ∧ sec = 3#u32 ∨ b = false ∧ sec = 2#u32) →
      core.option.Option.is_some_and bald_reloc_recovery.excluded.retain.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairFileIdUsizeBool (some ((0#u32 : bald_input_types.FileId),n))
        (files,.from [places] (by simp; scalar_tac)) = ok b := by
    intro n sec b real which
    simp only [core.option.Option.is_some_and]
    have f0 : files.val[0]? = some file := by simp [files]
    have s2 : file.sections.val[2]? = some (header 0x403#u64) := by simp [file]
    have s3 : file.sections.val[3]? = some (header 0x80000002#u64) := by simp [file]
    have p3 : places.val[3]? = some gone := by simp [places]
    have yes : (0x80000002 : Nat) &&& 2147483648 ≠ 0 := by decide
    have no : (0x403 : Nat) &&& 2147483648 = 0 := by decide
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [bald_reloc_recovery.excluded.retain.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairFileIdUsizeBool.call_once,bald_input_types.FileId.index,Slice.index_usize,f0,real,
        bald_reloc_recovery.excluded.retain.closure.closure.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once,bald_input_types.SectionId.index,s3,p3,flag,header,gone,none_,lift,
        core.option.Option.is_some_and,bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,yes]
    · simp [bald_reloc_recovery.excluded.retain.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairFileIdUsizeBool.call_once,bald_input_types.FileId.index,Slice.index_usize,f0,real,
        bald_reloc_recovery.excluded.retain.closure.closure.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once,bald_input_types.SectionId.index,s2,flag,header,lift,
        core.option.Option.is_some_and,no]
  rcases this with h | h | h
  · have z : q.val = 0 := by omega
    have g_ : names.globals.index_usize (UScalar.cast .Usize (0#u32 : Std.U32)) = ok (name_ (.Section ⟨0#u32,3#u32⟩) 0#u8) := by simp [names,alloc.vec.Vec.index_usize]
    simp [Slice.index_usize,z,h,bald_input_types.GlobalId.index,g_,name_,bald_input_types.SymbolId.index]
    rw [outs _ _ true three (.inl ⟨rfl,rfl⟩)]
    simp; rfl
  · have z : q.val = 1 := by omega
    have g_ : names.globals.index_usize (UScalar.cast .Usize (1#u32 : Std.U32)) = ok (name_ (.Section ⟨0#u32,4#u32⟩) 1#u8) := by simp [names,alloc.vec.Vec.index_usize]
    simp [Slice.index_usize,z,h,bald_input_types.GlobalId.index,g_,name_,bald_input_types.SymbolId.index]
    rw [outs _ _ false four (.inr ⟨rfl,rfl⟩)]
    simp; rfl
  · have z : q.val = 2 := by omega
    have g_ : names.globals.index_usize (UScalar.cast .Usize (2#u32 : Std.U32)) = ok (name_ .WeakUndef 0#u8) := by simp [names,alloc.vec.Vec.index_usize]
    simp [Slice.index_usize,z,h,bald_input_types.GlobalId.index,g_,name_,core.option.Option.is_some_and]
    rfl

/-- **The second step** leaves out the word that names the symbol of the excluded section. -/
theorem excluded_hold : ∃ l, bald_reloc_recovery.excluded.retain files (.from [places] (by simp; scalar_tac)) 0#u32 names true sites = ok (.Ok (),l) ∧
    l.val = [site 0#u32,site 1#u32,site 3#u32,site 4#u32] := by
  obtain ⟨⟨l,run⟩,is⟩ := left_ (inst := bald_reloc_recovery.excluded.retain.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool) (k := (file,names,0#u32,true,files,.from [places] (by simp; scalar_tac)))
    (keeps := fun m => decide (m ≠ 3)) excluded_
  have first : Slice.index_usize files (UScalar.cast .Usize (0#u32 : Std.U32)) = ok file := by simp [Slice.index_usize,files]
  refine ⟨l,?_,?_⟩
  · unfold bald_reloc_recovery.excluded.retain
    simp only [bald_input_types.FileId.index,first,bind_ok,run,uncurry]
  · rw [(kept _ file sites _ (fun n => (excludes files _ 0#u32 names true file n).imp fun _ h => h.1) _ run rfl).is,is]
    rfl

/-- What the third step says of each word. -/
private theorem offset (i m : Std.U32) (n : Std.U64) (h : n.val / 2 ^ 32 = m.val) (at_ : rows.val[i.val]? = some (row n)) (from_ : 1 ≤ m.val) (small : m.val < 6) :
    bald_reloc_recovery.tls.names_offset files names flags (0#usize,file) (some .X86_64) (site i) = ok (decide (m.val = 2 ∨ m.val = 4)) := by
  have low : file.first_global = 3#usize := rfl
  have kind : bald_elf_types.STT_TLS = 6#u8 := by unfold bald_elf_types.STT_TLS; rfl
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) rows (UScalar.cast .Usize i) = ok (some (row n)) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,at_]
  have type_ : ∃ t, bald_elf_abi.Rela.rtype (row n) = ok t := by
    unfold bald_elf_abi.Rela.rtype
    have low_ : ((row n).r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val < 2^32 := by
      have : ((row n).r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = (row n).r_info.val % 2^32 := by
        change (row n).r_info.val &&& (2^32-1) = _
        exact Nat.and_two_pow_sub_one_eq_mod _ _
      omega
    obtain ⟨o,run,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec ((row n).r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX))
    obtain ⟨u,rfl,_⟩ := fits (by rw [U32.max_eq]; omega)
    exact ⟨u,by simp only [lift,Std.bind_ok,Std.bind_tc_ok,run,core.result.Result.expect]⟩
  obtain ⟨t,type_⟩ := type_
  have row_ : names.file_globals.index_usize 0#usize =
      ok (.from [0#u32,1#u32,2#u32] (by simp; scalar_tac)) := by simp [names,alloc.vec.Vec.index_usize]
  have s1 : file.symbols.val[1]? = some (symbol 1#u8 1#u16) := by simp [file]
  have s2 : file.symbols.val[2]? = some (symbol 6#u8 2#u16) := by simp [file]
  have s4 : file.symbols.val[4]? = some (symbol 0x16#u8 2#u16) := by simp [file]
  have f0 : files.val[0]? = some file := by simp [files]
  have g0 : names.globals.index_usize (UScalar.cast .Usize (0#u32 : Std.U32)) = ok (name_ (.Section ⟨0#u32,3#u32⟩) 0#u8) := by simp [names,alloc.vec.Vec.index_usize]
  have g1 : names.globals.index_usize (UScalar.cast .Usize (1#u32 : Std.U32)) = ok (name_ (.Section ⟨0#u32,4#u32⟩) 1#u8) := by simp [names,alloc.vec.Vec.index_usize]
  have g2 : names.globals.index_usize (UScalar.cast .Usize (2#u32 : Std.U32)) = ok (name_ .WeakUndef 0#u8) := by simp [names,alloc.vec.Vec.index_usize]
  have : m.val = 1 ∨ m.val = 2 ∨ m.val = 3 ∨ m.val = 4 ∨ m.val = 5 := by omega
  have lower (few : m.val < 3) : bald_reloc_recovery.tls.names_offset files names flags (0#usize,file) (some .X86_64) (site i) = (do
      let s ← Slice.index_usize file.symbols (UScalar.cast .Usize m)
      let i3 ← bald_elf_abi.Sym.sym_type s
      ok (decide (i3 = bald_elf_types.STT_TLS))) := by
    have few : m.val < file.first_global.val := few
    unfold bald_reloc_recovery.tls.names_offset
    simp [site,SectionRelocationId.impl.section,SectionRelocationId.impl.relocation,bald_input_types.SectionId.index,bald_input_types.RelocationId.index,ObjectFile.relas_for,
      ForeignCalls.function0,bald_reloc_records.Relocations.at,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,ofOption,sym_ n m h,
      core.result.Result.unwrap,core.option.Option.is_some_and,bald_reloc_recovery.tls.names_offset.closure.Insts.CoreOpsFunctionFnOnceTupleArchBool.call_once,type_,no_slot,lift,row_,few]
  have upper (many : 3 ≤ m.val) : ∃ q : Std.Usize, q.val = m.val - 3 ∧ bald_reloc_recovery.tls.names_offset files names flags (0#usize,file) (some .X86_64) (site i) = (do
      let global ← Slice.index_usize (.from [0#u32,1#u32,2#u32] (by simp; scalar_tac)) q
      let i4 ← bald_input_types.GlobalId.index global
      bald_reloc_recovery.tls.tls_global files names flags i4) := by
    obtain ⟨q,e,e',is⟩ := Straight.minusSize (UScalar.cast .Usize m) file.first_global (by rw [low]; simpa using many)
    have not_ : ¬ m.val < file.first_global.val := by rw [low]; simpa using many
    refine ⟨q,by rw [is,low]; simp,?_⟩
    unfold bald_reloc_recovery.tls.names_offset
    simp [site,SectionRelocationId.impl.section,SectionRelocationId.impl.relocation,bald_input_types.SectionId.index,bald_input_types.RelocationId.index,ObjectFile.relas_for,
      ForeignCalls.function0,bald_reloc_records.Relocations.at,bald_reloc_records.Relocations.get,get,core.option.Option.copied,core.option.Option.expect,ofOption,sym_ n m h,
      core.result.Result.unwrap,core.option.Option.is_some_and,bald_reloc_recovery.tls.names_offset.closure.Insts.CoreOpsFunctionFnOnceTupleArchBool.call_once,type_,no_slot,lift,row_,not_,e,e']
  have tls_ : bald_resolve_types.TLS_REFERENCE = 1#u8 := by unfold bald_resolve_types.TLS_REFERENCE; rfl
  have way : bald_reloc_scan.GF_INTERPOSABLE = ok 1#u8 := by simp only [bald_reloc_scan.GF_INTERPOSABLE]; rw [Straight.shl _ _ (by decide)]; rfl
  have six : (6#u8 : Std.U8) &&& 15#u8 = 6#u8 := by decide
  have six' : (0x16#u8 : Std.U8) &&& 15#u8 = 6#u8 := by decide
  have one_ : (1#u8 : Std.U8) &&& 1#u8 ≠ 0#u8 := by decide
  rcases this with v | v | v | v | v
  · rw [lower (by omega)]
    simp [Slice.index_usize,v,s1,bald_elf_abi.Sym.sym_type,symbol,kind]
  · rw [lower (by omega)]
    simp [Slice.index_usize,v,s2,bald_elf_abi.Sym.sym_type,symbol,kind,six]
  all_goals
    obtain ⟨q,is,run⟩ := upper (by omega)
    rw [run]
    simp [Slice.index_usize,is,v,bald_input_types.GlobalId.index,bald_reloc_recovery.tls.tls_global,g0,g1,g2,name_,tls_,way,flags,f0,s4,symbol,bald_elf_abi.Sym.sym_type,kind,bald_input_types.FileId.index,
      bald_input_types.SymbolId.index,lift,six',one_]

/-- **The third step** leaves out the words with the offsets of the two thread-local variables, one local and one global. -/
theorem threads_leave : ∃ l, bald_reloc_recovery.tls.retain files names flags 0#usize sites = ok l ∧ l.val = [site 0#u32,site 2#u32,site 4#u32] := by
  have first : Slice.index_usize files 0#usize = ok file := by simp [Slice.index_usize,files]
  have a := offset 0#u32 1#u32 0x100000001#u64 (by simp) (by simp [rows]) (by simp) (by simp)
  have b := offset 1#u32 2#u32 0x200000001#u64 (by simp) (by simp [rows]) (by simp) (by simp)
  have c := offset 2#u32 3#u32 0x300000001#u64 (by simp) (by simp [rows]) (by simp) (by simp)
  have d := offset 3#u32 4#u32 0x400000001#u64 (by simp) (by simp [rows]) (by simp) (by simp)
  have e := offset 4#u32 5#u32 0x500000001#u64 (by simp) (by simp [rows]) (by simp) (by simp)
  obtain ⟨value_,returns_⟩ := threads_loop files names flags 0#usize sites file first rfl
  obtain ⟨l,run⟩ := returns_ (by
    intro s m
    simp only [sites,alloc.vec.Vec.from_val,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    exacts [⟨_,a⟩,⟨_,b⟩,⟨_,c⟩,⟨_,d⟩,⟨_,e⟩])
  refine ⟨l,run,?_⟩
  rw [(value_ l run).1]
  simp [sites,List.filter_cons,verdict,a,b,c,d,e]

#print axioms locals_hold
#print axioms excluded_hold
#print axioms threads_leave
end DroppedSites
