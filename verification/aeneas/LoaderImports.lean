import LoaderWrites

/-! The relocations by name in `.rela.dyn` (`write_imports_and_ifuncs` in `bald-output-dyn-relocs`), for x86-64: for each GOT word of a name that the loader finds, and for each variable
of a library that the program has a copy of. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_relocs
open bald_got_key bald_input_types bald_layout_types
open LoaderIplt (Image Layout Dynamic Casts)
open LoaderWrites RelaTable
namespace LoaderImports
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

/-- What Bald's tables say: the GOT word of a name, and the row of its dynamic symbol. -/
structure Tables where
  slot : GlobalId → Std.U64
  symbol : GlobalId → Std.U32

/-- `R_X86_64_GLOB_DAT` for the word of a name. -/
def named (t : Tables) (got : Nat) (g : GlobalId) : Option Row := some ⟨got+(t.slot g).val,6,(t.symbol g).val,0⟩

/-- `R_X86_64_COPY` for a variable. -/
def copied (t : Tables) (c : CopyRelocation) : Option Row := some ⟨c.address.val,5,(t.symbol c.global).val,0⟩

/-- The same if another name of the same variable has the whole size. -/
def aliased (copies : List CopyRelocation) (a : CopyAlias) : Option Row := (copies[a.copy.val]?).map fun c => ⟨c.address.val,5,a.index.val,0⟩

/-- All of them, in order. -/
def rows (t : Tables) (layout : Layout σ) (dynamic : Dynamic σ) : List Row :=
  dynamic.glob_dat.val.filterMap (named t layout.got_addr.val) ++
    (dynamic.copies.val.filter (fun c => !c.duplicate)).filterMap (copied t) ++
    (dynamic.copy_aliases.val.filter (·.copy_record)).filterMap (aliased dynamic.copies.val)

/-- The tables of `t` are those of this link. -/
structure Known (t : Tables) (layout : Layout σ) (dynamic : Dynamic σ) : Prop where
  /-- Only ppc64 and AArch64 have words for the sum of a name and an addend. -/
  plain : layout.got.addends = none
  /-- Bald stops if a name has no word. -/
  slot : ∀ g ∈ dynamic.glob_dat.val, layout.got.get (.Addr (.Global g)) = ok (some (t.slot g))
  symbol : ∀ g, g ∈ dynamic.glob_dat.val ∨ (∃ c ∈ dynamic.copies.val, c.duplicate = false ∧ c.global = g) → dynamic.dynsym_map.index g = ok (t.symbol g)
  /-- Bald also stops if a script leaves out the place of a copy. -/
  place : ∀ c ∈ dynamic.copies.val, c.duplicate = false → c.address ≠ 0#u64
  copy : ∀ a ∈ dynamic.copy_aliases.val, a.copy_record = true → a.copy.val < dynamic.copies.val.length
  /-- No address wraps. -/
  room : ∀ g ∈ dynamic.glob_dat.val, layout.got_addr.val+(t.slot g).val < 2^64

theorem kinds : bald_elf_arch_dynamic.r_glob_dat (σ := σ) .X86_64 = ok 6#u32 ∧ bald_elf_arch_dynamic.r_copy (σ := σ) .X86_64 = ok 5#u32 := by
  constructor
  · simp only [bald_elf_arch_dynamic.r_glob_dat,bald_elf_arch_dynamic.dynamic,bind_ok]
    with_unfolding_all rfl
  · simp only [bald_elf_arch_dynamic.r_copy,bald_elf_arch_dynamic.dynamic,bind_ok]
    with_unfolding_all rfl

/-- The row of the symbol is in the upper half of the field with the type. -/
theorem info_is (n : Std.U64) (small : n.val < 2^32) (kind : Std.U32) : ∃ s : Std.U64, n <<< 32#i32 = ok s ∧ Std.U64.wrapping_shl n (IScalar.hcast .U32 32#i32) = s ∧
    (s ||| UScalar.cast .U64 kind).val = n.val*2^32+kind.val := by
  refine ⟨⟨n.bv <<< 32⟩,Straight.shl n 32#i32 ⟨by decide,by decide⟩,Straight.shlU64 n 32#i32 ⟨by decide,by decide⟩,?_⟩
  have low : kind.val < 2^32 := by scalar_tac
  have shifted : (⟨n.bv <<< 32⟩ : Std.U64).val = n.val <<< 32 := by
    change (n.bv <<< 32).toNat = _
    rw [BitVec.toNat_shiftLeft,show n.bv.toNat = n.val from rfl]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.shiftLeft_eq]; omega
  have same : (UScalar.cast .U64 kind : Std.U64).val = kind.val := by simp
  rw [UScalar.val_or,shifted,same,← Nat.shiftLeft_add_eq_or_of_lt low,Nat.shiftLeft_eq]

omit [Calls σ] in
/-- Loops get the fields of the layout one by one. -/
theorem fields (l : Layout σ) : ({ l with arch := l.arch, got := { l.got with size := l.got.size } } : Layout σ) = l := rfl

variable {t : Tables} {resolution : bald_resolve_types.Resolution (σ := σ)} {layout : Layout σ} {dynamic : Dynamic σ}

/-- The relocation for a GOT word, as `emit` builds it. -/
theorem got_row (casts : Casts σ) (x64 : layout.arch = .X86_64) (s : Std.U64) (g : Std.U32) (fits : layout.got_addr.val+s.val < 2^64) (out : Image) (at_ : Std.Usize)
    (room : at_.val+24 ≤ out.bytes.ptr.val.length) :
    ∃ a sh mid next, layout.got_addr + s = ok a ∧ Std.U64.wrapping_add layout.got_addr s = a ∧ (UScalar.cast .U64 g : Std.U64) <<< 32#i32 = ok sh ∧
      Std.U64.wrapping_shl (UScalar.cast .U64 g) (IScalar.hcast .U32 32#i32) = sh ∧ layout.put out at_ ⟨a,sh ||| UScalar.cast .U64 6#u32,0#i64⟩ = ok (.Ok (),mid,next) ∧
      next.val = at_.val+24 ∧ Holds out.bytes.ptr.val mid.bytes.ptr.val at_.val [⟨layout.got_addr.val+s.val,6,g.val,0⟩] := by
  obtain ⟨a,add,wrap,va⟩ := Straight.plus64 layout.got_addr s (by scalar_tac)
  have same : (UScalar.cast .U64 g : Std.U64).val = g.val := by simp
  obtain ⟨sh,shift,shift',vs⟩ := info_is (UScalar.cast .U64 g) (by rw [same]; scalar_tac) 6#u32
  obtain ⟨mid,next,put,vn,held⟩ := put_row casts x64 out at_ ⟨a,sh ||| UScalar.cast .U64 6#u32,0#i64⟩ (row := ⟨layout.got_addr.val+s.val,6,g.val,0⟩) va (by rw [vs,same]; rfl) rfl room
  exact ⟨a,sh,mid,next,add,wrap,shift,shift',put,vn,held⟩

/-- The relocation for a copy. -/
theorem copy_row (casts : Casts σ) (x64 : layout.arch = .X86_64) (place : Std.U64) (n : Std.U64) (small : n.val < 2^32) (out : Image) (at_ : Std.Usize) (room : at_.val+24 ≤ out.bytes.ptr.val.length) :
    ∃ r mid next, write_imports_and_ifuncs.closure_2.Insts.CoreOpsFunctionFnPairU64U64Rela.call (σ := σ) layout.arch (place,n) = ok r ∧ layout.put out at_ r = ok (.Ok (),mid,next) ∧
      next.val = at_.val+24 ∧ Holds out.bytes.ptr.val mid.bytes.ptr.val at_.val [⟨place.val,5,n.val,0⟩] := by
  obtain ⟨sh,shift,shift',vs⟩ := info_is n small 5#u32
  obtain ⟨mid,next,put,vn,held⟩ := put_row casts x64 out at_ ⟨place,sh ||| UScalar.cast .U64 5#u32,0#i64⟩ (row := ⟨place.val,5,n.val,0⟩) rfl vs rfl room
  refine ⟨_,mid,next,?_,put,vn,held⟩
  simp only [write_imports_and_ifuncs.closure_2.Insts.CoreOpsFunctionFnPairU64U64Rela.call,uncurry,shift,shift',x64,kinds.2,lift,bind_ok]

/-- What each round returns if `put` succeeds. -/
theorem taken {l : Layout σ} {out mid : Image} {at_ next : Std.Usize} {r : bald_elf_abi.Rela} (h : l.put out at_ r = ok (.Ok (),mid,next)) :
    ({ l with arch := l.arch, got := { l.got with size := l.got.size } } : Layout σ).put out at_ r = ok (.Ok (),mid,next) := h

theorem copy_kept (l : List CopyRelocation) (s : Slice CopyRelocation) (h : s.val = l) :
    (core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorSliceIter CopyRelocation) write_imports_and_ifuncs.closure_3.Insts.CoreOpsFunctionFnMutTupleShared9Shared8CopyRelocationBool).Yields
      ⟨⟨s,0⟩,()⟩ (l.filter fun c => !c.duplicate) := by
  subst h
  exact (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0).filter _ _ _ fun x _ => by
    simp [write_imports_and_ifuncs.closure_3.Insts.CoreOpsFunctionFnMutTupleShared9Shared8CopyRelocationBool.call_mut]

theorem alias_kept (l : List CopyAlias) (s : Slice CopyAlias) (h : s.val = l) :
    (core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorSliceIter CopyAlias) write_imports_and_ifuncs.closure_4.Insts.CoreOpsFunctionFnMutTupleShared9Shared8CopyAliasBool).Yields
      ⟨⟨s,0⟩,()⟩ (l.filter (·.copy_record)) := by
  subst h
  exact (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0).filter _ _ _ fun x _ => by
    simp [write_imports_and_ifuncs.closure_4.Insts.CoreOpsFunctionFnMutTupleShared9Shared8CopyAliasBool.call_mut]

theorem member {l : List GlobalId} {g : GlobalId} (h : g ∈ l) : decide (g ∈ l) = true := decide_eq_true h

/-- **Bald writes exactly these relocations**, in this order from `at_` on, and changes no other byte. -/
theorem by_name (casts : Casts σ) (x64 : layout.arch = .X86_64) (known : Known t layout dynamic) (out : Image) (at_ : Std.Usize)
    (room : at_.val+24*(rows t layout dynamic).length ≤ out.bytes.ptr.val.length) :
    Ends (·.bytes.ptr.val) (write_imports_and_ifuncs out resolution layout dynamic at_) (fun out next => (.Ok (),out,next)) out.bytes.ptr.val at_.val (rows t layout dynamic) := by
  have glob : bald_elf_arch_dynamic.r_glob_dat (σ := σ) layout.arch = ok 6#u32 := by rw [x64]; exact kinds.1
  have plain : core.option.Option.is_some layout.got.addends = false := by rw [known.plain]; rfl
  unfold rows at room ⊢
  simp only [List.length_append] at room
  unfold write_imports_and_ifuncs write_imports_and_ifuncs_loop0
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine Ends.bind (first := fun o n => (.Ok (),o,n)) ?_ fun o n e h => ⟨_,_,rfl,e,h⟩
  refine Ends.loop (ds := []) (core.iter.traits.iterator.Iterator.Yields.ofSlice dynamic.glob_dat 0) (named t layout.got_addr.val) rfl (.nil _ _) ?_ ?_ ?_
  · simp only [List.nil_append,List.drop_zero]; omega
  · intro g mem i j o a step fits
    have mem : g ∈ dynamic.glob_dat.val := mem
    have step : core.slice.iter.IteratorSliceIter.next i = ok (some g,j) := step
    obtain ⟨p,sh,mid,next,add,wrap,shift,shift',put,vn,held⟩ := got_row casts x64 (t.slot g) (t.symbol g) (known.room g mem) o a fits
    refine ⟨mid,next,?_,vn,held⟩
    simp only [write_imports_and_ifuncs_loop0.body,step,bind_ok,uncurry,GotTarget.global,known.slot g mem,add,wrap,known.symbol g (.inl mem),DynamicSymbolId.get,lift,shift,shift',glob,taken put,
      core.result.Result.Insts.CoreOpsTry.branch]
  · intro k l o a stop here held
    have stop : core.slice.iter.IteratorSliceIter.next k = ok (none,l) := stop
    simp only [write_imports_and_ifuncs_loop0.body,stop,bind_ok,uncurry,plain,Bool.false_eq_true,ite_false,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.filter.default]
    refine Ends.bind (first := fun o n => (.Ok (),o,n,true)) ?_ fun o n e h => ⟨_,_,by simp only [uncurry,ite_true],e,h⟩
    unfold write_imports_and_ifuncs_loop0_loop2
    refine Ends.loop (copy_kept _ dynamic.copies rfl) (copied t) here held ?_ ?_ ?_
    · simp only [List.nil_append,List.drop_zero,List.length_append]; omega
    · intro c mem i j o a step fits
      obtain ⟨mem,own⟩ := List.mem_filter.mp mem
      have own : c.duplicate = false := by simpa using own
      have step : core.iter.adapters.filter.Filter.next _ write_imports_and_ifuncs.closure_3.Insts.CoreOpsFunctionFnMutTupleShared9Shared8CopyRelocationBool i = ok (some c,j) := step
      have same : (UScalar.cast .U64 (t.symbol c.global) : Std.U64).val = (t.symbol c.global).val := by simp
      obtain ⟨r,mid,next,made,put,vn,held⟩ := copy_row casts x64 c.address (UScalar.cast .U64 (t.symbol c.global)) (by rw [same]; scalar_tac) o a fits
      rw [same] at held
      refine ⟨mid,next,?_,vn,held⟩
      simp only [write_imports_and_ifuncs_loop0_loop2.body,step,bind_ok,uncurry,known.place c mem own,ite_false,known.symbol _ (.inr ⟨c,mem,own,rfl⟩),DynamicSymbolId.get,lift,made,taken put,
        core.result.Result.Insts.CoreOpsTry.branch]
    · intro k l o a stop here held
      have stop : core.iter.adapters.filter.Filter.next _ write_imports_and_ifuncs.closure_3.Insts.CoreOpsFunctionFnMutTupleShared9Shared8CopyRelocationBool k = ok (none,l) := stop
      simp only [write_imports_and_ifuncs_loop0_loop2.body,stop,bind_ok,uncurry,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.filter.default]
      refine Ends.bind (first := fun o n => (o,n,none)) ?_ fun o n e h => ⟨_,_,rfl,e,h⟩
      unfold write_imports_and_ifuncs_loop0_loop2_loop0
      refine Ends.loop (alias_kept _ dynamic.copy_aliases rfl) (aliased dynamic.copies.val) here held ?_ ?_ ?_
      · simp only [List.nil_append,List.drop_zero,List.length_append]; omega
      · intro x mem i j o a step fits
        obtain ⟨mem,own⟩ := List.mem_filter.mp mem
        have step : core.iter.adapters.filter.Filter.next _ write_imports_and_ifuncs.closure_4.Insts.CoreOpsFunctionFnMutTupleShared9Shared8CopyAliasBool i = ok (some x,j) := step
        have lt := known.copy x mem own
        have there : dynamic.copies.val[x.copy.val]? = some dynamic.copies.val[x.copy.val] := List.getElem?_eq_getElem lt
        have one : aliased dynamic.copies.val x = some ⟨dynamic.copies.val[x.copy.val].address.val,5,x.index.val,0⟩ := by simp only [aliased,there,Option.map_some]
        rw [one] at fits ⊢
        have cast_ : (UScalar.cast .Usize x.copy : Std.Usize).val = x.copy.val := by simp
        have found : Slice.index_usize dynamic.copies (UScalar.cast .Usize x.copy) = ok dynamic.copies.val[x.copy.val] := by
          simp only [Slice.index_usize,Slice.getElem?_Usize_eq,cast_,there]
        have same : (core.convert.num.FromU64U32.from x.index).val = x.index.val := by simp
        obtain ⟨r,mid,next,made,put,vn,held⟩ := copy_row casts x64 dynamic.copies.val[x.copy.val].address (core.convert.num.FromU64U32.from x.index) (by rw [same]; scalar_tac) o a fits
        rw [same] at held
        refine ⟨mid,next,?_,vn,held⟩
        simp only [write_imports_and_ifuncs_loop0_loop2_loop0.body,step,bind_ok,uncurry,CopyRelocationId.index,found,DynamicSymbolId.get,core.convert.IntoFrom.into,lift,made,taken put,
          core.result.Result.Insts.CoreOpsTry.branch]
      · intro k l o a stop here held
        have stop : core.iter.adapters.filter.Filter.next _ write_imports_and_ifuncs.closure_4.Insts.CoreOpsFunctionFnMutTupleShared9Shared8CopyAliasBool k = ok (none,l) := stop
        exact ⟨_,_,by simp only [write_imports_and_ifuncs_loop0_loop2_loop0.body,stop,bind_ok,uncurry],here,held⟩

#print axioms by_name
end LoaderImports
