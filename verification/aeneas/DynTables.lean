import LayoutSeats
/-! The sections of the tables for the loader on x86-64: the dynamic symbols with their names, both hash tables, the versions and the relocations. Each function gives
its tables sections with the right size, alignment, type and flags, which are rooms of the claim about the layout (`LayoutSeats.Makes.seats`). -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DynTables
open bald_layout_dyn bald_layout_dyn.bald_layout_dyn_sections AllPaths
open PayloadSections GotSizes LayoutSeats
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [Foreign σ]

/-- One write of the size and the alignment. -/
theorem put {before mid : OutSecs} {n f ty k} (h : Found before mid n f ty k) {size a : Std.U64} {r : OutputSection × (OutputSection → alloc.vec.Vec OutputSection)} {last : OutputSection}
    (one : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut mid.secs k = ok r)
    (two : OutputSection.set_generated_alignment {r.1 with size} a = ok last) : Table before {mid with secs := r.2 last} n f ty k size a := by
  obtain ⟨at_,put⟩ := changed _ _ one
  obtain ⟨x,y,z,v,w⟩ := generated two
  have size_ : last.size = size := y
  rw [← size_]
  exact h.table at_ x z (.inl v) (.inl w) (put _)

/-- What the steps before a table leave for it. -/
structure Open (a b : OutSecs) (n : Nat) : Prop where
  mode : b.append_descriptions = false
  names : Names b
  few : b.secs.val.length ≤ a.secs.val.length + n

theorem Open.next {a b c : OutSecs} {m : Nat} (h : Open a b m) {n f ty k size align} (t : Table b c n f ty k size align) : Open a c (m+1) :=
  ⟨t.mode.trans h.mode,t.names,by have := h.few; have := t.grows; omega⟩

theorem facts : bald_elf_types.Arch.word_size .X86_64 = ok 8#u64 ∧ bald_layout_placement.sym_size .X86_64 = ok 24#u64 ∧ bald_elf_types.Arch.sysv_hash_word .X86_64 = ok 4#u64 ∧
    bald_elf_types.Arch.reloc_entry_size .X86_64 = ok 24#u64 ∧ bald_elf_types.Arch.uses_rela .X86_64 = ok true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [bald_elf_types.Arch.reloc_entry_size,bald_elf_types.Arch.reloc_format,bald_elf_types.Arch.is_ppc64,bald_elf_types.Arch.is_aarch64,bald_layout_placement.sym_size,
      bald_elf_types.Arch.sysv_hash_word,bald_elf_types.Arch.uses_rela,bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit,bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64,
      bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant,bald_elf_types.RelocFormat.read_discriminant]
  all_goals first | rfl | decide

private theorem types : bald_elf_types.SHT_DYNSYM ≠ bald_elf_types.SHT_NOBITS ∧ bald_elf_types.SHT_STRTAB ≠ bald_elf_types.SHT_NOBITS ∧ bald_elf_types.SHT_HASH ≠ bald_elf_types.SHT_NOBITS ∧
    bald_elf_types.SHT_GNU_HASH ≠ bald_elf_types.SHT_NOBITS ∧ bald_elf_types.SHT_GNU_VERSYM ≠ bald_elf_types.SHT_NOBITS ∧ bald_elf_types.SHT_GNU_VERDEF ≠ bald_elf_types.SHT_NOBITS ∧
    bald_elf_types.SHT_GNU_VERNEED ≠ bald_elf_types.SHT_NOBITS ∧ bald_elf_types.SHT_RELA ≠ bald_elf_types.SHT_NOBITS ∧ bald_elf_types.SHT_RELR ≠ bald_elf_types.SHT_NOBITS ∧
    bald_elf_types.SHT_ANDROID_RELR ≠ bald_elf_types.SHT_NOBITS := by
  unfold bald_elf_types.SHT_DYNSYM bald_elf_types.SHT_STRTAB bald_elf_types.SHT_HASH bald_elf_types.SHT_GNU_HASH bald_elf_types.SHT_GNU_VERSYM bald_elf_types.SHT_GNU_VERDEF
    bald_elf_types.SHT_GNU_VERNEED bald_elf_types.SHT_RELA bald_elf_types.SHT_RELR bald_elf_types.SHT_ANDROID_RELR bald_elf_types.SHT_NOBITS
  decide

theorem flat14 {n : Slice Std.U8} (ty : Std.U32) (a : n.val.length = 14) (b : n.val ≠ [46#u8,112#u8,114#u8,101#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8]) : Flat n ty := by
  have x : ¬n.len = 11#usize := fun h => by have := congrArg UScalar.val h; simp at this; omega
  have y : n.len = 14#usize := UScalar.eq_of_val_eq (by simpa using a)
  have take : n.val.take 14 = n.val := List.take_of_length_le (by omega)
  unfold Flat bald_gnu_section_policy.array_type
  rw [ite_eq_right x,ite_eq_left y]
  simp only [lift,bind_ok,core.intrinsics.slice_prefix_mismatch]
  rw [ite_eq_left (by simp; omega)]
  have no : ¬(n.val.take 14 = [46#u8,112#u8,114#u8,101#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8]) := by rw [take]; exact b
  have other : n.val.take (14#usize : Std.Usize).val ≠ List.take (14#usize : Std.Usize).val
      (Array.to_slice (Array.make 14#usize [46#u8,112#u8,114#u8,101#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8])).val := by simpa using no
  rw [ite_eq_right other,bind_ok]
  split
  · rename_i h; exact absurd (congrArg IScalar.val h) (by decide)
  · rfl

/-- Whether a program wants the SysV table, and the GNU one. -/
def sysv : bald_args_elf.HashStyle → Bool
  | .Gnu => false
  | _ => true
def gnu : bald_args_elf.HashStyle → Bool
  | .Sysv => false
  | _ => true

private theorem sysv_ (h : bald_args_elf.HashStyle) : core.cmp.PartialEq.ne.trait_default bald_args_elf.HashStyle.Insts.CoreCmpPartialEqHashStyle h .Gnu = ok (sysv h) := by
  cases h <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_args_elf.HashStyle.Insts.CoreCmpPartialEqHashStyle.eq,Discriminant.read_discriminant,bald_args_elf.HashStyle.read_discriminant,sysv,gnu]
private theorem gnu_ (h : bald_args_elf.HashStyle) : core.cmp.PartialEq.ne.trait_default bald_args_elf.HashStyle.Insts.CoreCmpPartialEqHashStyle h .Sysv = ok (gnu h) := by
  cases h <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_args_elf.HashStyle.Insts.CoreCmpPartialEqHashStyle.eq,Discriminant.read_discriminant,bald_args_elf.HashStyle.read_discriminant,sysv,gnu]

private theorem wide (n : Std.Usize) : n.val < 2^64 := by
  have h : n.val < 2^System.Platform.numBits := n.bv.isLt
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega

/-- The tables for `nsym` symbols whose names take `strings` bytes. `words` is the size of the GNU hash table. -/
def symbols (nsym strings : Nat) (style : bald_args_elf.HashStyle) (lld : Bool) (words : Nat) : List Told :=
  [(.symbols,text ".dynsym",nsym*24,8),(.strings,text ".dynstr",strings,1)] ++
    (if sysv style then [(.hashes,text ".hash",4*(2+max nsym 1+nsym),if lld then 4 else 8)] else []) ++
    if gnu style then [(.gnuHashes,text ".gnu.hash",words,8)] else []

theorem symbol_tables {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length + 4 < 2^32)
    (metadata : bald_layout_types.DynamicMetadata) (nsym : Std.U64) (few : nsym.val < 2^40) (opts : bald_layout_dyn_options.DynamicOutputOptions) (x86 : opts.arch = .X86_64) :
    Every (configure_symbol_tables metadata before nsym opts) fun out => ∃ bytes : Nat,
      (gnu opts.policy.hash_style = true → ∃ shape size, bald_elf_hash.GnuHashShape.new metadata.gnu_hash_nexports 64#u32 = ok shape ∧
        bald_elf_hash.GnuHashShape.table_size shape metadata.gnu_hash_nexports 8#u64 = ok size ∧ bytes = size.val) ∧
      Makes before out.2 (symbols nsym.val metadata.dynstr.val.length opts.policy.hash_style opts.policy.lld_exports bytes)
        ([out.1.dynsym,out.1.dynstr] ++ out.1.hash.toList ++ out.1.gnu_hash.toList) := by
  obtain ⟨word_,sym_,hash_,_,_⟩ := facts
  have open_ : Open before before 0 := ⟨mode,names,by omega⟩
  unfold configure_symbol_tables
  simp only [x86,word_,sym_,hash_,sysv_,gnu_,allocated,bytes_,bind_ok,uncurry]
  refine Every.step fun ⟨k1,o1⟩ get1 => Every.step fun w1 write1 => Every.step fun x1 size1 => Every.step fun new1 made1 => ?_
  have x1_ := times (a := nsym) (b := 24#u64) (c := x1) _ rfl (by simp; omega) (by first | exact .inl size1 | exact .inr size1)
  have t1 := put (plain mode names (by omega) _ _ _ (flat _ (by simp) (by simp)) _ get1) write1 made1
  have open1 := open_.next t1
  refine Every.step fun ⟨k2,o2⟩ get2 => Every.step fun v2 strings => Every.step fun w2 write2 => Every.step fun x2 size2 => Every.step fun w3 write3 => Every.step fun new2 made2 => ?_
  obtain rfl : v2 = metadata.dynstr := (ParseRun.same strings).symm
  have x2_ : x2.val = metadata.dynstr.val.length := by
    rw [← ParseRun.same size2,UScalar.cast_val_eq]
    have := alloc.vec.Vec.len_val metadata.dynstr
    exact Nat.mod_eq_of_lt (wide _)
  have t2 := sized (plain open1.mode open1.names (by have := open1.few; omega) _ _ _ (flat _ (by simp) (by simp)) _ get2) write2 write3 made2
  have open2 := open1.next t2
  have two := (single .symbols t1 (by decide) (by decide) types.1).append (single .strings t2 (by decide) (by decide) types.2.1)
  -- The SysV table.
  refine Every.step fun p hash => ?_
  have three : let mid : OutSecs := {append_descriptions := p.1,secs := p.2.1,by_name := p.2.2.1,by_command := p.2.2.2.1}
      Open before mid 3 ∧ Makes before mid ([(.symbols,text ".dynsym",nsym.val*24,8),(.strings,text ".dynstr",metadata.dynstr.val.length,1)] ++
        (if sysv opts.policy.hash_style then [(.hashes,text ".hash",4*(2+max nsym.val 1+nsym.val),if opts.policy.lld_exports then 4 else 8)] else [])) ([k1,k2] ++ p.2.2.2.2.toList) := by
    rw [x1_,x2_] at two
    refine Every.either (P := fun p => let mid : OutSecs := {append_descriptions := p.1,secs := p.2.1,by_name := p.2.2.1,by_command := p.2.2.2.1}
      Open before mid 3 ∧ Makes before mid _ ([k1,k2] ++ p.2.2.2.2.toList)) (fun yes => ?_) (fun no => ?_) p hash
    · rw [ite_eq_left yes]
      refine Every.step fun ⟨k3,o3⟩ get3 => Every.step fun w3 write3 => Every.step fun a ha => Every.step fun b hb => Every.step fun c hc => Every.step fun d hd => Every.step fun align hl => Every.step fun new3 made3 => Every.value ?_
      have a_ : a.val = max nsym.val 1 := by rw [← ParseRun.same ha]; simp
      have v2 : (2#u64 : Std.U64).val = 2 := rfl
      have v4 : (4#u64 : Std.U64).val = 4 := rfl
      have b_ := plus (a := 2#u64) (b := a) (c := b) rfl (by omega) (by first | exact .inl hb | exact .inr hb)
      have c_ := plus (b := nsym) (c := c) b_ (by omega) (by first | exact .inl hc | exact .inr hc)
      have d_ := times (a := 4#u64) (b := c) (c := d) 4 rfl (by omega) (by first | exact .inl hd | exact .inr hd)
      have t3 := put (plain open2.mode open2.names (by have := open2.few; omega) _ _ _ (flat _ (by simp) (by simp)) _ get3) write3 made3
      have l_ : align.val = if opts.policy.lld_exports then 4 else 8 := by
        split at hl <;> rename_i lld <;> cases ParseRun.same hl <;> simp [lld]
      have := two.append (single .hashes t3 (by decide) (by rw [l_]; split <;> decide) types.2.2.1)
      rw [d_,c_,a_,l_] at this
      exact ⟨open2.next t3,this⟩
    · rw [ite_eq_right no]
      exact Every.value ⟨⟨open2.mode,open2.names,Nat.le_trans open2.few (by omega)⟩,by rw [List.append_nil]; exact two⟩
  obtain ⟨open3,three⟩ := three
  refine Every.either (fun yes => ?_) fun no => Every.value ⟨0,fun h => absurd h no,?_⟩
  · refine Every.step fun ⟨k4,o4⟩ get4 => Every.step fun w4 write4 => Every.step fun a ha => Every.step fun b hb => Every.step fun shape make => Every.step fun x size => Every.step fun new4 made4 => Every.value ?_
    have b_ : b = 64#u32 := by
      have := ParseRun.same ha
      subst this
      exact (ParseRun.same (show ok (64#u32 : Std.U32) = ok b from by first | exact hb | (rw [← hb]; rfl))).symm
    subst b_
    have t4 := put (plain open3.mode open3.names (by have := open3.few; omega) _ _ _ (flat _ (by simp) (by simp)) _ get4) write4 made4
    refine ⟨x.val,fun _ => ⟨shape,x,make,size,rfl⟩,?_⟩
    have := three.append (single .gnuHashes t4 (by decide) (by decide) types.2.2.2.1)
    unfold symbols
    rw [ite_eq_left yes]
    exact this
  · unfold symbols
    rw [ite_eq_right no]
    simp only [Option.toList,List.append_nil]
    exact three

/-- Sums and products that fit return the same in both builds. -/
private theorem plus_ {a b : Std.U64} (h : a.val + b.val < 2^64) : ∃ c, a + b = ok c ∧ lift (U64.wrapping_add a b) = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c,run,value⟩ := Straight.result (UScalar.add_spec (x := a) (y := b) (by rw [UScalar.max_U64_eq]; omega))
  refine ⟨c,run,?_,value⟩
  have : U64.wrapping_add a b = c := UScalar.eq_of_val_eq (by
    simp only [U64.wrapping_add,UScalar.wrapping_add_val_eq,UScalar.size_def]
    rw [value]; exact Nat.mod_eq_of_lt h)
  rw [this]; rfl

private theorem times_ {a b : Std.U64} (h : a.val * b.val < 2^64) : ∃ c, a * b = ok c ∧ lift (U64.wrapping_mul a b) = ok c ∧ c.val = a.val * b.val := by
  obtain ⟨c,run,value⟩ := Straight.result (UScalar.mul_spec (x := a) (y := b) (by rw [UScalar.max_U64_eq]; omega))
  refine ⟨c,run,?_,value⟩
  have : U64.wrapping_mul a b = c := UScalar.eq_of_val_eq (by
    simp only [U64.wrapping_mul,UScalar.wrapping_mul_val_eq,UScalar.size_def]
    rw [value]; exact Nat.mod_eq_of_lt h)
  rw [this]; rfl

/-- The sum of the sizes of all records. -/
private theorem total {T : Type} (inst : core.ops.function.FnMut Unit T Std.U64) (v : alloc.vec.Vec T) (size : T → Nat) (fits : (v.val.map size).sum < 2^64)
    (one : ∀ x ∈ v.val, size x < 2^64 → ∃ n : Std.U64, inst.call_mut () x = ok (n,()) ∧ n.val = size x) :
    ∃ r : Std.U64, core.iter.traits.iterator.Iterator.sum.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter T) inst) core.iter.traits.accum.checked.SumU64
        ⟨⟨alloc.vec.Vec.deref v,0⟩,()⟩ = ok r ∧
      core.iter.traits.iterator.Iterator.sum.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter T) inst) core.iter.traits.accum.wrapping.SumU64
        ⟨⟨alloc.vec.Vec.deref v,0⟩,()⟩ = ok r ∧ r.val = (v.val.map size).sum := by
  have each : ∀ x ∈ v.val, ∃ n : Std.U64, inst.call_mut () x = ok (n,()) ∧ n.val = size x := fun x m =>
    one x m (Nat.lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map_of_mem m)) fits)
  choose! g hg using each
  have same : (alloc.vec.Vec.deref v).val = v.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref v) 0).map inst () g (fun e m => (hg e (by simpa [same] using m)).1)
  rw [List.drop_zero,same] at yields
  have sums : ((v.val.map g).map UScalar.val).sum = (v.val.map size).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun e m => (hg e m).2)
  have := sumU64 yields (by rw [sums]; exact fits)
  rw [sums] at this
  exact this

private theorem length_ {T : Type} (v : alloc.vec.Vec T) : (UScalar.cast .U64 (alloc.vec.Vec.len v) : Std.U64).val = v.val.length := by
  rw [UScalar.cast_val_eq]
  exact (Nat.mod_eq_of_lt (wide (alloc.vec.Vec.len v))).trans (by simp)

/-- The version of each symbol, the versions that this file defines, and those that it needs. -/
def versions (nsym : Nat) (defined needed : List Nat) (lld : Bool) : List Told :=
  (if defined = [] ∧ needed = [] then [] else [(.versions,text ".gnu.version",nsym*2,2)]) ++
    (if defined = [] then [] else [(.defines,text ".gnu.version_d",defined.sum,if lld then 4 else 8)]) ++
      if needed = [] then [] else [(.needs,text ".gnu.version_r",needed.sum,8)]

/-- The sizes of the records with the entries that follow them. -/
def definition (v : bald_layout_types.VerDef) : Nat := 28 + v.parent_name_offsets.val.length*8
def need (v : bald_layout_types.VerNeed) : Nat := 16 + v.auxes.val.length*16

theorem version_tables {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length + 3 < 2^32)
    (metadata : bald_layout_types.DynamicMetadata) (nsym : Std.U64) (few : nsym.val < 2^40) (lld : Bool)
    (fits : (metadata.verdefs.val.map definition).sum < 2^64) (fits2 : (metadata.verneeds.val.map need).sum < 2^64) :
    Every (configure_version_sections metadata before nsym .X86_64 lld) fun out =>
      Makes before out.2 (versions nsym.val (metadata.verdefs.val.map definition) (metadata.verneeds.val.map need) lld)
        (out.1.symbol_versions.toList ++ out.1.definitions.toList ++ out.1.requirements.toList) := by
  have open_ : Open before before 0 := ⟨mode,names,by omega⟩
  have word_ := facts.1
  have empty_ {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by
    unfold alloc.vec.Vec.is_empty; congr 1; cases e : v.val <;> simp [e]
  obtain ⟨d,d1,d2,d_⟩ := total configure_version_sections.closure.Insts.CoreOpsFunctionFnMutTupleShared2VerDefU64 metadata.verdefs definition fits (by
    intro x _ small
    unfold definition at small ⊢
    have len := length_ x.parent_name_offsets
    obtain ⟨m,m1,m2,m_⟩ := times_ (a := UScalar.cast .U64 (alloc.vec.Vec.len x.parent_name_offsets)) (b := 8#u64) (by rw [len]; show _*8 < _; omega)
    obtain ⟨n,n1,n2,n_⟩ := plus_ (a := 28#u64) (b := m) (by rw [m_,len]; show 28+_*8 < _; omega)
    refine ⟨n,?_,by rw [n_,m_,len]; rfl⟩
    have twenty : (20#u64 + 8#u64 : Result Std.U64) = ok 28#u64 := rfl
    have twenty_ : lift (U64.wrapping_add 20#u64 8#u64) = ok 28#u64 := rfl
    simp only [configure_version_sections.closure.Insts.CoreOpsFunctionFnMutTupleShared2VerDefU64,configure_version_sections.closure.Insts.CoreOpsFunctionFnMutTupleShared2VerDefU64.call_mut,twenty,twenty_,wide_,m1,m2,n1,n2,bind_ok])
  obtain ⟨u,u1,u2,u_⟩ := total configure_version_sections.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VerNeedU64 metadata.verneeds need fits2 (by
    intro x _ small
    unfold need at small ⊢
    have len := length_ x.auxes
    obtain ⟨m,m1,m2,m_⟩ := times_ (a := UScalar.cast .U64 (alloc.vec.Vec.len x.auxes)) (b := 16#u64) (by rw [len]; show _*16 < _; omega)
    obtain ⟨n,n1,n2,n_⟩ := plus_ (a := 16#u64) (b := m) (by rw [m_,len]; show 16+_*16 < _; omega)
    refine ⟨n,?_,by rw [n_,m_,len]; rfl⟩
    simp only [configure_version_sections.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VerNeedU64,configure_version_sections.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2VerNeedU64.call_mut,wide_,m1,m2,n1,n2,bind_ok])
  have nil_ {T : Type} (f : T → Nat) (l : List T) : l.map f = [] ↔ l = [] := List.map_eq_nil_iff
  unfold configure_version_sections versions
  simp only [word_,allocated,bytes_,empty_,bind_ok,uncurry,nil_]
  -- The version of each symbol.
  refine Every.step fun p1 first => ?_
  have one : Open before p1.1 1 ∧ Makes before p1.1 (if metadata.verdefs.val = [] ∧ metadata.verneeds.val = [] then [] else [(.versions,text ".gnu.version",nsym.val*2,2)]) p1.2.toList := by
    have make : Every (do
        let (k,o) ← bald_layout_script_types.OutSecs.get_sec before (Array.to_slice (Array.make 12#usize [46#u8,103#u8,110#u8,117#u8,46#u8,118#u8,101#u8,114#u8,115#u8,105#u8,111#u8,110#u8])) 2#u64
          bald_elf_types.SHT_GNU_VERSYM
        let w ← alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut o.secs k
        let i ← ok (⟨BitVec.ofNat 64 (nsym.val*2)⟩ : Std.U64)
        let new ← OutputSection.set_generated_alignment {w.1 with size := i} 2#u64
        ok ({o with secs := w.2 new},some k)) fun p => Open before p.1 1 ∧ Makes before p.1 [(.versions,text ".gnu.version",nsym.val*2,2)] p.2.toList := by
      refine Every.step fun ⟨k,o⟩ get => Every.step fun w write => Every.known rfl (Every.step fun new made => Every.value ?_)
      have t := put (plain mode names (by omega) _ _ _ (flat _ (by simp) (by simp)) _ get) write made
      have := single .versions t (by decide) (by decide) types.2.2.2.2.1
      have size_ : (⟨BitVec.ofNat 64 (nsym.val*2)⟩ : Std.U64).val = nsym.val*2 := Nat.mod_eq_of_lt (by omega)
      rw [size_] at this
      exact ⟨open_.next t,this⟩
    obtain ⟨m,m1,m2,m_⟩ := times_ (a := nsym) (b := 2#u64) (by show _*2 < _; omega)
    have m_ : m = ⟨BitVec.ofNat 64 (nsym.val*2)⟩ := UScalar.eq_of_val_eq (m_.trans (Nat.mod_eq_of_lt (show nsym.val*2 < 2^64 by omega)).symm)
    simp only [m1,m2,m_] at first
    by_cases needs : metadata.verneeds.val = [] <;> by_cases defs : metadata.verdefs.val = []
    · simp only [needs,defs,decide_true,ite_true] at first
      cases ParseRun.same first
      simp only [needs,defs,and_true,ite_true]
      exact ⟨⟨mode,names,by omega⟩,.nothing _⟩
    all_goals
      simp only [needs,defs,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,and_true,and_false,false_and] at first ⊢
      exact make p1 first
  obtain ⟨open1,one⟩ := one
  refine Every.step fun p second => ?_
  have two : Open before p.1 2 ∧ Makes before p.1 ((if metadata.verdefs.val = [] ∧ metadata.verneeds.val = [] then [] else [(.versions,text ".gnu.version",nsym.val*2,2)]) ++
      if metadata.verdefs.val = [] then [] else [(.defines,text ".gnu.version_d",(metadata.verdefs.val.map definition).sum,if lld then 4 else 8)]) (p1.2.toList ++ p.2.toList) := by
    refine (Every.either (P := fun p => Open before p.1 2 ∧ Makes before p.1 ((if metadata.verdefs.val = [] ∧ metadata.verneeds.val = [] then [] else [(.versions,text ".gnu.version",nsym.val*2,2)]) ++
      if metadata.verdefs.val = [] then [] else [(.defines,text ".gnu.version_d",(metadata.verdefs.val.map definition).sum,if lld then 4 else 8)]) (p1.2.toList ++ p.2.toList)) (fun yes => ?_) fun no => ?_) p second
    · have yes := of_decide_eq_true yes
      rw [ite_eq_left yes]
      exact Every.value ⟨⟨open1.mode,open1.names,Nat.le_trans open1.few (by omega)⟩,one.append (.nothing _)⟩
    · have no : metadata.verdefs.val ≠ [] := by simpa using no
      rw [ite_eq_right no]
      refine Every.step fun ⟨k,o⟩ get => Every.known rfl (Every.known rfl (Every.step fun x sum => Every.step fun w write => Every.step fun align hl => Every.step fun new made => Every.value ?_))
      obtain rfl : x = d := ParseRun.same (sum.symm.trans (by first | exact d1 | exact d2))
      have l_ : align.val = if lld then 4 else 8 := by
        split at hl <;> rename_i old <;> cases ParseRun.same hl <;> simp [old]
      have t := put (plain open1.mode open1.names (by have := open1.few; omega) _ _ _ (flat14 _ (by simp) (by simp)) _ get) write made
      have := single .defines t (by decide) (by rw [l_]; split <;> decide) types.2.2.2.2.2.1
      rw [l_,d_] at this
      exact ⟨open1.next t,one.append this⟩
  obtain ⟨open2,two⟩ := two
  refine Every.either (fun yes => ?_) fun no => ?_
  · have yes := of_decide_eq_true yes
    rw [ite_eq_left yes]
    exact Every.value (by simpa only [Option.toList,List.append_nil] using two)
  · have no : metadata.verneeds.val ≠ [] := by simpa using no
    rw [ite_eq_right no]
    refine Every.step fun ⟨k,o⟩ get => Every.known rfl (Every.known rfl (Every.step fun x sum => Every.step fun w write => Every.step fun new made => Every.value ?_))
    obtain rfl : x = u := ParseRun.same (sum.symm.trans (by first | exact u1 | exact u2))
    have t := put (plain open2.mode open2.names (by have := open2.few; omega) _ _ _ (flat14 _ (by simp) (by simp)) _ get) write made
    have := single .needs t (by decide) (by decide) types.2.2.2.2.2.2.1
    rw [u_] at this
    exact two.append this

/-- The relocations that the loader applies one by one, and those of the packed table. -/
def relocations (count : Nat) (packed : Option Nat) : List Told :=
  (if count = 0 then [] else [(.relocations,text ".rela.dyn",count*24,8)]) ++ match packed with
    | none => []
    | some size => [(.packed,text ".relr.dyn",size,8)]

theorem relative_table {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32) (plan : DynamicRelocationPlan)
    (x86 : plan.arch = .X86_64) :
    Every (configure_relative_relocations before plan) fun out => Makes before out.2 (relocations 0 (plan.relr_size.map (·.val))) out.1.toList := by
  unfold configure_relative_relocations relocations
  cases plan.relr_size with
  | none => exact Every.value (.nothing _)
  | some size =>
    simp only [x86,facts.1,allocated,bytes_,bind_ok,uncurry]
    refine Every.step fun type_ ht => Every.step fun _ _ => Every.step fun b _ => Every.step fun p get => Every.step fun w write => Every.step fun new made => Every.value ?_
    have kind : type_ ≠ bald_elf_types.SHT_NOBITS := by
      split at ht <;> cases ParseRun.same ht
      · exact types.2.2.2.2.2.2.2.2.2
      · exact types.2.2.2.2.2.2.2.2.1
    have found : Found before p.1 (Array.to_slice (Array.make 9#usize [46#u8,114#u8,101#u8,108#u8,114#u8,46#u8,100#u8,121#u8,110#u8])) 2#u64 type_ p.2 := by
      refine (Every.either (P := fun p => Found before p.1 (Array.to_slice (Array.make 9#usize [46#u8,114#u8,101#u8,108#u8,114#u8,46#u8,100#u8,121#u8,110#u8])) 2#u64 type_ p.2) (fun _ => ?_) fun _ => ?_) p get
      · exact Every.step fun ⟨k,o⟩ add => Every.value (unique names room _ _ _ _ add)
      · exact Every.step fun ⟨k,o⟩ add => Every.value (payload mode names room _ _ _ (flat _ (by simp) (by simp)) _ add)
    exact single .packed (put found write made) (by decide) (by decide) kind

theorem relocation_tables {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length + 1 < 2^32) (plan : DynamicRelocationPlan)
    (x86 : plan.arch = .X86_64) (few : plan.count.val < 2^40) (android : plan.android_packed_relocs = false) :
    Every (configure_dynamic_relocations before plan) fun out =>
      Makes before out.2 (relocations plan.count.val (plan.relr_size.map (·.val))) (out.1.dynamic.toList ++ out.1.relative.toList) := by
  obtain ⟨word_,_,_,entry_,rela_⟩ := facts
  unfold configure_dynamic_relocations
  simp only [x86,android,word_,entry_,rela_,allocated,bytes_,bind_ok,uncurry,Bool.false_eq_true,ite_true,ite_false]
  refine Every.step fun p first => ?_
  have one : Open before p.1 1 ∧ Makes before p.1 (if plan.count.val = 0 then [] else [(.relocations,text ".rela.dyn",plan.count.val*24,8)]) p.2.toList := by
    refine (Every.either (P := fun p => Open before p.1 1 ∧ Makes before p.1 (if plan.count.val = 0 then [] else [(.relocations,text ".rela.dyn",plan.count.val*24,8)]) p.2.toList) (fun yes => ?_) fun no => ?_) p first
    · have yes : plan.count.val ≠ 0 := by have : (0#u64 : Std.U64).val < plan.count.val := yes; exact Nat.ne_of_gt this
      rw [ite_eq_right yes]
      refine Every.step fun ⟨k,o⟩ get => Every.step fun w write => ?_
      have x_ {x : Std.U64} := times (a := plan.count) (b := 24#u64) (c := x) _ rfl (by show _*24 < _; omega)
      -- The product is a step only if it is checked.
      first
        | refine Every.step fun x size => Every.step fun new made => Every.value ?_
        | refine Every.step fun new made => Every.value ?_
      have t := put (payload mode names (by omega) _ _ _ (flat _ (by simp) (by simp)) _ get) write made
      have := single .relocations t (by decide) (by decide) types.2.2.2.2.2.2.2.1
      first | rw [x_ (.inl size)] at this | rw [show (U64.wrapping_mul plan.count 24#u64).val = _ from x_ (.inr rfl)] at this
      exact ⟨Open.next ⟨mode,names,by omega⟩ t,this⟩
    · have no : plan.count.val = 0 := by have : ¬(0#u64 : Std.U64).val < plan.count.val := no; exact Nat.eq_zero_of_not_pos this
      rw [ite_eq_left no]
      exact Every.value ⟨⟨mode,names,Nat.le_succ _⟩,.nothing _⟩
  obtain ⟨open1,one⟩ := one
  refine Every.step fun ⟨k,o⟩ second => Every.value ?_
  exact one.append (relative_table open1.mode open1.names (by have := open1.few; omega) plan x86 _ second)

/-- The path of the loader with the zero after it. -/
theorem interpreter {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32) (wanted : Bool) (interp : Str) :
    Every (bald_layout_dyn_init.configure_interpreter before wanted interp) fun out =>
      (out.1 = none ∧ out.2 = before) ∨ ∃ k size, out.1 = some k ∧ core.str.Str.len interp = ok size ∧ (size.val + 1 < 2^64 → Makes before out.2 [(.interpreter,text ".interp",size.val+1,1)] [k]) := by
  unfold bald_layout_dyn_init.configure_interpreter
  simp only [allocated,bytes_,bind_ok,uncurry]
  refine Every.either (fun _ => Every.step fun b _ => Every.either (fun _ => Every.value (.inl ⟨rfl,rfl⟩)) fun _ => ?_) fun _ => Every.value (.inl ⟨rfl,rfl⟩)
  refine Every.step fun ⟨k,o⟩ get => Every.step fun len len_ => Every.step fun wide1 hw => ?_
  have wide_ : wide1.val = len.val := by rw [← ParseRun.same hw,UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (wide len)
  have x_ {x : Std.U64} (few : len.val + 1 < 2^64) := plus (b := 1#u64) (c := x) wide_ (by show _ + 1 < _; exact few)
  have done_ {x : Std.U64} {w1 w2 : OutputSection × (OutputSection → alloc.vec.Vec OutputSection)} {new : OutputSection} (few : len.val + 1 < 2^64)
      (hx : wide1 + 1#u64 = ok x ∨ lift (core.num.U64.wrapping_add wide1 1#u64) = ok x)
      (write1 : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut o.secs k = ok w1)
      (write2 : alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut (w1.2 {w1.1 with size := x}) k = ok w2)
      (made : OutputSection.set_generated_alignment w2.1 1#u64 = ok new) : Makes before {o with secs := w2.2 new} [(.interpreter,text ".interp",len.val+1,1)] [k] := by
    have t := sized (plain mode names room _ _ _ (flat _ (by simp) (by simp)) _ get) write1 write2 made
    have := single .interpreter t (by decide) (by decide) (by unfold bald_elf_types.SHT_PROGBITS bald_elf_types.SHT_NOBITS; decide)
    rw [x_ few hx] at this
    exact this
  -- The two builds add the zero before or after the first write.
  first
    | exact Every.step fun x hx => Every.step fun w1 write1 => Every.step fun w2 write2 => Every.step fun new made => Every.value (.inr ⟨k,len,rfl,len_,fun few => done_ few (.inl hx) write1 write2 made⟩)
    | exact Every.step fun w1 write1 => Every.step fun x hx => Every.step fun w2 write2 => Every.step fun new made => Every.value (.inr ⟨k,len,rfl,len_,fun few => done_ few (.inr hx) write1 write2 made⟩)

#print axioms interpreter
/-- The table of names gives the first entry with the name. -/
private theorem looked {V : Type} (m : List (Slice Std.U8 × V)) (q : Slice Std.U8) : hashbrown_1.map.HashMap.get (Box.Insts.CoreCmpEq alloc.alloc.Global (Slice.Insts.CoreCmpEq core.cmp.EqU8))
    (Box.Insts.CoreHashHash alloc.alloc.Global (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)
    (equivalent.Equivalent.Blanket (Slice.Insts.CoreCmpEq core.cmp.EqU8) (Box.Insts.CoreBorrowBorrow (Slice Std.U8) alloc.alloc.Global)) m q = ok ((m.find? (·.1 = q)).map (·.2)) := by
  have same (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (b = a)) := by
    rw [core.slice.cmp.PartialEqSlice.eq_u8]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
    exact ⟨fun h => ((Slice.eq_iff _ _).mpr (List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h)).symm,fun h => by rw [h]⟩
  unfold hashbrown_1.map.HashMap.get
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨k,v⟩ := e
    rw [List.foldr_cons,ih]
    have one : equivalent.Equivalent.Blanket.equivalent (Slice.Insts.CoreCmpEq core.cmp.EqU8) (Box.Insts.CoreBorrowBorrow (Slice Std.U8) alloc.alloc.Global) q k = ok (decide (k = q)) := by
      exact (bind_tc_ok _ _).trans (same q k)
    simp only [one,bind_ok]
    by_cases h : k = q <;> simp [h]

/-- The dynamic section, with 16 bytes for each of its tags. Bald makes it writable unless `-z rodynamic` asks otherwise. -/
theorem dynamic {before : OutSecs} (mode : before.append_descriptions = false) (names : Names before) (room : before.secs.val.length < 2^32) (fresh : Fresh before (text ".dynamic"))
    (metadata : bald_layout_types.DynamicMetadata) (symbols_ : Option OutputSectionId × Option OutputSectionId) (versions_ : Option OutputSectionId × Option OutputSectionId × Option OutputSectionId)
    (plt : Bool) (count : Std.U64) (relr : Bool) (tags relacount : Std.U64) (flags_ : Std.U64 × Bool) (flags_1 : Std.U64) (shared rodynamic : Bool) (spare : Std.U64) :
    Every (bald_layout_dyn_init.table.configure_dynamic_table metadata before symbols_ versions_ plt count relr tags relacount flags_ flags_1 .X86_64 shared rodynamic spare) fun out =>
      out.1.2.val < 2^59 → Makes before out.2 [(.dynamic,text ".dynamic",out.1.2.val*16,8)] [out.1.1] := by
  obtain ⟨a,b⟩ := symbols_
  obtain ⟨c,d,e⟩ := versions_
  obtain ⟨f,g⟩ := flags_
  unfold bald_layout_dyn_init.table.configure_dynamic_table
  have none_ : before.by_name.find? (·.1 = Array.to_slice (Array.make 8#usize [46#u8,100#u8,121#u8,110#u8,97#u8,109#u8,105#u8,99#u8])) = none := by
    cases h : before.by_name.find? (·.1 = Array.to_slice (Array.make 8#usize [46#u8,100#u8,121#u8,110#u8,97#u8,109#u8,105#u8,99#u8])) with
    | none => rfl
    | some x =>
      obtain ⟨s,at_,named⟩ := names (Array.to_slice (Array.make 8#usize [46#u8,100#u8,121#u8,110#u8,97#u8,109#u8,105#u8,99#u8])) x.2 (by simp [bound,h])
      exact absurd (by rw [named]; rfl) (fresh _ s at_)
  simp only [facts.1,looked,none_,Option.map_none,bytes_,bind_ok,uncurry]
  -- The sum of the tags is not of interest here.
  repeat (fail_if_success refine Every.step (m := bald_layout_script_types.OutSecs.get_payload_sec _ _ _ _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  rename_i n _ f1 hf
  simp only [allocated,writable,bind_ok] at hf
  have f_ : f1 = 2#u64 ∨ f1 = 3#u64 := by
    split at hf <;> have := ParseRun.same hf
    · exact .inl this.symm
    · exact .inr this.symm
  refine Every.step fun ⟨k,o⟩ get => Every.step fun w write => Every.step fun fl hfl => Every.step fun y hy => Every.step fun z hz => Every.step fun new made => Every.value fun few => ?_
  have few : n.val < 2^59 := few
  have y_ := times (a := n) (b := 8#u64) (c := y) _ rfl (by show _*8 < _; omega) (by first | exact .inl hy | exact .inr hy)
  have z_ := times (a := y) (b := 2#u64) (c := z) _ y_ (by show _*8*2 < _; omega) (by first | exact .inl hz | exact .inr hz)
  have z_ : z.val = n.val*16 := by
    rw [z_]; show n.val*8*2 = _; omega
  obtain rfl : w.1.flags ||| f1 = fl := ParseRun.same hfl
  obtain ⟨at_,put⟩ := changed _ _ write
  obtain ⟨x1,x2,x3,x4,x5⟩ := generated made
  have size_ : new.size = z := x2
  have found := payload (n := Array.to_slice (Array.make 8#usize [46#u8,100#u8,121#u8,110#u8,97#u8,109#u8,105#u8,99#u8])) mode names room f1 bald_elf_types.SHT_DYNAMIC (flat _ (by simp) (by simp)) _ get
  have t := found.table at_ x1 x3 (.inr x4) (.inl x5) (put new)
  rw [size_] at t
  have bytes : bald_elf_types.SHT_DYNAMIC ≠ bald_elf_types.SHT_NOBITS := by unfold bald_elf_types.SHT_DYNAMIC bald_elf_types.SHT_NOBITS; decide
  show Makes before _ [(.dynamic,text ".dynamic",n.val*16,8)] [k]
  rw [← z_]
  rcases f_ with rfl | rfl <;> exact single .dynamic t (by decide) (by decide) bytes

#print axioms dynamic
#print axioms version_tables
#print axioms relative_table
#print axioms relocation_tables

#print axioms symbol_tables

end DynTables
