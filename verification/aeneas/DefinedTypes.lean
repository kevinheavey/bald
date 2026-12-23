import ResolveDsoTypes
import ParLaws
import Straight

/-! The types that the files define are collected in parallel, as a loop would. -/
open Aeneas Aeneas.Std Result bald_resolve_dso_types
open bald_input_types (ObjectFile)
open bald_elf_abi (Sym)
open core.iter.traits.iterator (Iterator Iterator.Yields Iterator.fold.default)
namespace DefinedTypes
variable {σ : Type} [Foreign σ]

/-- The ELF type under which a symbol counts: a common symbol is an object. -/
def kind (s : Sym) : Nat :=
  let type := s.st_info.val % 16
  if s.st_shndx.val = 0xfff2 ∧ type ≠ 6 then 1 else type

/-- The bit of a type. IFUNC, 10, shares FUNC's, 2, and NOTYPE has none. -/
def typeBits : Nat → BitVec 16
  | 0 => 0
  | 10 => 1 <<< 2
  | k => 1 <<< k

/-- The bits of one symbol. -/
def bits (s : Sym) : BitVec 16 := typeBits (kind s)

/-- The globals that a file defines. -/
def defined (file : ObjectFile) : List Sym :=
  (file.symbols.val.drop file.first_global.val).filter fun s => s.st_shndx.val ≠ 0

/-- The bits of symbols, one after another. -/
def union (symbols : List Sym) : BitVec 16 := symbols.foldl (fun bits_ s => bits_ ||| bits s) 0

private theorem fold_yields {I T F B : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs)
    (fn : core.ops.function.FnMut F (B × T) B) (f : F) (g : B → T → B) (acc : B)
    (call : ∀ b, ∀ x ∈ xs, fn.call_mut f (b,x) = ok (g b x,f)) : Iterator.fold.default it fn i acc f = ok (xs.foldl g acc) := by
  induction h generalizing acc with
  | nil stop => rw [Iterator.fold.default,loop]; simp [stop]
  | cons step _ ih =>
    have rest := fun acc' => ih acc' fun b x hx => call b x (List.mem_cons_of_mem _ hx)
    unfold Iterator.fold.default at rest ⊢
    rw [loop]
    simp [step,call acc _ List.mem_cons_self,rest]

private theorem union_from (symbols : List Sym) (start : BitVec 16) :
    symbols.foldl (fun bits_ s => bits_ ||| bits s) start = start ||| union symbols := by
  induction symbols generalizing start with
  | nil => simp [union]
  | cons s rest ih => rw [union,List.foldl_cons,List.foldl_cons,ih,ih (0 ||| bits s),BitVec.or_assoc]; simp

theorem union_append (a b : List Sym) : union (a ++ b) = union a ||| union b := by
  rw [union,List.foldl_append,union_from]; rfl

private theorem bit_of (k : Std.U8) (h : k.val < 16) : defined_types.bit k = ok ⟨typeBits k.val⟩ := by
  have cases : ∀ n < 16, k.val = n → k = ⟨BitVec.ofNat 8 n⟩ := fun n hn e =>
    UScalar.eq_of_val_eq (by rw [e]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have which : ∃ n, n < 16 ∧ k.val = n := ⟨_,h,rfl⟩
  obtain ⟨n,hn,e⟩ := which
  have := cases n hn e
  subst this
  clear cases h e
  unfold defined_types.bit
  rw [bald_elf_types.STT_FUNC]
  interval_cases n <;> rfl

private theorem type_of (s : Sym) : (s.st_info &&& 15#u8).val = s.st_info.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

private theorem symbol (native : Std.U16) (s : Sym) :
    defined_types.closure.closure_1.Insts.CoreOpsFunctionFnMutPairU16Shared6SymU16.call_mut () (native,s) =
      ok (⟨native.bv ||| bits s⟩,()) := by
  have type := type_of s
  have small : s.st_info.val % 16 < 16 := Nat.mod_lt _ (by decide)
  have other := bit_of (s.st_info &&& 15#u8) (by omega)
  have one := bit_of 1#u8 (by decide)
  have common : (s.st_shndx = 65522#u16) ↔ s.st_shndx.val = 0xfff2 :=
    ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have tls : (s.st_info &&& 15#u8 = 6#u8) ↔ s.st_info.val % 16 = 6 := by
    rw [← type]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  rw [type] at other
  have finish (k : Std.U8) (n : Nat) (run : defined_types.bit k = ok ⟨typeBits n⟩) :
      (Std.bind (defined_types.bit k) fun i => Std.bind (lift (native ||| i)) fun i => ok (i,())) =
        ok ((⟨native.bv ||| typeBits n⟩ : Std.U16),()) := by
    simp only [run,lift,bind_ok]; rfl
  have shape : defined_types.closure.closure_1.Insts.CoreOpsFunctionFnMutPairU16Shared6SymU16.call_mut () (native,s) =
      Std.bind (if s.st_shndx = 65522#u16 ∧ s.st_info &&& 15#u8 ≠ 6#u8 then ok 1#u8 else ok (s.st_info &&& 15#u8))
        fun k => Std.bind (defined_types.bit k) fun i => Std.bind (lift (native ||| i)) fun i => ok (i,()) := by
    unfold defined_types.closure.closure_1.Insts.CoreOpsFunctionFnMutPairU16Shared6SymU16.call_mut
    have code : bald_elf_abi.Sym.is_common s = ok (decide (s.st_shndx = 65522#u16)) := by
      rw [bald_elf_abi.Sym.is_common,bald_elf_abi.SHN_COMMON]
    have own : bald_elf_abi.Sym.sym_type s = ok (s.st_info &&& 15#u8) := rfl
    rw [bald_elf_types.STT_TLS,bald_elf_types.STT_OBJECT]
    generalize s.st_info &&& 15#u8 = t at own ⊢
    by_cases c : s.st_shndx = 65522#u16 <;> by_cases h : t.val = 6 <;> simp [code,own,c,h]
  rw [shape]
  unfold bits kind
  by_cases c : s.st_shndx.val = 0xfff2 ∧ s.st_info.val % 16 ≠ 6
  · rw [ite_eq_left c,ite_eq_left ⟨common.mpr c.1,mt tls.mp c.2⟩,bind_ok]
    exact finish _ _ one
  · rw [ite_eq_right c,ite_eq_right fun h => c ⟨common.mp h.1,mt tls.mpr h.2⟩,bind_ok]
    exact finish _ _ other

private theorem file_bits (file : ObjectFile) (h : file.first_global.val ≤ file.symbols.val.length) :
    defined_types.closure.Insts.CoreOpsFunctionFnTupleShared3Shared4ObjectFileU16.call () file =
      ok ⟨union (defined file)⟩ := by
  obtain ⟨tail,index,is⟩ : ∃ tail, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Sym)
      file.symbols { start := file.first_global } = ok tail ∧ tail.val = file.symbols.val.drop file.first_global.val := by
    obtain ⟨tail,run,is,_⟩ := Straight.result
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨file.first_global⟩ file.symbols h)
    exact ⟨tail,run,is⟩
  have run := ((Iterator.Yields.ofSlice tail 0).filter
    defined_types.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared7Shared6SymBool ()
    (fun s => s.st_shndx.val ≠ 0) (fun s _ => by
      have undef : (s.st_shndx = 0#u16) ↔ s.st_shndx.val = 0 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
      simp [defined_types.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared7Shared6SymBool.call_mut,
        bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,undef]))
  have folded := fold_yields run defined_types.closure.closure_1.Insts.CoreOpsFunctionFnMutPairU16Shared6SymU16 ()
    (fun b s => ⟨b.bv ||| bits s⟩) 0#u16 fun b s _ => symbol b s
  unfold defined_types.closure.Insts.CoreOpsFunctionFnTupleShared3Shared4ObjectFileU16.call
  simp only [index,bind_ok]
  refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans
    (Eq.trans folded ?_))
  congr 1
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  rw [is,List.drop_zero]
  unfold union defined
  generalize List.filter _ _ = symbols
  change _ = symbols.foldl _ (0#u16).bv
  generalize 0#u16 = start
  induction symbols generalizing start with
  | nil => rfl
  | cons s rest ih => exact ih _

/-- Whatever the schedule, the result has the bits of every global that the files define. -/
theorem all_types (par : bald_par.Par) (files : Slice ObjectFile)
    (valid : ∀ f ∈ files.val, f.first_global.val ≤ f.symbols.val.length) :
    defined_types par files = ok ⟨union (files.val.flatMap defined)⟩ := by
  have mapped := ParLaws.gives_map defined_types.closure.Insts.CoreOpsFunctionFnTupleShared3Shared4ObjectFileU16 ()
    (ParLaws.gives_iter par files) (ParLaws.each_pure _ (fun f => (⟨union (defined f)⟩ : Std.U16)) files.val
      fun f hf => file_bits f (valid f hf))
  obtain ⟨out,run,right⟩ := ParLaws.reduce_ok (op := defined_types.closure_2.Insts.CoreOpsFunctionFnPairU16U16U16)
    (identity := defined_types.closure_1.Insts.CoreOpsFunctionFnTupleU16) () () mapped
    (fun parts out => out.bv = parts.foldr (fun p rest => p.bv ||| rest) 0) ⟨0#u16,rfl,rfl⟩ (fun x _ => by simp)
    (fun l r a b inside ha hb => ⟨a ||| b,rfl,by
      change a.bv ||| b.bv = _
      rw [ha,hb,List.foldr_append]
      clear ha inside
      induction l with
      | nil => simp
      | cons x l ih => exact (BitVec.or_assoc _ _ _).trans (congrArg (x.bv ||| ·) ih)⟩)
  refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans
    (Eq.trans run ?_))
  congr 1
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  refine Eq.trans right ?_
  clear right run mapped valid
  induction files.val with
  | nil => rfl
  | cons f rest ih =>
    rw [List.map_cons,List.foldr_cons,ih,List.flatMap_cons]
    exact (union_append _ _).symm

#print axioms all_types
end DefinedTypes
