import LinkSlotRows
import LinkSlotVisitor

/-! Objects with just the null symbol, an optional absolute FILE
local and one ordinary global can bypass both loops. Compare the
shortcut at that input index with the translated eager assignment. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types Slots.bald_resolve_types Slots.bald_elf_abi
namespace LinkReference.Slots
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- The local prefix shapes of the two small-object paths. -/
inductive SmallFile (o : ObjectFile) (last : Sym) : Bool → Std.Usize → Prop
  | bare {z : Sym} : o.symbols.val = [z,last] → z.st_shndx = 0#u16 →
      SmallFile o last false 1#usize
  | named {z label : Sym} : o.symbols.val = [z,label,last] → z.st_shndx = 0#u16 →
      label.st_info &&& 15#u8 = 4#u8 → label.st_shndx = 65521#u16 →
      SmallFile o last true 2#usize

variable {c : FileSymbolContext} {g : Global} {id : GlobalId} {v : Std.U64}
  {obj : ObjectFile} {last : Sym} {file cap : Std.Usize} {hasFile : Bool}
  {row : Slice GlobalId}

/-- A successful suffix count gives the same bit pattern in the
checked and wrapping translations of single_global. -/
private theorem counts {n k r : Std.Usize} (sub : n - k = ok r) :
    n - k = ok r ∧ lift (Std.Usize.wrapping_sub n k) = ok r := by
  have diff := UScalar.sub_equiv n k
  rw [sub] at diff
  have wrap : Std.Usize.wrapping_sub n k = r :=
    (UScalar.eq_equiv_bv_eq _ _).mpr diff.2.2.symm
  exact ⟨sub, by rw [wrap]; rfl⟩

private theorem suffix {n k : Std.Usize} (eq : n.val = k.val + 1) :
    n - k = ok 1#usize := by
  obtain ⟨x,run,val,_⟩ := LinkRepair.Extracted.returns (UScalar.sub_spec (x := n) (y := k) (by scalar_tac))
  rw [run]
  congr 1
  apply UScalar.eq_of_val_eq
  scalar_tac

def singleValues : Locals.eager.SingleValues → List SymbolValue
  | .Bare vs | .WithFile vs => vs.val

theorem single_values (hasFile : Bool) (fv v : SymbolValue) :
    ∃ vs, Locals.eager.single_values hasFile fv v = ok vs ∧
      singleValues vs = (if hasFile then [0#u64,fv] else [0#u64]) ++ [v] := by
  cases hasFile <;>
    simp [Locals.eager.single_values,Locals.bald_input_types.SymbolValue.impl.ZERO,singleValues]

/-- No assumption that this file's sole global has ID zero. -/
structure SingleId (c : FileSymbolContext) (file : Std.Usize) (row : Slice GlobalId)
    (id : GlobalId) : Prop where
  map : c.resolution.file_globals.val[file.val]? = some row
  first : row.val[0]? = some id

/-- Other local counts, missing globals and longer suffixes must use
the normal loop. No reads of the resolution are needed to reject them. -/
theorem other_count (c : FileSymbolContext) (file : Std.Usize)
    (safe : cap.val ≤ obj.symbols.val.length)
    (other : (cap ≠ 1#usize ∧ cap ≠ 2#usize) ∨ obj.symbols.val.length ≠ cap.val + 1) :
    single_global false c (file,obj) cap = ok none := by
  by_cases one : cap = 1#usize
  · subst cap
    have a : 0 < obj.symbols.val.length := by scalar_tac
    have zero := List.getElem?_eq_getElem a
    obtain ⟨n,sub,val,_⟩ := LinkRepair.Extracted.returns
      (UScalar.sub_spec (x := Slice.len obj.symbols) (y := 1#usize) (by simpa using safe))
    have ne : n ≠ 1#usize := by simp at other; scalar_tac
    simp [single_global,Slice.index_usize,zero,Sym.impl.is_undef,counts sub,ne]
  by_cases two : cap = 2#usize
  · subst cap
    have a : 0 < obj.symbols.val.length := by scalar_tac
    have b : 1 < obj.symbols.val.length := by scalar_tac
    have zero := List.getElem?_eq_getElem a
    have next := List.getElem?_eq_getElem b
    obtain ⟨n,sub,val,_⟩ := LinkRepair.Extracted.returns
      (UScalar.sub_spec (x := Slice.len obj.symbols) (y := 2#usize) (by simpa using safe))
    have ne : n ≠ 1#usize := by simp at other; scalar_tac
    simp [single_global,Slice.index_usize,zero,next,Sym.impl.is_undef,Sym.impl.sym_type,
      Sym.impl.is_abs,counts sub,ne]
    split <;> try simp
    split <;> simp
  simp [single_global,one,two]

/-- Eligibility compares the actual suffix symbol type and winning
value. A zero address always returns to the general walk. -/
theorem single (shape : SmallFile obj last hasFile cap) (mapping : SingleId c file row id)
    (live : Live c id g v) :
    single_global false c (file,obj) cap =
      ok (if (last.st_info &&& 15#u8) = 6#u8 ∨ (last.st_info &&& 15#u8) = 3#u8 ∨ v = 0#u64
          then none else some (hasFile,v)) := by
  have symbol : c.resolution.globals.val[id.val]? = some g := by simpa [index] using live.symbol
  have addr : c.resolution.values.val[id.val]?.getD 0#u64 = v := by simpa [index] using live.address
  have sub : Slice.len obj.symbols - cap = ok 1#usize := by
    apply suffix
    cases shape <;> simp_all
  cases shape
  case' bare rows null =>
    simp [single_global,Sym.impl.is_undef,SHN_UNDEF,null,counts sub,Slice.index_usize,rows]
  case' named rows null info abs =>
    simp [single_global,Sym.impl.is_undef,SHN_UNDEF,null,Sym.impl.is_abs,SHN_ABS,
      Sym.impl.sym_type,bald_elf_types.STT_FILE,abs,info,counts sub,Slice.index_usize,rows]
  all_goals
    simp [Sym.impl.sym_type,alloc.vec.Vec.index_usize,mapping.map,mapping.first,
      symbol,addr,GlobalId.impl.index,get,value live.resolved,core.option.Option.is_some_and,
      single_global.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once]
    generalize last.st_info &&& 15#u8 = ty
    have zero : v.val = 0 ↔ v = 0#u64 :=
      ⟨fun h => UScalar.eq_of_val_eq h,fun h => by rw [h]; rfl⟩
    split
    · rw [ite_eq_left (Or.inl (by decide))]
      simp
    · rw [ite_eq_left (Or.inr (Or.inl (by decide)))]
      simp
    · rename_i _ h₁ h₂
      have tls : ty ≠ 6#u8 := fun h => h₁ (h.trans (by decide))
      have sec : ty ≠ 3#u8 := fun h => h₂ (h.trans (by decide))
      simp [tls,sec,zero]
      split <;> rfl

/-- Both shapes return the same global as the general assignment
closure and the same flags as the translated local and global steps.
The FILE value is the one returned by the regular visitor. -/
theorem single_agrees (wide : Bool) (fileValue : SymbolValue) (shape : SmallFile obj last hasFile cap)
    (mapping : SingleId c file row id) (live : Live c id g v)
    (tls : last.st_info &&& 15#u8 ≠ 6#u8) (sec : last.st_info &&& 15#u8 ≠ 3#u8)
    (nz : v ≠ 0#u64) :
    single_global false c (file,obj) cap = ok (some (hasFile,v)) ∧
    ∃ vs fs localFlag globalFlag, Locals.eager.single_values hasFile fileValue v = ok vs ∧
      singleValues vs = (if hasFile then [0#u64,fileValue] else [0#u64]) ++ [v] ∧
      Locals.eager.single_flags wide hasFile fileValue v = ok fs ∧
      Locals.eager.flags wide 0#u8 true none 0#u64 = ok 0#u8 ∧
      Locals.eager.flags wide 4#u8 false none fileValue = ok localFlag ∧
      fs.val = (if hasFile then [0#u8,localFlag] else [0#u8]) ++ [globalFlag] ∧
      assign_globals.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeU8PairSymbolValueU8.call
        wide false (BuiltinFn _ _) ((fun _ => ok ()),obj,c,file,row)
          (0#usize,cap,last.st_info &&& 15#u8) = ok (v,globalFlag) := by
  obtain ⟨vs,pack,slots⟩ := single_values hasFile fileValue v
  obtain ⟨fs,run,flags⟩ := single_flags wide hasFile fileValue v
  refine ⟨by simp [single shape mapping live,tls,sec,nz],vs,fs,wideFlag wide fileValue 0#u8,
    wideFlag wide v 0#u8,pack,slots,run,?_,local_flags _ _ _ _ (by decide) (by simp) _,flags,?_⟩
  · simp [local_flags _ _ 0#u8 none (by decide) (by simp),wideFlag]
  · exact (routed (off := 0#usize) wide c file obj cap mapping.first sec).trans
      (assign wide live tls (.placed nz))

end LinkReference.Slots
