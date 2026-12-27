import LinkSlotDeferred
import LinkSlotLoop

/-! The global suffix written by the eager, unmixed TLS path. The result
at the offending index is derived independently of all the other slots. -/
open Aeneas Aeneas.Std Result Slots Slots.bald_input_types Slots.bald_resolve_types
open LinkReference.Slots

namespace DriverProductionDeferred
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Assignment where
  context : FileSymbolContext
  file : Std.Usize
  obj : ObjectFile
  wide : Bool
  values : Slice SymbolValue
  flags : Slice Std.U8

def Assignment.run (a : Assignment) :=
  assign_globals a.wide false (BuiltinFn _ _) a.context (a.file,a.obj) a.obj.first_global
    a.values a.flags (fun _ => ok ())

def Assignment.call (a : Assignment) (row : Slice GlobalId) (off i : Std.Usize) (ty : Std.U8) :=
  assign_globals.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeU8PairSymbolValueU8.call
    a.wide false (BuiltinFn _ _) ((fun _ => ok ()),a.obj,a.context,a.file,row) (off,i,ty)

/-- File-relative lookup and absolute symbol index. No outcomes assumed
for the selected symbol, including its initial value or flag byte. -/
structure Mapped (a : Assignment) (n : Std.U32) (id : GlobalId) (g : Global) : Prop where
  vl : a.values.val.length = a.obj.symbols.val.length
  fl : a.flags.val.length = a.obj.symbols.val.length
  global : a.obj.first_global.val ≤ n.val
  entry : ∃ sym, a.obj.symbols.val[n.val]? = some sym ∧ sym.st_info &&& 15#u8 ≠ 3#u8
  table : ∃ row, a.context.resolution.file_globals.val[a.file.val]? = some row ∧
    row.val[n.val - a.obj.first_global.val]? = some id ∧
    ∃ want : Nat → Pair, ∀ off i : Std.Usize, i.val = a.obj.first_global.val + off.val →
      i.val < a.obj.symbols.val.length → i.val ≠ n.val →
      ∃ sym, a.obj.symbols.val[i.val]? = some sym ∧
        a.call row off i (sym.st_info &&& 15#u8) = ok (want i.val)
  kept : swept a.context id = false
  symbol : a.context.resolution.globals.val[(index id).val]? = some g
  zero : a.context.resolution.values.val[(index id).val]?.getD 0#u64 = 0#u64

variable {a : Assignment} {n : Std.U32} {id : GlobalId} {g : Global}

theorem assigned (m : Mapped a n id g) (absent : g.def = .DeferredUndef) :
    ∃ vs fs f, a.run = ok (vs,fs) ∧ vs.val[n.val]? = some 0#u64 ∧
      fs.val[n.val]? = some f ∧ f &&& symbol_flags.DEFERRED ≠ 0#u8 := by
  obtain ⟨sym,read,plain⟩ := m.entry
  obtain ⟨row,file,mapping,want,other⟩ := m.table
  have lo := m.global
  have hi := (List.getElem?_eq_some_iff.mp read).1
  let j := UScalar.cast .Usize n
  obtain ⟨f,slot,set_⟩ := deferred (f := a.file) (obj := a.obj) (i := j)
    a.wide false (sym.st_info &&& 15#u8) m.kept m.symbol m.zero absent
  let result := fun k => if k = n.val then (0#u64,f) else want k
  have computes : Computes
      (assign_globals.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeU8PairSymbolValueU8
        a.wide false (BuiltinFn _ _)) ((fun _ => ok ()),a.obj,a.context,a.file,row)
      a.obj.symbols a.obj.first_global result := by
    intro off i pos inside
    by_cases hit : i.val = n.val
    · refine ⟨sym,by rw [hit,read],?_⟩
      have key : row.val[off.val]? = some id := by
        rwa [show off.val = n.val - a.obj.first_global.val by omega]
      have eq : i = j := UScalar.eq_of_val_eq (by simp [j,hit])
      simp only [result,hit,ite_true]
      rw [eq]
      simpa [assign_globals.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeU8PairSymbolValueU8.call,
        BuiltinFn,file_slot,bald_elf_types.STT_SECTION,plain,Slice.index_usize,key] using slot
    · simpa only [result,Assignment.call,ite_eq_right hit] using other off i pos inside hit
  obtain ⟨vs,fs,ran,vw,fw⟩ := fill_suffix computes (by omega) _ _ m.vl m.fl
  refine ⟨vs,fs,f,?_,?_,?_,set_⟩
  · unfold Assignment.run
    simp [assign_globals,alloc.vec.Vec.index_usize,file]
    exact ran
  · simpa [result] using vw.set n.val lo (by rw [m.vl]; exact hi)
  · simpa [result] using fw.set n.val lo (by rw [m.fl]; exact hi)

/-- After LLD's warning pass rewrites a surviving import to WeakUndef,
a non-TLS undefined reference gets only UNBOUND_IMPORT. Settlement itself
is outside the extraction. -/
theorem warned (m : Mapped a n id g) (weak : g.def = .WeakUndef)
    {sym : Slots.bald_elf_abi.Sym} (read : a.obj.symbols.val[n.val]? = some sym)
    (undef : sym.st_shndx = 0#u16) (plain : sym.st_info &&& 15#u8 ≠ 6#u8) :
    global_slot a.wide false a.context (a.file,a.obj) (UScalar.cast .Usize n) id
      (sym.st_info &&& 15#u8,false) = ok (0#u64,64#u8) ∧
      64#u8 &&& symbol_flags.DEFERRED = 0#u8 := by
  have live : Live a.context id g 0#u64 := ⟨m.kept,m.symbol,m.zero,by simp [weak]⟩
  have normal : Static a.context a.obj a.file (UScalar.cast .Usize n) g.def 0#u64 64#u8 := by
    rw [weak]
    exact Static.weak (noSection (by simpa using read) (.inl undef))
  exact ⟨by simpa [wideFlag] using assign a.wide live plain normal,by unfold symbol_flags.DEFERRED; decide⟩

#print axioms assigned
#print axioms warned
end DriverProductionDeferred
