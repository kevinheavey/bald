import DriverProductionApplyValueGlobal
import DriverProductionApplyValueLoop

/-! Eager serial assignment at one file-global index. The other
iterations can return arbitrary answers. -/
open Aeneas Aeneas.Std Result Slots Slots.bald_input_types
open LinkReference.Slots
namespace DriverProductionApplyValue

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The file map uses a suffix-relative index. The arrays and the ELF
symbol reader both use an absolute index. -/
structure Use (c : FileSymbolContext) (f : Std.Usize) (o : ObjectFile)
    (n id : Std.U32) (ids : Slice GlobalId) : Prop where
  file : c.resolution.file_globals.val[f.val]? = some ids
  global : o.first_global.val ≤ n.val
  redirect : ids.val[n.val - o.first_global.val]? = some id
  symbol : ∃ s, o.symbols.val[n.val]? = some s ∧ s.st_info &&& 15#u8 ≠ 3#u8 ∧
    s.st_info &&& 15#u8 ≠ 6#u8

/-- The exact callback passed to fill_globals, with unit for the prefetch hint. -/
def slot (wide : Bool) (c : FileSymbolContext) (f : Std.Usize) (o : ObjectFile)
    (ids : Slice GlobalId) (off i : Std.Usize) (ty : Std.U8) :=
  assign_globals.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeU8PairSymbolValueU8.call
    wide false (BuiltinFn _ _) ((fun _ => ok ()),o,c,f,ids) (off,i,ty)

variable {wide : Bool} {c : FileSymbolContext} {f : Std.Usize} {o : ObjectFile}
    {n id : Std.U32} {ids : Slice GlobalId} {v : Std.U64} {g : bald_resolve_types.Global}

/-- Read the resolver's value via the file redirect and compute the flag
byte, including the possible WIDE_ADDRESS bit. -/
theorem Use.selected (u : Use c f o n id ids) (live : Live c id g v) (nz : v ≠ 0#u64)
    (wide : Bool) (off i : Std.Usize) (pos : i.val = o.first_global.val + off.val)
    (eq : i.val = n.val) :
    ∃ s, o.symbols.val[i.val]? = some s ∧
      slot wide c f o ids off i (s.st_info &&& 15#u8) = ok (v,wideFlag wide v 0#u8) := by
  obtain ⟨s,read,plain,ty⟩ := u.symbol
  have mapping := u.redirect
  rw [show n.val - o.first_global.val = off.val by omega] at mapping
  refine ⟨s,by rw [eq,read],?_⟩
  have run := assign (obj := o) (f := f) (i := i) wide live ty nz
  simpa [slot,assign_globals.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeU8PairSymbolValueU8.call,
    BuiltinFn,file_slot,bald_elf_types.STT_SECTION,plain,Slice.index_usize,mapping] using run

/-- Any successful execution of assign_globals has written this pair. -/
theorem Use.fill (u : Use c f o n id ids) (live : Live c id g v) (nz : v ≠ 0#u64)
    {vs values : Slice SymbolValue} {fs flags : Slice Std.U8}
    (vl : vs.val.length = o.symbols.val.length) (fl : fs.val.length = o.symbols.val.length)
    (run : assign_globals wide false (BuiltinFn _ _) c (f,o) o.first_global
        vs fs (fun _ => ok ()) = ok (values,flags)) :
    values.val[n.val]? = some v ∧ flags.val[n.val]? = some (wideFlag wide v 0#u8) := by
  obtain ⟨_,read,_⟩ := u.symbol
  simp [assign_globals,alloc.vec.Vec.index_usize,u.file] at run
  exact filled u.global (List.getElem?_eq_some_iff.mp read).1 (u.selected live nz wide) vl fl run

#print axioms Use.selected
#print axioms Use.fill

end DriverProductionApplyValue
