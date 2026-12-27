import DriverNoInterpreterNames
import DriverAddressPass
import Interpreter

/-! Interpret the foreign hashbrown operations in the interpreter
translation on the same association list used by layout-bin-serial.
Use the ELF catalog's borrowed equality and first-match fold. Hashing
and script bodies are not reached on the empty-plan branch. -/
open Aeneas Aeneas.Std Result
open bald_layout_script_phdr_members
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open LoadStage
namespace DriverNoInterpreter

scoped instance types : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit⟩

scoped instance library : Calls Unit where
  function0 := fun _ _ _ _ _ _ => fail .undef
  function1 := fun _ k => ok k
  function2 := fun i => ok i
  function3 := fun i j => ok (i == j)
  function4 := fun eq borrow q k => do
    let b ← borrow.borrow k
    eq.partialEqInst.eq q b
  function5 := fun _ _ _ _ _ eq m q => m.foldr (fun (k,v) rest => do
    let same ← eq.equivalent q k
    if same then ok (some v) else rest) (ok none)
  function6 := fun _ => fail .undef

def literal : Slice Std.U8 :=
  Array.to_slice (Array.make 7#usize [46#u8,105#u8,110#u8,116#u8,101#u8,114#u8,112#u8])

private theorem get (m : interpreter_section.closure) (q : Slice Std.U8) :
    hashbrown_1.map.HashMap.get (Box.Insts.CoreCmpEq alloc.alloc.Global (Slice.Insts.CoreCmpEq core.cmp.EqU8))
      (Box.Insts.CoreHashHash alloc.alloc.Global (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
      (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)
      (equivalent.Equivalent.Blanket (Slice.Insts.CoreCmpEq core.cmp.EqU8)
        (Box.Insts.CoreBorrowBorrow (Slice Std.U8) alloc.alloc.Global)) m q =
      ok ((m.find? (·.1 = q)).map (·.2)) := by
  unfold hashbrown_1.map.HashMap.get
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨k,v⟩ := e
    have one : equivalent.Equivalent.Blanket.equivalent (Slice.Insts.CoreCmpEq core.cmp.EqU8)
        (Box.Insts.CoreBorrowBorrow (Slice Std.U8) alloc.alloc.Global) q k = ok (decide (q = k)) :=
      (bind_tc_ok _ _).trans (OutputLookup.slice_eq q k)
    simp only [Calls.function5] at ih ⊢
    rw [List.foldr_cons,ih]
    simp only [one,bind_ok]
    by_cases h : k = q
    · simp [h]
    · simp [h,Ne.symm h]

theorem lookup (m : interpreter_section.closure) :
    Interpreter.by_name (σ := Unit) m = ok ((m.find? (·.1 = literal)).map (·.2)) := by
  unfold Interpreter.by_name
    interpreter_section.closure.Insts.CoreOpsFunctionFnOnceTupleOptionOutputSectionId.call_once
  simp only [lift,bind_ok,get]
  change core.option.Option.copied _ ((m.find? (·.1 = literal)).map (·.2)) = _
  cases (m.find? (·.1 = literal)).map (·.2) <;> rfl

def readSection (s : Step.Section) : bald_layout_merge_types.OutputSection :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command,
    align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset,
    rank := s.rank, mbind_node := s.mbind_node, inputs := s.inputs, script_name_primary := s.script_name_primary,
    backend_metadata := s.backend_metadata, script_input_policy := s.script_input_policy }

variable {out : OutSecs} {xs : Slice Step.Section}

/-- The table and the vector at prepare can differ from the binner's
in contents, but the names must still be at the same indices. -/
def Preserved (out : OutSecs) (xs : Slice Step.Section) :=
  xs.val.map (·.name) = out.secs.val.map (·.name)

theorem located (t : OutputLookup.Table out) (same : Preserved out xs)
    {id} (hit : OutputLookup.bound out literal = some id) :
    ∃ s, xs.val[id.val]? = some s ∧ NameBytes.bytes s.name = keyBytes := by
  obtain ⟨low,n,_⟩ := OutputLookup.bound_low t hit
  have eq : out.secs.val[id.val].name = literal := of_decide_eq_true n
  have h : (xs.val.map (·.name))[id.val]? = some literal := by
    rw [same,List.getElem?_map,List.getElem?_eq_getElem low,Option.map_some,eq]
  rw [List.getElem?_map] at h
  obtain ⟨s,hs,e⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s,hs,by rw [e]; rfl⟩

/-- Includes a successful fallback to a loaded, nonempty input as
well as either rejection. No premise about the result of get. -/
theorem translated (t : OutputLookup.Table out) (same : Preserved out xs)
    (plans : Slice bald_layout_script_types.ScriptSecPlan) (nil : plans.val = []) :
    interpreter_section (σ := Unit) (over readSection xs) out.by_name plans none =
      ok (DriverAddressPass.interpreter xs (OutputLookup.bound out literal)) := by
  have low : ∀ id, OutputLookup.bound out literal = some id → id.val < (over readSection xs).val.length := by
    intro id h
    obtain ⟨s,e,_⟩ := located t same h
    simpa [over] using (List.getElem?_eq_some_iff.mp e).1
  rw [Interpreter.loaded _ _ _ nil _ (OutputLookup.bound out literal) (by simp) (fun _ => lookup _) low]
  unfold DriverAddressPass.interpreter
  cases OutputLookup.bound out literal with
  | none => rfl
  | some i =>
    simp only [Option.filter_some,over,Slice.from_val,List.getElem?_map]
    cases xs.val[i.val]? <;> simp [readSection,Nat.pos_iff_ne_zero]

/-- Even a change to the section vector cannot create a hit.
The generated closure only consults the name table. -/
theorem miss (b : Bins out) : OutputLookup.bound out literal = none := by
  cases h : OutputLookup.bound out literal with
  | none => rfl
  | some id =>
    obtain ⟨low,n,_⟩ := OutputLookup.bound_low b.index.1 h
    have e : out.secs.val[id.val].name = literal := of_decide_eq_true n
    exact absurd (show OutputNames.bytes out.secs.val[id.val].name = keyBytes by rw [e]; rfl)
      (b.index.2 _ (List.getElem_mem low))

theorem absent (b : Bins out) (xs : Slice Step.Section)
    (plans : Slice bald_layout_script_types.ScriptSecPlan) (nil : plans.val = []) :
    interpreter_section (σ := Unit) (over readSection xs) out.by_name plans none = ok none := by
  rw [Interpreter.loaded _ _ _ nil _ none (by simp) (fun _ => (lookup _).trans (congrArg ok (miss b)))
    (by simp)]
  rfl

theorem missing (b : Bins out) (same : Preserved out xs) :
    OutputLookup.bound out literal = none ∧
      ∀ s ∈ xs.val, NameBytes.bytes s.name ≠ keyBytes := by
  have no (s : Step.Section) (m : s ∈ xs.val) : NameBytes.bytes s.name ≠ keyBytes := by
    have mem := List.mem_map_of_mem (f := fun x : Step.Section => x.name) m
    rw [same] at mem
    obtain ⟨u,mu,e⟩ := List.mem_map.mp mem
    rw [← e]
    exact b.index.2 u mu
  exact ⟨miss b,no⟩

#print axioms miss
#print axioms absent
#print axioms lookup
#print axioms located
#print axioms translated
#print axioms missing
end DriverNoInterpreter
