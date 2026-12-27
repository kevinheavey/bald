import DriverAliasState
import DriverAliasStateControl
import LoopRounds

/-! Execute the normal MIR projection on the extracted Resolution.
Registers carry the live temporaries at fragment boundaries. Unsupported
variants and failed lookups cannot give a successful execution. -/
open Aeneas Aeneas.Std Result
namespace bald_script_gc_roots.DriverAliasState
open bald_input_types bald_resolve_types alloc.vec

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {σ : Type} [Foreign σ]
abbrev Iter := core.slice.iter.Iter GlobalId

inductive Registers (σ : Type) [Foreign σ] where
  | arg (lld : Bool)
  | iter (it : Iter)
  | item (it : Iter) (id : GlobalId)
  | direct (it : Iter) (i : Std.Usize) (g : Global (σ := σ)) (ref : InputSymbolId)
  | found (it : Iter) (i : Std.Usize) (g : Global (σ := σ)) (file : FileId) (sec : SectionId)
  | borrowed (it : Iter) (i : Std.Usize) (g : Global (σ := σ))

def testBit : core.ops.function.FnOnce SectionId (Vec Bool) Bool where
  call_once sec bits := do
    match closureCode with
    | some .readBit =>
      let j ← SectionId.index sec
      Vec.index_usize bits j
    | _ => fail .undef

/-- Dispatch on the extracted instruction and its operands. In particular
only a store to (*_13).2 writes through the borrow of the global. -/
def run (files : Slice (ObjectFile (σ := σ))) (discarded : Discarded) :
    Nat → Nat → Registers σ → Resolution (σ := σ) → Result (Resolution (σ := σ))
  | 0, _, _, _ => fail .undef
  | n+1, pc, regs, r => do
    match code pc, regs with
    | some (.lld y no), .arg flag => run files discarded n (if flag then y else no) regs r
    | some (.intoIter d), .arg _ =>
      let it ← alloc.vec.IntoIteratorSharedVec.into_iter r.defsym_aliases
      run files discarded n d (.iter it) r
    | some (.next empty item), .iter it =>
      let step ← core.slice.iter.IteratorSliceIter.next it
      match step.1 with
      | none => run files discarded n empty (.iter step.2) r
      | some id => run files discarded n item (.item step.2 id) r
    | some (.indexMut d), .item it id =>
      let i ← GlobalId.index id
      let borrow ← Vec.index_mut_usize r.globals i
      match borrow.1.def with
      | .Section ref => run files discarded n d (.direct it i borrow.1 ref) r
      | _ => fail .undef
    | some (.realSection d), .direct it i g ref =>
      let f ← FileId.index ref.file
      let obj ← Slice.index_usize files f
      let k ← SymbolId.index ref.sym
      let home ← obj.sym_real_section k
      match home with
      | some sec => run files discarded n d (.found it i g ref.file sec) r
      | none => fail .undef
    | some (.isSomeAnd y no), .found it i g file sec =>
      let f ← FileId.index file
      let row ← Slice.index_usize discarded f
      let view ← core.option.Option.as_ref row
      let bit ← core.option.Option.is_some_and testBit view sec
      run files discarded n (if bit then y else no) (.borrowed it i g) r
    | some (.absoluteZero d), .borrowed it i g =>
      let g' := { g with «def» := .Absolute 0#u64 0#u64 0#u8 false }
      run files discarded n d (.iter it) { r with globals := r.globals.set i g' }
    | some (.jump d), .borrowed it _ _ => run files discarded n d (.iter it) r
    | some .ret, _ => ok r
    | _, _ => fail .undef

/-- Two entry fragments, five per direct alias and two for exhaustion. -/
def discardedAliasValues (r : Resolution (σ := σ)) (files : Slice (ObjectFile (σ := σ)))
    (discarded : Discarded) (lld : Bool) :=
  run files discarded (r.defsym_aliases.val.length * 5 + 2 + 2) 0 (.arg lld) r

/-- ResolveOptions.defsym_aliases comes from args.elf.dynamic.defsym_aliases
(bald-elf-finish/src/lib.rs:265). No script alone does not rule out --defsym.
Execute the empty arm of resolve_defsym_aliases, projecting return field 1. -/
def aliasIds (opts : Slice (String × String)) : Result (Vec GlobalId) := do
  match producerCode 0 with
  | some (.isEmpty d) =>
    let empty ← core.slice.Slice.is_empty opts
    if empty then
      match producerCode d with
      | some .emptyPair => ok (Vec.new _)
      | _ => fail .undef
    else fail .undef
  | _ => fail .undef

theorem empty_ids (opts : Slice (String × String)) (empty : opts.val = []) :
    aliasIds opts = ok (Vec.new _) := by
  simp [aliasIds,producerTest,producerResult,core.slice.Slice.is_empty,empty]

#print axioms empty_ids
end bald_script_gc_roots.DriverAliasState
