import LinkResolverRead

/-! Re-evaluate an actual global definition. Command-line assignments
use the explicit script value from the static plan. Weak undefined
names cannot redirect on x86-64. Common storage is installed before
the worker and is read without recomputing its address. -/
open Aeneas Aeneas.Std Result GlobalEffects Relr.Extracted.Reader
open LinkObjects LinkLayout LinkPlan LinkResolve LinkReference.Batch
open Direct.bald_resolve_types
namespace LinkReference.Resolver
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def plain (mode : GlobalValue.Mode) (k : GlobalEffects.Kind) : Call :=
  let q : Tests := { kind := k, answer := fun t => t == .variant "_630" }
  { request := q, nested := q, fast := match mode with
    | .general => none
    | .fast _ => some (fun _ => false) }

def common (mode : GlobalValue.Mode) (old size : Std.U64) :=
  read (plain mode .common) old size (fun _ => fail .panic)

def script (mode : GlobalValue.Mode) (old : Std.U64) (l : Layout) (d : Defn) :=
  read (plain mode .linker) old (scalar d.size) fun
    | .linker => store (scalar (target l d)) (scalar d.size)
    | _ => fail .panic

def zero (mode : GlobalValue.Mode) (k : GlobalEffects.Kind) (old : Std.U64) :=
  read (plain mode k) old 0#u64 (fun _ => fail .panic)

def physical (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (key : Binding.Bytes) (index : Std.Usize) (old : Std.U64) (emit : Bool) (id : Eager.InputId) :
    Result Pair :=
  match Eager.locate r j id with
  | none => fail .panic
  | some x => do
    let entry ← Binding.rowAt x.bytes x.obj x.index
    match entry with
    | none => fail .panic
    | some (s,_) => lookup mode (Native.mapFor j l) l x s key index old emit

def run (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (word : Binding.Bytes) (index : Std.Usize) (old : Std.U64) (emit : Bool) : Definition → Result Pair
  | .Section id => physical mode r j l word index old emit id
  | .Common size _ => common mode old size
  | .WeakUndef => zero mode .weak old
  | .LinkerDefined =>
    match LinkResolve.lookup j.source.input (key (spellingOf word)) with
    | some d => script mode old l d
    | none => fail .panic
  | .Absolute value size _ _ =>
    read (plain mode .absolute) old size fun
      | .absolute => store value size
      | _ => fail .panic
  | .DiscardedCommon _ => zero mode .discarded old
  | .DeferredUndef => zero mode .deferred old
  | .Dynamic .. => fail .panic

theorem common_read (mode : GlobalValue.Mode) (old size : Std.U64) : common mode old size = ok (old,size) := by
  have tag : (plain mode .common).resolve = ⟨.ok,.previous⟩ := by cases mode <;> rfl
  rw [common,read,tag]
  simp [_root_.Slots.bald_input_types.SymbolValue.impl.resolved_value]

theorem script_read (mode : GlobalValue.Mode) (old : Std.U64) (l : Layout) (d : Defn) :
    script mode old l d = ok (scalar (target l d),scalar d.size) := by
  have tag : (plain mode .linker).resolve = ⟨.ok,.linker⟩ := by cases mode <;> rfl
  rw [script,read,tag]
  exact store_ok _ _

variable (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (word : Binding.Bytes) (index : Std.Usize) (old : Std.U64) (emit : Bool)

theorem weak_read :
    run mode r j l word index old emit .WeakUndef = ok (0#u64,0#u64) := by
  have tag : (plain mode .weak).resolve = ⟨.ok,.zero⟩ := by cases mode <;> rfl
  rw [run,zero,read,tag]
  simp [_root_.Slots.bald_input_types.SymbolValue.impl.ZERO]

theorem absolute_read (value size : Std.U64) (kind : Std.U8) (versionName : Bool) :
    run mode r j l word index old emit (.Absolute value size kind versionName) = ok (value,size) := by
  have tag : (plain mode .absolute).resolve = ⟨.ok,.absolute⟩ := by cases mode <;> rfl
  rw [run,read,tag]
  exact store_ok _ _

theorem deferred_read :
    run mode r j l word index old emit .DeferredUndef = ok (0#u64,0#u64) := by
  have tag : (plain mode .deferred).resolve = ⟨.ok,.zero⟩ := by cases mode <;> rfl
  rw [run,zero,read,tag]
  simp [_root_.Slots.bald_input_types.SymbolValue.impl.ZERO]

theorem discarded_read (size : Std.U64) :
    run mode r j l word index old emit (.DiscardedCommon size) = ok (0#u64,0#u64) := by
  have tag : (plain mode .discarded).resolve = ⟨.ok,.zero⟩ := by cases mode <;> rfl
  rw [run,zero,read,tag]
  simp [_root_.Slots.bald_input_types.SymbolValue.impl.ZERO]

end LinkReference.Resolver
