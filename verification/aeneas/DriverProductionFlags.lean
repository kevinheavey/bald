import GlobalFlags

/-! First GNU fixed-address x86-64 scan, with no DSOs or PIE loader.
In bald-layout-dyn-scan::scan_prepare, Binding::may_preempt_any requires
shared output and tls_binding requires a loader. Hence GlobalSet::default,
loader_weak = 0, imports_ignored_strong = false and waived::mark disabled.
The weak TLS switch still depends on dynamic_undefined_weak.

In bald-reloc/src/lib.rs, global_flags_of adds GF_INTERPOSABLE for
preemptible exports. definition_flags sets it for Dynamic, and
undefined_weak_flags can return the loader byte. The other arms can set
other bits even for a swept section or a linker-defined name.

The catalog starts at global_flags_of. We supply the policy record and
the ordered traversal of build_global_flags here. The calls on each row,
including the index conversion and membership test, are translated. -/
open Aeneas Aeneas.Std Result bald_reloc AllPaths
namespace LinkReference.Equivalence.DriverProductionFlags
open bald_input_types (GlobalId)
open bald_resolve_types (Global Resolution)

variable {ρ : Type} [Foreign ρ]

def policy (files : Slice bald_input_types.ObjectFile) (r : Resolution (σ := ρ))
    (publishWeak : Bool) : FlagPolicy (σ := ρ) :=
  ⟨files,r,⟨0#u8,false,!publishWeak⟩,true⟩

/-- Without preemption or loader weak flags, only DSO definitions interpose. This is
independent of the contents and order of both script assignment tables. -/
theorem classify (p : FlagPolicy (σ := ρ)) (weak : p.weak.loader_weak = 0#u8)
    (id : GlobalId) (g : Global) :
    Every (global_flags_of p (id,g) false)
      (fun f => f &&& 1#u8 = 0#u8 ↔ ¬ GlobalFlags.Library g) := by
  unfold global_flags_of definition_flags GlobalFlags.Library
  simp only [GlobalFlags.interposable,GlobalFlags.relaxable,GlobalFlags.base,
    GlobalFlags.dynamic,bind_ok,uncurry,Bool.false_eq_true,ite_false]
  cases g.def
  case Section =>
    simp only [section_flags,GlobalFlags.relaxable,GlobalFlags.base,GlobalFlags.ifunc,
      bind_ok,ite_true]
    refine Every.step fun _ _ => Every.step fun _ _ => Every.either (fun _ => ?_) fun _ => ?_
    · exact Every.value (by decide)
    refine Every.step fun _ _ => Every.step fun _ _ => Every.step fun _ _ =>
      Every.step fun _ _ => Every.step fun _ _ => Every.step fun mv hm => ?_
    split at hm <;> rw [ok.injEq] at hm <;> subst mv <;>
      simp only [lift,bind_ok] <;> every_path <;> decide
  case LinkerDefined =>
    simp only [linker_defined_flags,GlobalFlags.relaxable,GlobalFlags.base,GlobalFlags.ifunc,
      lift,bind_ok,Bool.false_eq_true,ite_false]
    every_path <;> decide
  case Absolute =>
    simp only [constant_flags,GlobalFlags.relaxable,GlobalFlags.base]
    every_path <;> decide
  case WeakUndef =>
    simp only [undefined_weak_flags,weak,GlobalFlags.weak]
    every_path <;> decide
  all_goals (every_path; decide)

/-- GlobalSet::default is Sparse(FxHashSet::default()). The catalog
includes the lookup via symbolic_word_gidx, with the Aeneas HashSet model. -/
def emptyExports : bald_layout_types.GlobalSet := .Sparse ⟨[]⟩

theorem lookup (id : GlobalId) :
    bald_layout_types.GlobalSet.contains emptyExports id = ok false := by
  simp [emptyExports,bald_layout_types.GlobalSet.contains,
    std.collections.hash.set.HashSet.contains,std.collections.hash.set.search]

/-- Indexed map in either branch of build_global_flags. Both collect
all entries in order, including unreferenced and swept globals. -/
def collect (p : FlagPolicy (σ := ρ)) (n : Nat) : List Global → Result (List Std.U8)
  | [] => ok []
  | g :: gs => do
    if h : n < 2^UScalarTy.Usize.numBits then
      let id ← GlobalId.from_usize_unchecked (Std.Usize.ofNatCore n h)
      let preempt ← bald_layout_types.GlobalSet.contains emptyExports id
      let f ← global_flags_of p (id,g) preempt
      let fs ← collect p (n+1) gs
      ok (f :: fs)
    else fail .panic

/-- A successful traversal preserves the slot count. Interposition is
disabled exactly when the whole table is free of DSO definitions. -/
theorem collected (p : FlagPolicy (σ := ρ)) (weak : p.weak.loader_weak = 0#u8)
    (n : Nat) (gs : List Global) :
    Every (collect p n gs) fun fs => fs.length = gs.length ∧
      ((∀ f ∈ fs, f &&& 1#u8 = 0#u8) ↔ ∀ g ∈ gs, ¬ GlobalFlags.Library g) := by
  induction gs generalizing n with
  | nil => exact Every.value (by simp)
  | cons g gs ih =>
    rw [collect]
    split
    · refine Every.step fun id _ => ?_
      simp only [lookup,bind_ok]
      refine Every.step fun f hf => Every.step fun fs hs => Every.value ?_
      obtain ⟨len,iff⟩ := ih (n+1) fs hs
      simp only [List.length_cons,len,List.forall_mem_cons,iff,classify p weak id g f hf,
        and_self]
    · intro _ h
      simp at h

#print axioms classify
#print axioms lookup
#print axioms collected
end LinkReference.Equivalence.DriverProductionFlags
