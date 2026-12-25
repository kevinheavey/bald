import GlobalFlags
/-! A name for which `global_flags` says something: a program asks for it with a weak reference, and no input has it. -/
open Aeneas Aeneas.Std Result bald_reloc AllPaths
namespace GlobalFlags.Example

inductive World : Type
instance : Foreign World := by constructor <;> exact Unit

/-- Nothing that the flags don't read. -/
def rest : bald_resolve_types.Resolution (σ := World) := by
  repeat' first
  | exact alloc.vec.Vec.new _
  | exact none
  | exact false
  | exact 0#usize
  | exact ⟨[]⟩
  | exact ()
  | constructor!

/-- The rules for a PIE with libraries: the loader looks for such a name. -/
def policy : FlagPolicy (σ := World) := ⟨.from [] (by simp),rest,⟨33#u8,false,false⟩,false⟩

/-- The name `x` with one weak reference. -/
def wanted : bald_resolve_types.Global :=
  ⟨(.from [120#u8] (by simp; scalar_tac) : Slice Std.U8),0#u32,.WeakUndef,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

end Example
open Example

/-- **The assumptions of `global_flags` hold together.** The loader looks for the name, and nothing of this link defines it. -/
theorem flags_hold : ∃ f, global_flags_of policy (0#u32,wanted) false = ok f ∧ Says policy.files policy.resolution policy.weak 0#u32 wanted false f ∧ has f 1#u8 ∧ has f 32#u8 := by
  have weak : wanted.strong_ref = ok none := rfl
  have run : global_flags_of policy (0#u32,wanted) false = ok 33#u8 := by
    simp only [wanted] at weak
    simp [weak,global_flags_of,definition_flags,wanted,undefined_weak_flags,policy,bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq,Discriminant.read_discriminant,bald_resolve_types.LostCopy.read_discriminant,
      bald_resolve_types.Global.impl.visibility]
  exact ⟨_,run,global_flags policy 0#u32 wanted false (by simp [policy,rest]) (by simp [policy,rest]) (.inr (.inl rfl)) _ run,by decide,by decide⟩

#print axioms flags_hold
end GlobalFlags
