import UndefinedNames
import BaldDriver

/-! The strong default-visible arm of the translated undefined binder.
The caller has already ruled out linker-owned definitions. -/
open Aeneas Aeneas.Std Result bald_resolve_bind_undefined
open NameBytes (bytes)
namespace DriverProductionDeferred
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Resolver (spelling : Slice Std.U8) : Prop :=
  bytes spelling = LinkReserved.ascii "__tls_get_addr" ∨
  bytes spelling = LinkReserved.ascii "___tls_get_addr"

private theorem compareArray (s : Slice Std.U8) {k} (a : Array Std.U8 k) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a =
      ok (bytes s == a.val.map (·.val)) := by
  have eq : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s (Array.to_slice a) =
      core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a := by
    have same : (Array.to_slice a).val = a.val := by simp
    unfold core.slice.cmp.PartialEqSlice.eq core.array.equality.SliceArray.eq
    simp only [Slice.length,same]
    split
    · congr 1
      funext x
      have : x.1.val = x.2.val ↔ x.1 = x.2 := ⟨UScalar.eq_of_val_eq,fun h => by rw [h]⟩
      simp [this]
    · rfl
  rw [← eq,core.slice.cmp.PartialEqSlice.eq_u8]
  simp [bytes]

variable {rules : bind.Rules} {spelling : Slice Std.U8}

theorem resolver (h : Resolver spelling) : bind.is_tls_resolver rules spelling = ok true := by
  rcases h with h | h <;>
    simp only [bind.is_tls_resolver,compareArray,h,bind_ok] <;> rfl

/-- Warn alone still defers in the binder. The later LLD layout pass
can change this result, whereas waivers bypass it here. -/
theorem warning (lld : rules.symbols.ld_lld = true) (exe : rules.shared = false)
    (warn : rules.undef_action = .Warn) (policy : rules.unresolved = .Default)
    (h : Resolver spelling) : bind.relaxes_away rules spelling = ok true := by
  simp [bind.relaxes_away,bind.waives_undefined,lld,exe,warn,policy,resolver (rules := rules) h]

theorem waived (lld : rules.symbols.ld_lld = true) (report : rules.undef_action = .ReportOnly)
    (text : Slice Std.U8) : bind.relaxes_away rules text = ok false := by
  simp [bind.relaxes_away,bind.waives_undefined,lld,report]

variable {σ S : Type} [Foreign σ] [Calls σ] {inst : bind.Surroundings (σ := σ) S}
  {g : bald_resolve_types.Global (σ := σ)} {s t : S} {at_ : Std.Usize}

/-- The exact returned global, classification and state. GNU's deferral
test itself does not inspect the undefined action. -/
theorem bindGNU (id : bald_input_types.GlobalId) (out : bald_resolve_shard_state.UndefinedClassification)
    (gnu : rules.symbols.ld_lld = false) (exe : rules.shared = false)
    (visible : g.visibility = 0#u8) {ref} (strong : g.strong_ref = ok (some ref))
    (text : bald_resolve_types.Global.impl.name g = ok spelling) (h : Resolver spelling)
    (missing : inst.provided s at_ g = ok (none,t)) :
    bind.import inst rules s at_ id g out = ok ({g with «def» := .DeferredUndef},out,t) := by
  have defer_ : bind.relaxes_away rules spelling = ok true := by
    simp [bind.relaxes_away,bind.waives_undefined,gnu,exe,resolver (rules := rules) h]
  simp only [bind.import,strong,visible,missing,core.option.Option.is_none,Option.isNone_some,
    text,defer_,bind_ok,uncurry,ite_true,ite_false,Bool.false_eq_true]

variable {τ : Type} [bald_output_apply_types.Foreign τ]

/-- What the stage hands to assignment for this file and symbol. -/
def Bound (prog : BaldStage.Program τ) (file sym : Nat) : Prop :=
  ∃ winner, prog.binding.of prog.files file sym = some winner ∧ winner.def = .DeferredUndef

/-- Project the binder's return to the real file map. The correspondence
with the global retained by the stage is external. It compares the tag
of the returned value, without prescribing which tag that is. -/
theorem boundGNU {prog : BaldStage.Program τ} {file sym : Nat}
    {id : bald_input_types.GlobalId} {out out' : bald_resolve_shard_state.UndefinedClassification}
    (gnu : rules.symbols.ld_lld = false) (exe : rules.shared = false)
    (visible : g.visibility = 0#u8) {ref} (strong : g.strong_ref = ok (some ref))
    (text : bald_resolve_types.Global.impl.name g = ok spelling) (h : Resolver spelling)
    (missing : inst.provided s at_ g = ok (none,t))
    {result t'} (ran : bind.import inst rules s at_ id g out = ok (result,out',t'))
    {winner} (stored : prog.binding.of prog.files file sym = some winner)
    (tag : winner.def = .DeferredUndef ↔ result.def = .DeferredUndef) :
    Bound prog file sym := by
  have actual := bindGNU id out gnu exe visible strong text h missing
  rw [actual] at ran
  have eq := congrArg Prod.fst (Result.ok_injective ran)
  exact ⟨winner,stored,tag.mpr (by rw [← show _ = result from eq])⟩

#print axioms boundGNU
#print axioms resolver
#print axioms warning
#print axioms waived
#print axioms bindGNU
end DriverProductionDeferred
