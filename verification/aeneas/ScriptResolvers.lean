import IndirectRows

/-! Which address the row of a linker's or script's indirect function has, for x86-64: without a PLT entry as its address it is the resolver's,
from the table that layout made for the PLT entries. `alias_owner` is about aliases in LLD's mode, and without its check a symbol has none. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives bound)
open bald_output_dyn_entry
open bald_input_types (GlobalId)
open bald_resolve_types (Global)
open bald_layout_types (DynStringOffset)
open DynamicRows (Plain number value)
open IndirectRows (canonical)
namespace ScriptResolvers
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The PLT entry of an indirect function. -/
def slot (r : Records (σ := σ)) (gidx : GlobalId) :=
  std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_got_key.GotTarget) bald_got_key.GotTarget.Insts.CoreCmpEq
    r.layout.synthetic.iplt.slots (.Global gidx)

/-- A program of LLD at a fixed address keeps the PLT entry as the address. -/
def fixed (r : Records (σ := σ)) : Prop := r.dynamic.lld = true ∧ r.layout.dynamic.shared = false ∧ r.layout.image.pie = false

/-- The resolver of a symbol that the linker or a script defines: it has one exactly if layout gave it a PLT entry that is not its address. -/
structure Script (r : Records (σ := σ)) (gidx : GlobalId) (g : Global) (s : Option Std.U64) : Prop where
  given : ∀ a, s = some a → g.def = .LinkerDefined ∧ ¬ fixed r ∧ canonical r gidx = ok false ∧
    ∃ n i, slot r gidx = ok (some n) ∧ bald_iplt_table.IpltSlotId.index n = ok i ∧ r.layout.synthetic.iplt_resolvers.val[i.val]? = some a
  complete : g.def = .LinkerDefined → ¬ fixed r → canonical r gidx = ok false →
    ∀ n i, slot r gidx = ok (some n) → bald_iplt_table.IpltSlotId.index n = ok i → s = r.layout.synthetic.iplt_resolvers.val[i.val]?

theorem script_is (r : Records (σ := σ)) (gidx : GlobalId) (g : Global) (x86 : r.layout.target.arch = .X86_64) :
    Gives (Records.script_resolver r gidx g none) (Script r gidx g) := by
  have family : bald_elf_types.Arch.is_x86_family r.layout.target.arch = ok true := by
    rw [x86]; simp [bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64]
  -- Without a PLT entry as the address and with an entry in the table, the resolver is what the table has.
  have look : ∀ {called : Result Bool}, Gives called (· = true) → ¬ fixed r → g.def = .LinkerDefined →
      Gives (do
        let called ← called
        if called then
          let b ← core.option.Option.unwrap_or_else Records.script_resolver.closure.Insts.CoreOpsFunctionFnOnceTupleBool none (r.layout.synthetic.iplt,gidx)
          if b then
            let gt ← bald_got_key.GotTarget.global gidx
            let o ← std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_got_key.GotTarget) bald_got_key.GotTarget.Insts.CoreCmpEq
              r.layout.synthetic.iplt.slots gt
            let cf ← core.option.Try.branch o
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let s := alloc.vec.Vec.deref r.layout.synthetic.iplt_resolvers
              let i ← bald_iplt_table.IpltSlotId.index val
              let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) s i
              core.option.Option.copied core.marker.CopyU64 o1
            | core.ops.control_flow.ControlFlow.Break residual => core.option.FromResidual.from_residual Std.U64 residual
          else ok none
        else ok none) fun s => Script r gidx g s := by
    intro called yes moves def_
    refine Gives.step fun c c_ => ?_
    rw [yes c c_]
    simp only [ite_true,core.option.Option.unwrap_or_else,Records.script_resolver.closure.Insts.CoreOpsFunctionFnOnceTupleBool,
      Records.script_resolver.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once,uncurry,bald_got_key.GotTarget.global,bind_ok,bind_tc_ok]
    refine Gives.step fun b b_ => ?_
    obtain ⟨own,own_,b_⟩ := bound b_
    change canonical r gidx = ok own at own_
    cases own with
    | true =>
      obtain rfl : b = false := by simpa using b_.symm
      exact Gives.ret ⟨fun _ no => (nomatch no),fun _ _ no => by rw [own_] at no; simp at no⟩
    | false =>
      obtain rfl : b = true := by simpa using b_.symm
      simp only [ite_true]
      refine Gives.step fun o o_ => ?_
      change slot r gidx = ok o at o_
      cases o with
      | none =>
        simp only [core.option.Try.branch,bind_ok,bind_tc_ok,core.option.FromResidual.from_residual]
        exact Gives.ret ⟨fun _ no => (nomatch no),fun _ _ _ n i no => by rw [o_] at no; simp at no⟩
      | some n =>
        simp only [core.option.Try.branch,bind_ok,bind_tc_ok]
        refine Gives.step fun i i_ => Gives.step fun o1 got_ => ?_
        obtain rfl : r.layout.synthetic.iplt_resolvers.val[i.val]? = o1 := by
          have := got_
          simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,
            show (alloc.vec.Vec.deref r.layout.synthetic.iplt_resolvers).val = r.layout.synthetic.iplt_resolvers.val from Slice.from_val _ _] using got_
        refine Gives.imp (p := fun s => s = r.layout.synthetic.iplt_resolvers.val[i.val]?) ?_ fun s eq => ?_
        · unfold core.option.Option.copied
          cases r.layout.synthetic.iplt_resolvers.val[i.val]? <;> exact Gives.ret rfl
        · subst eq
          refine ⟨fun a is => ⟨def_,moves,own_,n,i,o_,i_,is⟩,fun _ _ _ n' i' a b => ?_⟩
          rw [o_] at a
          obtain rfl : n = n' := by simpa using a
          rw [i_] at b
          obtain rfl : i = i' := by simpa using b
          rfl
  have none_ : ¬ (g.def = .LinkerDefined ∧ ¬ fixed r) → Gives (ok none) fun s => Script r gidx g s :=
    fun no => Gives.ret ⟨fun _ no => (nomatch no),fun a b => absurd ⟨a,b⟩ no⟩
  have called : ∀ {rest : Result Bool}, Gives (do
      let b ← bald_elf_types.Arch.is_x86_family r.layout.target.arch
      if b then ok true else rest) (· = true) := by
    intro rest
    simp only [family,bind_ok,bind_tc_ok,ite_true]
    exact Gives.ret rfl
  have called' : ∀ {rest : Result Bool}, Gives (do
      let gt ← bald_got_key.GotTarget.global gidx
      let word ← std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket bald_got_key.GotTarget) bald_got_key.GotTarget.Insts.CoreCmpEq
        r.layout.synthetic.iplt.resolver_words gt
      if word then ok true else (do
        let b ← bald_elf_types.Arch.is_x86_family r.layout.target.arch
        if b then ok true else rest)) (· = true) := by
    intro rest
    refine Gives.step fun _ _ => Gives.step fun b _ => ?_
    split
    · exact Gives.ret rfl
    · exact called
  unfold Records.script_resolver
  by_cases def_ : g.def = .LinkerDefined
  · rw [def_]
    simp only [bind_ok,bind_tc_ok,ite_true,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false]
    by_cases lld : r.dynamic.lld = true
    · by_cases shared : r.layout.dynamic.shared = true
      · simp only [lld,shared,ite_true]
        exact look called' (by simp [fixed,shared]) def_
      · by_cases pie : r.layout.image.pie = true
        · simp only [lld,shared,pie,ite_true,ite_false]
          exact look called' (by simp [fixed,pie]) def_
        · simp only [lld,shared,pie,ite_true,ite_false]
          exact none_ fun h => h.2 ⟨lld,by simpa using shared,by simpa using pie⟩
    · simp only [lld,ite_false]
      exact look called' (by simp [fixed,lld]) def_
  · refine Gives.step fun b b_ => ?_
    obtain rfl : b = false := by
      cases h : g.def <;> rw [h] at b_ <;> first | exact absurd h def_ | simpa using b_.symm
    simp only [Bool.false_eq_true,ite_false]
    exact none_ fun h => def_ h.1

/-- Without LLD's aliases, `resolvers` gives no alias, and the script's resolver as above. -/
theorem resolvers_is (r : Records (σ := σ)) (gidx : GlobalId) (g : Global) (x86 : r.layout.target.arch = .X86_64) (gnu : r.inspect_ifunc_aliases = false) :
    Gives (Records.resolvers r gidx g) fun both => both.1 = none ∧ Script r gidx g both.2 := by
  unfold Records.resolvers Records.alias_owner
  simp only [gnu,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.map]
  exact Gives.step fun s ran => Gives.ret ⟨rfl,script_is r gidx g x86 s ran⟩

#print axioms script_is
#print axioms resolvers_is

end ScriptResolvers
