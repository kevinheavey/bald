import RuntimeGate

/-! Extracted assignments from the argument finalizer install the
accepted mode, names, threading and collection settings. Other fields
of the projected backend options are preserved. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link runtime
open Wasm.Kind Wasm.Kind.Link
namespace Wasm.Runtime

def installed (o : Options) (f : ThreadRequests) (q : Requests) (g : Option Bool)
    (s : Strip) (c p : Bool) (t : Overrides) : Options :=
  { o with
    module := ⟨mode q, (entry q).map .Borrowed, if active q g then .Collect p else .Disabled,
      t.merge.getD (!q.relocatable)⟩
    sections := sections s c
    threading := tmode f
    export_dynamic := t.dynamic.getD (q.shared && !q.relocatable)
    table := policyOf (tableFor q f) }

def prepared (q : Requests) (f : ThreadRequests) : Interfaces :=
  ⟨memoryFor q,tableFor q f,tmode f⟩

theorem initial : runtime_initial = ok (⟨none,none⟩,⟨false,false,false⟩) := by
  simp [runtime_initial,memory.Requests.Insts.CoreDefaultDefault.default,
    table.Requests.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default]

theorem configure (f : ThreadRequests) (q : Requests) (g : Option Bool)
    (s : Strip) (c : Bool) :
    runtime_link (prepared q f) g s c = ok (inputs f g s c) := by
  obtain ⟨x,y⟩ := f
  cases x <;> cases y <;>
    simp [runtime_link,prepared,tmode,inputs,LinkOptions.Insts.CoreDefaultDefault.default,
      Strip.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
      core.option.Option.Insts.CoreDefaultDefault.default,
      Threading.Insts.CoreCmpPartialEqThreading.eq,Threading.read_discriminant,Discriminant.read_discriminant]

theorem assign (o : Options) (q : Requests) (f : ThreadRequests) (g : Option Bool)
    (s : Strip) (c p : Bool) (t : Overrides) :
    runtime_install o (prepared q f)
      ⟨mode q,active q g,(entry q).map .Borrowed,sections s c,policyOf (tableFor q f)⟩ p t =
        ok (installed o f q g s c p t) := by
  have rel : (mode q).relocatable = ok q.relocatable := by
    cases r : q.relocatable <;> cases h : q.shared <;> cases d : q.pie <;>
      simp [mode,r,h,d,OutputKind.relocatable]
  have sh : (mode q).shared = ok q.shared := by
    cases r : q.relocatable <;> cases h : q.shared <;> cases d : q.pie <;>
      simp [mode,r,h,d,OutputKind.shared]
  have unwrap (v : Option Bool) (x : Bool) :
      core.option.Option.unwrap_or v x = v.getD x := by cases v <;> rfl
  cases a : active q g <;> cases b : q.shared <;>
    simp [runtime_install,installed,prepared,runtime.gc.GarbageCollection.new,
      Options.relocatable,Options.shared,rel,sh,a,b,unwrap,lift]

theorem collection (o : Options) (q : Requests) (f : ThreadRequests) (g : Option Bool)
    (s : Strip) (c p : Bool) (t : Overrides) :
    runtime_gc (installed o f q g s c p t) = ok (active q g, p && active q g) := by
  cases a : active q g <;> cases p <;>
    simp [runtime_gc,installed,a,runtime.gc.GarbageCollection.enabled,runtime.gc.GarbageCollection.reports]

#print axioms initial
#print axioms configure
#print axioms assign
#print axioms collection

end Wasm.Runtime
