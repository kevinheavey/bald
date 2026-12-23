import LinkTarget

/-! Non-preemptible global names are looked up first in the changed
objects and then in the retained executable. The latter can supply
visibility even when the former supplies the address and size. -/
open Aeneas Aeneas.Std Result
open bald_elf_replace_resolve
namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem visibility (s : Sym) : bald_elf_replace_elf.Symbol.impl.visibility s = ok (vis s) := rfl

def pinnedTarget (s : Sym) (p : Pinned) (old : Option Sym) : Target :=
  { defined s p.address p.size with
    function := p.function
    gnu_hidden := p.visibility.any hidden || old.any (fun g => hidden (vis g))
    gnu_localized := old.any (fun g => decide (bindOf g = 0#u8)) }

def imageTarget (s g : Sym) : Target :=
  { defined s g.value g.size with
    absolute := decide (g.shndx = 65521#u32)
    function := decide (tag g = 2#u8)
    gnu_hidden := hidden (vis g)
    gnu_localized := decide (bindOf g = 0#u8) }

private theorem old_hidden (q : Query) (old : Option Sym) :
    core.option.Option.is_some_and
      (Bindings.target.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared5SymbolBool
        q.changed q.globals q.imports q.callback) old () = ok (old.any (fun g => hidden (vis g))) := by
  cases old with
  | none => rfl
  | some s =>
    simp only [core.option.Option.is_some_and,
      Bindings.target.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared5SymbolBool.call_once,
      visibility,bind_ok,Option.any,hidden]
    generalize vis s = b
    split <;> simp_all

private theorem old_local (q : Query) (old : Option Sym) :
    core.option.Option.is_some_and
      (Bindings.target.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared5SymbolBool
        q.changed q.globals q.imports q.callback) old () =
      ok (old.any (fun g => decide (bindOf g = 0#u8))) := by
  cases old with
  | none => rfl
  | some s =>
    simp only [core.option.Option.is_some_and,
      Bindings.target.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared5SymbolBool.call_once,
      binding,bind_ok,bald_elf_types.STB_LOCAL,Option.any]

theorem pinned {q : Query} {s : Sym} {p : Pinned} {prior : Option Sym} (sym : External s)
    (preempt : q.imports.preemptible q.context.imports q.key = ok none)
    (own : q.changed.named q.context.changed q.key = ok (some p))
    (image : q.globals.named q.context.globals q.key = ok prior) :
    q.run s = ok (.Ok (pinnedTarget s p prior)) := by
  enter_lookup sym preempt
  simp only [own,bind_ok,image,old_hidden q,old_local q,define q,pinnedTarget]
  cases h : p.visibility with
  | none => simp
  | some v =>
    simp only [Option.any,hidden]
    split <;> simp_all

def Within (q : Query) : Prop :=
  bounds.data_bound q.key = ok false ∨
  (bounds.data_bound q.key = ok true ∧ q.callback.call q.escape () = ok false)

theorem retained {q : Query} {s g : Sym} (sym : External s)
    (preempt : q.imports.preemptible q.context.imports q.key = ok none)
    (own : q.changed.named q.context.changed q.key = ok none)
    (image : q.globals.named q.context.globals q.key = ok (some g))
    (within : Within q) (normal : tag g ≠ 10#u8) :
    q.run s = ok (.Ok (imageTarget s g)) := by
  enter_lookup sym preempt
  simp only [own,bind_ok,image,define q,kind,ite_eq_right normal,bald_elf_types.STT_FUNC,
    visibility,binding,imageTarget,hidden]
  rcases within with h | ⟨h,escape⟩
  · rw [h,bind_ok,ite_eq_right (by decide)]
    generalize vis g = v
    split <;> simp_all
  · rw [h,bind_ok,ite_eq_left rfl,escape,bind_ok,ite_eq_right (by decide)]
    generalize vis g = v
    split <;> simp_all

end LinkReference.Binding
