import LinkReferenceDynamicExitProofs
import LinkReferenceDynamicCompareScopeProofs

/-! A call within a provider must use the scope of the running PIE.
Looking up the provider as a new root can choose a different function. -/
namespace LinkHistoryDynamic.Relay
open LinkReference.Dynamic LinkReference.Dynamic.Compare Relr.Dynamic
open Relr.Elf (peek)

structure Frame where
  object : Dso
  sym : Relr.Dynamic.Symbol
  fn : Code.Function

def Frame.pc (f : Frame) := f.sym.addr - f.object.src.bias

variable {src : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source}

structure Present (g : Loaded src files) (f : Frame) : Prop where
  inside : f.object ∈ g.objects
  declared : ∃ i r, Code.Declared f.object f.sym i r f.fn.body.length ∧ r.value = f.pc
  identity : f.fn = Code.image f.sym f.fn.body
  text : ∀ calls, fetch f.object (g.after f.object calls).mem f.pc f.fn.body.length = .ok f.fn.body

def enter (g : Loaded src files) (o : Dso) (s : Relr.Dynamic.Symbol) (mem : o ∈ g.objects) :
    Except String {f : Frame // Present g f ∧ f.object = o ∧ f.sym = s} := do
  let ⟨fn,ok⟩ ← Code.locate [o] s
  return ⟨⟨o,s,fn⟩,by
    obtain ⟨obj,inside,i,r,decl,identity,body⟩ := ok
    have objEq := List.mem_singleton.mp inside
    subst obj
    have addr : r.value = s.addr-o.src.bias := by
      rw [decl.2.2.2.2.2.2.2.2.1,Nat.add_sub_cancel_left]
    refine ⟨⟨mem,⟨i,r,decl,addr⟩,identity,?_⟩,rfl,rfl⟩
    intro calls
    dsimp only [Frame.pc]
    rw [fetchObjectAfter g mem,← addr]
    exact body⟩

def readAt (g : Loaded src files) (o : Dso) (e : Binding) (calls : List Relr.Dynamic.Request) :=
  let st := g.after o calls
  if e.jump then (Lazy.invoke policy (scopeOf g.objects) o st e.request).1
  else some (peek 8 st.mem e.site)

structure Bound (g : Loaded src files) (o : Dso) (e : Binding) (f : Frame) : Prop where
  member : e.request ∈ o.rs
  selected : Selected (scopeOf g.objects) e.sym f.sym
  address : ∀ calls, readAt g o e calls = some f.sym.addr

private theorem read {g : Loaded src files} {o : Dso} {e : Binding} {v : Nat}
    (inside : o ∈ g.objects) (mem : e.request ∈ o.rs)
    (win : resolve (scopeOf g.objects) e.sym = some v) (small : v < 2^64)
    (history : List Relr.Dynamic.Request) : readAt g o e history = some v := by
  have valid := ((Lazy.group_sound g).2.2 o inside).2.2.2.2 history
  unfold readAt
  dsimp only
  split
  · rename_i yes
    rw [show e.request = ⟨e.site,.jump e.sym⟩ by simp [Binding.request,yes]] at mem ⊢
    have call := valid.2 _ _ mem
    have eq : resolveWith policy.dynamicWeak (scopeOf g.objects) e.sym = some v := win
    rw [eq,Option.map_some,Nat.mod_eq_of_lt small] at call
    exact call
  · rename_i no
    rw [show e.request = ⟨e.site,.glob e.sym⟩ by simp [Binding.request,no]] at mem
    obtain ⟨w,hw,word⟩ := valid.1.rows _ mem
    have eq := (resolve_iff _ _ _).mpr hw
    rw [win] at eq
    cases eq
    rw [Nat.mod_eq_of_lt small] at word
    exact congrArg some word

def imported (g : Loaded src files) (o : Dso) (inside : o ∈ g.objects) (e : Binding) :
    Except String {f : Frame // Present g f ∧ Bound g o e f} := do
  let scope := scopeOf g.objects
  match hit : search false scope e.sym with
  | none => throw "missing nested function definition"
  | some s =>
    if ok : e.request ∈ o.rs ∧ resolve scope e.sym = some s.addr then
      match found : g.objects.find? (·.dir.soname == s.owner) with
      | none => throw "missing nested function owner"
      | some owner =>
        let ⟨f,loaded,_,sym⟩ ← enter g owner s (List.mem_of_find?_eq_some found)
        return ⟨f,loaded,by
          subst s
          obtain ⟨_,_,decl,_⟩ := loaded.declared
          have small := decl.2.2.2.2.2.2.2.2.2
          exact ⟨ok.1,(selected_iff ..).mp hit,read inside ok.1 ok.2 (by omega)⟩⟩
    else throw "nested call does not resolve to a function"

end LinkHistoryDynamic.Relay
