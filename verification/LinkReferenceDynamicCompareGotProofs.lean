import LinkReferenceDynamicAgreement
import LinkReferenceDynamicCompareGot

namespace LinkReference.Dynamic.Compare
open Relr.Dynamic Relr.Elf

variable {b : ByteArray} {op : Operand} {v : Nat}

/-- In a lazy stub the word might still point back into the resolver.
In a GOT load (including a short stub), the word itself is the value. -/
def Binding.readAt {src : Source} {files : List Source} (g : Loaded src files) (o : Dso) (history : List Request) (e : Binding) : Option Nat :=
  let st := g.after o history
  if e.jump then
    (Lazy.invoke policy (scopeOf g.objects) o st e.request).1
  else some (peek 8 st.mem e.site)

theorem readObjectAfter {src : Source} {files : List Source} {g : Loaded src files} {o : Dso} {e : Binding} (inside : o ∈ g.objects)
    (mem : e.request ∈ o.rs)
    (win : resolve (scopeOf g.objects) e.sym = some v) (history : List Request) :
    e.readAt g o history = some (v % 2^64) := by
  have valid := ((Lazy.group_sound g).2.2 o inside).2.2.2.2 history
  unfold Binding.readAt
  dsimp only
  split
  · rename_i yes
    rw [show e.request = ⟨e.site,.jump e.sym⟩ by simp [Binding.request,yes]] at mem ⊢
    have call := valid.2 _ _ mem
    have eq : resolveWith policy.dynamicWeak (scopeOf g.objects) e.sym = some v := win
    rw [eq] at call
    exact call
  · rename_i no
    rw [show e.request = ⟨e.site,.glob e.sym⟩ by simp [Binding.request,no]] at mem
    obtain ⟨w,hw,word⟩ := valid.1.rows _ mem
    have eq := (resolve_iff _ _ _).mpr hw
    rw [win] at eq
    cases eq
    exact congrArg some word

end LinkReference.Dynamic.Compare
