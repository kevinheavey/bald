import LinkReferenceDynamicRuntimeInitializers

/-! For each symbolic callback in loader order, the two reopened
graphs select the same function and owner through their own hashes.
The dependency batch proof covers the installed address. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.Initializers
open Relr.Dynamic
open TlsUse.Dependencies

variable {x : TlsUse.Dependencies.Program} {a : Object}

def Resolved (g : Group x a) (s : Site) (k : Binding) :=
  let os := a::g.libs
  ∃ ref w, Runtime.atIndex s.image s.row.index = some ref ∧ w ∈ Runtime.entries os ∧
    SelectedWith false ((Runtime.entries os).map Runtime.Entry.sym) ref.sym w.sym ∧
    k = binding s ref w ∧ Placed g s w

private theorem resolved {g : Group x a} {s : Site} {p : Runtime.Entry × Runtime.Entry}
    (ok : selection (a::g.libs) s = some p) (put : Placed g s p.2) :
    Resolved g s (binding s p.1 p.2) := by
  cases row : Runtime.atIndex s.image s.row.index with
  | none => simp [selection,row] at ok
  | some ref =>
    cases hit : Runtime.choose false (Runtime.entries (a::g.libs)) ref.sym with
    | error _ => simp [selection,row,hit,Except.toOption] at ok
    | ok result =>
      cases result with
      | none => simp [selection,row,hit,Except.toOption] at ok
      | some w =>
        obtain ⟨hw,sel⟩ := Runtime.chosen hit
        have eq : (ref,w) = p := by simpa [selection,row,hit,Except.toOption] using ok
        subst p
        exact ⟨ref,w,row,hw,sel,rfl,put⟩

/-- Every lookup has a real cell in the relocation batch. A lazy
call can remain unresolved until the loader applies its direct plan. -/
theorem installed {g : Group x a} {s : Site} {k : Binding} (ok : Resolved g s k) :
    ∃ ref w, k = binding s ref w ∧
      ∃ c ∈ g.batches.flatten, c.site = s.image.src.bias+s.row.offset ∧
        (c.action = .data (Runtime.word w.sym.addr) ∨
          (s.row.kind = 7 ∧ c.action = .jump
            (s.image.src.bias+Relr.Elf.peek 8 (TlsCompare.initial s.image) s.row.offset)
            (some ⟨.direct w.sym.addr,0⟩))) ∧
        ∀ cs, g.batches.flatten ⊆ cs → Runtime.valid cs → ∀ mem calls,
          Relr.Store.read (Runtime.loaded mem cs calls) c.site c.size =
            Runtime.content (Runtime.relocated mem cs) calls c := by
  obtain ⟨ref,w,_,_,_,eq,_,_,_,_,_,c,hc,_,site,plan⟩ := ok
  exact ⟨ref,w,eq,c,hc,site,plan,fun _ sub safe mem calls => Runtime.effect safe mem calls _ (sub hc)⟩

/-- Each callback of one program has a callback at the same position of the other, with the same function. -/
theorem paired {x y : TlsUse.Dependencies.Program} {a b : Object} {l : Group x a} {r : Group y b} (same : Same l r) :
    (sites l).length = (sites r).length ∧
    ∀ (i : Nat) s, (sites l)[i]? = some s →
      ∃ t k, (sites r)[i]? = some t ∧ Resolved l s k ∧ Resolved r t k := by
  obtain ⟨length,paired⟩ := same
  refine ⟨length,?_⟩
  intro i s first
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp first
  have within : i < (sites r).length := length ▸ lt
  let t := (sites r)[i]
  have second : (sites r)[i]? = some t := List.getElem?_eq_getElem within
  have pair : (s,t) ∈ (sites l).zip (sites r) := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i,by simp [List.zip,List.getElem?_zipWith,first,second]⟩
  obtain ⟨u,hu,v,hv,eq,pl,pr⟩ := paired _ pair
  exact ⟨t,_,second,resolved hu pl,eq.symm ▸ resolved hv pr⟩

end LinkReference.Dynamic.RuntimeCompare.Application.Initializers
