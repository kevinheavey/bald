import LinkReferenceDynamicTlsRuntimeProofs

/-! Directly reading a DSO's own exported variable and accessing it
through a dynamic TLS relocation need not select the same storage.
A valid trace searches the earlier modules before this definition. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Dynamic (DynSym)
open Relr.Dynamic.Tls (Binding Module lookup exports)
open Relr.Dynamic.Runtime (Config)

variable {x : Image} {b : ByteArray} {c : Certificate x b}
  {cfg : Config} {d : DynSym}

theorem Public.declared (c : Certificate x b) (mem : d ∈ definitions c.obj) :
    Defined x b c.obj d := by
  have used : (definitions c.obj).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ := c.publicTls.2 used
  exact all d mem

private theorem unique (c : Certificate x b) {e : DynSym}
    (left : d ∈ Public.definitions c.obj) (right : e ∈ Public.definitions c.obj)
    (eq : e.name = d.name) : e = d := by
  obtain ⟨_,_,_,_,one,_⟩ := Public.declared c left
  obtain ⟨_,_,_,_,two,_⟩ := Public.declared c right
  rw [eq] at two
  exact Option.some.inj (two.symm.trans one)

private theorem append (xs ys : List Module) (n : Name) :
    lookup (xs ++ ys) n = (lookup xs n).orElse (fun _ => lookup ys n) := by
  simp [lookup,exports,List.find?_append]

private theorem singleton (c : Certificate x b) (mem : d ∈ Public.definitions c.obj)
    (own delta : Nat) :
    lookup [Public.self b c.obj own delta] d.name = some ⟨d.name,own,delta,d.value⟩ := by
  let m := Public.self b c.obj own delta
  cases h : lookup [m] d.name with
  | none =>
    have miss := List.find?_eq_none.mp h
    have entry : Binding.mk d.name own delta d.value ∈ exports [m] := by
      simpa [exports,m,Public.self] using (List.mem_map_of_mem
        (f := fun s : DynSym => Binding.mk s.name own delta s.value) mem)
    exact False.elim (by simpa using miss _ entry)
  | some w =>
    obtain ⟨name,_,q,member,s,hs,eq,id,off,value⟩ := Relr.Dynamic.Tls.selected h
    have same : q = m := List.mem_singleton.mp member
    subst q
    have := unique c mem hs eq
    subst s
    cases w
    simp only [m,Public.self] at name id off value
    simp [name,id,off,value]

/-- The first public match wins, including against the local definition.
Without a match in the preloaded scope, this DSO precedes its dependencies. -/
theorem Runtime.resolution (t : Trace c cfg) (mem : d ∈ Public.definitions c.obj) :
    lookup t.scope d.name =
      (lookup t.preload d.name).orElse (fun _ => some ⟨d.name,t.own,t.delta,d.value⟩) := by
  have live : (Public.self b c.obj t.own t.delta).defs.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)
  rw [t.ordered,modules]
  simp only [live,Bool.false_eq_true,ite_false,append,singleton c mem]
  cases lookup t.preload d.name <;> rfl

theorem Runtime.preempted (t : Trace c cfg) (mem : d ∈ Public.definitions c.obj)
    {w : Binding} (earlier : lookup t.preload d.name = some w) :
    lookup t.scope d.name = some w ∧ w.id ≠ t.own := by
  obtain ⟨m,hm,_,_,_,id,_⟩ := (Relr.Dynamic.Tls.selected earlier).2.2
  refine ⟨by rw [resolution t mem,earlier]; rfl,?_⟩
  intro e
  apply t.distinct
  rw [← e,← id]
  exact List.mem_map_of_mem hm

end LinkReference.Dynamic.TlsUse
