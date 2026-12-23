import LinkReferenceDynamicCompareScope

/-! Each comparison row comes from an actual relocation site in a
reachable DSO. After any binding history a slot read or a PLT invocation
returns that layout's selected address, with the recorded addend. -/
namespace LinkReference.Dynamic.Compare.Scope
open Relr.Dynamic

def Chosen (scope : List Relr.Dynamic.Symbol) (s : Relr.Dynamic.Symbol)
    (provider : Option Key) (v : Nat) :=
  ((s.bindLocal = true ∨ s.visibility ≠ 0) ∧ s.defined = true ∧
    provider = some (key s) ∧ v = s.addr) ∨
  (s.bindLocal = false ∧ s.visibility = 0 ∧
    ((∃ w ∈ scope, Selected scope s w ∧ provider = some (key w) ∧ v = w.addr) ∨
      (s.weak = true ∧ provider = none ∧ v = 0 ∧ ∀ w, ¬ Selected scope s w)))

theorem chosen {scope : List Relr.Dynamic.Symbol} {s : Relr.Dynamic.Symbol} {v : Nat}
    (res : Resolved scope s v) : Chosen scope s (winner scope s) v := by
  rcases res with ⟨localUse,defn,_,value⟩ | ⟨globalUse,vis,selected⟩
  · exact .inl ⟨localUse,defn,by simp [winner,localUse],value⟩
  refine .inr ⟨globalUse,vis,?_⟩
  rcases selected with ⟨w,hit,value⟩ | ⟨weak,zero,missing⟩
  · exact .inl ⟨w,(selected_visible _ _ _ hit).1,hit,
      by simp [winner,globalUse,vis,(selected_iff ..).mpr hit],value⟩
  have miss : search false scope s = none := by
    cases h : search false scope s with
    | none => rfl
    | some w => exact False.elim (missing w ((selected_iff ..).mp h))
  exact .inr ⟨weak,by simp [winner,globalUse,vis,miss],zero,missing⟩

variable {src dst : Source} {files others : List Source} {g : Loaded src files} {h : Loaded dst others}
  {r : Request} {o : Dso} {s : Relr.Dynamic.Symbol}

def read (g : Loaded src files) (o : Dso) (r : Request) (calls : List Request) : Option Nat :=
  let state := g.after o calls
  match r.expr with
  | .jump _ => (Lazy.invoke policy (scopeOf g.objects) o state r).1
  | _ => some (Relr.Elf.peek 8 state.mem r.site)

def Binds (g : Loaded src files) (o : Dso) (r : Request) (x : Outcome) :=
  ∃ s v, r.expr.ref = some s ∧ x.requester = o.dir.soname ∧ x.reference = key s ∧
    x.addend = adjustment r.expr ∧ Chosen (scopeOf g.objects) s x.provider v ∧
    ∀ calls, read g o r calls = some ((v+x.addend.getD 0) % 2^64)

private theorem resolves (ready : g.objects.all (bindNow g.objects)) (inside : o ∈ g.objects)
    (site : r ∈ o.rs) (sym : r.expr.ref = some s) :
    ∃ v, Resolved (scopeOf g.objects) s v := by
  have ok := List.all_eq_true.mp ready o inside
  have value := ((apply_sound ok o.src.bias (List.Perm.refl _)).1 r site).2
  obtain ⟨p,e⟩ := r
  cases e <;> cases sym <;> obtain ⟨v,win,_⟩ := value <;> exact ⟨v,win⟩

theorem bound (ready : g.objects.all (bindNow g.objects)) (inside : o ∈ g.objects)
    (site : r ∈ o.rs) (sym : r.expr.ref = some s) :
    Binds g o r (outcome (scopeOf g.objects) o r s) := by
  obtain ⟨v,res⟩ := resolves ready inside site sym
  have win := (resolve_iff ..).mpr res
  refine ⟨s,v,sym,rfl,rfl,rfl,chosen res,?_⟩
  intro calls
  have valid := ((Lazy.group_sound g).2.2 o inside).2.2.2.2 calls
  have word := valid.1.rows _ site
  obtain ⟨p,e⟩ := r
  cases e with
  | relr | relative => contradiction
  | jump t =>
    cases sym
    have invoke := valid.2 p s site
    have target : resolveWith policy.dynamicWeak (scopeOf g.objects) s = some v := win
    rw [target] at invoke
    exact invoke
  | glob t | absolute t =>
    cases sym
    obtain ⟨u,hu,eq⟩ := word
    have same := (resolve_iff ..).mpr hu
    rw [win] at same
    cases same
    exact congrArg some eq

def Covers (g : Loaded src files) (h : Loaded dst others) :=
  ∀ o ∈ g.objects, ∀ r ∈ o.rs, ∀ s, r.expr.ref = some s →
    ∃ x, Binds g o r x ∧ ∃ p ∈ h.objects, ∃ q ∈ p.rs, Binds h p q x

private theorem covers (left : g.objects.all (bindNow g.objects))
    (right : h.objects.all (bindNow h.objects))
    (incl : ∀ x ∈ rows g.objects, x ∈ rows h.objects) : Covers g h := by
  intro o inside r site s sym
  let x := outcome (scopeOf g.objects) o r s
  have mem : x ∈ rows g.objects :=
    List.mem_flatMap.mpr ⟨o,inside,List.mem_filterMap.mpr ⟨r,site,by rw [sym]; rfl⟩⟩
  obtain ⟨p,hp,entry⟩ := List.mem_flatMap.mp (incl x mem)
  obtain ⟨q,hq,result⟩ := List.mem_filterMap.mp entry
  obtain ⟨t,ht,eq⟩ := Option.map_eq_some_iff.mp result
  exact ⟨x,bound left inside site sym,p,hp,q,hq,eq ▸ bound right hp hq ht⟩

/-- Equality is bidirectional on actual sites, allowing duplicate
lookups to share a word in the other layout. Each direction ranges
over all objects, including transitive dependencies. -/
theorem Twin.equivalent (a : Twin g h) : Covers g h ∧ Covers h g :=
  ⟨covers a.ready.1 a.ready.2 a.same.1,covers a.ready.2 a.ready.1 a.same.2⟩

theorem equivalent {j : Job} {b : ByteArray} {libs : List InputFile} (a : Agreement j b libs) :
    Covers a.left a.right ∧ Covers a.right a.left :=
  Twin.equivalent ⟨a.ready,a.same⟩

end LinkReference.Dynamic.Compare.Scope
