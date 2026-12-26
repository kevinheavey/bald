import DriverDomainOpen
import DriverStages

/-! Two direct arguments naming one file. Editing on the same snapshot
returns the same object, but a strict owner must identify an occurrence. -/
namespace LinkReference.Equivalence.DriverAliasPair
open CoreLink DriverDomainOpen DriverGnuDomain
open SystemLink (ObjectFile Input Claim)
open SystemLink.Stages.Chosen (numbered numbered_snoc)

theorem identities (p : String) : numbered [p,p] = [(p,0),(p,1)] := by
  rw [show [p,p] = [p] ++ [p] from rfl, numbered_snoc,
    show [p] = [] ++ [p] from rfl, numbered_snoc]
  simp [show numbered [] = [] from rfl]

variable {disk : Files} {r : System.Reader} {p : String} {f : ObjectFile}

theorem directPair (direct : Direct disk p) (x y : ScriptSource.Flags) :
    ∀ q ∈ ([(p,x),(p,y)] : List Entry).map Prod.fst, Direct disk q := by
  simp [direct]

/-- There is just one edit to justify, even with different occurrence flags. -/
theorem opened (full : Full r) (direct : Direct disk p) (x y : ScriptSource.Flags)
    (edited : edit disk r p = .ok f) :
    (System.openInputs r (arguments [(p,x),(p,y)]) : Snapshot _).run disk =
      .ok [.object f,.object f] ∧
    f.path = p ∧ disk.read p = some f.bytes ∧ regular f.bytes = true ∧
    numbered ([f,f].map (·.path)) = [(p,0),(p,1)] := by
  have ok : (System.openInputs r (arguments [(p,x),(p,y)]) : Snapshot _).run disk =
      .ok [.object f,.object f] := by
    rw [openInputs r (directPair direct x y)]
    change (List.mapM (edit disk r) [p,p]).map _ = _
    simp only [List.mapM_cons,edited]
    rfl
  obtain ⟨_,_,_,_,atIndex⟩ := positions full (directPair direct x y) ok
  obtain ⟨g,hg,path,read,reg,_⟩ := atIndex 0 (by simp)
  have same : f = g := Input.object.inj (Option.some.inj hg)
  subst g
  have name : f.path = p := path
  exact ⟨ok,name,read,reg,by simpa only [List.map_cons,List.map_nil,name] using identities p⟩

/-- The permissive run witnesses both retained offers even when the
symbol index, path, bytes and drop sets agree. -/
theorem twice {c : SystemLink.Choosing} {n : String} {i : Nat}
    (files : c.files.toList = [f,f]) (drops : c.dropped.toList = [{},{}])
    (strong : (⟨n,i,.regular false⟩ : Offer Claim) ∈ (f.summary {}).offers) :
    c.Twice := by
  refine ⟨n,0,1,i,i,f,f,{},{},.inl (by decide),?_,?_,?_,?_,strong,strong⟩
  · rw [← Array.getElem?_toList,files]; rfl
  · rw [← Array.getElem?_toList,drops]; rfl
  · rw [← Array.getElem?_toList,files]; rfl
  · rw [← Array.getElem?_toList,drops]; rfl

/-- For regular objects with no dropped sections, a successful strict
binding must give every strong definition its own file and symbol. -/
def Owns (fs : List ObjectFile) (owner : String → Option ((String × Nat) × Nat)) : Prop :=
  ∀ (j : Nat) (obj : ObjectFile), fs[j]? = some obj → ∀ u, (numbered (fs.map (·.path)))[j]? = some u →
    ∀ n i, (⟨n,i,.regular false⟩ : Offer Claim) ∈ (obj.summary {}).offers →
      owner n = some (u,i)

theorem noOwner {n : String} {i : Nat}
    (strong : (⟨n,i,.regular false⟩ : Offer Claim) ∈ (f.summary {}).offers)
    (owner) : ¬ Owns [f,f] owner := by
  intro owns
  have ids : numbered ([f,f].map (·.path)) = [(f.path,0),(f.path,1)] := identities _
  have a := owns 0 f rfl (f.path,0) (by rw [ids]; rfl) n i strong
  have b := owns 1 f rfl (f.path,1) (by rw [ids]; rfl) n i strong
  cases a.symm.trans b

/-- Raw handles can differ. Only their path and payload need agree.
Use the driver's actual parse traversal to recover both object rows. -/
theorem parsedPair {t : Between} (c : LinkRoutes.Calls t.types) {args : List String}
    (payload : t.types.Raw → String × ByteArray) (observe : t.types.Object → ObjectFile)
    (selects : ∀ rs, LinkRoutes.Ideal.raw c disk args = some rs →
      rs.map payload = [(f.path,f.bytes),(f.path,f.bytes)])
    (parses : ∀ u obj, payload u = (f.path,f.bytes) → c.parse u = some obj → observe obj = f)
    (us) (ok : LinkRoutes.Ideal.objects c disk args = some us) :
    us.map observe = [f,f] := by
  unfold LinkRoutes.Ideal.objects at ok
  cases h : LinkRoutes.Ideal.raw c disk args with
  | none => rw [h] at ok; cases ok
  | some rs =>
    rw [h] at ok
    have shape := selects rs h
    rcases rs with _ | ⟨u,_ | ⟨v,_ | ⟨w,ws⟩⟩⟩ <;> simp at shape
    change [u,v].mapM c.parse = some us at ok
    rw [List.mapM_cons,List.mapM_cons] at ok
    cases hu : c.parse u <;> rw [hu] at ok
    · cases ok
    cases hv : c.parse v <;> rw [hv] at ok
    · cases ok
    cases ok
    simp only [List.map_cons,List.reverse_nil,List.map_nil,parses _ _ shape.1 hu,parses _ _ shape.2 hv]

/-- Transfer to the driver with separate object and binding observations.
Neither stage is assumed to succeed. -/
theorem drivenRefused {t : Between} (c : LinkRoutes.Calls t.types) {args : List String}
    (observe : t.types.Object → ObjectFile) (owner : t.Binding → String → Option ((String × Nat) × Nat))
    {n : String} {i : Nat}
    (strong : (⟨n,i,.regular false⟩ : Offer Claim) ∈ (f.summary {}).offers)
    (payload : t.types.Raw → String × ByteArray)
    (selects : ∀ rs, LinkRoutes.Ideal.raw c disk args = some rs →
      rs.map payload = [(f.path,f.bytes),(f.path,f.bytes)])
    (parses : ∀ u obj, payload u = (f.path,f.bytes) → c.parse u = some obj → observe obj = f)
    (binds : ∀ us b, LinkRoutes.Ideal.objects c disk args = some us →
      LinkRoutes.Ideal.binding c disk args = some b → Owns (us.map observe) (owner b)) :
    (driven c).link disk args = none := by
  rw [driven_link]
  apply LinkRoutes.link_none_inputs
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro prog ok
  obtain ⟨_,parsed,bound,_⟩ := LinkRoutes.known ok
  have h := binds _ _ parsed bound
  rw [parsedPair c payload observe selects parses _ parsed] at h
  exact noOwner strong _ h

#print axioms opened
#print axioms twice
#print axioms drivenRefused
end LinkReference.Equivalence.DriverAliasPair
