import LinkReferenceDynamicCompareCodeProofs

/-! Compare sized, exported function definitions of two independently
placed DSOs, including functions no current caller uses. Ignore the
order of symbol rows and allow different load biases. -/
namespace LinkHistoryDynamic
open LinkReference.Dynamic LinkReference.Dynamic.Compare Relr.Dynamic

def definitions (o : Dso) : List Relr.Dynamic.Symbol :=
  o.symbols.indexed.filterMap fun (i,s) =>
    if publicRow s && o.raw[i]?.any (fun r => r.info%16 == 2) then some s else none

variable {j k : Job} {b d : ByteArray}

def readExport (g : Group j b) (s : Relr.Dynamic.Symbol) : Except String Code.Function := do
  return (← Code.locate g.objects s).val

def exports (g : Group j b) := (definitions g.main).mapM (readExport g)

def Loaded (g : Group j b) (s : Relr.Dynamic.Symbol) (f : Code.Function) :=
  ∃ o ∈ g.objects, ∃ i r, Code.Declared o s i r f.body.length ∧
    f = Code.image s f.body ∧ ∀ calls,
      fetch o (g.after o calls).mem r.value f.body.length = .ok f.body

private theorem loaded {g : Group j b} {s : Relr.Dynamic.Symbol} {f : Code.Function}
    (ok : readExport g s = .ok f) : Loaded g s f := by
  obtain ⟨result,_,h⟩ := Dir.bound ok
  cases h
  obtain ⟨o,mem,i,r,decl,eq,code⟩ := result.property
  refine ⟨o,mem,i,r,decl,eq,?_⟩
  intro calls
  rw [fetchObjectAfter g mem]
  exact code

def Includes (g : Group j b) (h : Group k d) :=
  ∀ s ∈ definitions g.main, ∃ f, Loaded g s f ∧ ∃ t ∈ definitions h.main, Loaded h t f

private theorem includes {g : Group j b} {h : Group k d} {xs ys : List Code.Function}
    (left : exports g = .ok xs) (right : exports h = .ok ys) (perm : xs.Perm ys) :
    Includes g h := by
  intro s mem
  obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨f,hf,read⟩ := (Dir.mapped left).2 _ _ row
  have found : f ∈ ys := perm.mem_iff.mp (List.mem_iff_getElem?.mpr ⟨i,hf⟩)
  obtain ⟨n,value⟩ := List.mem_iff_getElem?.mp found
  have idx : n < (definitions h.main).length := by
    rw [← (Dir.mapped right).1]
    exact List.getElem?_eq_some_iff.mp value |>.choose
  obtain ⟨y,atY,ok⟩ := (Dir.mapped right).2 n _ (List.getElem?_eq_getElem idx)
  rw [value] at atY
  cases atY
  exact ⟨f,loaded read,_,List.getElem_mem idx,loaded ok⟩

structure ExportAgreement (g : Group j b) (h : Group k d) where
  left : List Code.Function
  right : List Code.Function
  nonempty : left ≠ []
  source : exports g = .ok left
  destination : exports h = .ok right
  same : left.Perm right

theorem ExportAgreement.bodies {g : Group j b} {h : Group k d} (a : ExportAgreement g h) :
    Includes g h ∧ Includes h g :=
  ⟨includes a.source a.destination a.same,includes a.destination a.source a.same.symm⟩

def compareExports (g : Group j b) (h : Group k d) : Except String (ExportAgreement g h) := do
  match l : exports g, r : exports h with
  | .error e,_ | _,.error e => throw e
  | .ok xs,.ok ys =>
    if used : xs ≠ [] then
      if same : xs.Perm ys then return ⟨xs,ys,used,l,r,same⟩
      throw "exported function bodies differ"
    throw "expected exported functions"

end LinkHistoryDynamic
