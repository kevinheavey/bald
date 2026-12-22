import LinkReferenceDynamicRuntimeScope

/-! The installed callback words in a reopened dependency. This uses
the actual application scope and assigned load bias. TLS writes,
optional hooks and lazy calls can share any valid schedule with it. -/
namespace LinkReference.Dynamic.TlsUse.Dependencies
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Record word)
open TlsCrt (Target)

variable {x : TlsUse.Image} {root o : Object} {p n i : Nat}

theorem hooks (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x) :
    ∃ rs, Runtime.records o = .ok rs ∧ TlsCrt.Valid o rs := by
  obtain ⟨rs,found,h⟩ := g.callbacks o member tls
  cases eq : Runtime.records o with
  | error _ => simp [eq,Except.toOption] at found
  | ok rows =>
    simp [eq,Except.toOption] at found
    exact ⟨rs,congrArg Except.ok found,h⟩

theorem direct (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x)
    (tag : o.dir.ts.lookup 12 = some p ∨ o.dir.ts.lookup 13 = some p) :
    Target o p ∧ o.src.bias+p < 2^64 := by
  obtain ⟨_,_,_,_,_,init,fini,_⟩ := hooks g member tls
  have code : Target o p := tag.elim (fun ha => init p ha) (fun ha => fini p ha)
  refine ⟨code,?_⟩
  have fits := code.1
  simp only [Provider.executable,Bool.and_eq_true,decide_eq_true_eq,Nat.max_self] at fits
  omega

private theorem constant (cfg : Runtime.Config) (os : List Object) (o : Object) (q a : Nat) :
    Runtime.lowerCell cfg os [] o ⟨q,8,0,a,false⟩ =
      .ok ⟨o.src.bias+q,.data (word (o.src.bias+a))⟩ := by
  simp [Runtime.lowerCell,Relr.Dynamic.Runtime.lower,Runtime.recipe,need,Runtime.Recipe.action,Ifunc.Plan.value,
    Runtime.word,bind,Except.bind,pure,Except.pure]

private theorem relative (g : Graph x root) {rs : List Record} (rows : Runtime.records o = .ok rs)
    {q a : Nat} (row : Record.mk q 8 0 a false ∈ rs) {cs : List Runtime.Cell}
    (compiled : batch x root g.libs o = .ok cs) :
    Runtime.Cell.mk (o.src.bias+q) (.data (word (o.src.bias+a))) ∈ cs := by
  let r := Record.mk q 8 0 a false
  have app : appRow x root o r = true := by
    simp [appRow,r,Record.padding,delegated]
  unfold batch at compiled
  obtain ⟨_,_,compiled⟩ := LinkObjects.bind_read compiled
  obtain ⟨_,decoded,compiled⟩ := LinkObjects.bind_read compiled
  rw [rows] at decoded
  cases decoded
  obtain ⟨out,hout,compiled⟩ := LinkObjects.bind_read compiled
  obtain ⟨_,_,compiled⟩ := LinkObjects.bind_read compiled
  cases compiled
  obtain ⟨c,hc,cell⟩ := LinkObjects.read_all hout r (List.mem_filter.mpr ⟨row,app⟩)
  rw [show r = Record.mk q 8 0 a false from rfl,constant] at cell
  exact (Except.ok.inj cell).symm ▸ hc

theorem callback (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x)
    (tags : TlsCrt.Published o p n) (index : i < n/8) :
    ∃ a, Target o a ∧ o.src.bias+a < 2^64 ∧
      ∀ cs, batch x root g.libs o = .ok cs →
      ∀ all, cs ⊆ all → Runtime.valid all → ∀ mem calls,
        Relr.Store.read (Runtime.loaded mem all calls) (o.src.bias+(p+8*i)) 8 = word (o.src.bias+a) := by
  obtain ⟨rs,rows,_,_,_,_,_,init,fini,_⟩ := hooks g member tls
  have array : TlsCrt.Table o rs p n := by
    rcases tags with ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [TlsCrt.ArrayAt,a,b] using init
    · simpa only [TlsCrt.ArrayAt,a,b] using fini
  obtain ⟨r,mem,eq,code⟩ := array.2.2.2.2.2 i (List.mem_range.mpr index)
  have row := eq ▸ mem
  refine ⟨r.addend,code,?_,?_⟩
  · have fits := code.1
    simp only [Provider.executable,Bool.and_eq_true,decide_eq_true_eq,Nat.max_self] at fits
    omega
  · intro cs compiled all sub safe mem calls
    have effect := Runtime.effect safe mem calls _ (sub (relative g rows row compiled))
    simpa only [Runtime.Cell.size,Runtime.width,Runtime.content] using effect

/-- The actual dependency batch already provides the callback words.
Any larger valid schedule (for example one with TLS and system writes
interleaved) preserves them too. -/
def Installed (o : Object) (p i : Nat) (cs : List Runtime.Cell) :=
  ∃ a, Target o a ∧ o.src.bias+a < 2^64 ∧ Runtime.valid cs ∧
    ∀ all, cs ⊆ all → Runtime.valid all → ∀ mem calls,
      Relr.Store.read (Runtime.loaded mem all calls) (o.src.bias+(p+8*i)) 8 = word (o.src.bias+a)

private theorem installed (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x)
    (tags : TlsCrt.Published o p n) (index : i < n/8)
    {os : List Object} {batches : List (List Runtime.Cell)} (used : o ∈ os)
    (compiled : os.mapM (batch x root g.libs) = .ok batches) (safe : Runtime.valid batches.flatten) :
    Installed o p i batches.flatten := by
  obtain ⟨cs,mem,lowered⟩ := LinkObjects.read_all compiled o used
  obtain ⟨a,code,bound,effect⟩ := callback g member tls tags index
  refine ⟨a,code,bound,safe,fun all sub => effect cs lowered all ?_⟩
  exact fun _ h => sub (List.mem_flatten.mpr ⟨cs,mem,h⟩)

theorem startup (s : Scope x root) (member : o ∈ s.libs) (tls : o.dir.soname ∈ names x)
    (tags : TlsCrt.Published o p n) (index : i < n/8) :
    Installed o p i s.batches.flatten :=
  installed s.toGraph member tls tags index (List.mem_cons_of_mem root member) s.lowered s.safe

theorem compared (s : RuntimeCompare.Application.Group x root)
    (member : o ∈ s.libs) (tls : o.dir.soname ∈ names x)
    (tags : TlsCrt.Published o p n) (index : i < n/8) :
    Installed o p i s.batches.flatten :=
  installed s.toGraph member tls tags index member s.lowered s.safe

theorem optional (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x)
    {d : DynSym} (row : o.raw[i]? = some d) (nonzero : i ≠ 0)
    (hook : TlsCrt.hook o i d = true) :
    delegated x o i = true ∧ ∃ rs, Runtime.records o = .ok rs ∧
      ∃ r ∈ rs, r = Record.mk r.offset 6 i 0 false := by
  obtain ⟨rs,rows,_,_,_,_,_,_,_,_,slots⟩ := hooks g member tls
  refine ⟨?_,rs,rows,slots (i,d) (List.mk_mem_indexed_iff_getElem?.mpr row) hook⟩
  simp [delegated,row,hook,tls,nonzero]

end LinkReference.Dynamic.TlsUse.Dependencies
