import LinkReferenceDynamicTlsScope

/-! The installed callback words in a reopened dependency. This uses
the actual application scope and assigned load bias. TLS writes,
optional hooks and lazy calls can share any valid schedule with it. -/
namespace LinkReference.Dynamic.TlsUse.Dependencies
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Record word)
open TlsCrt (Target)

variable {x : Program} {root o : Object} {p n i : Nat}

theorem hooks (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x) :
    ∃ rs, Runtime.records o = .ok rs ∧ TlsCrt.Valid o rs (callbackBound x root g.libs o) := by
  obtain ⟨rs,found,h⟩ := g.callbacks o member tls
  cases eq : Runtime.records o with
  | error _ => simp [eq,Except.toOption] at found
  | ok rows =>
    simp [eq,Except.toOption] at found
    exact ⟨rs,congrArg Except.ok found,h⟩

private theorem targetBound {d : Object} {a : Nat} (code : Target d a) : d.src.bias+a < 2^64 := by
  have fits := code.1
  simp only [Provider.executable,Bool.and_eq_true,decide_eq_true_eq,Nat.max_self] at fits
  omega

theorem direct (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x)
    (tag : o.dir.ts.lookup 12 = some p ∨ o.dir.ts.lookup 13 = some p) :
    Target o p ∧ o.src.bias+p < 2^64 := by
  obtain ⟨_,_,_,_,_,init,fini,_⟩ := hooks g member tls
  have code : Target o p := tag.elim (fun ha => init p ha) (fun ha => fini p ha)
  exact ⟨code,targetBound code⟩

private theorem constant (cfg : Runtime.Config) (os : List Object) (o : Object) (q a : Nat) :
    Runtime.lowerCell cfg os [] o ⟨q,8,0,a,false⟩ =
      .ok ⟨o.src.bias+q,.data (word (o.src.bias+a))⟩ := by
  simp [Runtime.lowerCell,Relr.Dynamic.Runtime.lower,Runtime.recipe,need,Runtime.Recipe.action,Ifunc.Plan.value,
    Runtime.word,bind,Except.bind,pure,Except.pure]

private theorem lowered (g : Graph x root) {rs : List Record} (rows : Runtime.records o = .ok rs)
    {r : Record} (row : r ∈ rs) (app : appRow x root o r = true)
    {cs : List Runtime.Cell} (compiled : batch x root g.libs o = .ok cs)
    {v : Runtime.Cell} (valid : (Runtime.lowerCell (Extended.config fun _ _ => 0)
      (root::g.libs) [] o r).toOption = some v) : v ∈ cs := by
  unfold batch at compiled
  obtain ⟨_,_,compiled⟩ := LinkObjects.bind_read compiled
  obtain ⟨_,decoded,compiled⟩ := LinkObjects.bind_read compiled
  rw [rows] at decoded
  cases decoded
  obtain ⟨out,hout,compiled⟩ := LinkObjects.bind_read compiled
  obtain ⟨_,_,compiled⟩ := LinkObjects.bind_read compiled
  cases compiled
  obtain ⟨c,hc,cell⟩ := LinkObjects.read_all hout r (List.mem_filter.mpr ⟨row,app⟩)
  rw [cell] at valid
  exact (Option.some.inj valid) ▸ hc

/-- A relative pointer stays within its defining image. A symbolic
pointer can instead name a definition in an earlier dependency. -/
def Origin (os : List Object) (o : Object) (q : Nat) (d : Object) (a : Nat) :=
  ∃ rs, Runtime.records o = .ok rs ∧
    ((d = o ∧ Record.mk q 8 0 a false ∈ rs) ∨
     ∃ j ref w, Record.mk q 1 j 0 false ∈ rs ∧ Runtime.atIndex o j = some ref ∧
       w ∈ Runtime.entries os ∧
       SelectedWith false ((Runtime.entries os).map Runtime.Entry.sym) ref.sym w.sym ∧
       w.raw.info % 16 = 2 ∧ w.sym.owner = d.dir.soname ∧ w.raw.value = a ∧
       w.sym.addr = d.src.bias+a)

theorem callback (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x)
    (tags : TlsCrt.Published o p n) (index : i < n/8) :
    ∃ d ∈ root::g.libs, ∃ a, Target d a ∧ d.src.bias+a < 2^64 ∧
      Origin (root::g.libs) o (p+8*i) d a ∧
      ∀ cs, batch x root g.libs o = .ok cs →
      ∀ all, cs ⊆ all → Runtime.valid all → ∀ mem calls,
        Relr.Store.read (Runtime.loaded mem all calls) (o.src.bias+(p+8*i)) 8 = word (d.src.bias+a) := by
  obtain ⟨rs,rows,_,_,_,_,_,init,fini,_⟩ := hooks g member tls
  have array : TlsCrt.Table o rs p n (callbackBound x root g.libs o) := by
    rcases tags with ⟨a,b⟩ | ⟨a,b⟩
    · simpa only [TlsCrt.ArrayAt,a,b] using init
    · simpa only [TlsCrt.ArrayAt,a,b] using fini
  obtain ⟨r,hr,slot⟩ := array.2.2.2.2.2 i (List.mem_range.mpr index)
  have effect (v : Nat) (app : appRow x root o r = true)
      (value : (Runtime.lowerCell (Extended.config fun _ _ => 0) (root::g.libs) [] o r).toOption =
        some ⟨o.src.bias+(p+8*i),.data (word v)⟩)
      (cs) (compiled : batch x root g.libs o = .ok cs) (all) (sub : cs ⊆ all)
      (safe : Runtime.valid all) (mem calls) :
      Relr.Store.read (Runtime.loaded mem all calls) (o.src.bias+(p+8*i)) 8 = word v := by
    simpa only [Runtime.Cell.size,Runtime.width,Runtime.content] using
      Runtime.effect safe mem calls _ (sub (lowered g rows hr app compiled value))
  rcases slot with ⟨eq,code⟩ | ⟨eq,_,_,ok⟩
  · refine ⟨o,List.mem_cons_of_mem root member,r.addend,code,targetBound code,
      ⟨rs,rows,Or.inl ⟨rfl,eq ▸ hr⟩⟩,effect _ ?_ ?_⟩
    · rw [eq]
      simp [appRow,Record.padding,delegated]
    · rw [eq,constant]
      rfl
  · have found : Callback x root g.libs o r := of_decide_eq_true ok
    obtain ⟨app,ref,atRef,_,_,w,win,ty,_,_,⟨d,hd,owner,addr,code⟩,cell⟩ := found
    have lookup : Runtime.choose false (Runtime.entries (root::g.libs)) ref.sym = .ok (some w) := by
      cases h : Runtime.choose false (Runtime.entries (root::g.libs)) ref.sym with
      | error _ => simp [h,Except.toOption] at win
      | ok hit =>
        cases hit <;> simp [h,Except.toOption] at win
        exact congrArg Except.ok (congrArg some win)
    obtain ⟨hw,sel⟩ := Runtime.chosen lookup
    refine ⟨d,hd,w.raw.value,code,targetBound code,
      ⟨rs,rows,Or.inr ⟨r.index,ref,w,eq ▸ hr,atRef,hw,sel,ty,owner,rfl,addr⟩⟩,effect _ app ?_⟩
    have off : r.offset = p+8*i := congrArg Record.offset eq
    rwa [addr,off] at cell

/-- The actual dependency batch already provides the callback words.
Any larger valid schedule (for example one with TLS and system writes
interleaved) preserves them too. -/
def Installed (os : List Object) (o : Object) (p i : Nat) (cs : List Runtime.Cell) :=
  ∃ d ∈ os, ∃ a, Target d a ∧ d.src.bias+a < 2^64 ∧
    Origin os o (p+8*i) d a ∧ Runtime.valid cs ∧
    ∀ all, cs ⊆ all → Runtime.valid all → ∀ mem calls,
      Relr.Store.read (Runtime.loaded mem all calls) (o.src.bias+(p+8*i)) 8 = word (d.src.bias+a)

theorem installed (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x)
    (tags : TlsCrt.Published o p n) (index : i < n/8)
    {os : List Object} {batches : List (List Runtime.Cell)} (used : o ∈ os)
    (compiled : os.mapM (batch x root g.libs) = .ok batches) (safe : Runtime.valid batches.flatten) :
    Installed (root::g.libs) o p i batches.flatten := by
  obtain ⟨cs,mem,lowered⟩ := LinkObjects.read_all compiled o used
  obtain ⟨d,hd,a,code,bound,origin,effect⟩ := callback g member tls tags index
  refine ⟨d,hd,a,code,bound,origin,safe,fun all sub => effect cs lowered all ?_⟩
  exact fun _ h => sub (List.mem_flatten.mpr ⟨cs,mem,h⟩)

theorem startup (s : Scope x root) (member : o ∈ s.libs) (tls : o.dir.soname ∈ names x)
    (tags : TlsCrt.Published o p n) (index : i < n/8) :
    Installed (root::s.libs) o p i s.batches.flatten :=
  installed s.toGraph member tls tags index (List.mem_cons_of_mem root member) s.lowered s.safe

/-- The same for a comparison, which lowers the libraries alone. -/
theorem compared (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x)
    (tags : TlsCrt.Published o p n) (index : i < n/8) {batches : List (List Runtime.Cell)}
    (lowered : g.libs.mapM (batch x root g.libs) = .ok batches) (safe : Runtime.valid batches.flatten) :
    Installed (root::g.libs) o p i batches.flatten :=
  installed g member tls tags index member lowered safe

/-- Any explicit or packed relative relocation in a compared library
uses its own assigned bias. This also covers a particular private
array entry selected by a comparison, even when the order of the
physical records differs from the order of the calls. -/
theorem relativeCell (g : Graph x root) {os : List Object} {batches : List (List Runtime.Cell)} (member : o ∈ os)
    (compiled : os.mapM (batch x root g.libs) = .ok batches)
    {rs : List Record} (rows : Runtime.records o = .ok rs) {q a : Nat}
    (row : Record.mk q 8 0 a false ∈ rs)
    (all : List Runtime.Cell) (sub : batches.flatten ⊆ all) (safe : Runtime.valid all)
    (mem calls) :
    Relr.Store.read (Runtime.loaded mem all calls) (o.src.bias+q) 8 = word (o.src.bias+a) := by
  obtain ⟨cs,used,compiled⟩ := LinkObjects.read_all compiled o member
  let v : Runtime.Cell := ⟨o.src.bias+q,.data (word (o.src.bias+a))⟩
  have cell : v ∈ cs := by
    refine lowered g rows row ?_ compiled ?_
    · simp [appRow,Record.padding,delegated]
    · rw [constant]
      rfl
  simpa only [v,Runtime.Cell.size,Runtime.width,Runtime.content] using
    Runtime.effect safe mem calls v (sub (List.mem_flatten.mpr ⟨cs,used,cell⟩))

theorem optional (g : Graph x root) (member : o ∈ g.libs) (tls : o.dir.soname ∈ names x)
    {d : DynSym} (row : o.raw[i]? = some d) (nonzero : i ≠ 0)
    (hook : TlsCrt.hook o i d = true) :
    delegated x o i = true ∧ ∃ rs, Runtime.records o = .ok rs ∧
      ∃ r ∈ rs, r = Record.mk r.offset 6 i 0 false := by
  obtain ⟨rs,rows,_,_,_,_,_,_,_,_,slots⟩ := hooks g member tls
  refine ⟨?_,rs,rows,slots (i,d) (List.mk_mem_indexed_iff_getElem?.mpr row) hook⟩
  simp [delegated,row,hook,tls,nonzero]

end LinkReference.Dynamic.TlsUse.Dependencies
