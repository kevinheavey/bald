import LinkHistoryPlanned
import LinkHistoryLookupProofs

/-! What holds of a project after any sequence of accepted and rejected links. -/
namespace LinkHistoryClients.Planned
open LinkDelta.Planned SystemLink SystemLink.Compare
open LinkObjects (bind_read)
open LinkHistoryDynamic (keyOf)

/-- These are the files under those numbers. -/
def Supplies (fs : Files) (ks : List Nat) (bs : List ByteArray) :=
  bs.length = ks.length ∧ ∀ (i : Nat) k, ks[i]? = some k → ∃ b, bs[i]? = some b ∧ fs k = some b

def Uses (c : Client) (fs : Files) (i : Inputs) :=
  Supplies fs c.direct i.direct ∧ Supplies fs c.runtime i.runtime

private theorem supplies {c : Client} {fs : Files} {ks : List Nat} {bs : List ByteArray}
    (subset : ∀ k ∈ ks, k ∈ c.keys)
    (read : ks.mapM (readLibraryAt (c.scope fs)) = .ok bs) : Supplies fs ks bs := by
  obtain ⟨len,each⟩ := Relr.Dynamic.Dir.mapped read
  refine ⟨len,?_⟩
  intro i k index
  obtain ⟨b,pos,h⟩ := each _ _ index
  have used := subset k (List.mem_of_getElem? index)
  refine ⟨b,pos,?_⟩
  simp only [readLibraryAt,Recipe.scope,used,↓reduceIte] at h
  cases file : fs k <;> rw [file] at h <;> cases h
  rfl

theorem uses {c : Client} {fs : Files} {i : Inputs}
    (read : inputs c (c.scope fs) = .ok i) : Uses c fs i := by
  unfold inputs at read
  obtain ⟨_,direct,read⟩ := bind_read read
  obtain ⟨_,extra,read⟩ := bind_read read
  cases read
  exact ⟨supplies (fun _ h => List.mem_append_left _ h) direct,
    supplies (fun _ h => List.mem_append_right _ h) extra⟩

/-- A link that only sees the shared objects of its recipe is the link that sees all files. -/
theorem linked_alike {c : Client} {fs : Files} {k : Link} (ok : c.job.link (c.scope fs) = .ok k) : c.job.link fs = .ok k := by
  refine c.job.reads.steady (fun path known => ?_) ok
  unfold Source.disk at known ⊢
  dsimp only at known ⊢
  cases key : keyOf path with
  | error => simp
  | ok i =>
    simp only [key,Recipe.scope] at known ⊢
    split at known
    · rename_i listed
      simp [known,listed]
    · contradiction

/-- An installed output `c`: our file `a` and the other linker's `b`, with the libraries that are in each tree now. -/
structure Live (s : Directory Source) (c : Client) where
  a : ByteArray
  b : ByteArray
  l : Inputs
  r : Inputs
  k : Link
  first : s.files.reference c.dst = some a
  second : s.files.native c.dst = some b
  left : Uses c s.files.reference l
  right : Uses c s.files.native r
  planned : c.job.link (c.scope s.files.reference) = .ok k
  linked : k.fresh = .ok a
  checked : Checked k.image c.job l r a b

variable {s t : Directory Source} {c : Client}

theorem live (ok : Consistent policy s) (member : c ∈ s.live) : Nonempty (Live s c) := by
  obtain ⟨a,b,first,second,linked,compared⟩ := current ok member
  simp only [policy] at compared
  obtain ⟨l,left,h⟩ := bind_read compared
  obtain ⟨r,right,h⟩ := bind_read h
  obtain ⟨k,planned,h⟩ := bind_read h
  obtain ⟨checked,_,_⟩ := bind_read h
  refine ⟨a,b,l,r,k,first,second,uses left,uses right,planned,?_,checked⟩
  change (c.job.link (c.scope s.files.reference)).bind Link.fresh = .ok a at linked
  rw [planned] at linked
  exact linked

/-- Links of other outputs leave both files of `c` alone, even links of its own libraries. What the comparison says
of `c` then holds for the new libraries. -/
theorem incumbent (ok : Consistent policy s) (member : c ∈ s.live)
    {xs : List (Change Source)} (untouched : ∀ e ∈ xs, c.dst ≠ e.recipe.dst) :
    let t := run policy true s xs
    t = run policy false s xs ∧ ∃ view : Live t c, s.files.reference c.dst = some view.a ∧
      s.files.native c.dst = some view.b := by
  obtain ⟨remains,l,r,_⟩ := survives ok member untouched
  obtain ⟨view⟩ := live (history ok xs).1 remains
  exact ⟨(history ok xs).2,view,l.symm.trans view.first,r.symm.trans view.second⟩

/-- Both programs run in the same way with the libraries that are installed now. -/
theorem Live.runs (v : Live s c) {ask : Ask} (role : c.job.role = .run ask) :
    ∃ e : Execution v.k.image v.l v.r v.a v.b ask, (∀ n ∈ ask.status, e.status = n) ∧
      LinkReference.Dynamic.Compare.Scope.Covers e.run.left e.run.right ∧ LinkReference.Dynamic.Compare.Scope.Covers e.run.right e.run.left ∧
      LinkHistoryStartup.Equivalent e.run.left e.run.right e.run.twin.trace e.status :=
  let e := v.checked.execution ask role
  ⟨e,e.expected,e.run.found.1,e.run.found.2,LinkHistoryStartup.equivalent e.run.twin⟩

/-- A run that has to load data does, and both load the same value from the same place of the same variable. -/
theorem Execution.loads {x : Image} {l r : Inputs} {a b : ByteArray} {ask : Ask} (e : Execution x l r a b ask) (asks : ask.reads = true) :
    (∃ ref provider off width value, LinkReference.Dynamic.Compare.Chain.Event.load ref provider off width value ∈ e.run.twin.trace) ∧
      ∀ k ∈ e.run.twin.trace, LinkHistoryDynamic.Read.Seen e.run.left k ∧ LinkHistoryDynamic.Read.Seen e.run.right k :=
  ⟨(LinkHistoryDynamic.Read.Observation.exits ⟨e.run.twin,e.reads asks⟩).1,fun _ mem => LinkHistoryDynamic.Read.each e.run.twin mem⟩

/-- A run that has to store to a variable with several names does, and in the end each of them holds the last value in both. -/
theorem Execution.stores {x : Image} {l r : Inputs} {a b : ByteArray} {ask : Ask} (e : Execution x l r a b ask) (asks : ask.writes = true) :
    LinkHistoryDynamic.Mutation.Aliased e.run.twin.trace ∧
      LinkHistoryDynamic.Mutation.SameState e.run.left e.run.right e.run.twin.trace e.status :=
  ⟨e.writes asks,LinkHistoryDynamic.Mutation.state e.run.twin⟩

/-- An accepted link: both files are installed, and the other linker made its file from the plan of stores that it reported. -/
theorem published {e : Change Source} (ok : Consistent policy s) (accepted : candidate policy true s e = .ok t) :
    Consistent policy t ∧ e.recipe ∈ t.live ∧
    ∃ a b, t.files.reference e.recipe.dst = some a ∧ t.files.native e.recipe.dst = some b ∧
      LinkObjects.Observed.Produced (s.files.native e.recipe.dst) e.kind e.plan b ∧
      rebuild s.files.reference (e.recipe.edit policy) = .ok a := by
  obtain ⟨next,a,b,rfl,h,g⟩ := installed ok accepted
  exact ⟨next,List.mem_cons_self,a,b,by simp [put,install],by simp [put,install],h,g⟩

/-- If the other linker only changed its last output in place, the stores of both linkers give files that compare equal. -/
theorem repaired {e : Change Source} (ok : Consistent policy s) (accepted : candidate policy true s e = .ok t) (warm : e.kind.warm) :
    ∃ v : Live t e.recipe, ∃ prev ws, ∃ patch : LinkDelta.Patch, s.files.native e.recipe.dst = some prev ∧
      Relr.ByteStore.batch (LinkDelta.resize prev v.b.size) ws = some v.b ∧
      Relr.Elf.bytes v.b = Relr.Store.queue (Relr.Elf.bytes (LinkDelta.resize prev v.b.size)) ws ∧
      patch.run ((s.files.reference e.recipe.dst).getD ByteArray.empty) = some v.a ∧
      rebuild s.files.reference (e.recipe.edit policy) = .ok v.a ∧ ∃ own, (∃ c, v.k.image.audit own = .ok c) ∧ v.k.Finishes own v.a := by
  obtain ⟨next,member,a,b,ha,hb,made,fresh⟩ := published ok accepted
  obtain ⟨v⟩ := live next member
  have ea : v.a = a := Option.some.inj (v.first.symm.trans ha)
  have eb : v.b = b := Option.some.inj (v.second.symm.trans hb)
  obtain ⟨prev,ws,old,_,wrote,same⟩ := made.fast warm
  obtain ⟨u,_,_,sparse,_⟩ := LinkDelta.Planned.installed _ _ fresh
  refine ⟨v,prev,ws,u.patch,old,eb ▸ wrote,eb ▸ same,ea ▸ sparse,ea ▸ fresh,?_⟩
  have linked := v.linked
  unfold Link.fresh Image.emit at linked
  obtain ⟨own,emitted,rest⟩ := bind_read linked
  obtain ⟨w,_,h⟩ := bind_read emitted
  obtain ⟨cert,audited,h⟩ := bind_read h
  cases h
  obtain ⟨o,ran,rest⟩ := bind_read rest
  exact ⟨own,⟨cert,audited⟩,o,ran,Except.ok.inj rest⟩

/-- Whatever is linked after an accepted output, and whether those links succeed, the output stays and still compares equal. -/
theorem future {e : Change Source} (ok : Consistent policy s) (accepted : candidate policy true s e = .ok t)
    {xs : List (Change Source)} (other : ∀ x ∈ xs, e.recipe.dst ≠ x.recipe.dst) :
    ∃ v : Live (run policy true t xs) e.recipe,
      t.files.reference e.recipe.dst = some v.a ∧ t.files.native e.recipe.dst = some v.b := by
  obtain ⟨next,member,_⟩ := published ok accepted
  exact (incumbent next member other).2

/-! ## Shared objects for programs that are not linked yet -/

def registered (s : Directory Source) (dst : Nat) := ∃ c ∈ s.live, c.dst = dst ∧ c.job.offers = true

open LinkHistoryLookup in
theorem signed (xs : List (Change Source)) {dst} (reg : registered (run policy true empty xs) dst) :
    let state := run policy true empty xs
    Signed state.files.reference state.files.native dst := by
  obtain ⟨_,mem,rfl,lib⟩ := reg
  obtain ⟨v⟩ := live (history (p := policy) (s := empty) (by simp [Consistent,empty]) xs).1 mem
  exact ⟨v.a,v.b,v.first,v.second,⟨v.checked.interface lib⟩⟩

open LinkHistoryLookup in
/-- A consumer may query any subset in any order. Its own source,
requests and result need not appear in the history. -/
theorem consumers (xs : List (Change Source)) (ks : List LinkHistoryLookup.Position)
    (reg : ∀ k ∈ ks, registered (run policy true empty xs) k.path) :
    let state := run policy true empty xs
    Nonempty (Context state.files.reference state.files.native ks) :=
  scope (fun k h => (signed xs (reg k h)).available)

open LinkHistoryLookup in
theorem modules (xs : List (Change Source)) (ks : List Allocation)
    (reg : ∀ k ∈ ks, registered (run policy true empty xs) k.path) :
    let state := run policy true empty xs
    Nonempty (Storage state.files.reference state.files.native ks) :=
  allocate (fun k h => signed xs (reg k h))

open LinkHistoryLookup Relr.Dynamic in
theorem chooseAfter (xs : List (Change Source)) (ks : List LinkHistoryLookup.Position)
    (reg : ∀ k ∈ ks, registered (run policy true empty xs) k.path)
    {ls rs : List Mixed.Image}
    (l : Placed (run policy true empty xs).files.reference LinkHistoryLookup.Position.reference ks ls)
    (r : Placed (run policy true empty xs).files.native LinkHistoryLookup.Position.native ks rs)
    (names : (ls.map (·.dir.soname)).Nodup) (dw : Bool) {u v : Symbol} (ref : erase u = erase v) :
    decision dw (Runtime.entries ls) u = decision dw (Runtime.entries rs) v := by
  obtain ⟨ctx⟩ := consumers xs ks reg
  rw [l.unique ctx.first] at names ⊢
  rw [r.unique ctx.second]
  exact ctx.typed (fun k h => signed xs (reg k h)) names dw ref

end LinkHistoryClients.Planned
