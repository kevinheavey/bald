import LinkReferenceDynamicSearch
import LinkReferenceDynamicCatchCompare
import LinkReferenceDynamicCatchProofs
import LinkReferenceDynamicRuntimeHandlerProofs

namespace LinkReference.Dynamic.RuntimeCompare.Unwind.Search
open Exceptions (Walk Actions Table)
open Relr.Dynamic.Runtime (Call)

theorem follows {b : ByteArray} {start last p fuel : Nat} {h : Actions} {fs : List Nat}
    (path : Walk b start last h p fs) (bound : fs.length ≤ fuel) :
    filters b fuel p = some fs := by
  induction path generalizing fuel with
  | stop lo hi good done =>
    cases fuel with
    | zero => simp at bound
    | succ n => simp [filters,done]
  | @step p q rest _ _ neg _ edge _ _ ih =>
    cases fuel with
    | zero => simp at bound
    | succ n =>
      have different : Relr.Elf.bytes b (p+1) ≠ 0 := by omega
      have next : p+1+Relr.Elf.bytes b (p+1)-128 = q := by omega
      simp only [List.length_cons,Nat.succ_le_succ_iff] at bound
      simp [filters,different,next,ih bound]

variable {accept : Nat → Option Bool} {fs : List Nat} {k : Nat}

theorem chosen (ok : first accept fs = some (some k)) :
    ∃ before after, fs = before ++ k::after ∧
      (∀ j ∈ before, accept j = some false) ∧ accept k = some true := by
  induction fs with
  | nil => simp [first] at ok
  | cons x xs ih =>
    cases hx : accept x with
    | none => simp [first,hx] at ok
    | some v =>
      cases v with
      | true =>
        simp [first,hx] at ok
        subst k
        exact ⟨[],xs,rfl,by simp,hx⟩
      | false =>
        obtain ⟨prior,tail,eq,skipped,selected⟩ := ih (by simpa [first,hx] using ok)
        exact ⟨x::prior,tail,by simp [eq],by simpa [hx] using skipped,selected⟩

theorem firstOf {before : List Nat} (after : List Nat)
    (skipped : ∀ j ∈ before, accept j = some false) (take : accept k = some true) :
    first accept (before ++ k::after) = some (some k) := by
  induction before with
  | nil => simp [first,take]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at skipped
    simp [first,skipped.1,ih skipped.2]

theorem missed : first accept fs = some none ↔ ∀ j ∈ fs, accept j = some false := by
  induction fs with
  | nil => simp [first]
  | cons x xs ih =>
    cases hx : accept x with
    | none => simp [first,hx]
    | some v => cases v <;> simp [first,hx,ih]

/-- The concrete decoder reads exactly the finite chain certified
for this call-site root. This also includes cleanup and Rust filters. -/
theorem chain {a : Source} {t : Table} {root : Nat} (valid : a.Valid t)
    (live : root ∈ t.roots) :
    ∃ h fs, t.chain = some h ∧
      filters (array a.data) h.count (t.start+root-1) = some fs ∧
      Walk (array a.data) t.start t.last h (t.start+root-1) fs ∧
      ∀ i ∈ fs, Filter a t h i := by
  obtain ⟨h,fs,read,bound,path,good⟩ := actionChain valid live
  exact ⟨h,fs,read,follows path bound,path,good⟩

variable {x : Subject} {b : ByteArray} {a : Source} {m : Correspondence}

/-- A selected handler has a positive index, an in-bounds pad and
a chain with no earlier match. If it has no type indirection, the
input validation made that catch-all terminal. -/
theorem handler {t : Table} {c : Exceptions.CallSite} {off pad : Nat} {name : Option Name}
    {test : Name → Option Bool} (valid : a.Valid t) (cxx : a.language = .cxx)
    (hit : select t off = some c)
    (ok : decideSite test a.body.types (array a.data) t c = some (.handler pad k name)) :
    pad = c.pad ∧ 0 < pad ∧ pad < a.body.row.span.size ∧ k ≠ 0 ∧
    ∃ h before after, t.chain = some h ∧
      Walk (array a.data) t.start t.last h (t.start+c.action-1) (before ++ k::after) ∧
      (∀ j ∈ before, accepts test a.body.types j = some false) ∧
      ((∃ e ∈ a.body.types, e.index = k ∧ name = some e.name ∧ test e.name = some true) ∨
        (name = none ∧ h.terminal (array a.data) t.start k = true)) := by
  have nonzero : c.pad ≠ 0 := by
    intro eq
    simp [decideSite,eq] at ok
  have act : c.action ≠ 0 := by
    intro eq
    simp [decideSite,nonzero,eq] at ok
  obtain ⟨_,_,_,bound,live⟩ := selected valid hit
  obtain ⟨pos,root⟩ := live act
  obtain ⟨h,fs,read,decoded,path,good⟩ := chain valid root
  cases found : first (accepts test a.body.types) fs with
  | none => simp [decideSite,nonzero,act,read,decoded,found] at ok
  | some v =>
    cases v with
    | none =>
      simp [decideSite,nonzero,act,read,decoded,found] at ok
      split at ok <;> cases ok
    | some index =>
      simp [decideSite,nonzero,act,read,decoded,found] at ok
      obtain ⟨rfl,rfl,rfl⟩ := ok
      obtain ⟨prior,tail,rfl,skipped,accepted⟩ := chosen found
      have nz : index ≠ 0 := by intro eq; simp [accepts,eq] at accepted
      refine ⟨rfl,pos,bound,nz,h,prior,tail,read,path,skipped,?_⟩
      have validFilter := (good index (by simp)).resolve_left nz
      simp only [cxx,Exceptions.Language.rustStd,Bool.false_eq_true,↓reduceIte] at validFilter
      cases elem : a.body.types.find? (·.index == index) with
      | some e =>
        refine .inl ⟨e,List.mem_of_find?_eq_some elem,by simpa using List.find?_some elem,?_,?_⟩
        · simp [typeAt,elem]
        · simpa [accepts,nz,typeAt,elem] using accepted
      | none =>
        refine .inr ⟨by simp [typeAt,elem],validFilter.resolve_left ?_⟩
        rintro ⟨e,mem,idx⟩
        have present : (a.body.types.find? (·.index == index)).isSome :=
          List.find?_isSome.mpr ⟨e,mem,by simp [idx]⟩
        simp [elem] at present

/-- A successful dispatch comes from the site covering this PC.
The handler theorem above can then recover the entire prefix of
the selected action chain. -/
theorem dispatched {t : Table} {ds : List Rtti.Entry} {src : Name} {off pad : Nat}
    {name : Option Name} (valid : a.Valid t)
    (ok : dispatch a a.data ds src off = some (.handler pad k name)) :
    a.language = .cxx ∧ off < a.body.row.span.size ∧
      ∃ c, select t off = some c ∧ decideSite (matchesType ds src) a.body.types
        (array a.data) t c = some (.handler pad k name) := by
  unfold dispatch at ok
  obtain ⟨_,lang,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,inside,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,decoded,ok⟩ := Option.bind_eq_some_iff.mp ok
  have eq := Option.some.inj (decoded.symm.trans valid.1)
  subst u
  have cxx : a.language = .cxx := by
    apply Classical.byContradiction
    intro other
    simp [guard,other] at lang
  have lt : off < a.body.row.span.size := by
    apply Classical.byContradiction
    intro other
    simp [guard,other] at inside
  refine ⟨cxx,lt,?_⟩
  cases site : select t off with
  | none => simp [site] at ok
  | some c => exact ⟨c,rfl,by simpa [site] using ok⟩

theorem userMatch {ds : List Rtti.Entry} {src dst : Name}
    (user : Cxx.imported src = false) (ok : matchesType ds src dst = some true) :
    ∃ c, Rtti.conversion ds src dst = some (some c) ∧ Rtti.Match ds ⟨src,[]⟩ dst c := by
  cases eq : Rtti.conversion ds src dst with
  | none => simp [matchesType,user,eq] at ok
  | some value =>
    cases value with
    | none => simp [matchesType,user,eq] at ok
    | some c => exact ⟨c,rfl,Rtti.converted eq⟩

theorem placement (p : Agreement x b) (src : Name) (data : List Nat) (off : Nat) :
    dispatch a data p.referenceTypes.nodes src off = dispatch a data p.otherTypes.nodes src off := by
  have present := congrArg Option.isSome (sameConversion p src src)
  simp only [Option.isSome_map] at present
  have eq : matchesType p.referenceTypes.nodes src = matchesType p.otherTypes.nodes src := by
    funext dst
    have h := congrArg (Option.map Option.isSome) (sameConversion p src dst)
    simp only [Option.map_map,Function.comp_def,Option.isSome_map] at h
    unfold matchesType
    rw [h]
  unfold dispatch
  rw [present,eq]

/-- Independent loader histories and addresses lead to the same
handler index and relative landing pad, or the same non-handler
result. The shared input type indices have separately checked
indirections in each image. -/
theorem loaded (p : Agreement x b) (live : m ∈ p.ranges.hits) (input : sourceFor x m = some a)
    (l : Schedule p.left) (r : Schedule p.right) (lc rc : List Call) (src : Name) (off : Nat) :
    dispatch a (a.loaded m.first.frame.lsda (l.mem lc)) p.referenceTypes.nodes src off =
    dispatch a (a.loaded m.second.frame.lsda (r.mem rc)) p.otherTypes.nodes src off := by
  have same := p.same m live
  simp only [Same,input] at same
  obtain ⟨⟨t,_,valid⟩,left,right,_⟩ := same
  rw [attachedData left valid l lc,attachedData right valid r rc]
  exact placement p src a.data off

end LinkReference.Dynamic.RuntimeCompare.Unwind.Search
