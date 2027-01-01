import UndefinedRefused

/-! A listed ordinary GNU failure goes through the pending-reference queue. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose bald_undefined_collect
open bald_input_types (GlobalId FileId)
open bald_undefined_references (Locations)
open messages (Context Messages Undefined)
variable {σ : Type} [Foreign σ] [Calls σ]
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def OnePending (m : Messages) (site : Site) (g : GlobalId) : Prop :=
  m.warnings.val = [] ∧ m.reports.val = [] ∧ m.failures.val = [] ∧
    m.pending.val = [(site,0#usize,g,0#u8)] ∧ m.hidden.val = []

private def single {α : Type} (x : α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from [x] (by simp; scalar_tac)

private theorem pushOne {α : Type} (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.new α) x = ok (single x) := by
  unfold alloc.vec.Vec.push
  dsimp only
  rw [dite_eq_left (by simp; scalar_tac)]
  rfl

private theorem pendOne (site : Site) (g : GlobalId) {l : Locations} (one : l.sites.val = [site]) :
    messages.pend (alloc.vec.Vec.new Pending) (some l) g 0#u8 =
      ok (single (site,0#usize,g,0#u8)) := by
  have is : l.sites = single site := alloc.vec.Vec.ext _ _ one
  simp only [messages.pend,is,core.slice.Slice.iter,bind_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,messages.pend_loop]
  have head : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Site) ⟨⟨(single site).deref,0⟩,0#usize⟩ =
      ok (some (0#usize,site),⟨⟨(single site).deref,1⟩,1#usize⟩) := by
    obtain ⟨j,plus,_,val⟩ := Straight.plusSize 0#usize 1#usize (by scalar_tac)
    have hj : j = 1#usize := UScalar.eq_of_val_eq val
    subst j
    have next := (LoopRounds.item (single site).deref 0 site [] rfl).1
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,next,plus,hj]
  have stop := LoopRounds.noItem (single site).deref 1 rfl
  rw [LoopRounds.more (y := (⟨⟨(single site).deref,1⟩,1#usize⟩,single (site,0#usize,g,0#u8)))
    (by simp [messages.pend_loop.body,head,pushOne])]
  exact LoopRounds.last (by simp [messages.pend_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,stop])

theorem ordinaryReturn {c : Context (σ := σ)} {u : Undefined (σ := σ)} {m : Messages}
    {site : Site} {l : Locations} {f : FileId}
    (gnu : c.ld_lld = false) (action : u.action = .Fail) (origin : u.origin = .File f)
    (sites : u.sites = some l) (one : l.sites.val = [site])
    (empty : m.warnings.val = [] ∧ m.reports.val = [] ∧ m.failures.val = [] ∧
      m.pending.val = [] ∧ m.hidden.val = []) :
    ∃ out, messages.ordinary c u m = ok out ∧ OnePending out site u.index := by
  obtain ⟨w,r,fails,p,h⟩ := empty
  have start : m.pending = alloc.vec.Vec.new Pending := alloc.vec.Vec.ext _ _ p
  refine ⟨{m with pending := single (site,0#usize,u.index,0#u8)},?_,w,r,fails,rfl,h⟩
  simp [messages.ordinary,messages.Undefined.listed,sites,origin,gnu,action,messages.bucket,start,pendOne site u.index one]

#print axioms ordinaryReturn

open bald_resolve_types (Global)
open bald_args_diagnostics (Diagnostics ResolveError)
open messages.references.closure_1.Insts

/-- Foreign calls for the selected symbol and the single reached site. The returned
symbol must also be a valid Rust string that fits a slice when borrowed again. -/
structure PrintCalls (c : Context (σ := σ)) (site : Site) (glob : Global (σ := σ)) : Prop where
  sortEmpty : alloc.slice.Slice.sort (σ := σ) alloc.string.String.Insts.CoreCmpOrd
    (Slice.new String) = ok (Slice.new String)
  limit : ∃ n, Diagnostics.error_limit c.diagnostics = ok n
  render : ∃ bytes cow owned symbol text last,
    bald_global_name.ShortBytes.get glob.name = ok bytes ∧
    Diagnostics.symbol c.diagnostics bytes = ok cow ∧
    alloc.borrow.Cow.into_owned Str.Insts.AllocBorrowToOwnedString cow = ok owned ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref owned = ok symbol ∧
    bald_undefined_references.gnu_reference CoreOpsFunctionFnTupleShared7SliceU8String
      (c.files,c.lines) (site,0#usize) (symbol,false) c.diagnostics none = ok (text,last)

private abbrev keyFn := messages.conclude.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6TupleTupleUsizeUsizeU64UsizeGlobalIdU8PairTupleUsizeUsizeU64Usize
private abbrev keyOrd := Pair.Insts.CoreCmpOrd
  (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize core.cmp.OrdU64) core.cmp.OrdUsize

private def prior (x y : Pending) : Bool :=
  decide (x.1.1.val < y.1.1.val ∨ x.1.1.val = y.1.1.val ∧
    (x.1.2.1.val < y.1.2.1.val ∨ x.1.2.1.val = y.1.2.1.val ∧
      (x.1.2.2.val < y.1.2.2.val ∨ x.1.2.2.val = y.1.2.2.val ∧ x.2.1.val < y.2.1.val)))

/-- Even sorting one pending reference uses the library's lawful-key check. -/
private theorem lawful : core.slice.Slice.KeyOrder keyFn keyOrd () prior := by
  refine ⟨⟨fun r => (r.1,r.2.1),fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · obtain ⟨⟨a1,a2,a3⟩,a4,a5,a6⟩ := a
    obtain ⟨⟨b1,b2,b3⟩,b4,b5,b6⟩ := b
    simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,
      core.tuple.PartialOrdTriple.partial_cmp,prior,liftFun2,
      core.cmp.impls.PartialOrdUsize.partial_cmp,core.cmp.impls.PartialOrdU64.partial_cmp,
      compare,compareOfLessAndEq]
    split_ifs <;> simp_all
  · intro a b h; simp only [prior,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h k; simp only [prior,decide_eq_false_iff_not] at *; omega

private theorem sortOne (x : Pending) :
    core.slice.Slice.sort_unstable_by_key keyFn keyOrd (single x).slice () = ok (single x).slice := by
  obtain ⟨s,sort,perm,_⟩ := Straight.result
    (core.slice.Slice.sort_unstable_by_key.spec _ _ (single x).slice () _ lawful)
  have same : s = (single x).slice := Slice.ext _ _ (List.perm_singleton.mp perm)
  exact same ▸ sort


attribute [local implicit_reducible] alloc.vec.into_iter.IntoIter
private abbrev nilV (α : Type) := alloc.vec.Vec.new α
private abbrev emptyStr := nilV String

private theorem refs {c : Context (σ := σ)} {site : Site} {g : GlobalId}
    {glob : Global (σ := σ)} (calls : PrintCalls c site glob)
    (atGlobal : c.globals.val[g.val]? = some glob) (clean : glob.lost_copy = .None)
    (limit : Std.Usize) :
    ∃ err, messages.references c (single (site,0#usize,g,0#u8)) limit
      (nilV ResolveError,emptyStr,emptyStr) = ok (single err,emptyStr,emptyStr) := by
  obtain ⟨bytes,cow,owned,symbol,text,last,get,format,own,deref,gnu⟩ := calls.render
  have lookup : Slice.index_usize c.globals (UScalar.cast .Usize g) = ok glob :=
    indexed (by simpa using atGlobal)
  have drop : messages.dropped c glob = ok none := by
    simp [messages.dropped,clean,bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq]
  let err : ResolveError := {kind := .Other, message := text}
  let p : Pending := (site,0#usize,g,0#u8)
  have first : alloc.vec.into_iter.IteratorIntoIter.next (single p) =
      ok (some p,nilV Pending) := rfl
  have start (all : Bool) (shown : all = true → ¬ (nilV ResolveError).len ≥ limit) :
      messages.references_loop.body c c.lines c.ld_lld c.excluded limit all (single p)
        (nilV ResolveError) emptyStr emptyStr none =
      ok (cont (nilV Pending,single err,emptyStr,emptyStr,last)) := by
    have rc : ResolveError.other text = ok err := rfl
    cases all <;>
      simp [messages.references_loop.body,uncurry,first,p,GlobalId.index,lookup,Global.impl.name,
        get,CoreOpsFunctionFnTupleShared7SliceU8String.call,format,own,deref,gnu,drop,rc,nilV,pushOne]
    · rfl
    · have nonzero : limit.val ≠ 0 := by simpa using shown rfl
      rw [ite_eq_right nonzero]; rfl
  have run (all : Bool) (shown : all = true → ¬ (nilV ResolveError).len ≥ limit) :
      messages.references_loop c (single p) c.lines c.ld_lld c.excluded limit
        (nilV ResolveError) emptyStr emptyStr none all = ok (single err,emptyStr,emptyStr) := by
    unfold messages.references_loop
    rw [LoopRounds.more (y := (nilV Pending,single err,emptyStr,emptyStr,last)) (by exact start all shown)]
    have stop : alloc.vec.into_iter.IteratorIntoIter.next (nilV Pending) = ok (none,nilV Pending) := rfl
    exact LoopRounds.last (by simp [messages.references_loop.body,stop])
  have scan := core.slice.iter.IteratorSliceIter.all_eq
    messages.references.closure.Insts.CoreOpsFunctionFnMutTupleShared6TupleTupleUsizeUsizeU64UsizeGlobalIdU8Bool
    () (fun e => decide (e.2.2.2 = 0#u8)) (fun _ => rfl) (single p).deref 0
  refine ⟨err,?_⟩
  change messages.references c (single p) _ _ = _
  simp only [messages.references,uncurry,core.slice.Slice.iter,bind_ok,scan,alloc.vec.IntoIteratorVec.into_iter]
  split
  · rename_i h
    simp only [bind_ok]
    apply run
    intro _
    change ¬ 0#usize ≥ limit
    simp at h
    scalar_tac
  · simpa only [bind_ok] using run false (by simp)

private theorem stop {α : Type} :
    alloc.vec.into_iter.IteratorIntoIter.next (nilV α) = ok (none,nilV α) := rfl

private theorem noFailures (c : Context (σ := σ)) (limit : Std.Usize) :
    messages.failures c (nilV _).deref limit (nilV ResolveError) = ok (nilV ResolveError) := by
  simp only [messages.failures,alloc.vec.IntoIteratorVec.into_iter,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,messages.failures_loop]
  apply LoopRounds.last
  simp only [messages.failures_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,
      LoopRounds.noItem (nilV (Option Site × messages.Failure (σ := σ))).deref 0 (by simp [alloc.vec.Vec.deref,nilV,alloc.vec.Vec.new]),uncurry,bind_ok]

private theorem asEmpty {α : Type} {v : alloc.vec.Vec α} (h : v.val = []) :
    v = nilV α := alloc.vec.Vec.ext _ _ h

theorem concludeReturn {c : Context (σ := σ)} {m : Messages} {site : Site} {g : GlobalId}
    {glob : Global (σ := σ)}
    (calls : PrintCalls c site glob) (gnu : c.ld_lld = false)
    (atGlobal : c.globals.val[g.val]? = some glob) (clean : glob.lost_copy = .None)
    (shape : OnePending m site g) {errors : Errors} (empty : errors.val = []) :
    ∃ out, messages.conclude c m errors = ok out ∧ out.val.length = 1 := by
  obtain ⟨warnings,reports,failures,pending,hidden⟩ := shape
  obtain ⟨n,limit⟩ := calls.limit
  obtain ⟨e,run⟩ := refs calls atGlobal clean n
  have queue : m.pending = single (site,0#usize,g,0#u8) := alloc.vec.Vec.ext _ _ pending
  have noneHidden : messages.conclude_loop0 emptyStr (single e) = ok (single e) :=
    LoopRounds.last (by simp [messages.conclude_loop0.body,emptyStr,stop])
  have noneWarn : messages.conclude_loop1 c emptyStr = ok () :=
    LoopRounds.last (by simp [messages.conclude_loop1.body,emptyStr,stop])
  have noneReport : messages.conclude_loop2 c emptyStr = ok () :=
    LoopRounds.last (by simp [messages.conclude_loop2.body,emptyStr,stop])
  have sort : alloc.slice.Slice.sort (σ := σ) alloc.string.String.Insts.CoreCmpOrd
      emptyStr.slice = ok emptyStr.slice := calls.sortEmpty
  refine ⟨single e,?_,rfl⟩
  simp only [messages.conclude,asEmpty warnings,asEmpty reports,asEmpty failures,asEmpty hidden,
    asEmpty empty,queue,gnu,lift,alloc.vec.Vec.deref_mut,uncurry,bind_ok,Bool.false_eq_true,
    ite_false,sort,limit,noFailures,sortOne,run,alloc.vec.IntoIteratorVec.into_iter,
    noneHidden,noneWarn,noneReport]

#print axioms concludeReturn
end LinkReference.Equivalence.DriverRefusalReturns
