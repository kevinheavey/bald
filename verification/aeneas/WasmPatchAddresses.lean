import WasmPatchStores
import WasmLinkPointers

/-! The globals of the module that hold addresses, and what the start function and each thread put into them. `WasmLink.Meaning.Pointers.hold`
says that the claim asks for that. -/
open Aeneas Aeneas.Std Result bald_wasm_patch WasmLink.Meaning
namespace WasmPatch
set_option linter.unusedSimpArgs false
-- Of `x - y` and `wrapping_sub`, each overflow mode has one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ] {p : Patcher} {object : Nat → Nat} {bases : stores.Bases}

/-- Whether a loader supplies the address of `k`. -/
def outer (p : Patcher) (k : Key) : Bool := (find (global p.dynamic_got k)).isSome

/-- **The module's own globals for addresses**, by their first symbols. `Homes` in [WasmOwnAddresses](WasmOwnAddresses.lean) proves this of the list that
layout makes: `own` and `there` are its `used` and `own`, and `alike` is `Homes.apart`. -/
structure Homed (p : Patcher) (same : Key → Key → Prop) (symbols : List Key) : Prop where
  own : ∀ k ∈ symbols, outer p k = false
  there : ∀ k g, find (global p.got k) = some g → outer p k = false → ∃ o ∈ symbols, find (global p.got o) = some g
  alike : ∀ a b g, find (global p.got a) = some g → find (global p.got b) = some g → outer p a = false → outer p b = false → same a b
  order : symbols.Pairwise fun a b => ∀ g h, find (global p.got a) = some g → find (global p.got b) = some h → g.val < h.val

/-- The index of a map finds what a lookup does. -/
theorem home_ok {k : Key} {g : Std.U32} (h : alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index core.alloc.AllocatorCloneGlobal
    (core.borrow.Borrow.Blanket Key) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize)
    p.got k = ok g) : find (global p.got k) = some g := by
  unfold alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index at h
  obtain ⟨o,ho,h⟩ := bind_ok_ex h
  cases o with
  | none => simp at h
  | some v => cases ok_inj h; exact find_ok ho

/-! ### What the start function sets -/

/-- Whether the start function gives the symbol's global its value. -/
def Late (p : Patcher) (object : Nat → Nat) (k : Key) : Bool :=
  !(records p object).apart (row k) && !((records p object).symbol (row k)).func ||
    !(records p object).apart (row k) && !((records p object).value (row k)).any (records p object).stub

theorem late_ok {k : Key} {b : Bool} (run : addresses.Patcher.late p k = ok b) : Late p object k = b := by
  unfold addresses.Patcher.late at run
  obtain ⟨os,hos,run⟩ := bind_ok_ex run
  have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects,eq_comm] using hos
  subst this
  obtain ⟨i,i1⟩ := k
  simp only [uncurry] at run
  obtain ⟨o,ho,run⟩ := bind_ok_ex run
  obtain ⟨s,hs,run⟩ := bind_ok_ex run
  obtain ⟨m,hm,run⟩ := bind_ok_ex run
  have symbol := symbol_ok (object := object) (t := (i,i1)) (at_ok ho) (at_ok hs)
  have kinds : (if s.kind != 0#u8 then ok true else do
      let o1 ← bald_wasm_values.values.SymbolValues.get p.values (i,i1)
      let b1 ← core.option.Option.is_some_and addresses.Patcher.late.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool o1 p
      ok (!b1)) = ok b → (!((records p object).symbol (row (i,i1))).func || !((records p object).value (row (i,i1))).any (records p object).stub) = b := by
    intro run
    rw [symbol]
    split at run
    · next k =>
      have : (resolved o s).func = false := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne] using k
      rw [this,← ok_inj run]; rfl
    · next k =>
      have : (resolved o s).func = true := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne] using k
      rw [this]
      obtain ⟨v,hv,run⟩ := bind_ok_ex run
      obtain ⟨c,hc,run⟩ := bind_ok_ex run
      rw [← ok_inj run,value_of hv]
      cases v with
      | none => cases ok_inj hc; rfl
      | some v =>
        have : Patcher.is_stub p v = ok c := by
          simpa [core.option.Option.is_some_and,addresses.Patcher.late.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool,
            addresses.Patcher.late.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once] using hc
        simp [stub_ok (object := object) this]
  unfold Late Records.apart
  rw [threads_ok hm,symbol]
  rw [symbol] at kinds
  split at run
  · next yes =>
    simp only [lift,bind_ok] at run
    rw [yes,Bool.true_and]
    split at run
    · next marked =>
      have : (resolved o s).marked = true := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne,UScalar.val_and] using marked
      rw [this,← ok_inj run]; rfl
    · next marked =>
      have : (resolved o s).marked = false := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne,UScalar.val_and] using marked
      rw [this]
      simpa using kinds run
  · next no =>
    have no : m = false := by simpa using no
    rw [no]
    simpa using kinds run

def sight (x : Std.U32 × bald_wasm_shared.shared.Address) : Nat × Computed := (x.1.val,computed x.2)

/-- What the list has for a symbol: its global, and its address. -/
def Set (p : Patcher) (object : Nat → Nat) (bases : stores.Bases) (k : Key) (y : Nat × Computed) : Prop :=
  (∃ g, find (global p.got k) = some g ∧ y.1 = g.val) ∧ (records p object).target (loader p bases) (row k) 0 = some y.2

/-- The list has that for each late symbol, in order. -/
theorem sets_ok {symbols : Slice Key} {out : alloc.vec.Vec (Std.U32 × bald_wasm_shared.shared.Address)} {wide : Bool}
    (top : WasmField.Limit wide p.address_limit) (run : addresses.Patcher.global_addresses p bases symbols = ok (.Ok out)) :
    List.Forall₂ (Set p object bases) (symbols.val.filter (Late p object)) (out.val.map sight) := by
  unfold addresses.Patcher.global_addresses at run
  obtain ⟨it,hi,run⟩ := bind_ok_ex run
  have : it = ⟨symbols,0⟩ := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,eq_comm] using hi
  subst this
  unfold addresses.Patcher.global_addresses_loop at run
  refine PartialLoop.returns (inv := fun x : core.slice.iter.Iter Key × alloc.vec.Vec (Std.U32 × bald_wasm_shared.shared.Address) =>
      x.1.slice = symbols ∧ List.Forall₂ (Set p object bases) ((symbols.val.take x.1.i).filter (Late p object)) (x.2.val.map sight))
    (post := fun r => ∀ out, r = .Ok out → List.Forall₂ (Set p object bases) (symbols.val.filter (Late p object)) (out.val.map sight))
    ?_ ⟨rfl,by simp [alloc.vec.Vec.new]⟩ run out rfl
  rintro ⟨⟨symbols,i⟩,acc⟩ r ⟨rfl,has⟩ step
  simp only [uncurry] at step
  unfold addresses.Patcher.global_addresses_loop.body at step
  rw [next_row] at step
  dsimp only at has
  cases here : symbols.val[i]? with
  | none =>
    simp only [here,bind_ok] at step
    cases ok_inj step
    rintro out ⟨⟩
    rwa [List.take_of_length_le (List.getElem?_eq_none_iff.mp here)] at has
  | some k =>
    simp only [here,bind_ok,uncurry] at step
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    have grown : symbols.val.take (i+1) = symbols.val.take i++[k] := by rw [List.take_succ_eq_append_getElem lt,at_]
    obtain ⟨b,hb,step⟩ := bind_ok_ex step
    have known : Late p object k = b := late_ok hb
    split at step
    · next yes =>
      obtain ⟨g,hg,step⟩ := bind_ok_ex step
      obtain ⟨r1,ha,step⟩ := bind_ok_ex step
      cases r1 with
      | Err x =>
        simp only [branch_err,bind_ok,passes] at step
        cases ok_inj step
        rintro out ⟨⟩
      | Ok a =>
        simp only [branch_ok,bind_ok] at step
        obtain ⟨acc',hp,step⟩ := bind_ok_ex step
        cases ok_inj step
        refine ⟨rfl,?_⟩
        dsimp only
        rw [grown,(PartialLoop.pushed _ hp : acc'.val = _),List.filter_append,List.map_append]
        refine List.rel_append has ?_
        rw [List.filter_cons_of_pos (by simp [known,yes])]
        exact .cons ⟨⟨g,home_ok hg,rfl⟩,target_ok top ha⟩ .nil
    · next no =>
      cases ok_inj step
      refine ⟨rfl,?_⟩
      dsimp only
      rw [grown,List.filter_append,List.filter_cons_of_neg (by simpa [known] using no)]
      simpa using has

/-- What the other list has: the global of a thread-local, and its place in the block. -/
def Placed (p : Patcher) (object : Nat → Nat) (k : Key) (y : Std.U32 × Std.U64) : Prop :=
  find (global p.got k) = some y.1 ∧ ∃ n, (records p object).value (row k) = some n ∧ y.2.val = n-p.tls_base.val

def Own (p : Patcher) (object : Nat → Nat) (k : Key) : Bool := (records p object).apart (row k) && !((records p object).symbol (row k)).undefined

/-- **Each thread sets the globals of its thread-locals**, by their places in the block. -/
theorem places_ok {symbols : Slice Key} {out : alloc.vec.Vec (Std.U32 × Std.U64)} (run : addresses.Patcher.thread_addresses p symbols = ok out)
    (room : ∀ k ∈ symbols.val, Own p object k = true → ∀ n, (records p object).value (row k) = some n → p.tls_base.val ≤ n) :
    List.Forall₂ (Placed p object) (symbols.val.filter (Own p object)) out.val := by
  unfold addresses.Patcher.thread_addresses at run
  obtain ⟨m,hm,run⟩ := bind_ok_ex run
  have threads := threads_ok (object := object) hm
  split at run
  case isFalse no =>
    cases ok_inj run
    have : symbols.val.filter (Own p object) = [] := List.filter_eq_nil_iff.mpr fun k _ => by
      have no : m = false := by simpa using no
      simp [Own,Records.apart,threads,no]
    rw [this]
    exact .nil
  next yes =>
  obtain ⟨it,hi,run⟩ := bind_ok_ex run
  have : it = ⟨symbols,0⟩ := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,eq_comm] using hi
  subst this
  unfold addresses.Patcher.thread_addresses_loop at run
  refine PartialLoop.returns (inv := fun x : core.slice.iter.Iter Key × alloc.vec.Vec (Std.U32 × Std.U64) =>
      x.1.slice = symbols ∧ List.Forall₂ (Placed p object) ((symbols.val.take x.1.i).filter (Own p object)) x.2.val)
    (post := fun out => List.Forall₂ (Placed p object) (symbols.val.filter (Own p object)) out.val) ?_ ⟨rfl,by simp [alloc.vec.Vec.new]⟩ run
  rintro ⟨⟨symbols,i⟩,acc⟩ r ⟨rfl,has⟩ step
  simp only [uncurry] at step
  unfold addresses.Patcher.thread_addresses_loop.body at step
  rw [next_row] at step
  dsimp only at has
  cases here : symbols.val[i]? with
  | none =>
    simp only [here,bind_ok] at step
    cases ok_inj step
    dsimp only
    rwa [List.take_of_length_le (List.getElem?_eq_none_iff.mp here)] at has
  | some k =>
    simp only [here,bind_ok,uncurry] at step
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    have grown : symbols.val.take (i+1) = symbols.val.take i++[k] := by rw [List.take_succ_eq_append_getElem lt,at_]
    have mem : k ∈ symbols.val := List.mem_of_getElem? here
    obtain ⟨a,a1⟩ := k
    obtain ⟨os,hos,step⟩ := bind_ok_ex step
    have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects,eq_comm] using hos
    subst this
    obtain ⟨o,ho,step⟩ := bind_ok_ex step
    obtain ⟨s,hs,step⟩ := bind_ok_ex step
    have symbol := symbol_ok (object := object) (t := (a,a1)) (at_ok ho) (at_ok hs)
    have own : Own p object (a,a1) = ((resolved o s).marked && !(resolved o s).undefined) := by
      unfold Own Records.apart; rw [threads,yes,symbol,Bool.true_and]
    obtain ⟨_,flags,step⟩ := bind_ok_ex step
    cases lift_inj flags
    have skip : Own p object (a,a1) = false → List.Forall₂ (Placed p object) ((symbols.val.take (i+1)).filter (Own p object)) acc.val := fun no => by
      rw [grown,List.filter_append,List.filter_cons_of_neg (by simpa using no)]
      simpa using has
    split at step
    · next marked =>
      have marked : (resolved o s).marked = true := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne,UScalar.val_and] using marked
      obtain ⟨u,hu,step⟩ := bind_ok_ex step
      cases undefined_ok hu
      split at step
      · next missing =>
        have missing : (resolved o s).undefined = true := by simpa [resolved] using missing
        cases ok_inj step
        exact ⟨rfl,skip (by rw [own,marked,missing]; rfl)⟩
      · next there =>
        have there : (resolved o s).undefined = false := by simpa [resolved] using there
        obtain ⟨g,hg,step⟩ := bind_ok_ex step
        obtain ⟨v,hv,step⟩ := bind_ok_ex step
        obtain ⟨d,hd,step⟩ := bind_ok_ex step
        obtain ⟨acc',hp,step⟩ := bind_ok_ex step
        cases ok_inj step
        have value : (records p object).value (row (a,a1)) = some v.val := by
          unfold bald_wasm_values.values.SymbolValues.Insts.CoreOpsIndexIndexShared0PairUsizeUsizeU64.index at hv
          obtain ⟨x,hx,hv⟩ := bind_ok_ex hv
          rw [value_of hx]
          cases x with
          | none => simp [core.option.Option.expect] at hv
          | some x => simp only [core.option.Option.expect] at hv; cases ok_inj hv; rfl
        have is : Own p object (a,a1) = true := by rw [own,marked,there]; rfl
        have low := room _ mem is _ value
        have : d.val = v.val-p.tls_base.val := by first | exact minus (.inl hd) low | exact minus (.inr hd) low
        refine ⟨rfl,?_⟩
        dsimp only
        rw [grown,(PartialLoop.pushed _ hp : acc'.val = _),List.filter_append]
        refine List.rel_append has ?_
        rw [List.filter_cons_of_pos is]
        exact .cons ⟨home_ok hg,_,value,this⟩ .nil
    · next marked =>
      have marked : (resolved o s).marked = false := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne,UScalar.val_and] using marked
      cases ok_inj step
      exact ⟨rfl,skip (by rw [own,marked]; rfl)⟩

/-! ### Both lists -/

/-- Undefined references to one symbol share a global. They have to mean the same. Any other has its own. -/
def Alike (r : Records) (d : Loader) (a b : Row) : Prop :=
  a = b ∨ (r.symbol a).undefined = true ∧ (r.symbol b).undefined = true ∧ r.apart a = r.apart b ∧ r.null a = r.null b ∧
    (r.null a = false → r.target d a 0 = r.target d b 0)

private theorem matched {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, List.Forall₂ R l m →
    (∀ a ∈ l, ∃ b ∈ m, R a b) ∧ ∀ b ∈ m, ∃ a ∈ l, R a b := by
  intro l m h
  induction h with
  | nil => exact ⟨nofun,nofun⟩
  | cons first _ ih =>
    refine ⟨fun a ha => ?_,fun b hb => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_,List.mem_cons_self,first⟩
      · obtain ⟨b,hb,r⟩ := ih.1 a ha; exact ⟨b,List.mem_cons_of_mem _ hb,r⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_,List.mem_cons_self,first⟩
      · obtain ⟨a,ha,r⟩ := ih.2 b hb; exact ⟨a,List.mem_cons_of_mem _ ha,r⟩

/-- **These are the lists that the claim asks for.** `front` has what the start function sets before, the base of thread-locals. -/
theorem lists_ok {named : WasmLink.Meaning.Row → Prop} {symbols : Slice Key} {front sets : List (Nat × Computed)} {places : alloc.vec.Vec (Std.U32 × Std.U64)}
    {wide : Bool} (top : WasmField.Limit wide p.address_limit)
    (homes : Homed p (fun a b => Alike (records p object) (loader p bases) (row a) (row b)) symbols.val)
    (is : if (records p object).pic then ∃ out, addresses.Patcher.global_addresses p bases symbols = ok (.Ok out) ∧ sets = front++out.val.map sight else sets = [])
    (run : addresses.Patcher.thread_addresses p symbols = ok places)
    -- What `resolve` gives is a row.
    (rows : ∀ t, named t → ∃ k, t = row k)
    (fresh : ∀ x ∈ front, ∀ k g, find (global p.got k) = some g → outer p k = false → g.val ≠ x.1)
    (room : ∀ k ∈ symbols.val, Own p object k = true → ∀ n, (records p object).value (row k) = some n → p.tls_base.val ≤ n) :
    (records p object).Sets (loader p bases) named sets (places.val.map fun x => (x.1.val,x.2.val)) := by
  -- A named row with a global of the module's own.
  have entry : ∀ t g, named t → (records p object).got t = some g → (records p object).dynamic t = false →
      ∃ k g', t = row k ∧ g'.val = g ∧ find (global p.got k) = some g' ∧ outer p k = false := by
    intro t g hn got dynamic
    obtain ⟨k,rfl⟩ := rows t hn
    simp only [records,key_row] at got dynamic
    obtain ⟨g',hg,rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨k,g',rfl,rfl,hg,dynamic⟩
  -- What is in the list comes from one, and has the address of a symbol with the same global.
  have source : ∀ t g v, named t → (records p object).got t = some g → (records p object).dynamic t = false → (g,v) ∈ sets →
      (records p object).pic = true ∧ ∃ k, Alike (records p object) (loader p bases) t (row k) ∧ Late p object k = true ∧ outer p k = false ∧
        (records p object).target (loader p bases) (row k) 0 = some v := by
    intro t g v hn got dynamic mem
    obtain ⟨k,g',rfl,rfl,hk,out_⟩ := entry t g hn got dynamic
    split at is
    case isFalse => rw [is] at mem; cases mem
    next pic =>
    refine ⟨pic,?_⟩
    obtain ⟨out,ran,rfl⟩ := is
    rcases List.mem_append.mp mem with m | m
    · exact absurd rfl (fresh _ m _ _ hk out_)
    obtain ⟨x,mx,⟨g1,hg,same⟩,target⟩ := (matched (sets_ok (object := object) top ran)).2 _ m
    obtain ⟨mx,late⟩ := List.mem_filter.mp mx
    have ox := homes.own x mx
    cases UScalar.eq_of_val_eq same
    exact ⟨x,homes.alike _ _ _ hk hg out_ ox,late,ox,target⟩
  constructor
  · intro t g hn got dynamic apart pic null
    obtain ⟨k,g',rfl,rfl,hk,out_⟩ := entry t g hn got dynamic
    rw [ite_eq_left pic] at is
    obtain ⟨out,ran,rfl⟩ := is
    obtain ⟨x,mx,hx⟩ := homes.there _ _ hk out_
    obtain ⟨apart',null',target⟩ : (records p object).apart (row x) = false ∧ (records p object).null (row x) = false ∧
        (records p object).target (loader p bases) (row k) 0 = (records p object).target (loader p bases) (row x) 0 := by
      rcases homes.alike _ _ _ hk hx out_ (homes.own x mx) with e | ⟨_,_,a,n,t⟩
      · rw [← e]; exact ⟨apart,null,rfl⟩
      · exact ⟨a ▸ apart,n ▸ null,t null⟩
    have late : Late p object x = true := by
      unfold Late
      unfold Records.null at null'
      rw [apart']
      cases f : ((records p object).symbol (row x)).func with
      | false => rfl
      | true =>
        rw [f] at null'
        cases v : (records p object).value (row x) with
        | none => rfl
        | some v => rw [v] at null'; simpa using null'
    obtain ⟨y,my,⟨g1,hg,e⟩,is⟩ := (matched (sets_ok (object := object) top ran)).1 x (List.mem_filter.mpr ⟨mx,late⟩)
    cases hx.symm.trans hg
    refine ⟨y.2,target.trans is,List.mem_append_right _ ?_⟩
    rw [← e]
    exact my
  · intro t g v hn got dynamic apart null mem
    obtain ⟨_,k,same,_,ok_,target⟩ := source t g v hn got dynamic mem
    have null' : (records p object).null (row k) = true := by
      rcases same with rfl | ⟨_,_,_,n,_⟩
      · exact null
      · exact n ▸ null
    unfold Records.target at target
    rw [show (loader p bases).given (row k) = none by unfold outer at ok_; simpa [loader] using ok_] at target
    obtain ⟨func,stub⟩ := Bool.and_eq_true_iff.mp null'
    dsimp only at target
    rw [ite_eq_left func] at target
    cases e : (records p object).value (row k) with
    | none => rw [e] at target; exact (Option.some.inj target).symm
    | some n =>
      rw [e] at target stub
      dsimp only at target
      rw [ite_eq_left (show (records p object).stub n = true from stub)] at target
      exact (Option.some.inj target).symm
  · intro t g v hn got dynamic which mem
    obtain ⟨pic,k,same,late,_,_⟩ := source t g v hn got dynamic mem
    rcases which with no | apart
    · rw [pic] at no; cases no
    · have : (records p object).apart (row k) = true := by
        rcases same with rfl | ⟨_,_,a,_⟩
        · exact apart
        · exact a ▸ apart
      simp [Late,this] at late
  · intro t g hn got dynamic apart there
    obtain ⟨k,g',rfl,rfl,hk,out_⟩ := entry t g hn got dynamic
    obtain ⟨x,mx,hx⟩ := homes.there _ _ hk out_
    have e : row k = row x := by
      rcases homes.alike _ _ _ hk hx out_ (homes.own x mx) with e | ⟨u,_⟩
      · exact e
      · rw [there] at u; cases u
    have own : Own p object x = true := by unfold Own; rw [← e,apart,there]; rfl
    obtain ⟨y,my,first,n,value,place⟩ := (matched (places_ok run room)).1 x (List.mem_filter.mpr ⟨mx,own⟩)
    cases hx.symm.trans first
    have low := room x mx own n value
    rw [← e] at value
    exact ⟨n,value,low,List.mem_map.mpr ⟨y,my,by rw [place]; rfl⟩⟩

/-- Each global is set once. -/
theorem once_ok {symbols : Slice Key} {same} {out : alloc.vec.Vec (Std.U32 × bald_wasm_shared.shared.Address)} {wide : Bool}
    (top : WasmField.Limit wide p.address_limit) (homes : Homed p same symbols.val)
    (run : addresses.Patcher.global_addresses p bases symbols = ok (.Ok out)) : (out.val.map sight).Pairwise fun a b => a.1 < b.1 := by
  have list := sets_ok (object := fun x => x) top run
  have := homes.order.filter (Late p fun x => x)
  clear run homes
  generalize symbols.val.filter _ = l at list this
  generalize out.val.map sight = m at list
  induction list with
  | nil => exact .nil
  | @cons a b l m first rest ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp this
    refine List.pairwise_cons.mpr ⟨fun y my => ?_,ih h2⟩
    obtain ⟨x,mx,⟨g',hg',e'⟩,_⟩ := (matched rest).2 y my
    obtain ⟨g,hg,e⟩ := first.1
    rw [e,e']
    exact h1 x mx _ _ hg hg'

#print axioms lists_ok
#print axioms once_ok
#print axioms late_ok
#print axioms sets_ok
#print axioms places_ok
end WasmPatch
