import WasmPatchStores
import WasmLinkPointers
import CollectKept
import Aeneas.Std.BTreeMapSpec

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

abbrev keyOrd := Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize

/-- **The globals for addresses.** `alike` is `Homes.apart` in [WasmOwnAddresses](WasmOwnAddresses.lean), and `sorted` its `sorted`: the map is one. -/
structure Homed (p : Patcher) (same : Key → Key → Prop) : Prop where
  sorted : ∃ f, alloc.collections.btree.map.Compares keyOrd f ∧ alloc.collections.btree.map.Ordered f p.got.entries
  alike : ∀ a b g, find (global p.got a) = some g → find (global p.got b) = some g → outer p a = false → outer p b = false → same a b

theorem one_key {f : Key → Nat} (law : alloc.collections.btree.map.Compares keyOrd f) {a b : Key} (e : f a = f b) : a = b := by
  have := law a b
  rw [e,Nat.compare_eq_eq.mpr rfl] at this
  have is : core.tuple.OrdPair.cmp core.cmp.OrdUsize core.cmp.OrdUsize a b = ok ((compare a.1.val b.1.val).then (compare a.2.val b.2.val)) := by
    simp [core.tuple.OrdPair.cmp]
    cases h : compare a.1.val b.1.val <;> simp [Ordering.then]
  have := ok_inj (is.symm.trans this)
  rw [Ordering.then_eq_eq,Nat.compare_eq_eq,Nat.compare_eq_eq] at this
  exact Prod.ext (UScalar.eq_of_val_eq this.1) (UScalar.eq_of_val_eq this.2)

/-- A lookup finds what the map has. -/
theorem listed_iff {m : alloc.collections.btree.map.BTreeMap Key Std.U32 alloc.alloc.Global} {f : Key → Nat} (law : alloc.collections.btree.map.Compares keyOrd f)
    (sorted : alloc.collections.btree.map.Ordered f m.entries) {k : Key} {g : Std.U32} :
    find (global m k) = some g ↔ (k,g) ∈ m.entries := by
  obtain ⟨l,h,r,ran,cut⟩ := alloc.collections.btree.map.split.spec law k sorted
  have is : find (global m k) = h.map (·.2) := by
    apply find_ok
    simp [global,alloc.collections.btree.map.BTreeMap.get,alloc.collections.btree.map.BTreeMap.get_key_value,ran]
  rw [is,cut.join]
  constructor
  · intro e
    obtain ⟨⟨k',g'⟩,rfl,rfl⟩ := Option.map_eq_some_iff.mp e
    cases one_key law (cut.equal _ rfl)
    simp
  · intro m
    simp only [List.mem_append,Option.mem_toList] at m
    rcases m with (m | m) | m
    · exact absurd (cut.before _ m) (Nat.lt_irrefl _)
    · rw [m]; rfl
    · exact absurd (cut.after _ m) (Nat.lt_irrefl _)

/-! ### What the start function sets -/

/-- Whether the start function gives the symbol's global its value. -/
def Late (p : Patcher) (object : Nat → Nat) (k : Key) : Bool :=
  !outer p k && !(records p object).apart (row k) && !(((records p object).symbol (row k)).func && ((records p object).value (row k)).any (records p object).stub)

def sight (x : Std.U32 × bald_wasm_shared.shared.Address) : Nat × Computed := (x.1.val,computed x.2)

/-- What the list has for a symbol: its global, and its address. -/
def Set (p : Patcher) (object : Nat → Nat) (bases : stores.Bases) (x : Key × Std.U32) (y : Nat × Computed) : Prop :=
  y.1 = x.2.val ∧ (records p object).target (loader p bases) (row x.1) 0 = some y.2

abbrev Found := Std.U32 × bald_wasm_shared.shared.Address

/-- What a round adds for the symbol, if there is no error. -/
theorem added {k : Key} {g : Std.U32} {rest : List (Key × Std.U32)} {acc : alloc.vec.Vec Found} {r}
    (run : (do
      let r1 ← stores.Patcher.target_address p bases k 0#i64
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let acc1 ← alloc.vec.Vec.push acc (g,val)
        ok (ControlFlow.cont (rest,acc1))
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
        ok (ControlFlow.done (r2,acc))) = ok r) :
    (∃ e, r = .done (.Err e,acc)) ∨ ∃ v acc', stores.Patcher.target_address p bases k 0#i64 = ok (.Ok v) ∧ acc'.val = acc.val++[(g,v)] ∧ r = .cont (rest,acc') := by
  obtain ⟨r1,ha,run⟩ := bind_ok_ex run
  cases r1 with
  | Err x =>
    simp only [branch_err,bind_ok,passes] at run
    exact .inl ⟨_,(ok_inj run).symm⟩
  | Ok a =>
    simp only [branch_ok,bind_ok] at run
    obtain ⟨acc',hp,run⟩ := bind_ok_ex run
    exact .inr ⟨a,acc',ha,PartialLoop.pushed _ hp,(ok_inj run).symm⟩

/-- **One symbol.** -/
theorem late_ok {k : Key} {g : Std.U32} {rest : List (Key × Std.U32)} {acc : alloc.vec.Vec Found} {r}
    (run : addresses.Patcher.global_addresses_loop.body p p.address_limit p.tls_base p.tls_debug p.weak_start p.weak_end bases ((k,g)::rest) acc = ok r) :
    Late p object k = false ∧ r = .cont (rest,acc) ∨ Late p object k = true ∧
      ((∃ e, r = .done (.Err e,acc)) ∨ ∃ v acc', stores.Patcher.target_address p bases k 0#i64 = ok (.Ok v) ∧ acc'.val = acc.val++[(g,v)] ∧ r = .cont (rest,acc')) := by
  unfold addresses.Patcher.global_addresses_loop.body at run
  replace run := bind_ok_ex run
  obtain ⟨⟨o,l⟩,first,run⟩ := run
  cases ok_inj (first.symm.trans (show _ = ok (some (k,g),rest) from rfl))
  simp only [uncurry_apply_pair] at run
  obtain ⟨b,hb,run⟩ := bind_ok_ex run
  have hb : b = outer p k := (contains _ _ hb).symm
  unfold Late
  split at run
  · next yes => exact .inl ⟨by rw [← hb,yes]; rfl,(ok_inj run).symm⟩
  next no =>
  rw [← hb,show b = false by simpa using no]
  obtain ⟨os,hos,run⟩ := bind_ok_ex run
  have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects,eq_comm] using hos
  subst this
  obtain ⟨i,i1⟩ := k
  obtain ⟨o,ho,run⟩ := bind_ok_ex run
  obtain ⟨s,hs,run⟩ := bind_ok_ex run
  have symbol := symbol_ok (object := object) (t := (i,i1)) (at_ok ho) (at_ok hs)
  unfold Records.apart
  rw [symbol]
  -- The part for thread-locals, which is there for functions and for others.
  have tail : ∀ {r}, (do
      let b2 ← bald_wasm_options.Options.multithreaded p.opts
      if b2 then do
        let o2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Object) p.inputs.objects i
        let s1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Symbol) o2.symbols i1
        let i6 ← lift (s1.flags &&& 256#u32)
        if i6 = 0#u32 then do
          let r1 ← stores.Patcher.target_address p bases (i,i1) 0#i64
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val => do
            let acc1 ← alloc.vec.Vec.push acc (g,val)
            ok (ControlFlow.cont (rest,acc1))
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
            ok (ControlFlow.done (r2,acc))
        else ok (ControlFlow.cont (rest,acc))
      else do
        let r1 ← stores.Patcher.target_address p bases (i,i1) 0#i64
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => do
          let acc1 ← alloc.vec.Vec.push acc (g,val)
          ok (ControlFlow.cont (rest,acc1))
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
          ok (ControlFlow.done (r2,acc))) = ok r →
      ((records p object).threads && (resolved o s).marked) = true ∧ r = .cont (rest,acc) ∨ ((records p object).threads && (resolved o s).marked) = false ∧
        ((∃ e, r = .done (.Err e,acc)) ∨ ∃ v acc', stores.Patcher.target_address p bases (i,i1) 0#i64 = ok (.Ok v) ∧ acc'.val = acc.val++[(g,v)] ∧ r = .cont (rest,acc')) := by
    intro r run
    obtain ⟨m,hm,run⟩ := bind_ok_ex run
    rw [threads_ok hm]
    split at run
    · next yes =>
      rw [yes,Bool.true_and]
      rw [ho,bind_ok,hs,bind_ok] at run
      simp only [lift,bind_ok] at run
      split at run
      · next plain =>
        have : (resolved o s).marked = false := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne,UScalar.val_and] using plain
        exact .inr ⟨this,added run⟩
      · next marked =>
        have : (resolved o s).marked = true := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne,UScalar.val_and] using marked
        exact .inl ⟨this,(ok_inj run).symm⟩
    · next no =>
      rw [show m = false by simpa using no]
      exact .inr ⟨rfl,added run⟩
  split at run
  · next kind =>
    have func : (resolved o s).func = true := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne] using kind
    obtain ⟨v,hv,run⟩ := bind_ok_ex run
    obtain ⟨c,hc,run⟩ := bind_ok_ex run
    rw [func,value_of hv]
    have stub : (v.map (·.val)).any (records p object).stub = c := by
      cases v with
      | none => cases ok_inj hc; rfl
      | some v =>
        have : Patcher.is_stub p v = ok c := by
          simpa [core.option.Option.is_some_and,addresses.Patcher.global_addresses.closure.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool,
            addresses.Patcher.global_addresses.closure.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool.call_once] using hc
        simp [stub_ok (object := object) this]
    rw [stub]
    split at run
    · next yes => exact .inl ⟨by rw [yes]; simp,(ok_inj run).symm⟩
    · next no =>
      rw [show c = false by simpa using no]
      rcases tail run with ⟨a,b⟩ | ⟨a,b⟩
      · exact .inl ⟨by rw [a]; rfl,b⟩
      · exact .inr ⟨by rw [a]; rfl,b⟩
  · next kind =>
    have func : (resolved o s).func = false := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne] using kind
    rw [func]
    rcases tail run with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨by rw [a]; rfl,b⟩
    · exact .inr ⟨by rw [a]; rfl,b⟩

/-- **The list gets that for each late symbol,** in the order of the map. -/
theorem sets_ok {before out : alloc.vec.Vec Found} {wide : Bool} (top : WasmField.Limit wide p.address_limit)
    (run : addresses.Patcher.global_addresses p bases before = ok (.Ok (),out)) :
    ∃ new, out.val = before.val++new ∧ List.Forall₂ (Set p object bases) (p.got.entries.filter fun x => Late p object x.1) (new.map sight) := by
  unfold addresses.Patcher.global_addresses at run
  obtain ⟨it,hi,run⟩ := bind_ok_ex run
  cases ok_inj (hi.symm.trans (show _ = ok p.got.entries from rfl))
  unfold addresses.Patcher.global_addresses_loop at run
  refine PartialLoop.returns (inv := fun x : List (Key × Std.U32) × alloc.vec.Vec Found =>
      ∃ passed new, p.got.entries = passed++x.1 ∧ x.2.val = before.val++new ∧
        List.Forall₂ (Set p object bases) (passed.filter fun x => Late p object x.1) (new.map sight))
    (post := fun r => ∀ out, r = (.Ok (),out) → ∃ new, out.val = before.val++new ∧
      List.Forall₂ (Set p object bases) (p.got.entries.filter fun x => Late p object x.1) (new.map sight))
    ?_ ⟨[],[],rfl,by simp,.nil⟩ run out rfl
  rintro ⟨l,acc⟩ r ⟨passed,new,parts,has,each⟩ step
  simp only [uncurry_apply_pair] at step
  dsimp only at parts has
  cases l with
  | nil =>
    unfold addresses.Patcher.global_addresses_loop.body at step
    obtain ⟨⟨o,l⟩,first,step⟩ := bind_ok_ex step
    cases ok_inj (first.symm.trans (show _ = ok (none,[]) from rfl))
    cases ok_inj step
    rintro out ⟨⟩
    rw [List.append_nil] at parts
    exact ⟨new,has,parts ▸ each⟩
  | cons x l =>
    obtain ⟨k,g⟩ := x
    have grown : p.got.entries = (passed++[(k,g)])++l := by rw [parts,List.append_assoc]; rfl
    rcases late_ok (object := object) step with ⟨no,rfl⟩ | ⟨yes,⟨e,rfl⟩ | ⟨v,acc',target,has',rfl⟩⟩
    · refine ⟨passed++[(k,g)],new,grown,has,?_⟩
      rw [List.filter_append,List.filter_cons_of_neg (by simpa using no)]
      simpa using each
    · rintro out ⟨⟩
    · refine ⟨passed++[(k,g)],new++[(g,v)],grown,by dsimp only; rw [has',has,List.append_assoc],?_⟩
      rw [List.filter_append,List.map_append]
      refine List.rel_append each ?_
      rw [List.filter_cons_of_pos (by simpa using yes)]
      exact .cons ⟨rfl,target_ok top target⟩ .nil


/-! ### What each thread sets -/

/-- What the other list has: the global of a thread-local, and its place in the block. -/
def Placed (p : Patcher) (object : Nat → Nat) (x : Key × Std.U32) (y : Std.U32 × Std.U64) : Prop :=
  y.1 = x.2 ∧ ∃ n, (records p object).value (row x.1) = some n ∧ y.2.val = n-p.tls_base.val

def Own (p : Patcher) (object : Nat → Nat) (k : Key) : Bool :=
  !outer p k && (records p object).apart (row k) && !((records p object).symbol (row k)).undefined

theorem entries_yield {K V : Type} (l : List (K × V)) :
    (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V).Yields l l := by
  induction l with
  | nil => exact .nil (t := []) rfl
  | cons x l ih => exact .cons (t := l) rfl ih

/-- **Each thread sets the globals of its thread-locals**, by their places in the block. -/
theorem places_ok {out : alloc.vec.Vec (Std.U32 × Std.U64)} (run : addresses.Patcher.thread_addresses p = ok out)
    (room : ∀ x ∈ p.got.entries, Own p object x.1 = true → ∀ n, (records p object).value (row x.1) = some n → p.tls_base.val ≤ n) :
    List.Forall₂ (Placed p object) (p.got.entries.filter fun x => Own p object x.1) out.val := by
  unfold addresses.Patcher.thread_addresses at run
  obtain ⟨it,hi,run⟩ := bind_ok_ex run
  cases ok_inj (hi.symm.trans (show _ = ok p.got.entries from rfl))
  obtain ⟨f,hf,run⟩ := bind_ok_ex run
  cases ok_inj (hf.symm.trans (show _ = ok ⟨p.got.entries,p⟩ from rfl))
  obtain ⟨m,hm,run⟩ := bind_ok_ex run
  cases ok_inj (hm.symm.trans (show _ = ok ⟨⟨p.got.entries,p⟩,p⟩ from rfl))
  have all := CollectKept.collected (g := p) ?_ ?_ (entries_yield p.got.entries) (fun x : Key × Std.U32 => Own p object x.1) ?_ run
  · have both := (List.forall₂_and_left (p := fun x => x ∈ p.got.entries.filter fun x => Own p object x.1) _ _).mpr ⟨fun x m => m,all⟩
    refine both.imp fun x y h => ?_
    obtain ⟨m,h⟩ := h
    obtain ⟨k,g⟩ := x
    have mx := m
    obtain ⟨mx,own⟩ := List.mem_filter.mp mx
    change addresses.Patcher.thread_addresses.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared3PairUsizeUsizeShared4U32PairU32U64.call_mut p (k,g) = _ at h
    unfold addresses.Patcher.thread_addresses.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared3PairUsizeUsizeShared4U32PairU32U64.call_mut at h
    simp only [uncurry_apply_pair] at h
    obtain ⟨v,hv,h⟩ := bind_ok_ex h
    obtain ⟨d,hd,h⟩ := bind_ok_ex h
    cases ok_inj h
    have value : (records p object).value (row k) = some v.val := by
      unfold bald_wasm_values.values.SymbolValues.Insts.CoreOpsIndexIndexShared0PairUsizeUsizeU64.index at hv
      obtain ⟨x,hx,hv⟩ := bind_ok_ex hv
      rw [value_of hx]
      cases x with
      | none => simp [core.option.Option.expect] at hv
      | some x => simp only [core.option.Option.expect] at hv; cases ok_inj hv; rfl
    have low := room _ mx own _ value
    exact ⟨rfl,_,value,by first | exact minus (.inl hd) low | exact minus (.inr hd) low⟩
  · rintro f ⟨k,g⟩ b f' h
    change addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut f (k,g) = _ at h
    unfold addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut at h
    simp only [uncurry_apply_pair] at h
    obtain ⟨b,_,h⟩ := bind_ok_ex h
    split at h
    · obtain ⟨b,_,h⟩ := bind_ok_ex h
      split at h
      · cases ok_inj h; rfl
      · obtain ⟨_,_,h⟩ := bind_ok_ex h
        obtain ⟨_,_,h⟩ := bind_ok_ex h
        obtain ⟨_,_,h⟩ := bind_ok_ex h
        obtain ⟨b,_,h⟩ := bind_ok_ex h
        split at h
        · cases ok_inj h; rfl
        · obtain ⟨_,_,h⟩ := bind_ok_ex h
          obtain ⟨_,_,h⟩ := bind_ok_ex h
          obtain ⟨_,_,h⟩ := bind_ok_ex h
          cases ok_inj h; rfl
    · cases ok_inj h; rfl
  · rintro f ⟨k,g⟩ b f' h
    change addresses.Patcher.thread_addresses.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared3PairUsizeUsizeShared4U32PairU32U64.call_mut f (k,g) = _ at h
    unfold addresses.Patcher.thread_addresses.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared3PairUsizeUsizeShared4U32PairU32U64.call_mut at h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_,_,h⟩ := bind_ok_ex h
    obtain ⟨_,_,h⟩ := bind_ok_ex h
    cases ok_inj h; rfl
  · rintro ⟨⟨i,i1⟩,g⟩ b h
    change addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut p ((i,i1),g) = _ at h
    unfold addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut at h
    simp only [uncurry_apply_pair] at h
    obtain ⟨m,hm,h⟩ := bind_ok_ex h
    show Own p object (i,i1) = b
    unfold Own Records.apart
    rw [threads_ok hm]
    split at h
    case isFalse no => cases ok_inj h; rw [show m = false by simpa using no]; simp
    next yes =>
    rw [yes]
    obtain ⟨c,hc,h⟩ := bind_ok_ex h
    have hc : c = outer p (i,i1) := (contains _ _ hc).symm
    rw [← hc]
    split at h
    · next yes => cases ok_inj h; rw [yes]; rfl
    next no =>
    rw [show c = false by simpa using no]
    obtain ⟨os,hos,h⟩ := bind_ok_ex h
    have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects,eq_comm] using hos
    subst this
    obtain ⟨o,ho,h⟩ := bind_ok_ex h
    obtain ⟨s,hs,h⟩ := bind_ok_ex h
    rw [symbol_ok (object := object) (t := (i,i1)) (at_ok ho) (at_ok hs)]
    obtain ⟨u,hu,h⟩ := bind_ok_ex h
    cases undefined_ok hu
    split at h
    · next missing =>
      have missing : (resolved o s).undefined = true := by simpa [resolved] using missing
      cases ok_inj h
      rw [missing]; simp
    · next there =>
      have there : (resolved o s).undefined = false := by simpa [resolved] using there
      rw [ho,bind_ok,hs,bind_ok] at h
      simp only [lift,bind_ok] at h
      cases ok_inj h
      rw [there]
      by_cases plain : s.flags &&& 256#u32 = 0#u32
      · have : (resolved o s).marked = false := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne,UScalar.val_and] using plain
        rw [this,plain]; rfl
      · have : (resolved o s).marked = true := by simpa [resolved,UScalar.eq_equiv,bne_iff_ne,UScalar.val_and] using plain
        rw [this,bne_iff_ne.mpr plain]; rfl

/-! ### Both lists -/

/-- What stays of a list if symbols that share a global are left out: nothing else, and each global. -/
structure Settled (all sets : List (Nat × Computed)) : Prop where
  from_ : ∀ x ∈ sets, x ∈ all
  each : ∀ x ∈ all, ∃ y ∈ sets, y.1 = x.1

private theorem kept_each {β : Type} {R : Nat × β → Nat × β → Prop} [DecidableRel R] (is : ∀ a b, R a b ↔ a.1 ≠ b.1) :
    ∀ (l : List (Nat × β)) (a : Nat × β), ∀ x ∈ a::l, ∃ y ∈ l.destutter' R a, y.1 = x.1 := by
  intro l
  induction l with
  | nil => intro a x m; obtain rfl := List.mem_singleton.mp m; exact ⟨_,by simp,rfl⟩
  | cons b l ih =>
    intro a x m
    rw [List.destutter'_cons]
    split
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,List.mem_cons_self,rfl⟩
      · obtain ⟨y,my,e⟩ := ih b x m; exact ⟨y,List.mem_cons_of_mem _ my,e⟩
    · next same =>
      have same : a.1 = b.1 := by simpa [is] using same
      rcases List.mem_cons.mp m with rfl | m
      · exact ih _ _ List.mem_cons_self
      rcases List.mem_cons.mp m with rfl | m
      · obtain ⟨y,my,e⟩ := ih a a List.mem_cons_self; exact ⟨y,my,e.trans same⟩
      · exact ih a x (List.mem_cons_of_mem _ m)

private theorem rising {l : List (Nat × Computed)} (sorted : l.Pairwise fun a b => a.1 ≤ b.1) : (l.destutter fun a b => a.1 ≠ b.1).Pairwise fun a b => a.1 < b.1 := by
  have chain := List.isChain_destutter (R := fun a b : Nat × Computed => a.1 ≠ b.1) l
  have order := sorted.sublist (List.destutter_sublist (fun a b : Nat × Computed => a.1 ≠ b.1) l)
  generalize l.destutter (fun a b => a.1 ≠ b.1) = l at chain order
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp order
    refine List.pairwise_cons.mpr ⟨fun b mb => ?_,ih chain.tail h2⟩
    cases l with
    | nil => cases mb
    | cons c l =>
      have ne : a.1 ≠ c.1 := (List.isChain_cons_cons.mp chain).1
      have ac := h1 c List.mem_cons_self
      rcases List.mem_cons.mp mb with rfl | mb
      · omega
      · have := (List.pairwise_cons.mp h2).1 b mb; omega

/-- **Sorting the new items by their globals, and dropping each that has the global of the last one, settles a list.** Then each global is set once. `front` has
the base of thread-locals, or nothing. This is what `image::image` does with `sort_unstable_by_key` and `dedup_by_key`. -/
theorem settles {front new tail : List (Nat × Computed)} (perm : tail.Perm new) (sorted : tail.Pairwise fun a b => a.1 ≤ b.1) (short : front.length ≤ 1)
    (fresh : ∀ x ∈ front, ∀ y ∈ new, y.1 ≠ x.1) :
    Settled (front++new) ((front++tail).destutter fun a b => a.1 ≠ b.1) ∧ ((front++tail).destutter fun a b => a.1 ≠ b.1).Pairwise fun a b => a.1 ≠ b.1 := by
  have mem : ∀ x, x ∈ front++tail ↔ x ∈ front++new := fun x => by simp [perm.mem_iff]
  refine ⟨⟨fun x m => (mem x).mp ((List.destutter_sublist (fun a b : Nat × Computed => a.1 ≠ b.1) _).subset m),fun x m => ?_⟩,?_⟩
  · have m := (mem x).mpr m
    cases e : front++tail with
    | nil => rw [e] at m; cases m
    | cons a l => rw [e] at m; exact kept_each (R := fun a b : Nat × Computed => a.1 ≠ b.1) (fun _ _ => Iff.rfl) l a x m
  · match front, short with
    | [], _ => exact (rising sorted).imp Nat.ne_of_lt
    | [a], _ =>
      cases tail with
      | nil => exact List.pairwise_singleton _ _
      | cons b l =>
        have ne : a.1 ≠ b.1 := (fresh a List.mem_cons_self b (perm.mem_iff.mp List.mem_cons_self)).symm
        show (List.destutter' (fun a b : Nat × Computed => a.1 ≠ b.1) a (b::l)).Pairwise _
        rw [List.destutter'_cons,ite_eq_left ne]
        refine List.pairwise_cons.mpr ⟨fun y my => ?_,(rising sorted).imp Nat.ne_of_lt⟩
        exact (fresh a List.mem_cons_self y (perm.mem_iff.mp ((List.destutter_sublist (fun a b : Nat × Computed => a.1 ≠ b.1) (b::l)).subset my))).symm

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

/-- **These are the lists that the claim asks for.** `before` has what the start function sets already, the base of thread-locals, and `sets` what `settles` is about. -/
theorem lists_ok {named : WasmLink.Meaning.Row → Prop} {before : alloc.vec.Vec Found} {sets : List (Nat × Computed)} {places : alloc.vec.Vec (Std.U32 × Std.U64)}
    {wide : Bool} (top : WasmField.Limit wide p.address_limit)
    (homes : Homed p (fun a b => Alike (records p object) (loader p bases) (row a) (row b)))
    (is : if (records p object).pic then ∃ out, addresses.Patcher.global_addresses p bases before = ok (.Ok (),out) ∧ Settled (out.val.map sight) sets else sets = [])
    (run : addresses.Patcher.thread_addresses p = ok places)
    -- What `resolve` gives is a row.
    (rows : ∀ t, named t → ∃ k, t = row k)
    (fresh : ∀ x ∈ before.val, ∀ k g, find (global p.got k) = some g → outer p k = false → g ≠ x.1)
    (room : ∀ x ∈ p.got.entries, Own p object x.1 = true → ∀ n, (records p object).value (row x.1) = some n → p.tls_base.val ≤ n) :
    (records p object).Sets (loader p bases) named sets (places.val.map fun x => (x.1.val,x.2.val)) := by
  obtain ⟨order,law,sorted⟩ := homes.sorted
  -- A named row with a global of the module's own.
  have entry : ∀ t g, named t → (records p object).got t = some g → (records p object).dynamic t = false →
      ∃ k g', t = row k ∧ g'.val = g ∧ find (global p.got k) = some g' ∧ outer p k = false := by
    intro t g hn got dynamic
    obtain ⟨k,rfl⟩ := rows t hn
    simp only [records,key_row] at got dynamic
    obtain ⟨g',hg,rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨k,g',rfl,rfl,hg,dynamic⟩
  -- What is in the list comes from the map, and has the address of a symbol with the same global.
  have source : ∀ t g v, named t → (records p object).got t = some g → (records p object).dynamic t = false → (g,v) ∈ sets →
      (records p object).pic = true ∧ ∃ k, Alike (records p object) (loader p bases) t (row k) ∧ Late p object k = true ∧ outer p k = false ∧
        (records p object).target (loader p bases) (row k) 0 = some v := by
    intro t g v hn got dynamic mem
    obtain ⟨k,g',rfl,rfl,hk,out_⟩ := entry t g hn got dynamic
    split at is
    case isFalse => rw [is] at mem; cases mem
    next pic =>
    refine ⟨pic,?_⟩
    obtain ⟨out,ran,settled⟩ := is
    obtain ⟨new,all,each⟩ := sets_ok (object := object) top ran
    have m := settled.from_ _ mem
    rw [all,List.map_append] at m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨x,mx,e⟩ := List.mem_map.mp m
      exact absurd (UScalar.eq_of_val_eq (congrArg Prod.fst e).symm) (fresh x mx _ _ hk out_)
    obtain ⟨⟨x,gx⟩,mx,same,target⟩ := (matched each).2 _ m
    obtain ⟨mx,late⟩ := List.mem_filter.mp mx
    have hx := (listed_iff law sorted).mpr mx
    have ox : outer p x = false := by simp only [Late,Bool.and_eq_true,Bool.not_eq_true'] at late; exact late.1.1
    cases UScalar.eq_of_val_eq same
    exact ⟨x,homes.alike _ _ _ hk hx out_ ox,late,ox,target⟩
  constructor
  · intro t g hn got dynamic apart pic null
    obtain ⟨k,g',rfl,rfl,hk,out_⟩ := entry t g hn got dynamic
    have late : Late p object k = true := by
      unfold Late
      unfold Records.null at null
      rw [out_,apart]
      cases f : ((records p object).symbol (row k)).func with
      | false => rfl
      | true =>
        rw [f] at null
        cases v : (records p object).value (row k) with
        | none => rfl
        | some v => rw [v] at null; simpa using null
    have settled := by rw [ite_eq_left pic] at is; exact is
    obtain ⟨out,ran,settled⟩ := settled
    obtain ⟨new,all,each⟩ := sets_ok (object := object) top ran
    obtain ⟨y,my,e,_⟩ := (matched each).1 (k,g') (List.mem_filter.mpr ⟨(listed_iff law sorted).mp hk,late⟩)
    obtain ⟨⟨g1,v⟩,mz,ez⟩ := settled.each y (by rw [all,List.map_append]; exact List.mem_append_right _ my)
    obtain rfl : g1 = g'.val := ez.trans e
    obtain ⟨_,x,same,_,_,target⟩ := source (row k) _ v hn got dynamic mz
    refine ⟨v,?_,mz⟩
    rcases same with e | ⟨_,_,_,_,t⟩
    · rw [e]; exact target
    · rw [t null]; exact target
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
    have own : Own p object k = true := by unfold Own; rw [out_,apart,there]; rfl
    obtain ⟨y,my,first,n,value,place⟩ := (matched (places_ok run room)).1 (k,g') (List.mem_filter.mpr ⟨(listed_iff law sorted).mp hk,own⟩)
    exact ⟨n,value,room _ ((listed_iff law sorted).mp hk) own n value,List.mem_map.mpr ⟨y,my,by rw [place,first]; rfl⟩⟩

#print axioms lists_ok
#print axioms settles
#print axioms late_ok
#print axioms sets_ok
#print axioms places_ok
end WasmPatch
