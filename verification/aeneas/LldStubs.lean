import SlotUnion
import IfuncOrigins
/-! In LLD mode the names of an IFUNC get one slot in steps of their own. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases AllPaths
set_option linter.unusedSimpArgs false
namespace IfuncSlots
open MapLooks IfuncOrigins
open bald_got_key (GotTarget)
open bald_input_types (InputSymbolId)
open bald_iplt_table (IpltTable IpltSlotId)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- What the slots of the names have in common after a step that joins those of one origin. -/
structure United {O : Type} (origin : GotTarget → Option O) (Same : GotTarget → GotTarget → Prop) (t u : IpltTable) : Prop where
  stubs : Stubs (fun a b => ∃ c, Same a c ∧ Alike origin c b) u
  names : ∀ a, look u.slots a = none ↔ look t.slots a = none
  canonical : u.canonical = t.canonical
  resolver_words : u.resolver_words = t.resolver_words
  /-- Two names have one slot exactly if the first names of their old slots have one origin. -/
  one : ∀ a b s r i j, look t.slots a = some s → look t.slots b = some r → t.keys.val[s.val]? = some i → t.keys.val[r.val]? = some j → (look u.slots a = look u.slots b ↔ Alike origin i j)

noncomputable instance : DecidableEq InputSymbolId := Classical.decEq _

theorem symbol_eq (a b : InputSymbolId) : bald_input_types.InputSymbolId.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a,x⟩ := a
  obtain ⟨b,y⟩ := b
  show bald_input_types.InputSymbolId.Insts.CoreCmpPartialEqInputSymbolId.eq _ _ = _
  unfold bald_input_types.InputSymbolId.Insts.CoreCmpPartialEqInputSymbolId.eq
  by_cases f : a = b <;> simp [bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq,f]

/-- The input symbol that a name stands for, as `unify` finds it. -/
def source (r : origins.Origins (σ := σ)) : GotTarget → Option InputSymbolId
  | .Global id => match (origins.Origins.origin r id).match with | .ok o => o | _ => none
  | .Local file sym => some ⟨file,sym⟩

omit [ForeignCalls σ] in
theorem source_stands {r : origins.Origins (σ := σ)} (hk : Right r) {k : GotTarget} {s : InputSymbolId} (h : source r k = some s) : Stands r.resolution s k := by
  cases k with
  | Global id =>
    simp only [source] at h
    rw [origin_right hk] at h
    cases e : lld.origin r.resolution id <;> rw [e] at h <;> simp at h
    subst h
    exact origin_ok r.resolution id _ e s rfl
  | Local file sym => unfold source at h; simp at h; exact h.symm

omit [ForeignCalls σ] in
/-- **`unify` gives the names that stand for one input symbol one slot**, if the linker made any aliases. Other names of one resolver keep their slots. -/
theorem unified (r : bald_resolve_types.Resolution (σ := σ)) (o : origins.Origins (σ := σ)) {Same : GotTarget → GotTarget → Prop} (t : IpltTable) (h : Stubs Same t) :
    Every (lld.unify r o t) fun u => u = t ∧ (t.keys.val.length < 2 ∨ r.defsym_aliases.val = [] ∧ r.script_symbols.val = []) ∨ United (source o) Same t u := by
  have all : Every (lld.unify_origins bald_input_types.InputSymbolId.Insts.CoreCmpEq bald_input_types.InputSymbolId.Insts.CoreHashHash
      lld.unify.closure.Insts.CoreOpsFunctionFnMutTupleGotTargetOptionInputSymbolId t o) fun u => u = t ∧ (t.keys.val.length < 2 ∨ r.defsym_aliases.val = [] ∧ r.script_symbols.val = []) ∨ United (source o) Same t u := by
    refine (united _ _ _ o (source o) symbol_eq (fun g => ?_) t h).imp fun u ⟨a,b,c,d,e⟩ => .inr ⟨a,b,c,d,e⟩
    cases g with
    | Global id => exact Every.step fun a e => Every.value (by simp [source,e])
    | Local file sym => exact Every.known rfl (Every.value rfl)
  unfold lld.unify
  refine Every.either (fun few => Every.value (.inl ⟨rfl,.inl (by simpa using few)⟩)) (fun _ => ?_)
  refine Every.step fun b e1 => Every.either (fun x => ?_) (fun _ => all)
  refine Every.step fun b' e2 => Every.either (fun y => Every.value (.inl ⟨rfl,.inr ⟨?_,?_⟩⟩)) (fun _ => all)
  · subst x; simpa [alloc.vec.Vec.is_empty] using e1
  · subst y; simpa [alloc.vec.Vec.is_empty] using e2
#print axioms unified

abbrev Used (σ : Type) [Foreign σ] := origins.Origins (σ := σ) × core.ops.range.RangeInclusive bald_input_types.FileId × Slice (bald_input_types.ObjectFile (σ := σ))

/-- The place of a name's resolver, if its file is one of those in question. -/
def placed (c : Used σ) (g : GotTarget) : Option Place :=
  match (lld.share_places.closure.Insts.CoreOpsFunctionFnTupleGotTargetOptionTupleFileIdOptionSectionIdU64.call c g).match with
  | .ok o => o
  | _ => none

/-- If the search finds nothing, no numbered element passed the test. -/
theorem none_passes {T P : Type} (pred : core.ops.function.FnMut P (Std.Usize × T) Bool) (s : Slice T) (p : P) (own : ∀ x, Every (pred.call_mut p x) fun r => r.2 = p) :
    ∀ (left i : Nat) (c : Std.Usize), i + left = s.val.length → c.val = i →
      Every (core.iter.traits.iterator.Iterator.find.default (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter T)) pred ⟨⟨s,i⟩,c⟩ p) fun r => r.1 = none →
        ∀ (n : Nat) x, i ≤ n → s.val[n]? = some x → ∃ m : Std.Usize, m.val = n ∧ pred.call_mut p (m,x) = ok (false,p) := by
  intro left
  induction left with
  | zero =>
    intro i c len is
    exact fun _ _ _ n x more get => by have := (List.getElem?_eq_some_iff.1 get).1; omega
  | succ left ih =>
    intro i c len is
    unfold core.iter.traits.iterator.Iterator.find.default
    have at_ : i < s.val.length := by omega
    have next_ := (LoopRounds.item s i s.val[i] (s.val.drop (i+1)) (List.drop_eq_getElem_cons at_)).1
    obtain ⟨c',add,_,cv⟩ := Straight.plusSize c 1#usize (by have := s.property; scalar_tac)
    have cv : c'.val = i + 1 := by simpa [is] using cv
    refine looped_ (Every.known (x := (some (c,s.val[i]),⟨⟨s,i+1⟩,c'⟩)) ?_ (Every.step fun (yes,q) e2 => ?_))
    · show core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      simp only [next_,add,bind_ok,bind_tc_ok,uncurry]
    have : q = p := own _ _ e2
    subst this
    cases yes with
    | true => exact Every.value fun no => by cases no
    | false =>
      refine Every.value ((ih (i+1) c' (by omega) cv).imp fun r h no n x more get => ?_)
      by_cases here : n = i
      · subst here
        have : s.val[n] = x := (List.getElem?_eq_some_iff.1 get).2
        exact ⟨c,is,by rw [← this]; exact e2⟩
      · exact h no n x (by omega) get

omit [ForeignCalls σ] in
/-- `placed` is the place of the resolver, for files between the first and the last in question. -/
theorem placed_place {r : origins.Origins (σ := σ)} (hk : Right r) {files : Slice (bald_input_types.ObjectFile (σ := σ))} {lo hi : bald_input_types.FileId} {g : GotTarget} {p : Place}
    (h : resolver_place files r.resolution g = ok (some p)) (low : lo.val ≤ p.1.val) (high : p.1.val ≤ hi.val) : placed (r,⟨lo,hi,false⟩,files) g = some p := by
  have inside : ∀ f : bald_input_types.FileId, f = p.1 → core.ops.range.RangeInclusive.contains bald_input_types.FileId.Insts.CoreCmpPartialOrdFileId bald_input_types.FileId.Insts.CoreCmpPartialOrdFileId
      bald_input_types.FileId.Insts.CoreCmpPartialOrdFileId ⟨lo,hi,false⟩ f = ok true := by
    rintro f rfl
    have order : ∀ a b : bald_input_types.FileId, a.val ≤ b.val → core.cmp.PartialOrd.le_body bald_input_types.FileId.Insts.CoreCmpPartialOrdFileId.partial_cmp a b = ok true := by
      intro a b le_
      simp only [core.cmp.PartialOrd.le_body,bald_input_types.FileId.Insts.CoreCmpPartialOrdFileId.partial_cmp,bald_input_types.FileId.Insts.CoreCmpOrd.cmp,core.cmp.impls.OrdU32.cmp,bind_ok]
      rcases Nat.lt_or_eq_of_le le_ with less | same_
      · simp [compare,compareOfLessAndEq,less]
      · have : a = b := UScalar.eq_of_val_eq same_
        subst this; simp [compare,compareOfLessAndEq]
    simp [core.ops.range.RangeInclusive.contains,order _ _ low,order _ _ high]
  unfold placed
  have : lld.share_places.closure.Insts.CoreOpsFunctionFnTupleGotTargetOptionTupleFileIdOptionSectionIdU64.call (r,⟨lo,hi,false⟩,files) g = ok (some p) := by
    show (match g with | .Global id => _ | .Local file _ => _) = _
    cases g with
    | Global id =>
      have h' := h
      unfold resolver_place at h'
      cases e : lld.origin r.resolution id <;> simp only [e] at h' <;> try (simp at h'; done)
      rename_i o
      cases o with
      | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h'
      | some v =>
        have same_ : v.file = p.1 := by
          obtain ⟨s,_,_,l,is,_⟩ := place_ok files r.resolution _ _ h _ _ _ rfl
          rw [is,show s = v from Leads.one l (origin_ok r.resolution id _ e v rfl)]
        simp only [origin_right hk,e,bind_ok,core.option.Try.branch,inside _ same_,ite_true,place_right hk,h]
    | Local file sym =>
      have same_ : file = p.1 := by
        obtain ⟨s,_,_,l,is,_⟩ := place_ok files r.resolution _ _ h _ _ _ rfl
        rw [is,show s = ⟨file,sym⟩ from l]
      simp only [inside _ same_,bind_ok,ite_true,place_right hk,h]
  rw [this]; rfl

omit [ForeignCalls σ] in
theorem placed_call {c : Used σ} {g : GotTarget} {p : Place} (h : placed c g = some p) :
    lld.share_places.closure.Insts.CoreOpsFunctionFnTupleGotTargetOptionTupleFileIdOptionSectionIdU64.call c g = ok (some p) := by
  unfold placed at h
  cases e : lld.share_places.closure.Insts.CoreOpsFunctionFnTupleGotTargetOptionTupleFileIdOptionSectionIdU64.call c g <;> rw [e] at h <;> simp at h
  rw [h]

omit [ForeignCalls σ] in
theorem asked_keeps (c : lld.share_places.closure_1 (σ := σ)) (y : Std.Usize × GotTarget) :
    Every (lld.share_places.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared7GotTargetBool.call_mut c y) fun r => r.2 = c := by
  obtain ⟨c,s⟩ := c
  obtain ⟨n,g⟩ := y
  unfold lld.share_places.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared7GotTargetBool.call_mut
  exact Every.step fun _ _ => Every.step fun _ _ => Every.step fun _ _ => Every.value rfl

omit [ForeignCalls σ] in
/-- If the test says no for the first name of slot `m`, its place has this slot, or none. -/
theorem asked_no {c : Used σ} {places : Slice (Place × IpltSlotId)} {m : Std.Usize} {i : GotTarget} {p : Place} {x : IpltSlotId} (pi : placed c i = some p) (found_ : slot_at places p = ok (some x))
    (call : lld.share_places.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared7GotTargetBool.call_mut (c,places) (m,i) = ok (false,(c,places))) : x.val = m.val := by
  have call : (do
      let o ← lld.share_places.closure.Insts.CoreOpsFunctionFnTupleGotTargetOptionTupleFileIdOptionSectionIdU64.call c i
      let o1 ← core.option.Option.and_then lld.share_places.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleTupleFileIdOptionSectionIdU64OptionIpltSlotId o places
      let b ← core.option.Option.is_some_and lld.share_places.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleIpltSlotIdBool o1 m
      ok (b,((c,places) : lld.share_places.closure_1))) = ok (false,(c,places)) := call
  obtain ⟨k,k1,kv⟩ := index_slot x
  simp only [placed_call pi,bind_ok,core.option.Option.and_then,lld.share_places.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleTupleFileIdOptionSectionIdU64OptionIpltSlotId.call_once,found_,
    core.option.Option.is_some_and,lld.share_places.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleIpltSlotIdBool.call_once,k1,ok.injEq,Prod.mk.injEq] at call
  have : (k != m) = false := congrArg Prod.fst call
  have : k = m := by simpa using this
  rw [← kv,this]

omit [ForeignCalls σ] in
/-- **LLD mode gives all names of an IFUNC one slot if `places` has it**, which are the IFUNCs whose stub is their address. -/
theorem shared_lld (files : Slice (bald_input_types.ObjectFile (σ := σ))) (r : origins.Origins (σ := σ)) (places : Slice (Place × IpltSlotId)) {Same : GotTarget → GotTarget → Prop}
    (t : IpltTable) (h : Stubs Same t) :
    Every (lld.share_places files r t places) fun q => (q.1 = false → q.2 = t) ∧ ∀ first last, places.val.head? = some first → places.val.getLast? = some last →
      ((q.1 = true → United (placed (r,⟨first.1.1,last.1.1,false⟩,files)) Same t q.2) ∧
        ∀ a b s n i j p x, look t.slots a = some s → look t.slots b = some n → t.keys.val[s.val]? = some i → t.keys.val[n.val]? = some j →
          placed (r,⟨first.1.1,last.1.1,false⟩,files) i = some p → placed (r,⟨first.1.1,last.1.1,false⟩,files) j = some p → slot_at places p = ok (some x) → look q.2.slots a = look q.2.slots b) := by
  unfold lld.share_places
  refine Every.known (x := places.val.head?) rfl (Every.known (x := places.val.getLast?) (by simp [core.slice.Slice.last]) ?_)
  cases e1 : places.val.head? with
  | none => exact Every.value ⟨fun _ => rfl,fun _ _ no => by cases no⟩
  | some first =>
  cases e2 : places.val.getLast? with
  | none => exact Every.value ⟨fun _ => rfl,fun _ _ _ no => by cases no⟩
  | some last =>
  obtain ⟨⟨lo,_,_⟩,_⟩ := first
  obtain ⟨⟨hi,_,_⟩,_⟩ := last
  refine Every.known (x := ⟨lo,hi,false⟩) rfl (Every.known (x := ⟨alloc.vec.Vec.deref t.keys,0⟩) rfl (Every.known (x := ⟨⟨alloc.vec.Vec.deref t.keys,0⟩,0#usize⟩) rfl ?_))
  refine Every.step fun (several,_) e3 => ?_
  have united_ : Every (lld.unify_origins _ _ lld.share_places.closure.Insts.CoreOpsFunctionFnMutTupleGotTargetOptionTupleFileIdOptionSectionIdU64 t (r,⟨lo,hi,false⟩,files)) fun u =>
      United (placed (r,⟨lo,hi,false⟩,files)) Same t u :=
    (united _ (TupleTBC.Insts.CoreHashHash bald_input_types.FileId.Insts.CoreHashHash (core.option.Option.Insts.CoreHashHash bald_input_types.SectionId.Insts.CoreHashHash) U64.Insts.CoreHashHash)
      lld.share_places.closure.Insts.CoreOpsFunctionFnMutTupleGotTargetOptionTupleFileIdOptionSectionIdU64 (r,⟨lo,hi,false⟩,files) (placed (r,⟨lo,hi,false⟩,files)) place_eq
      (fun g => Every.step fun o e => Every.value (by simp [placed,e])) t h).imp fun u ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩
  refine Every.either (fun yes => Every.step fun u run => Every.value ⟨fun no => absurd (yes.symm.trans no) (by simp),fun f l ef el => ?_⟩) (fun no => Every.value ⟨fun _ => rfl,fun f l ef el => ⟨fun y => absurd y no,?_⟩⟩)
  · cases ef; cases el
    have u_ := united_ u run
    exact ⟨fun _ => u_,fun a b s n i j p x ha hb hi hj pi pj _ => (u_.one a b s n i j ha hb hi hj).2 (.inr ⟨p,pi,pj⟩)⟩
  · cases ef; cases el
    intro a b s n i j p x ha hb ki kj pi pj found_
    -- No name has another slot than its place, so both have that of their place.
    unfold core.iter.traits.iterator.Iterator.any.default at e3
    have at_ : ∀ (s : IpltSlotId) i, t.keys.val[s.val]? = some i → placed (r,⟨lo,hi,false⟩,files) i = some p → s = x := by
      intro s i ki pi
      cases e4 : core.iter.traits.iterator.Iterator.find.default (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter GotTarget))
          lld.share_places.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared7GotTargetBool ⟨⟨alloc.vec.Vec.deref t.keys,0⟩,0#usize⟩ ((r,⟨lo,hi,false⟩,files),places) <;>
        rw [e4] at e3 <;> try (simp at e3; done)
      rename_i q
      obtain ⟨u,w⟩ := q
      simp at e3
      have none_ : u = none := by
        have : several = false := by simpa using no
        rw [this] at e3
        simpa using e3.1
      obtain ⟨m,mv,call⟩ := none_passes lld.share_places.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared7GotTargetBool (alloc.vec.Vec.deref t.keys) ((r,⟨lo,hi,false⟩,files),places)
        (asked_keeps ((r,⟨lo,hi,false⟩,files),places)) t.keys.val.length 0 0#usize (by simp [alloc.vec.Vec.deref]) rfl _ e4
        none_ s.val i (Nat.zero_le _) (by simpa [alloc.vec.Vec.deref] using ki)
      exact (UScalar.eq_of_val_eq ((asked_no pi found_ call).trans mv)).symm
    rw [ha,hb,at_ s i ki pi,at_ n j kj pj]

omit [ForeignCalls σ] in
/-- So two names of one resolver have one slot, if `places` has it. Its files are those from the first to the last of `places`, which is sorted. -/
theorem one_slot_lld (files : Slice (bald_input_types.ObjectFile (σ := σ))) (r : origins.Origins (σ := σ)) (hk : Right r) (places : Slice (Place × IpltSlotId)) {Same : GotTarget → GotTarget → Prop}
    (t : IpltTable) (h : Stubs Same t) {first last : Place × IpltSlotId} (e1 : places.val.head? = some first) (e2 : places.val.getLast? = some last) {a b i j : GotTarget} {s n x : IpltSlotId} {p : Place}
    (sa : look t.slots a = some s) (sb : look t.slots b = some n) (ki : t.keys.val[s.val]? = some i) (kj : t.keys.val[n.val]? = some j)
    (pi : resolver_place files r.resolution i = ok (some p)) (pj : resolver_place files r.resolution j = ok (some p)) (low : first.1.1.val ≤ p.1.val) (high : p.1.val ≤ last.1.1.val) (has : slot_at places p = ok (some x)) :
    Every (lld.share_places files r t places) fun q => look q.2.slots a = look q.2.slots b :=
  (shared_lld files r places t h).imp fun _ q => (q.2 first last e1 e2).2 a b s n i j p x sa sb ki kj (placed_place hk pi low high) (placed_place hk pj low high) has
#print axioms shared_lld
#print axioms one_slot_lld
#print axioms none_passes
end IfuncSlots

namespace IfuncSlots
open MapLooks
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable)
variable {σ : Type} [Foreign σ]

/-- On a table ranked with one key per name the LLD pass compares the names
themselves. Missing origins never join distinct names. The early return is
excluded by the size and alias lists, independently of slot contents. -/
theorem ranked (r : bald_resolve_types.Resolution (σ := σ)) (o : origins.Origins (σ := σ))
    (t : IpltTable) (h : Stubs Eq t) (size : 2 ≤ t.keys.val.length)
    (aliases : r.defsym_aliases.val ≠ [] ∨ r.script_symbols.val ≠ []) :
    Every (lld.unify r o t) fun u =>
      (∀ k, look u.slots k = none ↔ look t.slots k = none) ∧
      (∀ k s, look u.slots k = some s → ∃ j, u.keys.val[s.val]? = some j ∧ Alike (source o) k j) ∧
      ∀ a b, look t.slots a ≠ none → look t.slots b ≠ none →
        (look u.slots a = look u.slots b ↔ Alike (source o) a b) := by
  refine (unified r o t h).imp fun u run => ?_
  rcases run with ⟨_,small | ⟨d,s⟩⟩ | joined
  · omega
  · exact False.elim (aliases.elim (· d) (· s))
  refine ⟨joined.names,fun k s m => ?_,fun a b x y => ?_⟩
  · obtain ⟨j,at_,_,rfl,same⟩ := joined.stubs.right k s m
    exact ⟨j,at_,same⟩
  · obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp x
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp y
    obtain ⟨_,ki,rfl⟩ := h.right a i hi
    obtain ⟨_,kj,rfl⟩ := h.right b j hj
    exact joined.one _ _ _ _ _ _ hi hj ki kj

#print axioms ranked
end IfuncSlots
