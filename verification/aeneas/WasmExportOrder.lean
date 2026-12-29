import WasmExportList

/-! Sorting the exports moves them, and does nothing else. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList
namespace WasmExportOrder
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A comparison that always returns, by an order. -/
def Lawful {T : Type} (cmp : T → T → Result Ordering) : Prop := ∃ f : T → T → Ordering, Std.TransCmp f ∧ ∀ a b, cmp a b = ok (f a b)

theorem Lawful.order {T K : Type} {cmp : K → K → Result Ordering} (h : Lawful cmp) (key : T → K) (xs : List T) :
    ∃ below, bald_par.sort.Order (fun a b => cmp (key a) (key b)) xs below := by
  obtain ⟨f,law,is⟩ := h
  refine ⟨fun a b => f (key a) (key b) == .lt,?_,?_,?_⟩
  · intro a _ b _
    exact ⟨_,is _ _,by simp⟩
  · intro a _ b _ lt
    have := Std.OrientedCmp.eq_swap (cmp := f) (a := key a) (b := key b)
    simp at lt ⊢
    rw [lt] at this
    intro gt
    rw [gt] at this
    cases this
  · intro a _ b _ c _ ab bc
    simp only [beq_eq_false_iff_ne,ne_eq] at *
    have h1 : (f (key a) (key b)).isLE := by
      rw [Std.OrientedCmp.eq_swap (cmp := f)]; cases h : f (key b) (key a) <;> simp_all
    have h2 : (f (key b) (key c)).isLE := by
      rw [Std.OrientedCmp.eq_swap (cmp := f)]; cases h : f (key c) (key b) <;> simp_all
    have := Std.TransCmp.isLE_trans h1 h2
    rw [Std.OrientedCmp.eq_swap (cmp := f)] at this
    cases h : f (key c) (key a) <;> simp_all

theorem stable_perm {T : Type} {cmp : T → T → Result Ordering} {s r : Slice T} (law : ∃ below, bald_par.sort.Order cmp s.val below)
    (h : bald_par.sort.stable cmp s = ok r) : r.val.Perm s.val := by
  unfold bald_par.sort.stable at h
  rw [dite_eq_left law] at h
  cases same h
  simpa using List.mergeSort_perm _ _

theorem keyed_back {T K F : Type} {key : T → Result (K × F)} : ∀ {xs : List T} {out : List (K × T)},
    (xs.mapM fun x => do let (k,_) ← key x; ok (k,x)) = ok out → out.map Prod.snd = xs := by
  intro xs
  induction xs with
  | nil => intro out h; cases same h; rfl
  | cons x xs ih =>
    intro out h
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    obtain ⟨ys,hys,h⟩ := bind_ok.mp h
    cases same h
    obtain ⟨⟨k,_⟩,_,hy⟩ := bind_ok.mp hy
    cases same hy
    simp [ih hys]

theorem number_lawful {ty : UScalarTy} {cmp : UScalar ty → UScalar ty → Result Ordering} (is : ∀ a b, cmp a b = ok (compare a.val b.val)) :
    Lawful cmp :=
  ⟨fun a b => compare a.val b.val,inferInstanceAs (Std.TransCmp (compareOn (fun a : UScalar ty => a.val))),is⟩

theorem u8_lawful : Lawful core.cmp.OrdU8.cmp := by
  refine number_lawful fun a b => ?_
  simp [core.cmp.impls.OrdU8.cmp]

theorem usize_lawful : Lawful core.cmp.OrdUsize.cmp := by
  refine number_lawful fun a b => ?_
  simp [core.cmp.impls.OrdUsize.cmp]

theorem bool_lawful : Lawful Bool.Insts.CoreCmpOrd.cmp :=
  ⟨fun a b => compare a.toNat b.toNat,inferInstanceAs (Std.TransCmp (compareOn Bool.toNat)),by
    intro a b; cases a <;> cases b <;> rfl⟩

theorem apart {T A : Type} {f : A → A → Ordering} (law : Std.TransCmp f) (key : T → A) :
    Std.TransCmp fun x y => f (key x) (key y) where
  eq_swap := law.eq_swap
  isLE_trans := law.isLE_trans

theorem pair_lawful {A B : Type} {a : core.cmp.Ord A} {b : core.cmp.Ord B} (ha : Lawful a.cmp) (hb : Lawful b.cmp) :
    Lawful (core.tuple.OrdPair.cmp a b) := by
  obtain ⟨f,lf,hf⟩ := ha
  obtain ⟨g,lg,hg⟩ := hb
  have := apart lf (Prod.fst : A × B → A)
  have := apart lg (Prod.snd : A × B → B)
  refine ⟨compareLex (fun x y => f x.1 y.1) (fun x y => g x.2 y.2),inferInstance,fun x y => ?_⟩
  simp only [core.tuple.OrdPair.cmp,hf,hg,bind_tc_ok,compareLex]
  cases f x.1 y.1 <;> rfl

theorem triple_lawful {A B C : Type} {a : core.cmp.Ord A} {b : core.cmp.Ord B} {c : core.cmp.Ord C} (ha : Lawful a.cmp)
    (hb : Lawful b.cmp) (hc : Lawful c.cmp) : Lawful (core.tuple.OrdTriple.cmp a b c) := by
  obtain ⟨f,lf,hf⟩ := ha
  obtain ⟨g,lg,hg⟩ := pair_lawful hb hc
  have := apart lf (Prod.fst : A × B × C → A)
  have := apart lg (Prod.snd : A × B × C → B × C)
  refine ⟨compareLex (fun x y => f x.1 y.1) (fun x y => g x.2 y.2),inferInstance,fun x y => ?_⟩
  simp only [core.tuple.OrdTriple.cmp,hf,hg,bind_tc_ok,compareLex]
  cases f x.1 y.1 <;> rfl

theorem rank_lawful : Lawful (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU8 core.cmp.OrdUsize core.cmp.OrdUsize).cmp :=
  triple_lawful u8_lawful usize_lawful usize_lawful

theorem sorted_perm {T F K : Type} {key : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K} (law : Lawful ord.cmp) {s r : Slice T}
    {f : F} (h : alloc.slice.Slice.sort_by_key key ord s f = ok r) : r.val.Perm s.val := by
  unfold alloc.slice.Slice.sort_by_key at h
  split at h
  · cases same h; exact .rfl
  · obtain ⟨keyed,all,h⟩ := bind_ok.mp h
    split at h
    · obtain ⟨out,sorted,h⟩ := bind_ok.mp h
      cases same h
      have back := keyed_back all
      have := (stable_perm (law.order Prod.fst _) sorted).map Prod.snd
      rw [Slice.from_val,back] at this
      simpa using this
    · simp at h

theorem cached_perm {T F K : Type} {key : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K} (law : Lawful ord.cmp) {s r : Slice T}
    {f : F} (h : alloc.slice.Slice.sort_by_cached_key key ord s f = ok r) : r.val.Perm s.val :=
  sorted_perm (key := key) law h

/-- Ranking keeps every export with its symbol. -/
theorem in_order_perm {exports : alloc.collections.btree.map.BTreeMap String Ref alloc.alloc.Global} {order : bald_wasm_export_order.ExportOrder}
    {objects : Slice bald_wasm_object.object.Object} {out}
    (h : in_order exports order objects = ok out) : (out.val.map Prod.snd).Perm exports.entries := by
  unfold in_order at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨ranked,walked,h⟩ := bind_ok.mp h
  obtain ⟨⟨s,back⟩,split_,h⟩ := bind_ok.mp h
  cases same split_
  obtain ⟨t,sorted,h⟩ := bind_ok.mp h
  have moved := sorted_perm rank_lawful sorted
  cases same h
  have all : ranked.val.map Prod.snd = exports.entries := by
    unfold in_order_loop at walked
    have := walk (view := fun v : List (String × Ref) => v)
      (fun es (b x : alloc.vec.Vec ((Std.U8 × Std.Usize × Std.Usize) × String × Ref)) =>
        x.val.map Prod.snd = b.val.map Prod.snd ++ es) ?_ ?_ _ _ _ _ rfl walked
    · simpa [alloc.vec.Vec.with_capacity] using this
    · intro i b r here go
      cases here
      unfold in_order_loop.body at go
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      cases same go
      exact ⟨_,rfl,by simp⟩
    · intro i b r t ts here go
      cases here
      unfold in_order_loop.body at go
      obtain ⟨_,e,go⟩ := bind_ok.mp go
      cases same e
      obtain ⟨_,_,go⟩ := bind_ok.mp go
      obtain ⟨_,pushed,go⟩ := bind_ok.mp go
      cases same go
      refine .inr ⟨_,_,rfl,rfl,fun x rest => ?_⟩
      rw [rest,push_vec pushed]
      simp
  rw [← all]
  exact moved.map _

theorem sort_perm {rows rows' : Slice Row} {ranks order wraps} (h : sort rows ranks order wraps = ok rows') : rows'.val.Perm rows.val := by
  unfold sort at h
  obtain ⟨b,_,h⟩ := bind_ok.mp h
  split at h
  · exact cached_perm rank_lawful h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    exact cached_perm (pair_lawful bool_lawful rank_lawful) h

#print axioms in_order_perm
#print axioms sort_perm
end WasmExportOrder
