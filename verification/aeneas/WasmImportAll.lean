import WasmImportUse

/-! All imports of a module: what each undefined symbol gets, the linker's own imports, and what a shared library imports although it
defines it. `Kept` holds from the empty tables on, whatever is done with them. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_import_rows WasmImportTables WasmImportUse ParseRun
namespace WasmImportAll
variable {σ : Type} [Foreign σ] [Calls σ]
variable {s : Symbols} {f0 : List (Import × Std.U32)} {g0 : List Import} {t0 : List (Import × Std.U32)} {g : Ref → Use → Prop}

theorem read {T : Type} {v : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    cases same h
    simpa using e

/-- There are no imports at first. -/
theorem new_ok {t : Rows} (run : Rows.new ([] : List (Ref × Std.U64)) = ok t) : Kept s [] [] [] g t := by
  unfold Rows.new at run
  obtain ⟨a,ha,run⟩ := bind_ok.mp run
  obtain ⟨b,hb,run⟩ := bind_ok.mp run
  obtain ⟨c,hc,run⟩ := bind_ok.mp run
  obtain ⟨d,hd,run⟩ := bind_ok.mp run
  obtain ⟨e,he,run⟩ := bind_ok.mp run
  cases same run
  cases same (show ok ([] : List _) = ok a from ha)
  cases same (show ok ([] : List _) = ok c from hc)
  cases same (show ok ([] : List _) = ok d from hd)
  cases same (show ok (⟨[],false⟩ : alloc.collections.btree.map.BTreeMap _ _ _) = ok e from he)
  have none_ : b.names = ([] : List _) := by
    unfold bald_wasm_import_identities.FunctionImports.Insts.CoreDefaultDefault.default at hb
    obtain ⟨m,hm,hb⟩ := bind_ok.mp hb
    obtain ⟨v,hv,hb⟩ := bind_ok.mp hb
    cases same hb
    unfold hashbrown_1.map.HashMap.Insts.CoreDefaultDefault.default at hm
    exact (same hm).symm
  constructor <;> intro x hx <;> simp [none_] at hx

/-- **What every undefined symbol gets.** `g` has at least what `decide` returns. -/
theorem add_undefined_ok {F : Type} {inst : core.ops.function.FnMut F Ref (core.result.Result Use anyhow.Error)} {d : F} {refs : Slice Ref} {t u : Rows}
    (h : Kept s f0 g0 t0 g t) (room : Room refs.val.length t)
    (asked : ∀ r ∈ refs.val, ∀ d d' w, inst.call_mut d r = ok (.Ok w,d') → g r w)
    (run : Rows.add_undefined inst t s refs d = ok (.Ok (),u)) :
    Kept s f0 g0 t0 g u ∧ Later refs.val.length t u ∧
      ∀ r ∈ refs.val, ∀ y, Symbols.get s r = ok y → bald_wasm_object.object.Symbol.undefined y = ok true →
        ∃ d d' w, inst.call_mut d r = ok (.Ok w,d') ∧ Served s g u r w := by
  let Done (k : Nat) (u : Rows) : Prop := Kept s f0 g0 t0 g u ∧ Later k t u ∧
      ∀ j r, j < k → refs.val[j]? = some r → ∀ y, Symbols.get s r = ok y → bald_wasm_object.object.Symbol.undefined y = ok true →
        ∃ d d' w, inst.call_mut d r = ok (.Ok w,d') ∧ Served s g u r w
  have len : (Slice.len refs).val = refs.val.length := by simp
  have all : ∀ v : core.result.Result Unit anyhow.Error × Rows, Rows.add_undefined inst t s refs d = ok v → v.1 = .Ok () → Done refs.val.length v.2 := by
    intro v run
    unfold Rows.add_undefined Rows.add_undefined_loop at run
    refine PartialLoop.returns (fun x => x.1.end = Slice.len refs ∧ x.1.start.val ≤ refs.val.length ∧ Done x.1.start.val x.2.1) (fun v => v.1 = .Ok () → Done refs.val.length v.2)
      ?_ ⟨rfl,by simp,h,Later.refl _ t,fun j r hj => by simp at hj⟩ run
    rintro ⟨it,a,d⟩ out ⟨stop,low,kept,later,before⟩ step
    simp only at stop low kept later before
    unfold Rows.add_undefined_loop.body at step
    obtain ⟨⟨o,it'⟩,next,step⟩ := bind_ok.mp step
    by_cases more : it.start.val < it.end.val
    · obtain ⟨⟨x,y⟩,next',rfl,start,stop'⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec it more)
      cases same (next'.symm.trans next)
      rw [stop,len] at more
      obtain ⟨r,at_,step⟩ := bind_ok.mp step
      have here := read at_
      have mem := List.mem_of_getElem? here
      obtain ⟨y,get_,step⟩ := bind_ok.mp step
      have get_ : Symbols.get s r = ok y := get_
      obtain ⟨b,test,step⟩ := bind_ok.mp step
      cases b with
      | false =>
        cases same step
        refine ⟨stop'.trans stop,by simp only [start]; omega,kept,?_,?_⟩
        · rw [start]; exact later.trans (Later.refl 1 a)
        · intro j q hj hq z hz un
          rw [start] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact before j q hj hq z hz un
          · cases here.symm.trans hq
            cases same (get_.symm.trans hz)
            cases same (test.symm.trans un)
      | true =>
        obtain ⟨⟨w,d'⟩,decided,step⟩ := bind_ok.mp step
        obtain ⟨_,cf,step⟩ := bind_ok.mp step
        rcases branched.mp cf with ⟨w,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
        case inr =>
          obtain ⟨_,left_,step⟩ := bind_ok.mp step
          cases same step
          intro fine
          simp only at fine
          subst fine
          exact (residual left_).elim
        obtain ⟨⟨w',c⟩,add,step⟩ := bind_ok.mp step
        obtain ⟨_,cf,step⟩ := bind_ok.mp step
        rcases branched.mp cf with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
        case inr =>
          obtain ⟨_,left_,step⟩ := bind_ok.mp step
          cases same step
          intro fine
          simp only at fine
          subst fine
          exact (residual left_).elim
        cases same step
        have room : Room 1 a := by
          have := room.1; have := room.2.1; have := room.2.2
          have := later.functions.2; have := later.globals.2; have := later.tags.2
          exact ⟨by omega,by omega,by omega⟩
        obtain ⟨kept',later',served⟩ := add_ok kept room at_ (asked r mem _ _ _ decided) add
        refine ⟨stop'.trans stop,by simp only [start]; omega,kept',?_,?_⟩
        · rw [start]; exact later.trans later'
        · intro j q hj hq z hz un
          rw [start] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · obtain ⟨d,d',w,a,b⟩ := before j q hj hq z hz un
            exact ⟨d,d',w,a,b.later later'⟩
          · cases here.symm.trans hq
            exact ⟨_,_,_,decided,served⟩
    · have stopped : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none,it) := by
        simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,more]
      cases same (stopped.symm.trans next)
      cases same step
      rw [stop,len] at more
      have full : it.start.val = refs.val.length := by omega
      intro _
      rw [← full]
      exact ⟨kept,later,before⟩
  obtain ⟨kept,later,served⟩ := all _ run rfl
  refine ⟨kept,later,fun r mem => ?_⟩
  obtain ⟨j,here⟩ := List.getElem?_of_mem mem
  exact served j r (List.getElem?_eq_some_iff.mp here).1 here

/-! ## The linker's own -/

/-- An import that the linker itself needs. -/
theorem own_function_ok {t u : Rows} {n : Str} {ty : Std.U32} (h : Kept s f0 g0 t0 g t) (room : Room 1 t) (run : Rows.own_function t n ty = ok u) :
    Kept s (f0 ++ [(⟨env,n,0#u32⟩,ty)]) g0 t0 g u ∧ Later 1 t u ∧ u.functions.val = t.functions.val ++ [(⟨env,n,0#u32⟩,ty)] := by
  unfold Rows.own_function at run
  obtain ⟨i,wide,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,ids⟩,put,run⟩ := bind_ok.mp run
  obtain ⟨names,named,run⟩ := bind_ok.mp run
  obtain ⟨items,push,run⟩ := bind_ok.mp run
  cases same run
  cases insert_ok put
  obtain ⟨k,names_⟩ := names_insert named
  have items_ : items.val = t.functions.val ++ [(⟨env,n,0#u32⟩,ty)] := PartialLoop.pushed _ push
  have last : i.val = t.functions.val.length := by
    rw [← same wide,UScalar.cast_val_eq]
    simpa using Nat.mod_eq_of_lt (show t.functions.val.length < 2^32 by have := room.1; omega)
  have at_ : items.val[i.val]? = some (⟨env,n,0#u32⟩,ty) := by rw [items_,last]; simp
  have more : t.functions.val <+: items.val := ⟨_,items_.symm⟩
  have later : Later 1 t { t with functions := items, function_ids := ((env,n,ty),i) :: t.function_ids, function_names := names } :=
    { Later.refl 1 t with functions := ⟨more,by simp [items_]⟩ }
  refine ⟨{ h with functions := ?_, values := h.meant later, functionIds := ?_, functionNames := ?_ },later,items_⟩
  · intro x hx
    rw [items_] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (h.functions x hx).imp (List.mem_append_left _) id
    · exact .inl (List.mem_append_right _ hx)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_,at_,rfl⟩
    · obtain ⟨x,b,c⟩ := h.functionIds p hp
      exact ⟨x,still more b,c⟩
  · intro p hp
    rw [names_] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_,at_,rfl,.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨x,b,c⟩ := h.functionNames p hp
      exact ⟨x,still more b,c⟩

/-- A global that a loader sets for the whole module. -/
theorem base_ok {t u : Rows} {n : Str} {ty : Std.U32} (h : Kept s f0 g0 t0 g t) (room : Room 1 t) (run : Rows.base t n ty = ok u) :
    Kept s f0 (g0 ++ [⟨env,n,ty⟩]) t0 g u ∧ Later 1 t u ∧ u.globals.val = t.globals.val ++ [⟨env,n,ty⟩] := by
  unfold Rows.base at run
  obtain ⟨i,wide,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,ids⟩,put,run⟩ := bind_ok.mp run
  obtain ⟨items,push,run⟩ := bind_ok.mp run
  cases same run
  cases insert_ok put
  have items_ : items.val = t.globals.val ++ [⟨env,n,ty⟩] := PartialLoop.pushed _ push
  have last : i.val = t.globals.val.length := by
    rw [← same wide,UScalar.cast_val_eq]
    simpa using Nat.mod_eq_of_lt (show t.globals.val.length < 2^32 by have := room.2.1; omega)
  have at_ : items.val[i.val]? = some ⟨env,n,ty⟩ := by rw [items_,last]; simp
  have more : t.globals.val <+: items.val := ⟨_,items_.symm⟩
  have later : Later 1 t { t with globals := items, loaded := ((env,n),i) :: t.loaded } := { Later.refl 1 t with globals := ⟨more,by simp [items_]⟩ }
  refine ⟨{ h with own := ?_, globals := ?_, values := h.meant later, addresses := ?_, globalIds := ?_, globalNames := ?_, loaded := ?_ },later,items_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.own x hx
    · cases List.mem_singleton.mp hx; rfl
  · intro x hx
    rw [items_] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (h.globals x hx).imp (List.mem_append_left _) id
    · exact .inl (List.mem_append_right _ hx)
  · intro p hp
    obtain ⟨x,b,c⟩ := h.addresses p hp
    exact ⟨x,still more b,c⟩
  · intro p hp
    obtain ⟨x,b,c⟩ := h.globalIds p hp
    exact ⟨x,still more b,c⟩
  · intro p hp
    obtain ⟨x,r,b,c⟩ := h.globalNames p hp
    exact ⟨x,r,still more b,c⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_,at_,rfl,.inl (by simp)⟩
    · obtain ⟨x,b,c,e⟩ := h.loaded p hp
      exact ⟨x,still more b,c,e.imp (List.mem_append_left _) id⟩

/-! ## What a shared library defines and also imports -/

open Classical in
/-- Weak symbols of a kind that a loader can override. -/
noncomputable def weak (s : Symbols) (kind : Std.U8) (r : Ref) : Bool :=
  decide (∃ y, Symbols.get s r = ok y ∧ y.kind = kind ∧ bald_wasm_import_names.preemptible y = ok true)

/-- The row imports a global that the module defines. -/
def WeakGlobal (s : Symbols) (r : Ref) (x : Import) : Prop :=
  ∃ y o types k ty, Symbols.get s r = ok y ∧ s.objects.val[r.1.val]? = some o ∧ s.type_maps.val[r.1.val]? = some types ∧
    (o.globals.val.length ≤ y.index.val → k = y.index.val-o.globals.val.length) ∧ o.global_types.val[k]? = some ty ∧
    bald_wasm_value_types.remap_value ty (alloc.vec.Vec.deref types) = ok (.Ok x.ty) ∧ x.module = env ∧ bald_wasm_wrap.wrap.output_name s.opts y.name = ok x.name

def WeakTag (s : Symbols) (r : Ref) (x : Import × Std.U32) : Prop :=
  ∃ y o types k ty, Symbols.get s r = ok y ∧ s.objects.val[r.1.val]? = some o ∧ s.type_maps.val[r.1.val]? = some types ∧
    (o.tag_imports.val.length ≤ y.index.val → k = y.index.val-o.tag_imports.val.length) ∧ o.tags.val[k]? = some ty ∧
    types.val[ty.val]? = some x.2 ∧ x.1.module = env ∧ bald_wasm_wrap.wrap.output_name s.opts y.name = ok x.1.name

def WeakFunction (s : Symbols) (r : Ref) (x : Import × Std.U32) : Prop :=
  ∃ y types ty, Symbols.get s r = ok y ∧ s.type_maps.val[r.1.val]? = some types ∧ bald_wasm_resolution.link.function_type_index s.objects r = ok (.Ok ty) ∧
    types.val[ty.val]? = some x.2 ∧ x.1.module = env ∧ bald_wasm_wrap.wrap.output_name s.opts y.name = ok x.1.name

omit [Calls σ] in
open Classical in
theorem weak_yes {kind : Std.U8} {r : Ref} {y} (get_ : Symbols.get s r = ok y) (k : y.kind = kind) (p : bald_wasm_import_names.preemptible y = ok true) : weak s kind r = true :=
  decide_eq_true ⟨y,get_,k,p⟩

omit [Calls σ] in
open Classical in
theorem weak_no {kind : Std.U8} {r : Ref} {y} (get_ : Symbols.get s r = ok y) (no : ¬(y.kind = kind ∧ bald_wasm_import_names.preemptible y = ok true)) : weak s kind r = false := by
  refine decide_eq_false fun ⟨z,a,b⟩ => no ?_
  cases same (get_.symm.trans a)
  exact b

/-- One more symbol of the list. -/
theorem taken {l : List Ref} {i : Nat} {r : Ref} {α : Type} {R : Ref → α → Prop} {keep : Ref → Bool} {xs ys : List α} (at_ : l[i]? = some r)
    (h : List.Forall₂ R ((l.take i).filter keep) xs) (one : if keep r then ∃ x, ys = xs ++ [x] ∧ R r x else ys = xs) : List.Forall₂ R ((l.take (i+1)).filter keep) ys := by
  rw [List.take_add_one,at_,List.filter_append]
  split at one
  · rename_i k
    obtain ⟨x,rfl,row⟩ := one
    exact List.rel_append h (by simpa [k] using row)
  · rename_i k
    subst one
    simpa [k] using h

private theorem gap {a b k : Std.Usize} (h : a - b = ok k ∨ lift (Std.Usize.wrapping_sub a b) = ok k) (le : b.val ≤ a.val) : k.val = a.val-b.val := by
  rcases h with h | h
  · have := UScalar.sub_equiv a b
    rw [h] at this
    have := this.2.1
    omega
  · rw [← same h,Std.Usize.wrapping_sub_val_eq]
    have := a.hBounds
    have := b.hBounds
    simp only [UScalar.size_def]
    rw [show a.val+(2^UScalarTy.Usize.numBits-b.val) = (a.val-b.val)+2^UScalarTy.Usize.numBits by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- A step after an error returns that error. -/
private theorem stuck {α β γ : Type} {e : anyhow.Error} {k : core.result.Result α anyhow.Error → γ → β} {c : γ} {d : β}
    (h : (do let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) (.Err e); ok (k r c)) = ok d) :
    ∃ r, d = k r c ∧ ∀ v, r ≠ .Ok v := by
  obtain ⟨r,a,b⟩ := bind_ok.mp h
  exact ⟨r,(same b).symm,fun v e => by subst e; exact residual a⟩

/-- **Weak globals and tags of a library**, each with a row of its own, in the order of the symbols. -/
theorem weak_rows {refs : Slice Ref} {t u : Rows} {more : Bool} (run : Rows.weak_definitions t s refs = ok (.Ok more,u)) :
    ∃ gs ts globals tags, u = { t with globals := globals, tags := tags } ∧ globals.val = t.globals.val ++ gs ∧ tags.val = t.tags.val ++ ts ∧ more = decide (gs ≠ []) ∧
      List.Forall₂ (WeakGlobal s) (refs.val.filter (weak s 2#u8)) gs ∧ List.Forall₂ (WeakTag s) (refs.val.filter (weak s 4#u8)) ts := by
  unfold Rows.weak_definitions Rows.weak_definitions_loop at run
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  obtain ⟨⟨o,globals,tags⟩,loop_,run⟩ := bind_ok.mp run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same run)
  cases same (show ok (⟨refs,0⟩ : core.slice.iter.Iter Ref) = ok it from start)
  let Done (i : Nat) (a : alloc.vec.Vec Import) (b : alloc.vec.Vec (Import × Std.U32)) : Prop :=
    ∃ gs ts, a.val = t.globals.val ++ gs ∧ b.val = t.tags.val ++ ts ∧
      List.Forall₂ (WeakGlobal s) ((refs.val.take i).filter (weak s 2#u8)) gs ∧ List.Forall₂ (WeakTag s) ((refs.val.take i).filter (weak s 4#u8)) ts
  have done_ := PartialLoop.returns (fun x => x.1.slice = refs ∧ Done x.1.i x.2.1 x.2.2)
    (fun v => ∀ m, v.1 = .Ok m → Done refs.val.length v.2.1 v.2.2 ∧ m = (alloc.vec.Vec.len v.2.1 != alloc.vec.Vec.len t.globals)) ?_ ⟨rfl,[],[],by simp,by simp,by simp,by simp⟩ loop_ more rfl
  · obtain ⟨⟨gs,ts,a,b,c,d⟩,e⟩ := done_
    rw [List.take_length] at c d
    refine ⟨gs,ts,globals,tags,rfl,a,b,?_,c,d⟩
    rw [e]
    have : (alloc.vec.Vec.len globals).val = (alloc.vec.Vec.len t.globals).val + gs.length := by simp [a]
    cases gs with
    | nil =>
      have : alloc.vec.Vec.len globals = alloc.vec.Vec.len t.globals := UScalar.eq_of_val_eq (by simpa using this)
      simp [this]
    | cons x gs =>
      have : alloc.vec.Vec.len globals ≠ alloc.vec.Vec.len t.globals := fun h => by rw [h] at this; simp at this
      simpa using this
  rintro ⟨it,a,b⟩ out ⟨whole,gs,ts,ha,hb,hg,ht⟩ step
  simp only at whole ha hb hg ht
  unfold Rows.weak_definitions_loop.body at step
  obtain ⟨⟨o,it'⟩,next,step⟩ := bind_ok.mp step
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only [whole] at slice_ none_ some_
  cases o with
  | none =>
    cases same step
    intro m e
    cases e
    refine ⟨⟨gs,ts,ha,hb,?_,?_⟩,rfl⟩ <;> [skip; skip]
    · rwa [List.take_of_length_le (none_ rfl).1,← List.take_length (l := refs.val)] at hg
    · rwa [List.take_of_length_le (none_ rfl).1,← List.take_length (l := refs.val)] at ht
  | some r =>
    obtain ⟨here,place⟩ := some_ r rfl
    obtain ⟨o1,object,step⟩ := bind_ok.mp step
    obtain ⟨y,get_,step⟩ := bind_ok.mp step
    have get_ : Symbols.get s r = ok y := get_
    obtain ⟨kind,kinds,step⟩ := bind_ok.mp step
    have kinds : (kind = true → y.kind = 2#u8 ∨ y.kind = 4#u8) ∧ (y.kind = 2#u8 ∨ y.kind = 4#u8 → kind = true) := by
      split at kinds
      · rename_i e; cases same kinds; exact ⟨fun _ => .inl e,fun _ => rfl⟩
      · rename_i e; cases same kinds; exact ⟨fun _ => .inr e,fun _ => rfl⟩
      · rename_i a b; cases same kinds; exact ⟨nofun,fun h => (h.elim a b).elim⟩
    have pass_over (no : ∀ k : Std.U8, (k = 2#u8 ∨ k = 4#u8) → ¬(y.kind = k ∧ bald_wasm_import_names.preemptible y = ok true)) : it'.slice = refs ∧ Done it'.i a b :=
      ⟨slice_,gs,ts,ha,hb,by rw [place]; exact taken here hg (by rw [weak_no get_ (no _ (.inl rfl))]; simp),
        by rw [place]; exact taken here ht (by rw [weak_no get_ (no _ (.inr rfl))]; simp)⟩
    cases kind with
    | false =>
      cases same step
      exact pass_over fun k hk ⟨is_,_⟩ => Bool.noConfusion (kinds.2 (is_ ▸ hk))
    | true =>
      obtain ⟨open_,preempt,step⟩ := bind_ok.mp step
      cases open_ with
      | false =>
        cases same step
        exact pass_over fun k _ ⟨_,yes⟩ => by cases same (preempt.symm.trans yes)
      | true =>
        obtain ⟨n,output,step⟩ := bind_ok.mp step
        obtain ⟨index,wide,step⟩ := bind_ok.mp step
        obtain ⟨types,maps,step⟩ := bind_ok.mp step
        have index_ : index.val = y.index.val := by rw [← same wide,widened]
        split at step
        · rename_i two
          obtain ⟨k,minus,step⟩ := bind_ok.mp step
          obtain ⟨old,at_,step⟩ := bind_ok.mp step
          obtain ⟨_,remap,step⟩ := bind_ok.mp step
          obtain ⟨_,cf,step⟩ := bind_ok.mp step
          rcases branched.mp cf with ⟨ty,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
          case inr =>
            obtain ⟨r,left_,step⟩ := bind_ok.mp step
            cases same step
            intro m e
            simp only at e
            subst e
            exact (residual left_).elim
          obtain ⟨a',push,step⟩ := bind_ok.mp step
          cases same step
          have grown := PartialLoop.pushed _ push
          have row : WeakGlobal s r ⟨env,n,ty⟩ := ⟨y,o1,types,k.val,old,get_,read object,read maps,fun le => by
            have := gap (by first | exact .inl minus | exact .inr minus) (by simpa [index_] using le)
            simpa [index_] using this,PartialLoop.got _ at_,remap,rfl,output⟩
          refine ⟨slice_,gs ++ [⟨env,n,ty⟩],ts,by rw [grown,ha]; simp; rfl,hb,?_,?_⟩
          · rw [place]; exact taken here hg (by rw [weak_yes get_ two preempt]; exact ⟨_,rfl,row⟩)
          · rw [place]; exact taken here ht (by rw [weak_no get_ (fun h => by rw [two] at h; exact absurd h.1 (by decide))]; simp)
        · rename_i two
          have four : y.kind = 4#u8 := (kinds.1 rfl).resolve_left two
          obtain ⟨k,minus,step⟩ := bind_ok.mp step
          obtain ⟨old,at_,step⟩ := bind_ok.mp step
          obtain ⟨j,wide',step⟩ := bind_ok.mp step
          obtain ⟨ty,type_,step⟩ := bind_ok.mp step
          obtain ⟨b',push,step⟩ := bind_ok.mp step
          cases same step
          have grown := PartialLoop.pushed _ push
          have row : WeakTag s r (⟨env,n,0#u32⟩,ty) := ⟨y,o1,types,k.val,old,get_,read object,read maps,fun le => by
            have := gap (by first | exact .inl minus | exact .inr minus) (by simpa [index_] using le)
            simpa [index_] using this,PartialLoop.got _ at_,by have := PartialLoop.got _ type_; rwa [← same wide',widened] at this,rfl,output⟩
          refine ⟨slice_,gs,ts ++ [(⟨env,n,0#u32⟩,ty)],ha,by rw [grown,hb]; simp; rfl,?_,?_⟩
          · rw [place]; exact taken here hg (by rw [weak_no get_ (fun h => two h.1)]; simp)
          · rw [place]; exact taken here ht (by rw [weak_yes get_ four preempt]; exact ⟨_,rfl,row⟩)

abbrev Names (σ : Type) [Foreign σ] := hashbrown_1.set.HashSet String foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global

/-- These have a stub, which a loader never binds. -/
def Suppressed (names : Names σ) (n : Str) : Prop :=
  hashbrown_1.set.HashSet.is_empty allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator names = ok false ∧
  hashbrown_1.set.HashSet.contains alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
    foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
    Str.Insts.CoreHashHash (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq alloc.string.String.Insts.CoreBorrowBorrowStr) names n = ok true

open Classical in
noncomputable def weakCall (s : Symbols) (names : Names σ) (r : Ref) : Bool :=
  decide (∃ y, Symbols.get s r = ok y ∧ y.kind = 0#u8 ∧ bald_wasm_import_names.preemptible y = ok true ∧ ¬Suppressed names y.name)

/-- **Weak functions of a library**, each with a row of its own, in the order of the symbols. -/
theorem weak_function_rows {refs : Slice Ref} {names : Names σ} {t u : Rows} (run : Rows.weak_calls t s refs names = ok (.Ok (),u)) :
    ∃ fs functions, u = { t with functions := functions } ∧ functions.val = t.functions.val ++ fs ∧
      List.Forall₂ (WeakFunction s) (refs.val.filter (weakCall s names)) fs := by
  classical
  unfold Rows.weak_calls Rows.weak_calls_loop at run
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  obtain ⟨⟨o,functions⟩,loop_,run⟩ := bind_ok.mp run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same run)
  cases same (show ok (⟨refs,0⟩ : core.slice.iter.Iter Ref) = ok it from start)
  let Done (i : Nat) (a : alloc.vec.Vec (Import × Std.U32)) : Prop :=
    ∃ fs, a.val = t.functions.val ++ fs ∧ List.Forall₂ (WeakFunction s) ((refs.val.take i).filter (weakCall s names)) fs
  have done_ := PartialLoop.returns (fun x => x.1.slice = refs ∧ Done x.1.i x.2) (fun v => v.1 = .Ok () → Done refs.val.length v.2) ?_ ⟨rfl,[],by simp,by simp⟩ loop_ rfl
  · obtain ⟨fs,a,c⟩ := done_
    rw [List.take_length] at c
    exact ⟨fs,functions,rfl,a,c⟩
  rintro ⟨it,a⟩ out ⟨whole,fs,ha,hf⟩ step
  simp only at whole ha hf
  unfold Rows.weak_calls_loop.body at step
  obtain ⟨⟨o,it'⟩,next,step⟩ := bind_ok.mp step
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only [whole] at slice_ none_ some_
  cases o with
  | none =>
    cases same step
    intro _
    refine ⟨fs,ha,?_⟩
    rwa [List.take_of_length_le (none_ rfl).1,← List.take_length (l := refs.val)] at hf
  | some r =>
    obtain ⟨here,place⟩ := some_ r rfl
    obtain ⟨y,get_,step⟩ := bind_ok.mp step
    have get_ : Symbols.get s r = ok y := get_
    have pass_over (no : ¬(y.kind = 0#u8 ∧ bald_wasm_import_names.preemptible y = ok true ∧ ¬Suppressed names y.name)) : it'.slice = refs ∧ Done it'.i a := by
      have : weakCall s names r = false := decide_eq_false fun ⟨z,a,b⟩ => no (by cases same (get_.symm.trans a); exact b)
      exact ⟨slice_,fs,ha,by rw [place]; exact taken here hf (by rw [this]; simp)⟩
    have one_more {types : alloc.vec.Vec Std.U32} {o1 : Std.U32 → Result (ControlFlow (core.slice.iter.Iter Ref × alloc.vec.Vec (Import × Std.U32)) (core.result.Result Unit anyhow.Error × alloc.vec.Vec (Import × Std.U32)))} {out}
        (zero : y.kind = 0#u8) (preempt : bald_wasm_import_names.preemptible y = ok true) (free : ¬Suppressed names y.name)
        (maps : Slice.index_usize s.type_maps r.1 = ok types)
        (step : (do
          let r1 ← bald_wasm_resolution.link.function_type_index s.objects r
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val => o1 val
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
            ok (done (r2,a))) = ok out)
        (is_ : ∀ val, o1 val = (do
            let i2 ← lift (UScalar.cast .Usize val)
            let ty ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) types i2
            let s1 ← bald_wasm_wrap.wrap.output_name s.opts y.name
            let v2 ← alloc.vec.Vec.push a ((⟨env,s1,0#u32⟩ : Import),ty)
            ok (cont (it',v2)))) :
        match out with
        | cont x => x.1.slice = refs ∧ Done x.1.i x.2
        | done v => v.1 = core.result.Result.Ok () → Done refs.val.length v.2 := by
      obtain ⟨_,type_,step⟩ := bind_ok.mp step
      obtain ⟨_,cf,step⟩ := bind_ok.mp step
      rcases branched.mp cf with ⟨n,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
      case inr =>
        obtain ⟨_,left_,step⟩ := bind_ok.mp step
        cases same step
        intro e
        simp only at e
        subst e
        exact (residual left_).elim
      simp only [is_] at step
      obtain ⟨j,wide,step⟩ := bind_ok.mp step
      obtain ⟨ty,at_,step⟩ := bind_ok.mp step
      obtain ⟨m,output,step⟩ := bind_ok.mp step
      obtain ⟨a',push,step⟩ := bind_ok.mp step
      cases same step
      have grown := PartialLoop.pushed _ push
      have row : WeakFunction s r (⟨env,m,0#u32⟩,ty) :=
        ⟨y,types,n,get_,read maps,type_,by have := PartialLoop.got _ at_; rwa [← same wide,widened] at this,rfl,output⟩
      have : weakCall s names r = true := decide_eq_true ⟨y,get_,zero,preempt,free⟩
      exact ⟨slice_,fs ++ [(⟨env,m,0#u32⟩,ty)],by rw [grown,ha]; simp,by rw [place]; exact taken here hf (by rw [this]; exact ⟨_,rfl,row⟩)⟩
    split at step
    · rename_i zero
      obtain ⟨open_,preempt,step⟩ := bind_ok.mp step
      cases open_ with
      | false =>
        cases same step
        exact pass_over fun ⟨_,yes,_⟩ => by cases same (preempt.symm.trans yes)
      | true =>
        obtain ⟨empty,test,step⟩ := bind_ok.mp step
        cases empty with
        | true =>
          obtain ⟨types,maps,step⟩ := bind_ok.mp step
          have := one_more zero preempt (fun h => by cases same (test.symm.trans h.1)) maps step fun _ => rfl
          cases out <;> exact this
        | false =>
          obtain ⟨has,look,step⟩ := bind_ok.mp step
          cases has with
          | true =>
            cases same step
            exact pass_over fun ⟨_,_,free⟩ => free ⟨test,look⟩
          | false =>
            obtain ⟨types,maps,step⟩ := bind_ok.mp step
            have := one_more zero preempt (fun h => by cases same (look.symm.trans h.2)) maps step fun _ => rfl
            cases out <;> exact this
    · rename_i zero
      cases same step
      exact pass_over fun h => zero h.1

/-- Rows at the end change nothing else. -/
theorem _root_.WasmImportUse.Kept.append {t : Rows} (h : Kept s f0 g0 t0 g t) {fs ts : List (Import × Std.U32)} {gs : List Import} {functions tags : alloc.vec.Vec (Import × Std.U32)} {globals : alloc.vec.Vec Import}
    (hf : functions.val = t.functions.val ++ fs) (hg : globals.val = t.globals.val ++ gs) (ht : tags.val = t.tags.val ++ ts) (own : ∀ x ∈ gs, x.module = env) :
    Kept s (f0 ++ fs) (g0 ++ gs) (t0 ++ ts) g { t with functions := functions, globals := globals, tags := tags } ∧
      Later (fs.length+gs.length+ts.length) t { t with functions := functions, globals := globals, tags := tags } := by
  have mf : t.functions.val <+: functions.val := ⟨_,hf.symm⟩
  have mg : t.globals.val <+: globals.val := ⟨_,hg.symm⟩
  have mt : t.tags.val <+: tags.val := ⟨_,ht.symm⟩
  have later : Later (fs.length+gs.length+ts.length) t { t with functions := functions, globals := globals, tags := tags } :=
    { Later.refl (fs.length+gs.length+ts.length) t with functions := ⟨mf,by rw [hf,List.length_append]; omega⟩, globals := ⟨mg,by rw [hg,List.length_append]; omega⟩, tags := ⟨mt,by rw [ht,List.length_append]; omega⟩ }
  refine ⟨⟨?_,?_,?_,?_,h.meant later,?_,?_,?_,?_,?_,?_,?_,?_⟩,later⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (h.own x) (own x)
  · intro x hx
    rw [hf] at hx
    exact (List.mem_append.mp hx).elim (fun hx => (h.functions x hx).imp (List.mem_append_left _) id) fun hx => .inl (List.mem_append_right _ hx)
  · intro x hx
    rw [hg] at hx
    exact (List.mem_append.mp hx).elim (fun hx => (h.globals x hx).imp (List.mem_append_left _) id) fun hx => .inl (List.mem_append_right _ hx)
  · intro x hx
    rw [ht] at hx
    exact (List.mem_append.mp hx).elim (fun hx => (h.tags x hx).imp (List.mem_append_left _) id) fun hx => .inl (List.mem_append_right _ hx)
  · intro p hp; obtain ⟨x,b,c⟩ := h.addresses p hp; exact ⟨x,still mg b,c⟩
  · intro p hp; obtain ⟨x,b,c⟩ := h.functionIds p hp; exact ⟨x,still mf b,c⟩
  · intro p hp; obtain ⟨x,b,c⟩ := h.globalIds p hp; exact ⟨x,still mg b,c⟩
  · intro p hp; obtain ⟨x,b,c⟩ := h.tagIds p hp; exact ⟨x,still mt b,c⟩
  · intro p hp; obtain ⟨x,b,c⟩ := h.functionNames p hp; exact ⟨x,still mf b,c⟩
  · intro p hp; obtain ⟨x,r,b,c⟩ := h.globalNames p hp; exact ⟨x,r,still mg b,c⟩
  · intro p hp; obtain ⟨x,r,b,c⟩ := h.tagNames p hp; exact ⟨x,r,still mt b,c⟩
  · intro p hp; obtain ⟨x,b,c,e⟩ := h.loaded p hp; exact ⟨x,still mg b,c,e.imp (List.mem_append_left _) id⟩

private theorem related {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x, R x y := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_,a⟩
    · exact ih y hy

theorem weak_definitions_ok {refs : Slice Ref} {t u : Rows} {more : Bool} (h : Kept s f0 g0 t0 g t) (run : Rows.weak_definitions t s refs = ok (.Ok more,u)) :
    ∃ gs ts, Kept s f0 (g0 ++ gs) (t0 ++ ts) g u ∧ Later (gs.length+ts.length) t u ∧ more = decide (gs ≠ []) ∧
      u.globals.val = t.globals.val ++ gs ∧ List.Forall₂ (WeakGlobal s) (refs.val.filter (weak s 2#u8)) gs ∧
      u.tags.val = t.tags.val ++ ts ∧ List.Forall₂ (WeakTag s) (refs.val.filter (weak s 4#u8)) ts := by
  obtain ⟨gs,ts,globals,tags,rfl,a,b,c,d,e⟩ := weak_rows run
  obtain ⟨kept,later⟩ := h.append (fs := []) (functions := t.functions) (by simp) a b fun x hx => by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,own,_⟩ := related d x hx
    exact own
  exact ⟨gs,ts,by simpa using kept,by simpa using later,c,a,d,b,e⟩

theorem weak_calls_ok {refs : Slice Ref} {names : Names σ} {t u : Rows} (h : Kept s f0 g0 t0 g t) (run : Rows.weak_calls t s refs names = ok (.Ok (),u)) :
    ∃ fs, Kept s (f0 ++ fs) g0 t0 g u ∧ Later fs.length t u ∧ u.functions.val = t.functions.val ++ fs ∧
      List.Forall₂ (WeakFunction s) (refs.val.filter (weakCall s names)) fs := by
  obtain ⟨fs,functions,rfl,a,b⟩ := weak_function_rows run
  obtain ⟨kept,later⟩ := h.append (gs := []) (ts := []) (globals := t.globals) (tags := t.tags) a (by simp) (by simp) (by simp)
  exact ⟨fs,by simpa using kept,by simpa using later,a,b⟩

#print axioms weak_rows
#print axioms weak_function_rows
#print axioms weak_definitions_ok
#print axioms weak_calls_ok
#print axioms new_ok
#print axioms add_undefined_ok
#print axioms own_function_ok
#print axioms base_ok
end WasmImportAll
