import OutputDynSymbols
import LoopRounds
import PartialLoop

/-! Which symbol gets which row of the dynamic symbol table. Threads fill runs of rows. An alias of a copied variable has the row that
layout gave it, and the ordinary symbols take the other rows in their order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_symbols
open PartialLoop (Gives)
open bald_layout_types (CopyAlias)
open bald_elf_abi (Sym)
namespace SymbolPlaces
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false

abbrev row (a : CopyAlias) : Nat := UScalar.val (ty := .U32) a.index

/-- The aliases have rows of their own, in ascending order. Row 0 stays empty. -/
def Ascending (l : List CopyAlias) : Prop := (l.map row).Pairwise (· < ·) ∧ ∀ a ∈ l, 0 < row a

/-- So many aliases come before this row. -/
def before (l : List CopyAlias) (n : Nat) : Nat := l.countP (row · < n)

theorem split_ {l : List CopyAlias} (up : Ascending l) (n i : Nat) (a : CopyAlias) (at_ : l[i]? = some a) : row a < n ↔ i < before l n := by
  induction l generalizing i with
  | nil => simp at at_
  | cons x xs ih =>
    obtain ⟨order,some_⟩ := up
    obtain ⟨least,rest⟩ := List.pairwise_cons.mp order
    have ih := ih ⟨rest,fun a m => some_ a (.tail _ m)⟩
    have small : ∀ y ∈ xs, row x < row y := fun y m => least _ (List.mem_map_of_mem m)
    unfold before at ih ⊢
    rw [List.countP_cons]
    cases i with
    | zero =>
      obtain rfl : x = a := by simpa using at_
      by_cases h : row x < n
      · simp [h]
      · have none_ : xs.countP (row · < n) = 0 := by
          rw [List.countP_eq_zero]; intro y m; have := small y m; simp; omega
        simp [h,none_]
    | succ i =>
      have at_ : xs[i]? = some a := by simpa using at_
      have := small a (List.mem_of_getElem? at_)
      have ih := ih i at_
      by_cases h : row x < n
      · simp only [h,decide_true,ite_true]; omega
      · have none_ : xs.countP (row · < n) = 0 := by
          rw [List.countP_eq_zero]; intro y m; have := small y m; simp; omega
        simp only [h,decide_false,Bool.false_eq_true,ite_false,none_]; omega

/-- There is room for the ordinary symbols. -/
theorem room {l : List CopyAlias} (up : Ascending l) : ∀ n, before l (n+1) ≤ n := by
  intro n
  have key : ∀ (l : List CopyAlias), Ascending l → ∀ i a, l[i]? = some a → i < row a := by
    intro l up i
    induction i with
    | zero => intro a at_; exact up.2 a (List.mem_of_getElem? at_)
    | succ i ih =>
      intro a at_
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      have prev := List.getElem?_eq_getElem (show i < l.length by omega)
      have one := ih _ prev
      have two : row l[i] < row a := by
        have := List.pairwise_iff_getElem.mp up.1 i (i+1) (by simp; omega) (by simpa using lt) (by omega)
        simp only [List.getElem_map] at this
        rw [(List.getElem?_eq_some_iff.mp at_).2] at this
        exact this
      omega
  by_cases h : before l (n+1) = 0
  · omega
  · have le : before l (n+1) ≤ l.length := List.countP_le_length
    have at_ := List.getElem?_eq_getElem (show before l (n+1) - 1 < l.length by omega)
    have := (split_ up (n+1) _ _ at_).mpr (by omega)
    have := key l up _ _ at_
    omega

theorem before_next {l : List CopyAlias} (up : Ascending l) (n : Nat) :
    before l (n+1) = before l n + if (l[before l n]?).any (row · == n) then 1 else 0 := by
  have mono : before l n ≤ before l (n+1) := List.countP_mono_left fun a _ h => by simp at *; omega
  have most : before l (n+1) ≤ l.length := List.countP_le_length
  cases at_ : l[before l n]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp at_
    simp; omega
  | some a =>
    have one := split_ up n _ a at_
    have two := split_ up (n+1) _ a at_
    have next : before l (n+1) ≤ before l n + 1 := by
      by_cases h : before l n + 1 < before l (n+1)
      · have at' := List.getElem?_eq_getElem (show before l n + 1 < l.length by omega)
        have c := (split_ up (n+1) _ _ at').mpr h
        have d := (split_ up n _ _ at').not
        have order := List.pairwise_iff_getElem.mp up.1 (before l n) (before l n+1) (by simp; omega) (by simp; omega) (by omega)
        simp only [List.getElem_map] at order
        rw [(List.getElem?_eq_some_iff.mp at_).2] at order
        omega
      · omega
    by_cases h : row a = n
    · simp only [Option.any_some,h,beq_self_eq_true,ite_true]; omega
    · simp only [Option.any_some,beq_iff_eq,h,ite_false]; omega

variable {M S : Type} (inst : MakeRows M S)

/-- What belongs in row `n`: the alias with this row, or else the ordinary symbol whose position is the number of ordinary rows before. -/
structure Right (f : M) (l : List CopyAlias) (n : Nat) (s : Sym) : Prop where
  copy : ∀ a ∈ l, row a = n → inst.of_alias f a = ok (.Ok s)
  usual : (∀ a ∈ l, row a ≠ n) → ∃ (position index : Std.Usize) (o o' : alloc.vec.Vec S), inst.ordinary f position index o = ok (.Ok s,o') ∧
    position.val = n-1-before l n ∧ index.val = n

private theorem index_ (x : bald_input_types.DynamicSymbolId) : ∃ i, bald_input_types.DynamicSymbolId.index x = ok i ∧ i.val = UScalar.val (ty := .U32) x := by
  refine ⟨_,rfl,?_⟩
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (UScalar.hBounds (ty := .U32) x) (by scalar_tac))

/-- After `k` rows. -/
def Inv (f : M) (rows : Slice Sym) (start : Nat) (l : List CopyAlias) (q : core.ops.range.Range Std.Usize × Slice Sym × alloc.vec.Vec S × Std.Usize × Std.Usize) : Prop :=
  ∃ k : Std.Usize, q.1 = ⟨k,Slice.len rows⟩ ∧ k.val ≤ rows.val.length ∧ q.2.1.val.length = rows.val.length ∧
    q.2.2.2.1.val = before l (start+k.val) ∧ q.2.2.2.2.val = start+k.val-1-before l (start+k.val) ∧
    ∀ j s, j < k.val → q.2.1.val[j]? = some s → Right inst f l (start+j) s

/-- At the end. -/
def Filled (f : M) (rows : Slice Sym) (start : Nat) (l : List CopyAlias) {R : Type} (r : core.result.Result Unit anyhow.Error × Slice Sym × R) : Prop :=
  r.1 = .Ok () → r.2.1.val.length = rows.val.length ∧ ∀ k s, r.2.1.val[k]? = some s → Right inst f l (start+k) s

/-- An error ends the loop. -/
local macro "fails" : tactic => `(tactic| (
  refine Gives.step fun r back => Gives.ret fun eq => ?_
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
  dsimp only at eq
  rw [← back] at eq
  cases eq))

/-- If `fill_rows` succeeds, each row holds the symbol that belongs there. -/
theorem placed (rows : Slice Sym) (start : Std.Usize) (aliases : Slice CopyAlias) (f : M) (o : alloc.vec.Vec S) (up : Ascending aliases.val)
    (positive : 0 < start.val) (small : start.val+rows.val.length ≤ Std.Usize.max) :
    Gives (fill_rows inst rows start aliases f o) (Filled inst f rows start.val aliases.val) := by
  have most : ∀ n, before aliases.val n ≤ aliases.val.length := fun _ => List.countP_le_length
  have wide := aliases.property
  obtain ⟨first,run,first_⟩ := Straight.result (core.slice.Slice.partition_point.spec
    (fill_rows.closure.Insts.CoreOpsFunctionFnMutTupleShared5CopyAliasBool inst) aliases start (before aliases.val start.val) (most _)
    fun i hi => by
      obtain ⟨j,got,j_⟩ := index_ aliases.val[i].index
      have := split_ up start.val i _ (List.getElem?_eq_getElem hi)
      simp only [fill_rows.closure.Insts.CoreOpsFunctionFnMutTupleShared5CopyAliasBool.call_mut,got,bind_ok,bind_tc_ok]
      have : (j < start) = (i < before aliases.val start.val) := by rw [← propext this]; exact congrArg (· < start.val) j_
      simp only [this])
  unfold fill_rows
  simp only [run,bind_ok,bind_tc_ok]
  have enough := room up (start.val-1)
  rw [show start.val-1+1 = start.val by omega] at enough
  obtain ⟨i,a1,b1,v1⟩ := Straight.minusSize start 1#usize (by simp; omega)
  have v1 : i.val = start.val-1 := v1
  obtain ⟨global,a2,b2,v2⟩ := Straight.minusSize i first (by omega)
  simp only [lift,a1,b1,a2,b2,bind_ok,bind_tc_ok]
  unfold fill_rows_loop
  refine Gives.loops (Inv inst f rows start.val aliases.val) ?_
    ⟨0#usize,rfl,Nat.zero_le _,rfl,by rw [first_]; rfl,by change global.val = _; rw [v2,v1,first_]; rfl,fun j s lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨it,table,o,alias_,global⟩ ⟨k,rfl,le,size,a_,g_,done_⟩
  dsimp only at size a_ g_ done_ ⊢
  unfold fill_rows_loop.body
  have len_ : (Slice.len rows).val = rows.val.length := by simp
  by_cases more : k.val < rows.val.length
  case neg =>
    simp only [LoopRounds.noNumber k (Slice.len rows) (by omega),bind_ok,uncurry]
    exact Gives.ret fun _ => ⟨size,fun j s at_ => done_ j s (by
      have : j < table.val.length := (List.getElem?_eq_some_iff.mp at_).1; omega) at_⟩
  obtain ⟨k',k_,next⟩ := LoopRounds.number k (Slice.len rows) (by omega)
  obtain ⟨index,a3,b3,v3⟩ := Straight.plusSize start k (by omega)
  have step_ := before_next up (start.val+k.val)
  have fits := room up (start.val+k.val-1)
  rw [show start.val+k.val-1+1 = start.val+k.val by omega] at fits
  simp only [next,bind_ok,uncurry,a3,b3,lift]
  -- Store the symbol and go on.
  have store (s : Sym) (o' : alloc.vec.Vec S) (alias' global' : Std.Usize) (right : Right inst f aliases.val (start.val+k.val) s)
      (a' : alias'.val = before aliases.val (start.val+k.val+1)) (g' : global'.val = start.val+k.val-before aliases.val (start.val+k.val+1)) :
      Gives (Slice.update table k s >>= fun t => ok (cont ((⟨k',Slice.len rows⟩ : core.ops.range.Range Std.Usize),t,o',alias',global')))
        (fun (r : ControlFlow (core.ops.range.Range Std.Usize × Slice Sym × alloc.vec.Vec S × Std.Usize × Std.Usize) (core.result.Result Unit anyhow.Error × Slice Sym × alloc.vec.Vec S)) =>
          match r with
          | cont q => Inv inst f rows start.val aliases.val q
          | done r => Filled inst f rows start.val aliases.val r) := by
    obtain ⟨t,put,are⟩ := Straight.result (Slice.update_spec table k s (by simpa using (show k.val < table.val.length by omega)))
    simp only [put,bind_ok,bind_tc_ok]
    have are : t.val = table.val.set k.val s := by rw [are]; simp
    refine Gives.ret ?_
    change Inv _ _ _ _ _ _
    refine ⟨k',rfl,by omega,by rw [are]; simpa using size,by rw [k_]; exact a',by dsimp only; rw [k_,g']; congr 1,fun j s' lt at_ => ?_⟩
    dsimp only at at_
    rw [are] at at_
    by_cases here : j = k.val
    · subst here
      rw [List.getElem?_set_self (by omega)] at at_
      cases at_; exact right
    · rw [List.getElem?_set_ne (fun h => here h.symm)] at at_
      exact done_ j s' (by omega) at_
  have sum : ∃ g' p, global + 1#usize = ok g' ∧ Std.Usize.wrapping_add global 1#usize = g' ∧ g' - 1#usize = ok p ∧ Std.Usize.wrapping_sub g' 1#usize = p ∧
      g'.val = global.val+1 ∧ p.val = global.val := by
    obtain ⟨g',a,b,v⟩ := Straight.plusSize global 1#usize (by simp; omega)
    obtain ⟨p,c,d,w⟩ := Straight.minusSize g' 1#usize (by rw [v]; simp)
    exact ⟨g',p,a,b,c,d,v,by rw [w,v]; simp⟩
  obtain ⟨g',p,a4,b4,a5,b5,v4,v5⟩ := sum
  have count_ : (Slice.len aliases).val = aliases.val.length := by simp
  -- An ordinary symbol.
  have usual (next_ : before aliases.val (start.val+k.val+1) = before aliases.val (start.val+k.val)) :
      ∀ (r : core.result.Result Sym anyhow.Error) (o' : alloc.vec.Vec S), inst.ordinary f p index o = ok (r,o') → ∀ s, r = .Ok s →
        Right inst f aliases.val (start.val+k.val) s := by
    intro r o' called s eq
    subst eq
    refine ⟨fun a mem e => ?_,fun _ => ⟨p,index,o,o',called,by omega,v3⟩⟩
    obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
    have one := split_ up (start.val+k.val) i a at_
    have two := split_ up (start.val+k.val+1) i a at_
    omega
  by_cases left : alias_.val < aliases.val.length
  · obtain ⟨a,at_⟩ : ∃ a, aliases.val[before aliases.val (start.val+k.val)]? = some a := ⟨_,by rw [← a_]; exact List.getElem?_eq_getElem left⟩
    have got : Slice.index_usize aliases alias_ = ok a := by
      obtain ⟨x,run,is⟩ := Straight.result (Slice.index_usize_spec aliases alias_ (by simpa using left))
      have : aliases.val[alias_.val]? = some x := by rw [is]; simp [left]
      rw [a_,at_] at this
      cases this; exact run
    obtain ⟨n,asked,n_⟩ := index_ a.index
    have same : n = index ↔ row a = start.val+k.val := by
      rw [UScalar.eq_equiv,n_]
      rw [v3]
    have lt : alias_ < Slice.len aliases := by change alias_.val < _; omega
    simp only [lt,ite_true,got,asked,bind_ok,same]
    rw [at_] at step_
    simp only [Option.any_some,beq_iff_eq] at step_
    by_cases here : row a = start.val+k.val
    · simp only [here,ite_true] at step_ ⊢
      obtain ⟨a',a6,b6,v6⟩ := Straight.plusSize alias_ 1#usize (by simp; omega)
      obtain ⟨q,a7,b7,v7⟩ := Straight.minusSize a' 1#usize (by rw [v6]; simp)
      have q_ : q = alias_ := UScalar.eq_of_val_eq (by rw [v7,v6]; simp)
      subst q_
      simp only [lift,a6,b6,a7,b7,got,bind_ok,bind_tc_ok]
      refine Gives.step fun r called => ?_
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok]
        fails
      | Ok s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok]
        refine Gives.imp (store s o a' global ⟨fun x mem e => ?_,fun no => absurd here (no a (List.mem_of_getElem? at_))⟩ (by rw [v6,a_]; simp; omega) (by omega))
          fun r h => by cases r <;> exact h
        obtain ⟨i,at'⟩ := List.getElem?_of_mem mem
        have one := split_ up (start.val+k.val) i x at'
        have two := split_ up (start.val+k.val+1) i x at'
        have : i = before aliases.val (start.val+k.val) := by omega
        rw [this,at_] at at'
        cases at'; exact called
    · simp only [here,ite_false] at step_ ⊢
      simp only [lift,a4,b4,a5,b5,bind_ok,bind_tc_ok]
      refine Gives.step fun ⟨r,o'⟩ called => ?_
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok]
        fails
      | Ok s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok]
        exact Gives.imp (store s o' alias_ g' (usual step_ _ o' called s rfl) (by omega) (by omega)) fun r h => by cases r <;> exact h
  · have lt : ¬ alias_ < Slice.len aliases := by change ¬ alias_.val < _; omega
    rw [List.getElem?_eq_none (by omega)] at step_
    simp only [Option.any_none,Bool.false_eq_true,ite_false] at step_
    simp only [lt,ite_false,lift,a4,b4,a5,b5,bind_ok,bind_tc_ok]
    refine Gives.step fun ⟨r,o'⟩ called => ?_
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok]
      fails
    | Ok s =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok]
      exact Gives.imp (store s o' alias_ g' (usual step_ _ o' called s rfl) (by omega) (by omega)) fun r h => by cases r <;> exact h

#print axioms placed
end SymbolPlaces
