import ArgsDiagnostics
import Straight

/-! Which input errors a link prints, and which one ends it. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator
namespace bald_args_diagnostics.input_errors
set_option linter.unusedSimpArgs false
variable {E I D R T : Type}

/-- The iterator starts with these items. Nothing is known of a later call. -/
inductive Leads (it : Iterator I T) : I → List T → Prop
  | nil {s} : Leads it s []
  | cons {s t x xs} (step : it.next s = ok (some x,t)) (rest : Leads it t xs) : Leads it s (x :: xs)

private theorem Leads.same {it : Iterator I T} {i j xs} (h : Leads it i xs) (step : it.next j = it.next i) : Leads it j xs := by
  cases h with
  | nil => exact .nil
  | cons next rest => exact .cons (step.trans next) rest

private theorem Leads.filterMap {F U : Type} {it : Iterator I T} {i xs} (h : Leads it i xs) (fn : core.ops.function.FnMut F T (Option U))
    (f : F) (g : T → Option U) (call : ∀ x, fn.call_mut f x = ok (g x,f)) :
    Leads (IteratorFilterMap it fn) ⟨i,f⟩ (xs.filterMap g) := by
  induction h with
  | nil => exact .nil
  | @cons s t x xs step _ ih =>
    rw [List.filterMap_cons]
    cases pick : g x with
    | none =>
      apply ih.same
      simp only [core.iter.adapters.filter_map.FilterMap.next]
      rw [loop.eq_1]
      simp [step,call,pick]
    | some y =>
      refine .cons ?_ ih
      simp only [core.iter.adapters.filter_map.FilterMap.next]
      rw [loop.eq_1]
      simp [step,call,pick]

/-- The callback on each error in turn. It may keep state and it may fail. -/
def say (fn : core.ops.function.FnMut R E Unit) (r : R) : List E → Result R
  | [] => ok r
  | e :: errors => do
    let (_,r) ← fn.call_mut r e
    say fn r errors

/-- All errors but the last are reported and the last one ends the link. Past a limit other than zero, as many as it
allows are reported, and the last of these also ends the link, with the notice. -/
def conclude (fn : core.ops.function.FnMut R E Unit) (r : R) (limit : Nat) (errors : List E) : Result (Option (Terminal E)) :=
  if limit ≠ 0 ∧ limit < errors.length then do
    let _ ← say fn r (errors.take limit)
    ok ((errors.take limit).getLast?.map .LimitAfter)
  else do
    let _ ← say fn r errors.dropLast
    ok (errors.getLast?.map .Error)

private theorem conclude_cons (fn : core.ops.function.FnMut R E Unit) (r : R) (limit : Nat) (a b : E) (errors : List E) (h : limit ≠ 1) :
    conclude fn r limit (a :: b :: errors) = (do let (_,r) ← fn.call_mut r a; conclude fn r (limit - 1) (b :: errors)) := by
  unfold conclude
  by_cases c : limit ≠ 0 ∧ limit < (a :: b :: errors).length
  · obtain ⟨k,rfl⟩ : ∃ k, limit = k + 2 := ⟨limit - 2,by omega⟩
    have c' : k + 1 ≠ 0 ∧ k + 1 < (b :: errors).length := by simp at c ⊢; omega
    rw [ite_eq_left c]
    simp only [show k + 2 - 1 = k + 1 from rfl,ite_eq_left c']
    simp [say,List.take_succ_cons,List.getLast?_cons_cons]
    exact congrArg (Bind.bind (fn.call_mut r a)) (funext fun p => by rcases p with ⟨_,_⟩; simp)
  · have c' : ¬ (limit - 1 ≠ 0 ∧ limit - 1 < (b :: errors).length) := by simp at c ⊢; omega
    rw [ite_eq_right c]
    simp only [ite_eq_right c']
    simp [say,List.dropLast_cons_cons,List.getLast?_cons_cons]
    exact congrArg (Bind.bind (fn.call_mut r a)) (funext fun p => by rcases p with ⟨_,_⟩; rfl)

private theorem shown (it : Iterator I E) (fn : core.ops.function.FnMut R E Unit) (xs : List E) :
    ∀ i pending (limit : Std.Usize) r, (it.Yields i xs ∨ Leads it i xs ∧ limit.val ≠ 0 ∧ limit.val ≤ xs.length) →
      (do let t ← finish_errors it fn pending i limit r; ok (some t)) = conclude fn r limit.val (pending :: xs) := by
  induction xs with
  | nil =>
    intro i pending limit r run
    rcases run with run | ⟨_,a,b⟩
    · cases run with | nil stop =>
      unfold finish_errors finish_errors_loop
      rw [loop.eq_def]
      simp [finish_errors_loop.body,stop,conclude,say]
    · simp at b; omega
  | cons x xs ih =>
    intro i pending limit r run
    obtain ⟨j,step,rest⟩ : ∃ j, it.next i = ok (some x,j) ∧
        (it.Yields j xs ∨ Leads it j xs ∧ limit.val ≠ 0 ∧ limit.val ≤ xs.length + 1) := by
      rcases run with run | ⟨run,a,b⟩
      · cases run with | cons step rest => exact ⟨_,step,.inl rest⟩
      · cases run with | cons step rest => exact ⟨_,step,.inr ⟨rest,a,by simpa using b⟩⟩
    unfold finish_errors finish_errors_loop at ih ⊢
    rw [loop.eq_def]
    generalize loop _ = rec at ih ⊢
    by_cases last : limit = 1#usize
    · subst last
      simp [finish_errors_loop.body,step,conclude,say]
      exact congrArg (Bind.bind (fn.call_mut r pending)) (funext fun p => by rcases p with ⟨_,_⟩; simp)
    · have not1 : limit.val ≠ 1 := fun h => last (UScalar.eq_of_val_eq h)
      have less : (core.num.Usize.saturating_sub limit 1#usize).val = limit.val - 1 := by
        change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (limit.val - 1))).toNat = _
        rw [BitVec.toNat_ofNat,Nat.zero_max]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) limit.hBounds)
      have go (r' : R) := ih j x (core.num.Usize.saturating_sub limit 1#usize) r'
        (by rw [less]; rcases rest with rest | ⟨rest,a,b⟩; exact .inl rest; exact .inr ⟨rest,by omega,by omega⟩)
      rw [conclude_cons _ _ _ _ _ _ not1,← less]
      simp only [← go]
      simp [finish_errors_loop.body,step,last,lift]
      exact congrArg (Bind.bind (fn.call_mut r pending)) (funext fun p => by rcases p with ⟨_,_⟩; simp)

/-- The error of a result. -/
def error : core.result.Result T E → Option E
  | .Ok _ => none
  | .Err e => some e

private theorem finished (it : Iterator I (core.result.Result T E)) (fn : core.ops.function.FnMut R E Unit) (i : I)
    (limit : Std.Usize) (r : R) (errors : List E)
    (run : (IteratorFilterMap it (finish.closure.Insts.CoreOpsFunctionFnMutTupleResultOption it fn)).Yields ⟨i,()⟩ errors ∨
      Leads (IteratorFilterMap it (finish.closure.Insts.CoreOpsFunctionFnMutTupleResultOption it fn)) ⟨i,()⟩ errors ∧
        limit.val ≠ 0 ∧ limit.val < errors.length) :
    finish it fn i limit r = conclude fn r limit.val errors := by
  cases errors with
  | nil =>
    rcases run with run | ⟨_,_,b⟩
    · cases run with | nil stop =>
      change core.iter.adapters.filter_map.FilterMap.next _ _ _ = _ at stop
      simp [finish,core.iter.traits.iterator.Iterator.filter_map.default,stop,core.option.Try.branch,
        core.option.FromResidual.from_residual,conclude,say]
    · simp at b
  | cons e errors =>
    obtain ⟨j,step,rest⟩ : ∃ j, core.iter.adapters.filter_map.FilterMap.next it
        (finish.closure.Insts.CoreOpsFunctionFnMutTupleResultOption it fn) ⟨i,()⟩ = ok (some e,j) ∧
        ((IteratorFilterMap it (finish.closure.Insts.CoreOpsFunctionFnMutTupleResultOption it fn)).Yields j errors ∨
          Leads (IteratorFilterMap it (finish.closure.Insts.CoreOpsFunctionFnMutTupleResultOption it fn)) j errors ∧
            limit.val ≠ 0 ∧ limit.val ≤ errors.length) := by
      rcases run with run | ⟨run,a,b⟩
      · cases run with | cons step rest => exact ⟨_,step,.inl rest⟩
      · cases run with | cons step rest => exact ⟨_,step,.inr ⟨rest,a,by simpa [Nat.lt_succ_iff] using b⟩⟩
    rw [← shown _ fn errors j e limit r rest]
    simp [finish,core.iter.traits.iterator.Iterator.filter_map.default,step,core.option.Try.branch]

private theorem heard (it : Iterator I (core.result.Result T E)) (fn : core.ops.function.FnMut R E Unit) (x : core.result.Result T E) :
    (finish.closure.Insts.CoreOpsFunctionFnMutTupleResultOption it fn).call_mut () x = ok (error x,()) := by
  cases x <;> simp [finish.closure.Insts.CoreOpsFunctionFnMutTupleResultOption,
    finish.closure.Insts.CoreOpsFunctionFnMutTupleResultOption.call_mut,core.result.Result.err,error]

/-- The inputs' errors in their order, for any inputs, limit and callback. -/
theorem finish_exact (it : Iterator I (core.result.Result T E)) (fn : core.ops.function.FnMut R E Unit) (i : I)
    (inputs : List (core.result.Result T E)) (limit : Std.Usize) (r : R) (run : it.Yields i inputs) :
    finish it fn i limit r = conclude fn r limit.val (inputs.filterMap error) :=
  finished it fn i limit r _ (.inl (run.filterMap _ () error (fun x _ => heard it fn x)))

/-- The first error past the limit settles the link: no later input is asked for. -/
theorem finish_early (it : Iterator I (core.result.Result T E)) (fn : core.ops.function.FnMut R E Unit) (i : I)
    (inputs : List (core.result.Result T E)) (limit : Std.Usize) (r : R) (run : Leads it i inputs) (some_ : limit.val ≠ 0)
    (past : limit.val < (inputs.filterMap error).length) :
    finish it fn i limit r = conclude fn r limit.val (inputs.filterMap error) :=
  finished it fn i limit r _ (.inr ⟨run.filterMap _ () error (heard it fn),some_,past⟩)

/-- One operand of the command line in argv order: whether it is a donor, and its result. -/
abbrev Operand (E : Type) := Bool × core.result.Result Unit E

def plain (argv : List (Operand E)) : List (core.result.Result Unit E) := (argv.filter (!·.1)).map (·.2)

/-- Each donor with the number of ordinary inputs before it. -/
def placed : Nat → List (Operand E) → List (Nat × core.result.Result Unit E)
  | _, [] => []
  | n, (true,r) :: argv => (n,r) :: placed n argv
  | n, (false,_) :: argv => placed (n + 1) argv

abbrev Donors (D E : Type) := core.iter.adapters.peekable.Peekable D (Std.Usize × core.result.Result Unit E)

/-- What is left of the donors, of which one may have been looked at. -/
private inductive Left (it : Iterator D (Std.Usize × core.result.Result Unit E)) :
    Donors D E → List (Std.Usize × core.result.Result Unit E) → Prop
  | fresh {d xs} (run : it.Yields d xs) : Left it ⟨d,none⟩ xs
  | seen {d x xs} (run : it.Yields d xs) : Left it ⟨d,some (some x)⟩ (x :: xs)
  | over {d} : Left it ⟨d,some none⟩ []

private theorem peeked {it : Iterator D (Std.Usize × core.result.Result Unit E)} {p xs} (h : Left it p xs) :
    ∃ p', core.iter.adapters.peekable.Peekable.peek it p = ok (xs.head?,p') ∧ Left it p' xs ∧ p'.peeked = some xs.head? := by
  cases h with
  | fresh run =>
    cases run with
    | nil stop => exact ⟨_,by simp [core.iter.adapters.peekable.Peekable.peek,stop]; rfl,.over,rfl⟩
    | cons step rest => exact ⟨_,by simp [core.iter.adapters.peekable.Peekable.peek,step],.seen rest,rfl⟩
  | seen run => exact ⟨_,by simp [core.iter.adapters.peekable.Peekable.peek],.seen run,rfl⟩
  | @over d => exact ⟨⟨d,some none⟩,by simp [core.iter.adapters.peekable.Peekable.peek],.over,rfl⟩

private theorem placed_from (argv : List (Operand E)) : ∀ n, ∀ d ∈ placed n argv, n ≤ d.1 := by
  induction argv with
  | nil => simp [placed]
  | cons x argv ih =>
    intro n d mem
    rcases x with ⟨_ | _,x⟩
    · have := ih (n + 1) d (by simpa [placed] using mem); omega
    · simp only [placed,List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact Nat.le_refl _
      · exact ih n d mem

private theorem ordered (it : Iterator I (core.result.Result Unit E)) (di : Iterator D (Std.Usize × core.result.Result Unit E))
    (argv : List (Operand E)) : ∀ i (p : Donors D E) ds (at_ : Std.Usize), it.Yields i (plain argv) → Left di p ds →
      ds.map (fun d => (d.1.val,d.2)) = placed at_.val argv → at_.val + (plain argv).length ≤ Usize.max →
      (OrderedIDPairUsizeResultTupleE.Insts.CoreIterTraitsIteratorIteratorResultTupleE it di).Yields ⟨i,p,at_⟩ (argv.map (·.2)) := by
  induction argv with
  | nil =>
    intro i p ds at_ inputs donors same room
    obtain rfl : ds = [] := by simpa [placed] using same
    obtain ⟨p',look,_,held⟩ := peeked donors
    obtain ⟨t,stop⟩ : ∃ t, it.next i = ok (none,t) := by cases inputs with | nil stop => exact ⟨_,stop⟩
    refine .nil (t := ⟨t,⟨p'.iter,none⟩,at_⟩) ?_
    change OrderedIDPairUsizeResultTupleE.Insts.CoreIterTraitsIteratorIteratorResultTupleE.next it di _ = _
    simp [OrderedIDPairUsizeResultTupleE.Insts.CoreIterTraitsIteratorIteratorResultTupleE.next,look,stop,
      core.iter.adapters.peekable.Peekable.next,held,core.option.Try.branch,core.option.FromResidual.from_residual]
  | cons x argv ih =>
    intro i p ds at_ inputs donors same room
    obtain ⟨p',look,left,held⟩ := peeked donors
    rcases x with ⟨_ | _,x⟩
    · have more : plain ((false,x) :: argv) = x :: plain argv := rfl
      rw [more] at inputs room
      simp only [placed] at same
      obtain ⟨j,step,rest⟩ : ∃ j, it.next i = ok (some x,j) ∧ it.Yields j (plain argv) := by
        cases inputs with | cons step rest => exact ⟨_,step,rest⟩
      simp only [List.length_cons] at room
      obtain ⟨n,sum,sum',is⟩ := Straight.plusSize at_ 1#usize (by change at_.val + 1 ≤ _; omega)
      have is : n.val = at_.val + 1 := is
      refine .cons (t := ⟨j,p',n⟩) ?_ (ih j p' ds n rest left (by rw [same,is]) (by omega))
      change OrderedIDPairUsizeResultTupleE.Insts.CoreIterTraitsIteratorIteratorResultTupleE.next it di _ = _
      cases ds with
      | nil =>
        simp [OrderedIDPairUsizeResultTupleE.Insts.CoreIterTraitsIteratorIteratorResultTupleE.next,look,step,sum,sum',lift]
      | cons d ds =>
        obtain ⟨d,r⟩ := d
        have wait : at_.val + 1 ≤ d.val := by
          refine placed_from argv (at_.val + 1) (d.val,r) ?_
          rw [← same]
          simp
        have wait : ¬ d.val ≤ at_.val := by omega
        simp [OrderedIDPairUsizeResultTupleE.Insts.CoreIterTraitsIteratorIteratorResultTupleE.next,look,step,sum,sum',lift,wait]
    · have more : plain ((true,x) :: argv) = plain argv := rfl
      rw [more] at inputs room
      cases ds with
      | nil => simp [placed] at same
      | cons d ds =>
        simp only [placed,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
        obtain ⟨d,r⟩ := d
        obtain ⟨⟨here,rfl⟩,same⟩ := same
        have due : d.val ≤ at_.val := by simpa using here.le
        have next : ∃ d', p'.iter = d' ∧ di.Yields d' ds := by
          cases left with
          | fresh => simp at held
          | seen run => exact ⟨_,rfl,run⟩
        obtain ⟨d',rfl,run⟩ := next
        refine .cons (t := ⟨i,⟨p'.iter,none⟩,at_⟩) ?_ (ih i _ ds at_ inputs (.fresh run) same room)
        change OrderedIDPairUsizeResultTupleE.Insts.CoreIterTraitsIteratorIteratorResultTupleE.next it di _ = _
        simp [OrderedIDPairUsizeResultTupleE.Insts.CoreIterTraitsIteratorIteratorResultTupleE.next,look,due,
          core.iter.adapters.peekable.Peekable.next,held,core.option.Try.branch]

/-- With a rejected option LLD also reads the inputs, and donors keep their places in argv. A bad value is the first error.
A conflict of output modes is one only if every input is good. -/
theorem rejected (it : Iterator I (core.result.Result Unit E)) (di : Iterator D (Std.Usize × core.result.Result Unit E))
    (fn : core.ops.function.FnMut R E Unit) (argv : List (Operand E)) (i : I) (d : D) (ds : List (Std.Usize × core.result.Result Unit E))
    (limit : Std.Usize) (r : R) (option : OptionError E) (inputs : it.Yields i (plain argv)) (donors : di.Yields d ds)
    (places : ds.map (fun d => (d.1.val,d.2)) = placed 0 argv) (room : (plain argv).length ≤ Usize.max) :
    (do let t ← finish_rejected it di fn option i d limit r; ok (some t)) =
      let errors := (argv.map (·.2)).filterMap error
      conclude fn r limit.val (match option with
        | .BeforeInputs e => e :: errors
        | .AfterInputs e => if errors.isEmpty then [e] else errors) := by
  have run := ordered it di argv i ⟨d,none⟩ ds 0#usize inputs (.fresh donors) places (by simpa using room)
  cases option with
  | BeforeInputs e =>
    have run := run.filterMap (finish_rejected.closure.Insts.CoreOpsFunctionFnMutTupleResultTupleEOption it di fn) () error
      (fun x _ => by cases x <;> simp [finish_rejected.closure.Insts.CoreOpsFunctionFnMutTupleResultTupleEOption,
        finish_rejected.closure.Insts.CoreOpsFunctionFnMutTupleResultTupleEOption.call_mut,core.result.Result.err,error])
    simp only [← shown _ fn _ _ e limit r (.inl run)]
    simp [finish_rejected,core.iter.traits.iterator.Iterator.peekable.default,core.iter.traits.iterator.Iterator.filter_map.default]
  | AfterInputs e =>
    have all := finish_exact _ fn _ _ limit r run
    simp only [finish_rejected,core.iter.traits.iterator.Iterator.peekable.default,bind_ok,bind_tc_ok,all]
    generalize (argv.map (·.2)).filterMap error = errors
    cases errors with
    | nil =>
      have one : ¬ (limit.val ≠ 0 ∧ limit.val < 1) := by omega
      simp [conclude,say,one,core.option.Option.unwrap_or]
    | cons x errors =>
      have last (l : List E) (h : l ≠ []) (f : E → Terminal E) : ∃ t, l.getLast?.map f = some t := by
        obtain ⟨y,e⟩ := List.getLast?_isSome.mpr h |> Option.isSome_iff_exists.mp
        exact ⟨f y,by rw [e]; rfl⟩
      unfold conclude
      by_cases c : limit.val ≠ 0 ∧ limit.val < (x :: errors).length
      · obtain ⟨t,e⟩ := last ((x :: errors).take limit.val) (by simp [c.1]) .LimitAfter
        simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,ite_eq_left c,e]
        simp [core.option.Option.unwrap_or]
      · obtain ⟨t,e⟩ := last (x :: errors) (by simp) .Error
        simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,ite_eq_right c,e]
        simp [core.option.Option.unwrap_or]

/-- Items of a list, and a callback that keeps the errors. -/
def items (T : Type) : Iterator (List T) T := { next := fun l => ok (l.head?,l.tail) }

theorem items_yield {T : Type} : ∀ l : List T, (items T).Yields l l
  | [] => .nil rfl
  | _ :: l => .cons rfl (items_yield l)

def keep : core.ops.function.FnMut (List Nat) Nat Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut := fun l e => ok ((),l ++ [e])

/-- With a limit of two, the third error is not reported. -/
theorem early_example : finish (items _) keep [.Ok (),.Err 1,.Err 2,.Err 3,.Ok ()] 2#usize [] = ok (some (.LimitAfter 2)) := by
  have run : Leads (items (core.result.Result Unit Nat)) [.Ok (),.Err 1,.Err 2,.Err 3,.Ok ()] [.Ok (),.Err 1,.Err 2,.Err 3] :=
    .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))
  have errors : [core.result.Result.Ok (),.Err 1,.Err 2,.Err 3].filterMap error = [1,2,3] := rfl
  rw [finish_early _ keep _ _ 2#usize [] run (by simp) (by rw [errors]; simp),errors]
  simp [conclude,say,keep]

/-- A donor with an error stands between a good and a bad input. -/
theorem rejected_example : (do let t ← finish_rejected (items _) (items _) keep (.BeforeInputs 1) [.Ok (),.Err 3] [(1#usize,.Err 2)] 0#usize []; ok (some t)) =
    ok (some (.Error 3)) := by
  have h := rejected (items _) (items _) keep [(false,.Ok ()),(true,.Err 2),(false,.Err 3)] [.Ok (),.Err 3] [(1#usize,.Err 2)] [(1#usize,.Err 2)]
    0#usize [] (.BeforeInputs 1) (items_yield _) (items_yield _) rfl (by simp [plain]; scalar_tac)
  have errors : (([(false,.Ok ()),(true,.Err 2),(false,.Err 3)] : List (Operand Nat)).map (·.2)).filterMap error = [2,3] := rfl
  rw [h]
  dsimp only
  rw [errors]
  simp [conclude,say,keep]

#print axioms finish_exact
#print axioms finish_early
#print axioms rejected
#print axioms early_example
#print axioms rejected_example
end bald_args_diagnostics.input_errors
