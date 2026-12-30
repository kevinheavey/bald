import PeAutoExport
import Straight
import ScanOn
import PeLinkReserved
import SplitChar
open Aeneas Aeneas.Std Result bald_pe_auto_export
namespace AutoFilter
set_option maxRecDepth 4000

theorem starts (s p : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 s p = ok (decide (p.val <+: s.val)) := by
  unfold core.slice.Slice.starts_with
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  split
  · congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,List.prefix_iff_eq_take,Slice.from_val,(List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]
  · next h => rw [decide_eq_false]; exact fun k => h (by simpa using k.length_le)

theorem ends (s p : Slice Std.U8) : core.slice.Slice.ends_with core.cmp.PartialEqU8 s p = ok (decide (p.val <:+ s.val)) := by
  unfold core.slice.Slice.ends_with
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  split
  · congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,List.suffix_iff_eq_drop,Slice.from_val,(List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]
  · next h => rw [decide_eq_false]; exact fun k => h (by simpa using k.length_le)

private theorem all_same : ∀ {x y : List Std.U8}, x.length = y.length → List.allM (fun (p : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq p.1 p.2) (x.zip y) = ok (decide (x = y))
  | [], [], _ => by simp; rfl
  | a :: x, b :: y, h => by
    have rest := all_same (x := x) (y := y) (by simpa using h)
    have one : core.cmp.PartialEqU8.eq a b = ok (decide (a = b)) := rfl
    simp only [List.zip_cons_cons,List.allM,bind_tc_ok]
    by_cases e : a = b
    · simp [e,rest]
    · simp [e]; rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem same (s : Slice Std.U8) {N : Std.Usize} (a : Array Std.U8 N) : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · next h => exact all_same h
  · next h => rw [decide_eq_false]; exact fun k => h (by rw [k])

/-- What rustc makes of a byte string in a pattern. -/
theorem fits (s : Slice Std.U8) {N : Std.Usize} (a : Array Std.U8 N) (len : Slice.len s = N) :
    core.intrinsics.slice_prefix_mismatch s (Array.to_slice a) N = if s.val = a.val then ok 0#i32 else ok 1#i32 := by
  have size : s.val.length = N.val := by have := congrArg UScalar.val len; simpa using this
  unfold core.intrinsics.slice_prefix_mismatch
  rw [ite_eq_left (by simp [size])]
  have whole : s.val.take N.val = s.val := List.take_of_length_le (by omega)
  have whole' : (Array.to_slice a).val.take N.val = a.val := by
    rw [Array.val_to_slice]
    exact List.take_of_length_le (Nat.le_of_eq a.property)
  rw [whole,whole']
  split <;> rfl

theorem any_ok {T : Type} {f : T → Result Bool} {good : T → Bool} (h : ∀ x, f x = ok (good x)) : ∀ l : List T, List.anyM f l = ok (l.any good)
  | [] => rfl
  | x :: xs => by
    rw [List.anyM,h x,bind_tc_ok,List.any_cons]
    cases good x
    · exact any_ok h xs
    · rfl

theorem listed (l : Slice (Slice Std.U8)) (s : Slice Std.U8) :
    core.slice.Slice.contains (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) l s = ok (l.val.any fun x => decide (s.val = x.val)) := by
  refine any_ok (fun x => (core.slice.cmp.PartialEqSlice.eq_u8 s x).trans (congrArg ok ?_)) l.val
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,(List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]

theorem any0 (l : Slice (Slice Std.U8)) (s : Slice Std.U8) : ∃ j, core.slice.iter.IteratorSliceIter.any gnu_allows.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3SliceU8Bool ⟨l,0⟩ s =
    ok (l.val.any fun p => decide (p.val <+: s.val),j) :=
  ScanOn.any gnu_allows.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3SliceU8Bool s (fun p => decide (p.val <+: s.val)) l fun p _ => by
    simp [gnu_allows.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3SliceU8Bool.call_mut,starts]
theorem any1 (l : Slice (Slice Std.U8)) (s : Slice Std.U8) : ∃ j, core.slice.iter.IteratorSliceIter.any gnu_allows.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared3SliceU8Bool ⟨l,0⟩ s =
    ok (l.val.any fun p => decide (p.val <+: s.val),j) := any0 l s

/-- Where the search ends. -/
noncomputable def rest (l : Slice (Slice Std.U8)) (s : Slice Std.U8) := (any0 l s).choose
theorem any0' (l : Slice (Slice Std.U8)) (s : Slice Std.U8) : core.slice.iter.IteratorSliceIter.any gnu_allows.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3SliceU8Bool ⟨l,0⟩ s =
    ok (l.val.any fun p => decide (p.val <+: s.val),rest l s) := (any0 l s).choose_spec
theorem any1' (l : Slice (Slice Std.U8)) (s : Slice Std.U8) : core.slice.iter.IteratorSliceIter.any gnu_allows.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared3SliceU8Bool ⟨l,0⟩ s =
    ok (l.val.any fun p => decide (p.val <+: s.val),rest l s) := (any0 l s).choose_spec

/-! ## The names -/

def bytes (s : String) : List Std.U8 := s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩

/-- A name that GNU `ld` never exports on its own. -/
def Reserved (m : PeLink.Machine) (n : List Std.U8) : Prop :=
  (∃ x ∈ (PeLink.gnuReserved m).names, n = bytes x) ∨ (∃ x ∈ (PeLink.gnuReserved m).prefixes, bytes x <+: n) ∨ ∃ x ∈ (PeLink.gnuReserved m).suffixes, bytes x <:+ n

/-- What `gnu_allows` does if the name may be exported. -/
def shares (object : Str) : Result Bool := do
  let o ← core.str.Str.strip_suffix core.str.pattern.PatternChar object ')'
  let member ← core.option.Option.and_then gnu_allows.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2StrOptionPairShared3StrShared4Str o ()
  let runtime ← core.option.Option.is_some_and gnu_allows.closure_3.Insts.CoreOpsFunctionFnOnceTuplePairShared2StrShared3StrBool member ()
  if runtime then ok false else do
    let s ← core.option.Option.map_or gnu_allows.closure_4.Insts.CoreOpsFunctionFnOnceTuplePairShared2StrShared3StrShared4Str member object ()
    let s ← gnu_allows.base s
    let b ← core.slice.Slice.contains (core.cmp.PartialEqShared core.cmp.PartialEqStr) (Array.to_slice (Array.make 10#usize [toStr "crt0.o",toStr "crt1.o",toStr "crt2.o",
      toStr "dllcrt1.o",toStr "dllcrt2.o",toStr "gcrt0.o",toStr "gcrt1.o",toStr "gcrt2.o",toStr "crtbegin.o",toStr "crtend.o"])) s
    ok (!b)

theorem space (x : String) : x.splitOn " " = (x.toList.splitOnP (· == ' ')).map String.ofList := SplitChar.split_char (by decide) (by decide) (by decide) (by decide) (by decide) x

theorem names64 : (PeLink.gnuReserved .x64).names = ["cygwin_crt0","cygwin_premain0","cygwin_premain1","cygwin_premain2","cygwin_premain3","_NULL_IMPORT_DESCRIPTOR",
    "_pei386_runtime_relocator","do_pseudo_reloc","impure_ptr","_impure_ptr","_fmode","environ","__dso_handle","DllEntryPoint","DllMain","DllMainCRTStartup","_cygwin_dll_entry",
    "_cygwin_crt0_common","_cygwin_noncygwin_dll_entry"] := by
  unfold PeLink.gnuReserved; simp only [space]; decide +kernel
theorem prefixes64 : (PeLink.gnuReserved .x64).prefixes = [".","__rtti_","__builtin_","__nm_","_head_","_IMPORT_DESCRIPTOR_"] := by
  unfold PeLink.gnuReserved; simp only [space]; decide +kernel

/-- One comparison of a pattern with byte strings of one length. `k` is a `match` on the number. -/
theorem one_ (s : Slice Std.U8) {N : Std.Usize} (a : Array Std.U8 N) (e : Result Bool) (k : Std.I32 → Result Bool) :
    (if Slice.len s = N then Aeneas.Std.bind (core.intrinsics.slice_prefix_mismatch s (Array.to_slice a) N) k else e) =
      if Slice.len s = N then (if s.val = a.val then k 0#i32 else k 1#i32) else e := by
  split
  · next h =>
    rw [fits s a h]
    split <;> rw [Aeneas.Std.bind_ok]
  · rfl
theorem Fitting {s : Slice Std.U8} {N : Std.Usize} {a : Array Std.U8 N} (h : s.val = a.val) : Slice.len s = N :=
  UScalar.eq_of_val_eq (by simp [h])

/-! A `match` asks for the length first. The bytes say it already. -/
theorem last_ {T : Type} (s : Slice Std.U8) {N : Std.Usize} (a : Array Std.U8 N) (x y : T) :
    (if Slice.len s = N then (if s.val = a.val then x else y) else y) = if s.val = a.val then x else y := by
  by_cases h : s.val = a.val
  · simp [h,Fitting h]
  · simp [h]
theorem next_ {T : Type} (s : Slice Std.U8) {N M : Std.Usize} (a : Array Std.U8 N) (c : Array Std.U8 M) (x y z : T) (ne : M.val ≠ N.val) :
    (if Slice.len s = N then (if s.val = a.val then x else y) else if s.val = c.val then x else z) =
      if s.val = a.val then x else if s.val = c.val then x else if Slice.len s = N then y else z := by
  by_cases h : s.val = a.val
  · simp [h,Fitting h]
  · by_cases k : s.val = c.val
    · have : Slice.len s ≠ N := fun e => ne (by rw [← e,Fitting k])
      simp [k,this]
    · simp [h,k]
theorem over_ {T : Type} (s : Slice Std.U8) {N M : Std.Usize} (c : Array Std.U8 M) (x y z : T) (ne : M.val ≠ N.val) :
    (if Slice.len s = N then y else if s.val = c.val then x else z) = if s.val = c.val then x else if Slice.len s = N then y else z := by
  by_cases k : s.val = c.val
  · have : Slice.len s ≠ N := fun e => ne (by rw [← e,Fitting k])
    simp [k,this]
  · simp [k]
theorem pick (p : Prop) [Decidable p] : (if p then ok true else ok false : Result Bool) = ok (decide p) := by split <;> simp [*]
theorem both (p : Prop) [Decidable p] (a b : Bool) : (if p then ok a else ok b : Result Bool) = ok (if p then a else b) := by split <;> rfl
/-- `Reserved` for lists that the kernel can look through. -/
def In (names prefixes suffixes : List String) (n : List Std.U8) : Prop :=
  (∃ x ∈ names, n = bytes x) ∨ (∃ x ∈ prefixes, bytes x <+: n) ∨ ∃ x ∈ suffixes, bytes x <:+ n
instance {a b c n} : Decidable (In a b c n) := by unfold In; infer_instance

section
variable {a b c : List String} {n : List Std.U8}
private theorem In.name {l : List Std.U8} (h : n = l) (is : ∃ x ∈ a, l = bytes x) : In a b c n := .inl (by rw [h]; exact is)
private theorem In.names {l : List (Slice Std.U8)} (h : (l.any fun x => decide (n = x.val)) = true) (is : ∀ y ∈ l, ∃ x ∈ a, y.val = bytes x) : In a b c n := by
  obtain ⟨y,mem,e⟩ := List.any_eq_true.mp h
  exact .inl (by rw [of_decide_eq_true e]; exact is y mem)
private theorem In.front {l : List Std.U8} (h : l <+: n) (is : ∃ x ∈ b, l = bytes x) : In a b c n := by
  obtain ⟨x,mem,e⟩ := is
  exact .inr (.inl ⟨x,mem,e ▸ h⟩)
private theorem In.fronts {l : List (Slice Std.U8)} (h : (l.any fun x => decide (x.val <+: n)) = true) (is : ∀ y ∈ l, ∃ x ∈ b, y.val = bytes x) : In a b c n := by
  obtain ⟨y,mem,e⟩ := List.any_eq_true.mp h
  exact In.front (of_decide_eq_true e) (is y mem)
private theorem In.end_ {l : List Std.U8} (h : l <:+ n) (is : ∃ x ∈ c, l = bytes x) : In a b c n := by
  obtain ⟨x,mem,e⟩ := is
  exact .inr (.inr ⟨x,mem,e ▸ h⟩)
end

open Lean Elab Tactic Meta in
/-- Two cases for the first condition on the left of the goal. `split` would simplify everything around it, and all the byte strings with that. -/
elab "take" h:ident : tactic => withMainContext do
  let some (_,goal,_) := (← instantiateMVars (← getMainTarget)).eq? | throwError "no equation"
  let rec look (e : Expr) (fuel : Nat := 9) : Option Expr := do
    let fuel + 1 := fuel | none
    let e ← e.find? fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars
    let c := e.getArg! 1
    if (c.find? fun e => e.isAppOfArity ``ite 5).isSome then look c fuel else some c
  let some c := look goal | throwError "no condition"
  let c ← Term.exprToSyntax c
  evalTactic (← `(tactic| by_cases $h : $c <;> [rw [ite_eq_left $h]; rw [ite_eq_right $h]]))

section
variable {n : Slice Std.U8} {x : String}
private theorem no_name {l : List Std.U8} (h : ¬n.val = l) (e : n.val = bytes x) (is : l = bytes x) : False := h (e.trans is.symm)
private theorem no_names {l : List (Slice Std.U8)} (h : ¬(l.any fun y => decide (n.val = y.val)) = true) (e : n.val = bytes x) (is : ∃ y ∈ l, y.val = bytes x) : False := by
  obtain ⟨y,mem,k⟩ := is
  exact h (List.any_eq_true.mpr ⟨y,mem,decide_eq_true (e.trans k.symm)⟩)
private theorem no_length {N : Std.Usize} (h : ¬Slice.len n = N) (e : n.val = bytes x) (is : (bytes x).length = N.val) : False :=
  h (UScalar.eq_of_val_eq (by rw [← is,← e]; simp))
private theorem no_front {l : List Std.U8} (h : ¬l <+: n.val) (e : bytes x <+: n.val) (is : l = bytes x) : False := h (is ▸ e)
private theorem no_fronts {l : List (Slice Std.U8)} (h : ¬(l.any fun y => decide (y.val <+: n.val)) = true) (e : bytes x <+: n.val) (is : ∃ y ∈ l, y.val = bytes x) : False := by
  obtain ⟨y,mem,k⟩ := is
  exact h (List.any_eq_true.mpr ⟨y,mem,decide_eq_true (k ▸ e)⟩)
private theorem no_end {l : List Std.U8} (h : ¬l <:+ n.val) (e : bytes x <:+ n.val) (is : l = bytes x) : False := h (is ▸ e)
end

open Lean Elab Tactic Meta in
/-- One of the comparisons that failed is that of `e`. -/
elab "refute" e:ident : tactic => withMainContext do
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let h ← Term.exprToSyntax d.toExpr
      for f in [``no_name,``no_names,``no_length,``no_front,``no_fronts,``no_end] do
        if ← tryTactic (withoutRecover <| evalTactic (← `(tactic| exact $(mkIdent f) $h $e (by decide +kernel)))) then return
  throwError "none of them"

open Lean Elab Tactic Meta in
/-- Runs each `match` on a known number. -/
elab "decided" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let answers ← [true,false].mapM fun b => mkAppM ``Aeneas.Std.Result.ok #[toExpr b]
  let new ← Meta.transform goal (pre := fun e => do
    if !e.hasLooseBVars && (← isMatcherApp e) then
      for answer in answers do
        if ← withNewMCtxDepth (isDefEq e answer) then return .done answer
    return .continue)
  liftMetaTactic fun g => return [← g.change new]

theorem names32 : (PeLink.gnuReserved .i386).names = ["cygwin_crt0","cygwin_premain0","cygwin_premain1","cygwin_premain2","cygwin_premain3","_NULL_IMPORT_DESCRIPTOR",
    "_pei386_runtime_relocator","do_pseudo_reloc","impure_ptr","_impure_ptr","_fmode","environ","__dso_handle","DllEntryPoint@0","DllMain@12","DllMainCRTStartup@12",
    "cygwin_attach_dll","_cygwin_dll_entry@12","_cygwin_crt0_common@8","_cygwin_noncygwin_dll_entry@12"] := by
  unfold PeLink.gnuReserved; simp only [space]; decide +kernel
theorem prefixes32 : (PeLink.gnuReserved .i386).prefixes = [".","__rtti_","__builtin_","__nm_","_head_","_IMPORT_DESCRIPTOR_"] := by
  unfold PeLink.gnuReserved; simp only [space]; decide +kernel

/-- What a C name is without the underscore of i386. -/
def plain (s : Slice Std.U8) : Slice Std.U8 := match h : s.val with
  | b :: l => if b = 95#u8 then .from l (by have := s.property; rw [h] at this; exact (Nat.le_succ _).trans this) else s
  | [] => s

private theorem cut_ok (s p : Slice Std.U8) (is : p.val = [95#u8]) : Aeneas.Std.bind (if p.length ≤ s.length then
      Aeneas.Std.bind (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 (s.cutAt p.length).1 p) fun found => ok (if found then some (s.cutAt p.length).2 else none)
    else ok none) (fun o => ok (core.option.Option.unwrap_or o s)) = ok (plain s) := by
  have one : p.length = 1 := congrArg List.length is
  rw [core.slice.cmp.PartialEqSlice.eq_u8,is,one]
  unfold plain
  split
  · next long =>
    split
    · next b l at_ =>
      by_cases e : b = 95#u8
      · simp [Slice.cutAt,at_,e,core.option.Option.unwrap_or]
      · have : ¬b.val = 95 := fun h => e (UScalar.eq_of_val_eq h)
        simp [Slice.cutAt,at_,e,this,core.option.Option.unwrap_or]
    · next at_ => simp [Slice.length,at_] at long
  · next short =>
    split
    · next b l at_ => simp [Slice.length,at_] at short
    · rw [bind_ok]; rfl

theorem plain_ok (s : Slice Std.U8) : (do
    let o ← core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 1#usize) core.cmp.PartialEqU8 s (Array.make 1#usize [ 95#u8 ])
    ok (core.option.Option.unwrap_or o s)) = ok (plain s) := by
  have h := cut_ok s (Array.to_slice (Array.make 1#usize [ 95#u8 ])) (by decide +kernel)
  refine Eq.trans ?_ h
  unfold core.slice.Slice.strip_prefix
  exact congrArg (Aeneas.Std.bind · _) (bind_ok (Array.to_slice (Array.make 1#usize [ 95#u8 ])) _)

set_option maxHeartbeats 4000000 in
/-- **A name that is reserved is never exported, and the file decides about any other.** -/
theorem split_ (object : Str) (s : Slice Std.U8) (i386 : Bool) : gnu_allows object s i386 =
    let r := PeLink.gnuReserved (if i386 then .i386 else .x64)
    if In r.names r.prefixes r.suffixes (if i386 then plain s else s).val then ok false else shares object := by
  dsimp only
  unfold gnu_allows
  cases i386
  case' false =>
    simp only [Bool.false_eq_true,ite_false,names64,prefixes64,show (PeLink.gnuReserved .x64).suffixes = ["_NULL_THUNK_DATA","_iname"] from rfl,bind_ok]
    generalize s = n
  case' true =>
    simp only [ite_true,names32,prefixes32,show (PeLink.gnuReserved .i386).suffixes = ["_NULL_THUNK_DATA","_iname"] from rfl]
    rw [plain_ok]
    simp only [bind_ok]
    generalize plain s = n
  all_goals
    simp only [Bool.false_eq_true,ite_false,same,starts,ends,listed,bind_ok,lift,core.slice.Slice.iter]
    simp only [one_,any0',any1',bind_ok,decide_eq_true_eq,uncurry_apply_pair]
    decided
    repeat first
      | rw [last_]
      | rw [ite_self]
      | (rw [next_ (ne := ?ne)]; case ne => scalar_tac)
      | (rw [over_ (ne := ?ne)]; case ne => scalar_tac)
    iterate 20 all_goals try (take h; all_goals try simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_true,ite_false])
    all_goals try (rw [ite_eq_left (by first
      | exact In.name ‹_› (by decide +kernel)
      | exact In.names ‹_› (by decide +kernel)
      | exact In.fronts ‹_› (by decide +kernel)
      | exact In.front ‹_› (by decide +kernel)
      | exact In.end_ ‹_› (by decide +kernel))])
    rw [ite_eq_right (by
      rintro (⟨x,mem,e⟩ | ⟨x,mem,e⟩ | ⟨x,mem,e⟩)
      all_goals
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        repeat' (first | subst mem | (rcases mem with rfl | mem))
        all_goals refute e)]
    unfold shares
    simp only [Aeneas.Std.bind_assoc,bind_ok,uncurry_apply_pair,ite_true,ite_false,Bool.false_eq_true]
    refine congrArg (Aeneas.Std.bind _) (funext fun o => congrArg (Aeneas.Std.bind _) (funext fun m => congrArg (Aeneas.Std.bind _) (funext fun r => ?_)))
    cases r <;> simp
#print axioms split_
end AutoFilter
