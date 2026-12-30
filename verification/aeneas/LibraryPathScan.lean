import LiteralText
import OptionGroups

/-! The sparse scan for LLD's search directories finds the directories of every `-L` and `--library-path` option,
in order, and none that another option owns. -/
open Aeneas Aeneas.Std Result ControlFlow bald_driver_options CliText OptionGroups
open core.str.pattern IteratorStream
namespace LibraryPathScan
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local implicit_reducible] Str

def after (word literal : Std.Str) : Option Std.Str :=
  if bytes literal <+: bytes word then some (Str.dropBytes word (bytes literal).length) else none

private theorem strip (w l : Std.Str) : core.str.Str.strip_prefix PatternStr w l = ok (after w l) := by
  simp only [core.str.Str.strip_prefix,after,width,List.find?_cons,List.find?_nil]
  by_cases h : bytes l <+: bytes w
  · have t : (Slice.val l).isPrefixOf (Slice.val w) = true := List.isPrefixOf_iff_prefix.mpr h
    simp [t,h,bytes]
  · have t : (Slice.val l).isPrefixOf (Slice.val w) = false := by
      rw [Bool.eq_false_iff]; exact fun c => h (List.isPrefixOf_iff_prefix.mp c)
    simp [t,h,bytes]

/-- The directory that an option names: its own word, or what is joined to it. -/
def directory (flag : Std.Str) (values : List Std.Str) : Option Std.Str :=
  if flag = toStr "-L" ∨ flag = toStr "--library-path" ∨ flag = toStr "-library-path" then values.head?
  else (after flag (toStr "-L")).or ((after flag (toStr "--library-path=")).or (after flag (toStr "-library-path=")))

theorem directory_exact (flag : Std.Str) (values : Slice Std.Str) :
    scan.search_directory flag values = ok (directory flag values.val) := by
  have first : (do let o ← core.slice.Slice.first values; core.option.Option.copied (Shared0T.Insts.CoreMarkerCopy Std.Str) o) =
      ok values.val.head? := by
    simp only [core.slice.Slice.first,bind_ok]
    cases values.val.head? <;> rfl
  unfold scan.search_directory directory
  simp only [core.str.traits.PartialEqStr.eq,bind_ok,decide_eq_true_eq]
  by_cases a : flag = toStr "-L"
  · simp only [a,ite_true,bind_ok,first,true_or]
  by_cases b : flag = toStr "--library-path"
  · simp only [eq_false a,eq_true b,ite_true,ite_false,bind_ok,first,true_or,or_true]
  by_cases c : flag = toStr "-library-path"
  · simp only [eq_false a,eq_false b,eq_true c,ite_true,ite_false,bind_ok,first,or_true]
  simp only [a,b,c,ite_false,bind_ok,Bool.false_eq_true,strip,or_self]
  cases after flag (toStr "-L") <;> cases after flag (toStr "--library-path=") <;> simp

/-- A word that the scan stops at. -/
def candidate (w : Std.Str) : Bool :=
  decide (w = toStr "--") || (bytes (toStr "-L")).isPrefixOf (bytes w) || (bytes (toStr "--library-path")).isPrefixOf (bytes w) ||
    (bytes (toStr "-library-path")).isPrefixOf (bytes w)

private theorem longer {a b w : Std.Str} (ab : bytes a <+: bytes b) (h : bytes b <+: bytes w) : (bytes a).isPrefixOf (bytes w) = true :=
  List.isPrefixOf_iff_prefix.mpr (ab.trans h)

theorem directory_candidate (w : Std.Str) (values : List Std.Str) (d : Std.Str) (h : directory w values = some d) : candidate w = true := by
  have long : bytes (toStr "--library-path") <+: bytes (toStr "--library-path=") := by decide +kernel
  have short : bytes (toStr "-library-path") <+: bytes (toStr "-library-path=") := by decide +kernel
  unfold directory at h
  split at h
  · rename_i is
    rcases is with rfl | rfl | rfl <;> decide +kernel
  · unfold after at h
    unfold candidate
    by_cases a : bytes (toStr "-L") <+: bytes w
    · simp [longer List.prefix_rfl a]
    by_cases b : bytes (toStr "--library-path=") <+: bytes w
    · simp [longer long b]
    by_cases c : bytes (toStr "-library-path=") <+: bytes w
    · simp [longer short c]
    simp [a,b,c] at h

variable {σ : Type} [Foreign σ] (count : Driver → Std.Str → Option Std.Str → Std.Usize)
    (counts : ∀ d w n, scan.operand_count d w n = ok (count d w n))
    (most : Driver → Std.Usize) (mosts : ∀ d, scan.max_operands d = ok (most d)) (bound : ∀ d w n, (count d w n).val ≤ (most d).val)

/-- The directories of a command line by its options. -/
def directories (d : Driver) (words : List Std.Str) : List Std.Str := (groups (count d) words).filterMap fun g => directory g.1 g.2

private theorem quiet (w : Std.Str) (h : candidate w = false) : w ≠ toStr "--" ∧ ∀ values, directory w values = none := by
  constructor
  · rintro rfl; revert h; decide +kernel
  · intro values
    cases e : directory w values with
    | none => rfl
    | some d => rw [directory_candidate w values d e] at h; cases h

/-- Words before `s` that name no directory and own nothing from `s` on can be left out. -/
private theorem skip (d : Driver) (words : List Std.Str) (a s : Nat) (le : a ≤ s) (inside : s ≤ words.length)
    (still : ∀ i w rest, a ≤ i → i < s → words.drop i = w :: rest → candidate w = false)
    (apart : ∀ i w rest, a ≤ i → i < s → words.drop i = w :: rest → i + 1 + (count d w rest.head?).val ≤ s) :
    directories count d (words.drop a) = directories count d (words.drop s) := by
  induction n : s - a using Nat.strongRecOn generalizing a with
  | _ n ih =>
    by_cases done_ : a = s
    · rw [done_]
    obtain ⟨w,rest,tail⟩ : ∃ w rest, words.drop a = w :: rest := List.exists_cons_of_length_pos (by rw [List.length_drop]; omega)
    obtain ⟨free,none_⟩ := quiet w (still a w rest (Nat.le_refl _) (by omega) tail)
    have ends := apart a w rest (Nat.le_refl _) (by omega) tail
    have more := ih _ (by omega) (a + 1 + (count d w rest.head?).val) ends (fun i w rest h => still i w rest (by omega))
      (fun i w rest h => apart i w rest (by omega)) rfl
    rw [← more,← List.drop_drop,← List.drop_drop,tail]
    simp only [directories,List.drop_one,List.tail_cons]
    rw [groups,ite_eq_right free,List.filterMap_cons]
    simp only [none_]

private theorem silent (d : Driver) (words : List Std.Str) (still : ∀ w ∈ words, candidate w = false) : directories count d words = [] := by
  induction n : words.length using Nat.strongRecOn generalizing words with
  | _ n ih =>
    cases words with
    | nil => simp [directories,groups]
    | cons w rest =>
      obtain ⟨free,none_⟩ := quiet w (still w (by simp))
      have more := ih _ (by rw [← n]; simp) (rest.drop (count d w rest.head?).val) (fun v h => still v (List.mem_cons_of_mem _ (List.mem_of_mem_drop h))) rfl
      simp only [directories] at more ⊢
      rw [groups,ite_eq_right free,List.filterMap_cons]
      simp only [none_,more]

private theorem next_search_exact (args : Slice Std.Str) (i : Std.Usize) (inside : i.val ≤ args.val.length) :
    ∃ t : Std.Usize, scan.next_search_loop args i = ok t ∧ i.val ≤ t.val ∧ t.val ≤ args.val.length ∧
      ∀ k w rest, i.val ≤ k → k < t.val → args.val.drop k = w :: rest → candidate w = false := by
  have limit := args.property
  induction n : args.val.length - i.val using Nat.strongRecOn generalizing i with
  | _ n ih =>
    cases tail : args.val.drop i.val with
    | nil =>
      have short := congrArg List.length tail
      rw [List.length_drop,List.length_nil] at short
      have l : (Slice.len args).val = args.val.length := rfl
      exact ⟨i,leave (by simp only [scan.next_search_loop.body,show ¬ i < Slice.len args by rw [UScalar.lt_equiv,l]; omega,ite_false]),
        Nat.le_refl _,inside,fun k _ _ a b => absurd b (by omega)⟩
    | cons w rest =>
      obtain ⟨long,go,read⟩ := below args i w rest tail
      have test : scan.may_search args i = ok (candidate w) := by
        simp only [scan.may_search,read,bind_ok,core.str.traits.PartialEqStr.eq,starts,decide_eq_true_eq,candidate]
        by_cases a : w = toStr "--" <;> cases b : (bytes (toStr "-L")).isPrefixOf (bytes w) <;>
          cases c : (bytes (toStr "--library-path")).isPrefixOf (bytes w) <;> simp [a,b,c]
      cases hit : candidate w with
      | true =>
        exact ⟨i,leave (by simp only [scan.next_search_loop.body,go,ite_true,test,hit,bind_ok]),Nat.le_refl _,inside,
          fun k _ _ a b => absurd b (by omega)⟩
      | false =>
        obtain ⟨j,add,addw,jv⟩ := Straight.plusSize i 1#usize (by simpa using (by omega : i.val + 1 ≤ Std.Usize.max))
        have jv : j.val = i.val + 1 := by simpa using jv
        obtain ⟨t,run,le,tl,still⟩ := ih (args.val.length - j.val) (by omega) j (by omega) rfl
        refine ⟨t,(turn ?_).trans run,by omega,tl,fun k v rest' a b here => ?_⟩
        · simp only [scan.next_search_loop.body,go,ite_true,test,hit,bind_ok,Bool.false_eq_true,ite_false,add,addw,lift]
        · by_cases same : k = i.val
          · rw [same,tail] at here; cases here; exact hit
          · exact still k v rest' (by omega) b here

private theorem inclusive (n : Nat) (r : core.ops.range.RangeInclusive Std.Usize) (fresh : r.exhausted = false) (size : r.end.val + 1 - r.start.val = n) :
    ∃ xs, Reads (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepUsize).next r xs ∧
      ∀ v : Nat, (∃ x ∈ xs, x.val = v) ↔ r.start.val ≤ v ∧ v ≤ r.end.val := by
  induction n generalizing r with
  | zero =>
    obtain ⟨⟨o,r'⟩,run,spec⟩ := Straight.result (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec r)
    simp only [show r.end.val < r.start.val by omega,or_true,ite_true] at spec
    obtain ⟨rfl,rfl⟩ := spec
    exact ⟨[],.nil run,fun v => by simp; omega⟩
  | succ n ih =>
    obtain ⟨⟨o,r'⟩,run,spec⟩ := Straight.result (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec r)
    simp only [fresh,Bool.false_eq_true,false_or,show ¬ r.end.val < r.start.val by omega,ite_false] at spec
    split at spec
    · obtain ⟨rfl,start,ends,on⟩ := spec
      obtain ⟨xs,reads,all⟩ := ih r' on (by rw [ends,start]; omega)
      refine ⟨r.start :: xs,.cons run reads,fun v => ?_⟩
      have := all v
      rw [ends,start] at this
      simp only [List.mem_cons,exists_eq_or_imp,this]
      omega
    · obtain ⟨rfl,-,-,off⟩ := spec
      obtain ⟨⟨o,r''⟩,run',spec⟩ := Straight.result (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec r')
      simp only [off,true_or,ite_true] at spec
      obtain ⟨rfl,rfl⟩ := spec
      exact ⟨[r.start],.cons run (.nil run'),fun v => by simp; omega⟩

/-- Whether an option at or after `floor` could own the word at `cut`, looking back no further than `maximum`. -/
theorem may_be_owned_exact {F : Type} (inst : core.ops.function.Fn F Std.Usize Std.Usize) (f : F) (arity : Nat → Nat) (floor cut maximum : Std.Usize)
    (le : floor.val ≤ cut.val) (reads : ∀ i : Std.Usize, floor.val ≤ i.val → i.val < cut.val → ∃ n : Std.Usize, inst.call f i = ok n ∧ n.val = arity i.val) :
    ∃ b, bald_driver_option_bounds.may_be_owned inst floor cut maximum f = ok b ∧
      (b = true ↔ ∃ i, floor.val ≤ i ∧ i < cut.val ∧ cut.val - i ≤ maximum.val ∧ cut.val ≤ i + arity i) := by
  obtain ⟨m,sub,subw,mv⟩ := Straight.minusSize cut floor le
  have least : (core.cmp.impls.OrdUsize.min maximum m).val = min maximum.val m.val := by
    unfold core.cmp.impls.OrdUsize.min
    split <;> scalar_tac
  obtain ⟨xs,reads_,all⟩ := inclusive _ ⟨1#usize,core.cmp.impls.OrdUsize.min maximum m,false⟩ rfl rfl
  simp only [least,show (1#usize : Std.Usize).val = 1 from rfl] at all
  have test : ∀ x ∈ xs, (bald_driver_option_bounds.may_be_owned.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool inst).call_mut (f,cut) x =
      ok (decide (x.val ≤ arity (cut.val - x.val)),(f,cut)) := by
    intro x mem
    have inside := (all x.val).mp ⟨x,mem,rfl⟩
    obtain ⟨i,back,backw,iv⟩ := Straight.minusSize cut x (by omega)
    obtain ⟨n,call,nv⟩ := reads i (by omega) (by omega)
    change bald_driver_option_bounds.may_be_owned.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut inst (f,cut) x = _
    unfold bald_driver_option_bounds.may_be_owned.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
    simp only [uncurry,back,backw,lift,bind_ok,call]
    rw [← iv,← nv]
    rfl
  obtain ⟨j,found⟩ := findOn _ _ _ _ reads_ test
  refine ⟨_,by simp only [bald_driver_option_bounds.may_be_owned,sub,subw,lift,bind_ok,core.ops.range.RangeInclusive.new,
    core.iter.traits.iterator.Iterator.any.default,found,uncurry]; rfl,?_⟩
  rw [List.isSome_find?,List.any_eq_true]
  constructor
  · rintro ⟨x,mem,yes⟩
    have inside := (all x.val).mp ⟨x,mem,rfl⟩
    have yes := of_decide_eq_true yes
    exact ⟨cut.val - x.val,by omega,by omega,by omega,by omega⟩
  · rintro ⟨i,a,b,c,e⟩
    obtain ⟨x,mem,xv⟩ := (all (cut.val - i)).mpr (by omega)
    refine ⟨x,mem,decide_eq_true ?_⟩
    rw [xv,show cut.val - (cut.val - i) = i by omega]
    omega

include counts mosts bound in
/-- The restart position comes before `target`, and no option before it reaches past it. -/
private theorem restart_exact (d : Driver) (args : Slice Std.Str) (a t : Std.Usize) (le : a.val ≤ t.val) (inside : t.val < args.val.length) :
    ∃ s : Std.Usize, scan.restart args d a t = ok s ∧ a.val ≤ s.val ∧ s.val ≤ t.val ∧
      ∀ i w rest, a.val ≤ i → i < s.val → args.val.drop i = w :: rest → i + 1 + (count d w rest.head?).val ≤ s.val := by
  have arity (s : Std.Usize) (st : s.val < args.val.length) (low : a.val ≤ s.val) :
      ∃ b, scan.owned_by_earlier args d a (most d) s = ok b ∧
        (b = true ↔ ∃ i, a.val ≤ i ∧ i < s.val ∧ s.val - i ≤ (most d).val ∧
          s.val ≤ i + (match args.val.drop i with | [] => 0 | w :: rest => (count d w rest.head?).val)) := by
    refine may_be_owned_exact scan.owned_by_earlier.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize (d,args)
      (fun i => match args.val.drop i with | [] => 0 | w :: rest => (count d w rest.head?).val) a s (most d) low (fun i _ is => ?_)
    obtain ⟨w,rest,tail⟩ : ∃ w rest, args.val.drop i.val = w :: rest := List.exists_cons_of_length_pos (by rw [List.length_drop]; omega)
    obtain ⟨long,-,read⟩ := below args i w rest tail
    obtain ⟨j,add,addw,jv⟩ := Straight.plusSize i 1#usize (by have := args.property; simpa using (by omega : i.val + 1 ≤ Std.Usize.max))
    have jv : j.val = i.val + 1 := by simpa using jv
    obtain ⟨v,more,here⟩ : ∃ v more, args.val.drop j.val = v :: more := List.exists_cons_of_length_pos (by rw [List.length_drop]; omega)
    obtain ⟨-,-,read'⟩ := below args j v more here
    have head : rest.head? = some v := by
      have : rest = args.val.drop j.val := by rw [jv,← List.drop_drop,tail]; rfl
      rw [this,here]; rfl
    refine ⟨count d w (some v),?_,by simp only [tail,head]⟩
    change scan.owned_by_earlier.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call (d,args) i = _
    unfold scan.owned_by_earlier.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call
    simp only [uncurry,read,read',add,addw,lift,bind_ok,counts]
  have walk (s : Std.Usize) (low : a.val ≤ s.val) (st : s.val ≤ t.val) :
      ∃ s' : Std.Usize, scan.restart_loop args d a (most d) s = ok s' ∧ a.val ≤ s'.val ∧ s'.val ≤ t.val ∧
        ∀ i w rest, a.val ≤ i → i < s'.val → args.val.drop i = w :: rest → i + 1 + (count d w rest.head?).val ≤ s'.val := by
    induction n : s.val - a.val using Nat.strongRecOn generalizing s with
    | _ m ih =>
      obtain ⟨b,test,means⟩ := arity s (by omega) low
      cases b with
      | true =>
        obtain ⟨i,ai,is,-,-⟩ := means.mp rfl
        obtain ⟨p,sub,subw,pv⟩ := Straight.minusSize s 1#usize (by simpa using (by omega : 1 ≤ s.val))
        have pv : p.val = s.val - 1 := by simpa using pv
        have fewer : p.val - a.val < m := by
          rw [pv,← n]
          exact (by omega : ∀ x y : Nat, y < x → x - 1 - y < x - y) _ _ (Nat.lt_of_le_of_lt ai is)
        have above : a.val ≤ p.val := by omega
        have under : p.val ≤ t.val := by omega
        obtain ⟨s',run,spec⟩ := ih _ fewer p above under rfl
        exact ⟨s',(turn (by simp only [scan.restart_loop.body,test,bind_ok,ite_true,sub,subw,lift])).trans run,spec⟩
      | false =>
        refine ⟨s,leave (by simp only [scan.restart_loop.body,test,bind_ok,Bool.false_eq_true,ite_false]),low,st,fun i w rest ai is tail => ?_⟩
        have none_ : ¬ _ := fun h => Bool.false_ne_true (means.mpr h)
        have few := bound d w rest.head?
        rcases Nat.lt_or_ge (most d).val (s.val - i) with far | near
        · omega
        · refine Nat.le_of_not_lt fun h => none_ ⟨i,ai,is,near,?_⟩
          simp only [tail]
          omega
  obtain ⟨s,run,spec⟩ := walk t le (Nat.le_refl _)
  exact ⟨s,by simp only [scan.restart,mosts,bind_ok,run],spec⟩

include counts in
/-- Whole options are read from `s` until one starts at `t` or goes past it. -/
private theorem seek_exact (d : Driver) (args : Slice Std.Str) (s t : Std.Usize) (le : s.val ≤ t.val) (inside : t.val < args.val.length)
    (still : ∀ i w rest, s.val ≤ i → i < t.val → args.val.drop i = w :: rest → candidate w = false) :
    ∃ e : Std.Usize, scan.Options.seek_loop args d s t = ok (decide (e = t),e) ∧ t.val ≤ e.val ∧ e.val ≤ args.val.length ∧
      directories count d (args.val.drop s.val) = directories count d (args.val.drop e.val) := by
  induction n : t.val - s.val using Nat.strongRecOn generalizing s with
  | _ n ih =>
    by_cases there : s < t
    swap
    · have same : s = t := UScalar.eq_of_val_eq (by rw [UScalar.lt_equiv] at there; omega)
      subst same
      exact ⟨s,leave (by simp only [scan.Options.seek_loop.body,there,ite_false,decide_true]),Nat.le_refl _,by omega,rfl⟩
    have lt : s.val < t.val := by rwa [UScalar.lt_equiv] at there
    obtain ⟨w,rest,tail⟩ : ∃ w rest, args.val.drop s.val = w :: rest := List.exists_cons_of_length_pos (by rw [List.length_drop]; omega)
    obtain ⟨long,-,-⟩ := below args s w rest tail
    obtain ⟨free,none_⟩ := quiet w (still _ w rest (Nat.le_refl _) lt tail)
    obtain ⟨values,k,step,-,kv,after_⟩ := next_option count counts ⟨args,s,d⟩ w rest tail free
    simp only at step kv after_
    have onward : directories count d (args.val.drop s.val) = directories count d (args.val.drop k.val) := by
      rw [tail,after_]
      simp only [directories]
      rw [groups,ite_eq_right free,List.filterMap_cons]
      simp only [none_]
    have go : scan.Options.seek_loop.body args d t s = ok (cont k) := by
      simp only [scan.Options.seek_loop.body,there,ite_true]
      rw [show scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next _ = _ from step]
      simp [core.option.Option.is_none]
    by_cases past : k.val < t.val
    · obtain ⟨e,run,te,el,same⟩ := ih (t.val - k.val) (by omega) k (by omega) (fun i w rest a => still i w rest (by omega)) rfl
      exact ⟨e,(turn go).trans run,te,el,onward.trans same⟩
    · refine ⟨k,(turn go).trans (leave ?_),by omega,by omega,onward⟩
      simp only [scan.Options.seek_loop.body,show ¬ k < t by rw [UScalar.lt_equiv]; exact past,ite_false]

include counts mosts bound in
/-- One step of the scan: it stands at an option that names a directory, or has gone on without missing any. -/
private theorem step_exact (d : Driver) (args : Slice Std.Str) (a : Std.Usize) (inside : a.val < args.val.length) :
    ∃ (found : Bool) (e : Std.Usize), scan.search_step args d a = ok (found,e) ∧ a.val ≤ e.val ∧ e.val ≤ args.val.length ∧
      directories count d (args.val.drop a.val) = directories count d (args.val.drop e.val) ∧
      (found = false → a.val < e.val) ∧
      (found = true → ∃ w rest dir, args.val.drop e.val = w :: rest ∧ w ≠ toStr "--" ∧
        directory w (rest.take (count d w rest.head?).val) = some dir) := by
  have l : (Slice.len args).val = args.val.length := rfl
  obtain ⟨t,search,at_,tl,still⟩ := next_search_exact args a (by omega)
  by_cases last : t = Slice.len args
  · have tv : t.val = args.val.length := by rw [last,l]
    have over : args.val.drop t.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨false,t,by simp only [scan.search_step,search,bind_ok,last,ite_true],by omega,by omega,?_,fun _ => by omega,by simp⟩
    rw [over,silent count d (args.val.drop a.val) (fun w mem => ?_)]
    · simp [directories,groups]
    · obtain ⟨k,kl,is⟩ := List.getElem_of_mem mem
      rw [List.length_drop] at kl
      refine still (a.val + k) w (args.val.drop (a.val + k + 1)) (by omega) (by omega) ?_
      rw [List.drop_eq_getElem_cons (by omega),← is,List.getElem_drop]
  have tl : t.val < args.val.length := by
    have : t.val ≠ args.val.length := fun h => last (UScalar.eq_of_val_eq h)
    omega
  obtain ⟨s,back,low,st,apart⟩ := restart_exact count counts most mosts bound d args a t at_ tl
  obtain ⟨e,run,te,el,same⟩ := seek_exact count counts d args s t st tl (fun i w rest h => still i w rest (by omega))
  have whole : directories count d (args.val.drop a.val) = directories count d (args.val.drop e.val) :=
    (skip count d args.val a.val s.val low (by omega) (fun i w rest h hs => still i w rest h (by omega)) apart).trans same
  by_cases there : e = t
  swap
  · refine ⟨false,e,by simp only [scan.search_step,search,bind_ok,last,ite_false,back,scan.Options.seek,run,uncurry,there,decide_false,Bool.false_eq_true],by omega,el,
      whole,fun _ => ?_,by simp⟩
    have : e.val ≠ t.val := fun h => there (UScalar.eq_of_val_eq h)
    omega
  subst there
  have start : scan.search_step args d a = (do
      let (o,options) ← next (scan.Options.mk args e d)
      match o with
      | none => ok (false,options.at)
      | some p => do
        let (flag,values) := p
        let o1 ← scan.search_directory flag values
        if core.option.Option.is_some o1 then ok (core.option.Option.is_some o1,e) else ok (core.option.Option.is_some o1,options.at)) := by
    simp only [scan.search_step,search,bind_ok,last,ite_false,back,scan.Options.seek,run,uncurry,decide_true,ite_true]
    rfl
  obtain ⟨w,rest,tail⟩ : ∃ w rest, args.val.drop e.val = w :: rest := List.exists_cons_of_length_pos (by rw [List.length_drop]; omega)
  by_cases stop : w = toStr "--"
  · subst stop
    refine ⟨false,Slice.len args,?_,by omega,Nat.le_refl _,?_,fun _ => by omega,by simp⟩
    · rw [start,next_stop _ rest tail]; simp
    · rw [whole,tail,l,List.drop_length]
      simp [directories,groups]
  obtain ⟨values,k,step,vv,kv,after_⟩ := next_option count counts ⟨args,e,d⟩ w rest tail stop
  simp only at step vv kv after_
  cases dir : directory w (rest.take (count d w rest.head?).val) with
  | some found =>
    refine ⟨true,e,?_,by omega,by omega,whole,by simp,fun _ => ⟨w,rest,found,tail,stop,dir⟩⟩
    rw [start,step]
    simp [directory_exact,vv,dir,core.option.Option.is_some]
  | none =>
    have long := congrArg List.length tail
    rw [List.length_drop,List.length_cons] at long
    refine ⟨false,k,?_,by omega,by omega,?_,fun _ => by omega,by simp⟩
    · rw [start,step]
      simp [directory_exact,vv,dir,core.option.Option.is_some]
    · rw [whole,tail,after_]
      simp only [directories]
      rw [groups,ite_eq_right stop,List.filterMap_cons]
      simp only [dir]

include counts mosts bound in
private theorem find_exact (d : Driver) (args : Slice Std.Str) (a : Std.Usize) (inside : a.val ≤ args.val.length) :
    ∃ e : Std.Usize, scan.next_library_path_loop args d false a = ok e ∧ a.val ≤ e.val ∧ e.val ≤ args.val.length ∧
      directories count d (args.val.drop a.val) = directories count d (args.val.drop e.val) ∧
      (args.val.drop e.val = [] ∨ ∃ w rest dir, args.val.drop e.val = w :: rest ∧ w ≠ toStr "--" ∧
        directory w (rest.take (count d w rest.head?).val) = some dir) := by
  have l : (Slice.len args).val = args.val.length := rfl
  induction n : args.val.length - a.val using Nat.strongRecOn generalizing a with
  | _ n ih =>
    by_cases more : a.val < args.val.length
    swap
    · refine ⟨a,leave ?_,Nat.le_refl _,inside,rfl,.inl (List.drop_eq_nil_of_le (by omega))⟩
      simp only [scan.next_library_path_loop.body,Bool.false_eq_true,ite_false,show ¬ a < Slice.len args by rw [UScalar.lt_equiv,l]; exact more]
    obtain ⟨found,e,step,up,el,same,onward,here⟩ := step_exact count counts most mosts bound d args a more
    have go : scan.next_library_path_loop.body args d false a = ok (cont (found,e)) := by
      simp only [scan.next_library_path_loop.body,Bool.false_eq_true,ite_false,show a < Slice.len args by rw [UScalar.lt_equiv,l]; exact more,ite_true,
        step,bind_ok,uncurry]
    cases found with
    | true =>
      refine ⟨e,(turn go).trans (leave ?_),up,el,same,.inr (here rfl)⟩
      simp only [scan.next_library_path_loop.body,ite_true]
    | false =>
      have lt := onward rfl
      obtain ⟨e',run,up',el',same',ends⟩ := ih (args.val.length - e.val) (by omega) e el rfl
      exact ⟨e',(turn go).trans run,by omega,el',same.trans same',ends⟩

include counts mosts bound in
/-- The scan yields the directories of all options, in order, and then ends. -/
theorem paths_exact (d : Driver) (args : Slice Std.Str) (a : Std.Usize) (inside : a.val ≤ args.val.length) :
    Reads scan.next_library_path (scan.Options.mk args a d) (directories count d (args.val.drop a.val)) := by
  induction n : args.val.length - a.val using Nat.strongRecOn generalizing a with
  | _ n ih =>
    obtain ⟨e,run,low,el,same,ends⟩ := find_exact count counts most mosts bound d args a inside
    rw [same]
    have start : scan.next_library_path (scan.Options.mk args a d) = (do
        let (o,options) ← next (scan.Options.mk args e d)
        let cf ← core.option.Try.branch o
        match cf with
        | .Continue p => do let (flag,values) := p; let o1 ← scan.search_directory flag values; ok (o1,options)
        | .Break residual => do let o1 ← core.option.FromResidual.from_residual Std.Str residual; ok (o1,options)) := by
      simp only [scan.next_library_path,run,bind_ok]
      rfl
    rcases ends with over | ⟨w,rest,dir,tail,free,names⟩
    · rw [over,show directories count d [] = [] by simp [directories,groups]]
      refine .nil (j := scan.Options.mk args e d) ?_
      rw [start,next_end _ over]
      simp [core.option.Try.branch,core.option.FromResidual.from_residual]
    · obtain ⟨values,k,step,vv,kv,after_⟩ := next_option count counts ⟨args,e,d⟩ w rest tail free
      simp only at step vv kv after_
      have long := congrArg List.length tail
      rw [List.length_drop,List.length_cons] at long
      have more := ih (args.val.length - k.val) (by omega) k (by omega) rfl
      rw [after_] at more
      have cons : directories count d (w :: rest) = dir :: directories count d (rest.drop (count d w rest.head?).val) := by
        simp only [directories]
        rw [groups,ite_eq_right free,List.filterMap_cons]
        simp only [names]
      rw [tail,cons]
      refine .cons ?_ more
      rw [start,step]
      simp [core.option.Try.branch,directory_exact,vv,names]

end LibraryPathScan

-- Outside of the variables above.
namespace LibraryPathScan
open core.str.pattern IteratorStream
set_option linter.unusedSimpArgs false

/-- `-L`, `-o` and `--library-path` take a word. -/
def example_count (w : Std.Str) : Std.Usize := if w = toStr "-L" ∨ w = toStr "-o" ∨ w = toStr "--library-path" then 1#usize else 0#usize

local instance : Foreign Unit where
  function0 _ w _ := ok (example_count w)
  function1 _ := ok 1#usize

/-- `-L one -o -Lx -Ltwo a.o`: `-Lx` is the name of the output. -/
theorem paths_example :
    Reads scan.next_library_path (scan.Options.mk (.from [toStr "-L",toStr "one",toStr "-o",toStr "-Lx",toStr "-Ltwo",toStr "a.o"]
      (by simp; scalar_tac)) 0#usize .Elf) [toStr "one",toStr "two"] := by
  have h := paths_exact (fun _ w _ => example_count w) (fun _ _ _ => rfl) (fun _ => 1#usize) (fun _ => rfl)
    (by intro d w n; unfold example_count; split <;> simp) .Elf
    (.from [toStr "-L",toStr "one",toStr "-o",toStr "-Lx",toStr "-Ltwo",toStr "a.o"] (by simp; scalar_tac)) 0#usize (by simp)
  have found : directories (fun _ w _ => example_count w) .Elf [toStr "-L",toStr "one",toStr "-o",toStr "-Lx",toStr "-Ltwo",toStr "a.o"] =
      [toStr "one",toStr "two"] := by
    have no : after (toStr "a.o") (toStr "-L") = none ∧ after (toStr "a.o") (toStr "--library-path=") = none ∧
        after (toStr "a.o") (toStr "-library-path=") = none ∧ after (toStr "-o") (toStr "-L") = none ∧
        after (toStr "-o") (toStr "--library-path=") = none ∧ after (toStr "-o") (toStr "-library-path=") = none := by decide +kernel
    have two : after (toStr "-Ltwo") (toStr "-L") = some (toStr "two") := by decide +kernel
    simp [directories,groups,example_count,directory,LiteralText.toStr_inj,no,two]
  simpa [found] using h

end LibraryPathScan

open LibraryPathScan
#print axioms may_be_owned_exact
#print axioms paths_exact
#print axioms paths_example
