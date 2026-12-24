import LibraryFormats

/-! Bald finds the first member of an archive where the reference does. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_library_target LibraryFormats
open LinkReference.ScriptSource (digit decimal piece padded symdef isIndex bsdName skipped firstMember headerAt nestedMember)
set_option linter.unusedSimpArgs false
namespace LibraryMember

theorem pair {α β γ : Type} (a : α) (b : β) (f : α → β → γ) : Std.uncurry f (a,b) = f a b := rfl

/-! ## Parts of an array -/

theorem at_ {n : Std.Usize} (h : Array Std.U8 n) (i : Std.Usize) (l : i.val < n.val) :
    ∃ b, Array.index_usize h i = ok b ∧ (raw h.val)[i.val]? = some (u b) ∧
      (raw h.val).drop i.val = u b :: (raw h.val).drop (i.val+1) := by
  have l' : i.val < h.val.length := by rw [h.property]; exact l
  obtain ⟨b,run,e⟩ := Straight.result (Array.index_usize_spec h i l')
  have l2 : i.val < (raw h.val).length := by simpa [raw] using l'
  have here : (raw h.val)[i.val] = u b := by simp [raw,e]
  exact ⟨b,run,by rw [List.getElem?_eq_getElem l2,here],by rw [List.drop_eq_getElem_cons l2,here]⟩

theorem front_run {n : Std.Usize} (h : Array Std.U8 n) (k : Std.Usize) (l : k.val ≤ n.val) :
    ∃ s : Slice Std.U8, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) h
      { «end» := k } = ok s ∧ raw s.val = (raw h.val).take k.val := by
  have l' : k.val ≤ h.val.length := by rw [h.property]; exact l
  refine ⟨_,by simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]; rw [ite_eq_left (by simpa using l')],?_⟩
  simp [List.slice,raw,List.map_take]

theorem allM_eq (xs ys : List Std.U8) (h : xs.length = ys.length) :
    List.allM (m := Result) (fun (x,y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) = ok (raw xs == raw ys) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => cases h
  | cons x xs ih => cases ys with
    | nil => cases h
    | cons y ys =>
      have one : decide (x = y) = (u x == u y) := by
        rw [Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq,u_injective.eq_iff]
      change (do let b ← ok (decide (x = y)); match b with
                 | true => List.allM (m := Result) (fun (x,y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys)
                 | false => pure false) = ok (raw (x::xs) == raw (y::ys))
      rw [one,ih ys (by simpa using h)]
      have : (raw (x::xs) == raw (y::ys)) = (u x == u y && raw xs == raw ys) := rfl
      rw [this]
      cases u x == u y
      · simp only [Std.bind_ok,Bool.false_and,pure]
      · simp only [Std.bind_ok,Bool.true_and]

theorem equal_run {n : Std.Usize} (s : Slice Std.U8) (a : Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (raw s.val == raw a.val) := by
  unfold core.array.equality.SliceArray.eq
  split
  · exact allM_eq _ _ (by assumption)
  · rename_i no
    congr 1
    symm
    rw [beq_eq_false_iff_ne]
    exact fun h => no (by simpa [raw] using congrArg List.length h)

/-! ## Numbers -/

/-- The same number, or one too large for any file. -/
def Same (o : Option Std.Usize) (n : Option Nat) : Prop :=
  (∀ v, o = some v → n = some v.val) ∧ (o = none → n = none ∨ ∃ k, n = some k ∧ Std.Usize.max < k)

def sum (v : Nat) (bs : List UInt8) : Nat := bs.foldl (fun n d => 10*n + (d.toNat-48)) v

theorem sum_le (v : Nat) (bs : List UInt8) : v ≤ sum v bs := by
  unfold sum
  induction bs generalizing v with
  | nil => exact le_refl _
  | cons d ds ih => exact Nat.le_trans (by dsimp only; omega) (ih _)

theorem sum_large (v : Nat) (bs : List UInt8) (h : Std.Usize.max < v) : some (sum v bs) = none ∨ ∃ k, some (sum v bs) = some k ∧ Std.Usize.max < k :=
  .inr ⟨_,rfl,Nat.lt_of_lt_of_le h (sum_le _ _)⟩

def part (h : Array Std.U8 60#usize) (i e : Nat) : List UInt8 := ((raw h.val).drop i).take (e-i)

theorem part_nil (h : Array Std.U8 60#usize) (i e : Nat) (l : e ≤ i) : part h i e = [] := by
  unfold part; rw [Nat.sub_eq_zero_of_le l]; rfl

theorem part_cons (h : Array Std.U8 60#usize) (i : Std.Usize) (e : Nat) (l : i.val < e) (le : e ≤ 60) :
    ∃ b, Array.index_usize h i = ok b ∧ part h i.val e = u b :: part h (i.val+1) e := by
  obtain ⟨b,run,_,cut⟩ := at_ h i (Nat.lt_of_lt_of_le l le)
  exact ⟨b,run,by unfold part; rw [cut,show e - i.val = (e-(i.val+1))+1 by omega,List.take_succ_cons]⟩

theorem step_one (i : Std.Usize) (l : i.val < 60) : ∃ j, i + 1#usize = ok j ∧ Std.Usize.wrapping_add i 1#usize = j ∧ j.val = i.val+1 := by
  simpa using Straight.plusSize i 1#usize (by scalar_tac)

theorem spaces_run (h : Array Std.U8 60#usize) (i e : Std.Usize) (l : i.val ≤ e.val) (le : e.val ≤ 60) :
    only_spaces h i e = ok (!(part h i.val e.val).any (· != 32)) := by
  unfold only_spaces only_spaces_loop
  induction k : e.val - i.val generalizing i with
  | zero =>
    have : ¬ i < e := by scalar_tac
    rw [loop.eq_def]
    simp only [only_spaces_loop.body,this,ite_false,Std.bind_ok]
    simp [part,k]
  | succ k ih =>
    obtain ⟨b,read,cut⟩ := part_cons h i e.val (by omega) le
    obtain ⟨j,add,wrap,jv⟩ := step_one i (by omega)
    have : i < e := by scalar_tac
    have again := ih j (by omega) (by omega)
    have same : (b != 32#u8) = (u b != 32) := lit_ne b 32#u8
    rw [loop.eq_def,cut,List.any_cons,← jv]
    cases c : (u b != 32) with
    | true => simp only [only_spaces_loop.body,this,ite_true,read,bind_ok,same,c,Std.bind_ok,Bool.true_or,Bool.not_true]
    | false =>
      have one : only_spaces_loop.body h e i = ok (cont j) := by
        simp only [only_spaces_loop.body,this,ite_true,read,bind_ok,same,c,Bool.false_eq_true,ite_false,add,wrap,lift]
      simp only [one,Std.bind_ok,Bool.false_or]
      exact again

theorem digit_value (b : Std.U8) (h : digit (u b) = true) : b - 48#u8 = ok (Std.U8.wrapping_sub b 48#u8) ∧
    (UScalar.cast .Usize (Std.U8.wrapping_sub b 48#u8)).val = (u b).toNat - 48 := by
  have small : digit (u b) = true → 48 ≤ b.val ∧ (Std.U8.wrapping_sub b 48#u8).val = (u b).toNat - 48 := by
    revert b; intro b _; revert b; apply all_bytes; decide +kernel
  refine ⟨by rw [Straight.sub b 48#u8 (small h).1]; rfl,?_⟩
  rw [UScalar.cast_val_eq,(small h).2]
  apply Nat.mod_eq_of_lt
  have := (u b).toNat_lt
  have : 2^32 ≤ 2^UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])
  omega

theorem mul_run (v : Std.Usize) : (∃ w : Std.Usize, Usize.checked_mul v 10#usize = some w ∧ w.val = 10*v.val) ∨
    (Usize.checked_mul v 10#usize = none ∧ Std.Usize.max < 10*v.val) := by
  have := Usize.checked_mul_bv_spec v 10#usize
  split at this <;> simp_all [Nat.mul_comm]

theorem add_run (v w : Std.Usize) : (∃ z : Std.Usize, Usize.checked_add v w = some z ∧ z.val = v.val + w.val) ∨
    (Usize.checked_add v w = none ∧ Std.Usize.max < v.val + w.val) := by
  have := Usize.checked_add_bv_spec v w
  split at this <;> simp_all

/-- The digits from here on. -/
theorem digits_run (h : Array Std.U8 60#usize) (i e : Std.Usize) (l : i.val ≤ e.val) (le : e.val ≤ 60) :
    ∃ s, digits_end h i e = ok s ∧ i.val ≤ s.val ∧ s.val ≤ e.val ∧ part h s.val e.val = (part h i.val e.val).dropWhile digit ∧
      part h i.val s.val = (part h i.val e.val).takeWhile digit := by
  unfold digits_end digits_end_loop
  induction k : e.val - i.val generalizing i with
  | zero =>
    have no : ¬ i < e := by scalar_tac
    refine ⟨i,?_,le_refl _,l,?_,?_⟩
    · rw [loop.eq_def]; simp only [digits_end_loop.body,no,ite_false,Std.bind_ok]
    · rw [part_nil h i.val e.val (by omega)]; rfl
    · rw [part_nil h i.val e.val (by omega),part_nil h i.val i.val (le_refl _)]; rfl
  | succ k ih =>
    have yes : i < e := by scalar_tac
    obtain ⟨b,read,cut⟩ := part_cons h i e.val (by omega) le
    rw [loop.eq_def,cut,List.dropWhile_cons,List.takeWhile_cons]
    cases d : digit (u b) with
    | false =>
      refine ⟨i,?_,le_refl _,l,cut,part_nil h i.val i.val (le_refl _)⟩
      simp only [digits_end_loop.body,yes,ite_true,read,digit_run,d,bind_ok,Bool.false_eq_true,ite_false,Std.bind_ok]
    | true =>
      obtain ⟨j,add,wrap,jv⟩ := step_one i (by omega)
      obtain ⟨s,run,lo,hi,rest,front⟩ := ih j (by omega) (by omega)
      have one : digits_end_loop.body h e i = ok (cont j) := by
        simp only [digits_end_loop.body,yes,ite_true,read,digit_run,d,bind_ok,add,wrap,lift]
      refine ⟨s,by simp only [one,Std.bind_ok]; exact run,by omega,hi,by rw [rest,jv]; rfl,?_⟩
      obtain ⟨b',read',cut'⟩ := part_cons h i s.val (by omega) (by omega)
      have : b' = b := by rw [read] at read'; simpa using read'.symm
      rw [cut',this,← jv,front]; rfl

theorem value_run (h : Array Std.U8 60#usize) (i e v : Std.Usize) (l : i.val ≤ e.val) (le : e.val ≤ 60)
    (all : ∀ c ∈ part h i.val e.val, digit c = true) :
    ∃ o, value_loop h i e v = ok o ∧ Same o (some (sum v.val (part h i.val e.val))) := by
  unfold value_loop
  induction k : e.val - i.val generalizing i v with
  | zero =>
    have no : ¬ i < e := by scalar_tac
    refine ⟨some v,?_,by rw [part_nil h i.val e.val (by omega)]; simp [Same,sum]⟩
    rw [loop.eq_def]
    simp only [value_loop.body,no,ite_false,Std.bind_ok]
  | succ k ih =>
    have yes : i < e := by scalar_tac
    obtain ⟨b,read,cut⟩ := part_cons h i e.val (by omega) le
    obtain ⟨j,add,wrap,jv⟩ := step_one i (by omega)
    rw [cut] at all
    obtain ⟨sub,val⟩ := digit_value b (all _ (List.mem_cons_self ..))
    have next : sum v.val (part h i.val e.val) = sum (10*v.val+((u b).toNat-48)) (part h j.val e.val) := by rw [cut,jv]; rfl
    rw [loop.eq_def,next]
    rcases mul_run v with ⟨w,mul,wv⟩ | ⟨mul,large⟩
    · rcases add_run w (UScalar.cast .Usize (Std.U8.wrapping_sub b 48#u8)) with ⟨z,plus,zv⟩ | ⟨plus,large⟩
      · obtain ⟨o,run,same⟩ := ih j z (by omega) (by rw [jv]; exact fun c m => all c (List.mem_cons_of_mem _ m)) (by omega)
        rw [zv,wv,val] at same
        have one : value_loop.body h e i v = ok (cont (j,z)) := by
          simp only [value_loop.body,yes,ite_true,read,bind_ok,mul,plus,sub,core.option.Try.branch,lift,add,wrap]
        exact ⟨o,by simp only [one,Std.bind_ok]; exact run,same⟩
      · rw [wv,val] at large
        have one : value_loop.body h e i v = ok (done none) := by
          simp only [value_loop.body,yes,ite_true,read,bind_ok,mul,plus,sub,core.option.Try.branch,lift,
            core.option.FromResidual.from_residual]
        exact ⟨none,by simp only [one,Std.bind_ok],by simp,fun _ => sum_large _ _ large⟩
    · have one : value_loop.body h e i v = ok (done none) := by
        simp only [value_loop.body,yes,ite_true,read,bind_ok,mul,core.option.Try.branch,lift,
          core.option.FromResidual.from_residual]
      exact ⟨none,by simp only [one,Std.bind_ok],by simp,fun _ => sum_large _ _ (by omega)⟩

/-- The value of the digits that `digits_end` finds. -/
theorem digits_value (h : Array Std.U8 60#usize) (i e : Std.Usize) (le : e.val ≤ 60) {s : Std.Usize}
    (lo : i.val ≤ s.val) (hi : s.val ≤ e.val) (front : part h i.val s.val = (part h i.val e.val).takeWhile digit) :
    ∃ o, bald_library_target.value h i s = ok o ∧ Same o (some (LinkReference.ScriptSource.value (part h i.val e.val))) := by
  obtain ⟨o,run,same⟩ := value_run h i s 0#usize lo (by omega) (by rw [front]; exact fun c m => List.all_eq_true.mp List.all_takeWhile c m)
  refine ⟨o,run,?_⟩
  rw [front] at same
  exact same

theorem number_run (h : Array Std.U8 60#usize) (i e : Std.Usize) (l : i.val < e.val) (le : e.val ≤ 60) :
    ∃ o, number h i e = ok o ∧ Same o (decimal (part h i.val e.val)) := by
  obtain ⟨s,digits,lo,hi,rest,front⟩ := digits_run h i e (by omega) le
  obtain ⟨o,run,same⟩ := digits_value h i e le lo hi front
  have empty : (s > i) ↔ ((part h i.val e.val).takeWhile digit).isEmpty = false := by
    rw [← front]
    constructor
    · intro more
      obtain ⟨b,_,cut⟩ := part_cons h i s.val (by scalar_tac) (by omega)
      rw [cut]; rfl
    · intro some_
      by_contra no
      rw [part_nil h i.val s.val (by scalar_tac)] at some_
      cases some_
  unfold number decimal
  simp only [digits,bind_ok]
  by_cases more : s > i
  · rw [ite_eq_left more,spaces_run h s e hi le,rest,empty.mp more]
    simp only [bind_ok,Bool.false_or]
    cases ((part h i.val e.val).dropWhile digit).any (· != 32) with
    | true => exact ⟨none,by simp,by simp [Same]⟩
    | false => exact ⟨o,by simpa using run,by simpa using same⟩
  · have : ((part h i.val e.val).takeWhile digit).isEmpty = true := by
      by_contra no; exact more (empty.mpr (by simpa using no))
    rw [ite_eq_right more,this]
    exact ⟨none,rfl,by simp [Same]⟩

/-! ## Headers -/

def spaced (bs : List UInt8) : List UInt8 := bs ++ List.replicate (16-bs.length) 32

theorem five (a b c d e : Bool) : (if a then true else if b then true else if c then true else if d then true else e) =
    ((a || (b || (c || d))) || e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem index_run (h : Array Std.U8 60#usize) : is_index h = ok (isIndex (raw h.val)) := by
  obtain ⟨s,cut,is_⟩ := front_run h 16#usize (by decide)
  obtain ⟨s9,cut9,is9⟩ := front_run h 9#usize (by decide)
  unfold is_index
  simp only [cut,cut9,bind_ok,equal_run,is_,is9,ite_ok]
  congr 1
  have e1 : padded "/" = raw (Array.make 16#usize [47#u8,32#u8,32#u8,32#u8,32#u8,32#u8,32#u8,32#u8,32#u8,32#u8,
    32#u8,32#u8,32#u8,32#u8,32#u8,32#u8]).val := by decide +kernel
  have e2 : padded "//" = raw (Array.make 16#usize [47#u8,47#u8,32#u8,32#u8,32#u8,32#u8,32#u8,32#u8,32#u8,32#u8,
    32#u8,32#u8,32#u8,32#u8,32#u8,32#u8]).val := by decide +kernel
  have e3 : padded "/SYM64/" = raw (Array.make 16#usize [47#u8,83#u8,89#u8,77#u8,54#u8,52#u8,47#u8,32#u8,32#u8,
    32#u8,32#u8,32#u8,32#u8,32#u8,32#u8,32#u8]).val := by decide +kernel
  have e4 : padded "/<ECSYMBOLS>/" = raw (Array.make 16#usize [47#u8,60#u8,69#u8,67#u8,83#u8,89#u8,77#u8,66#u8,79#u8,
    76#u8,83#u8,62#u8,47#u8,32#u8,32#u8,32#u8]).val := by decide +kernel
  have e5 : symdef = raw (Array.make 9#usize [95#u8,95#u8,46#u8,83#u8,89#u8,77#u8,68#u8,69#u8,70#u8]).val := by decide +kernel
  refine (five _ _ _ _ _).trans ?_
  simp only [isIndex,List.any_cons,List.any_nil,Bool.or_false,e1,e2,e3,e4,e5]
  rfl

theorem bsd_run (h : Array Std.U8 60#usize) : has_bsd_name h = ok (bsdName (raw h.val)) := by
  obtain ⟨s,cut,is_⟩ := front_run h 3#usize (by decide)
  unfold has_bsd_name
  simp only [cut,bind_ok,equal_run,is_]
  rfl

/-! ## Files -/

/-- The reader gives the bytes of `b`. -/
structure Reads {L : Type} (inst : Library L) (b : ByteArray) (Good : L → Prop) : Prop where
  head : ∀ f (i : Std.Usize), Good f → ∃ o f', inst.head f i = ok (o,f') ∧ Good f' ∧ o.map (fun a => raw a.val) = piece b i.val 20
  header : ∀ f (i : Std.Usize), Good f → ∃ o f', inst.header f i = ok (o,f') ∧ Good f' ∧ o.map (fun a => raw a.val) = piece b i.val 60
  bytes : ∀ f (i n : Std.Usize), Good f → ∃ o f', inst.bytes f i n = ok (o,f') ∧ Good f' ∧ o.map (fun a => raw a.val) = piece b i.val n.val
  text : ∀ f, Good f → ∃ v f', inst.text f = ok (some v,f') ∧ Good f' ∧ raw v.val = b.data.toList

variable {L : Type} {inst : Library L} {b : ByteArray} {Good : L → Prop}

theorem skipped_run (reads : Reads inst b Good) (f : L) (good : Good f) (h : Array Std.U8 60#usize) (start : Std.Usize) :
    ∃ f', is_skipped inst f h start = ok (skipped b (raw h.val) start.val,f') ∧ Good f' := by
  unfold is_skipped skipped
  simp only [bsd_run,bind_ok]
  cases bsdName (raw h.val) with
  | false => simp only [Bool.false_eq_true,ite_false,index_run,bind_ok]; exact ⟨f,rfl,good⟩
  | true =>
    obtain ⟨o,f',run,good',is_⟩ := reads.head f start good
    simp only [ite_true,run,bind_ok,← is_]
    cases o with
    | none => simp only [core.option.Try.branch,pair,core.option.FromResidual.from_residual,bind_ok]; exact ⟨f',rfl,good'⟩
    | some a =>
      obtain ⟨s,cut,front⟩ := front_run a 9#usize (by decide)
      simp only [core.option.Try.branch,pair,bind_ok,cut,equal_run,front]
      exact ⟨f',rfl,good'⟩

theorem piece_none (p n : Nat) (h : b.size < p+n) : piece b p n = none := by
  unfold LinkReference.ScriptSource.piece; rw [ite_eq_right (by omega)]

theorem member_none (p : Nat) (h : b.size < p+60) : firstMember b p = none := by
  rw [firstMember,dite_eq_right (by omega)]

/-- The object at the start of the first member. -/
def start (b : ByteArray) (o : Option Nat) : Option (List UInt8) := o.bind fun p => piece b p 20

/-- The same start, or neither has one. -/
def Meets (b : ByteArray) (o : Option Std.Usize) (n : Option Nat) : Prop := start b (o.map (·.val)) = start b n

theorem contents_run (small : b.size ≤ Std.Usize.max) (h : Array Std.U8 60#usize) (s : Std.Usize) :
    ∃ o, contents h s = ok o ∧ Meets b o (LinkReference.ScriptSource.contents (raw h.val) s.val) := by
  unfold contents LinkReference.ScriptSource.contents
  simp only [bsd_run,bind_ok]
  cases bsdName (raw h.val) with
  | false => simp only [Bool.false_eq_true,ite_false]; exact ⟨_,rfl,rfl⟩
  | true =>
    obtain ⟨o,run,same⟩ := number_run h 3#usize 16#usize (by decide) (by decide)
    change Same o (decimal ((List.drop 3 (raw h.val)).take 13)) at same
    simp only [ite_true,run,bind_ok]
    cases o with
    | none =>
      simp only [core.option.Try.branch,pair,core.option.FromResidual.from_residual,bind_ok]
      refine ⟨_,rfl,?_⟩
      rcases same.2 rfl with no | ⟨k,is_,large⟩
      · rw [no]; rfl
      · rw [is_]; unfold Meets start; simp only [Option.map_none,Option.bind_none,Option.map_some,Option.bind_some]
        rw [piece_none _ _ (by omega)]
    | some v =>
      simp only [core.option.Try.branch,pair,bind_ok,same.1 v rfl]
      rcases add_run s v with ⟨z,sum,zv⟩ | ⟨sum,large⟩
      · exact ⟨_,rfl,by rw [sum]; change start b (some z.val) = start b (some (s.val+v.val)); rw [zv]⟩
      · refine ⟨_,rfl,?_⟩
        rw [sum]; unfold Meets start; simp only [Option.map_none,Option.bind_none,Option.map_some,Option.bind_some]
        rw [piece_none _ _ (by omega)]

/-- The next header, or one beyond the end of every file. -/
theorem next_run (s v : Std.Usize) : ∃ o, next s v = ok o ∧
    match o with
    | some z => z.val = s.val + v.val + v.val%2
    | none => Std.Usize.max < s.val + v.val + v.val%2 := by
  unfold next
  rcases add_run s v with ⟨z,sum,zv⟩ | ⟨sum,large⟩
  · obtain ⟨m,mod,mv⟩ := Straight.result (Usize.rem_spec v (y := 2#usize) (by decide))
    have mv : m.val = v.val % 2 := by simpa using mv
    simp only [sum,lift,bind_ok,core.option.Try.branch,pair,mod]
    refine ⟨_,rfl,?_⟩
    rcases add_run z m with ⟨y,sum',yv⟩ | ⟨sum',large'⟩
    · rw [sum']; simp only; omega
    · rw [sum']; simp only; omega
  · simp only [sum,lift,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual]
    exact ⟨_,rfl,by simp only; omega⟩

theorem header_run (reads : Reads inst b Good) (f : L) (good : Good f) (i : Std.Usize) :
    ∃ o f', header_at inst f i = ok (o,f') ∧ Good f' ∧ o.map (fun a => raw a.val) = headerAt b i.val ∧
      ∀ h, o = some h → i.val+60 ≤ b.size := by
  obtain ⟨o,f1,run,good1,is_⟩ := reads.header f i good
  unfold header_at headerAt
  rw [← is_]
  cases o with
  | none =>
    refine ⟨none,f1,?_,good1,rfl,fun _ no => by cases no⟩
    simp only [run,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual]
  | some h =>
  have room : i.val+60 ≤ b.size := by
    by_contra no
    rw [piece_none _ _ (by omega)] at is_
    cases is_
  obtain ⟨x,readx,_,cutx⟩ := at_ h 58#usize (by decide)
  obtain ⟨y,ready,_,cuty⟩ := at_ h 59#usize (by decide)
  have ends : (raw h.val).drop 58 = [u x,u y] := by
    have none_ : (raw h.val).drop 60 = [] := List.drop_eq_nil_of_le (by simp [raw])
    change (raw h.val).drop 58 = _ :: (raw h.val).drop 59 at cutx
    change (raw h.val).drop 59 = _ :: (raw h.val).drop 60 at cuty
    rw [cutx,cuty,none_]
  have x_ : x = 96#u8 ↔ u x = 96 := lit x 96#u8
  have y_ : y = 10#u8 ↔ u y = 10 := lit y 10#u8
  simp only [run,bind_ok,core.option.Try.branch,pair,readx,ready,Option.map_some,Option.bind_some,ends]
  by_cases p : x = 96#u8
  · by_cases q : y = 10#u8
    · simp only [p,q,ite_true]
      exact ⟨_,f1,rfl,good1,rfl,fun _ _ => room⟩
    · simp only [p,q,ite_true,ite_false]
      have : ([u 96#u8,u y] == [96,10]) = false := by
        rw [beq_eq_false_iff_ne]; intro e; simp only [List.cons.injEq,and_true] at e; exact q (y_.mpr e.2)
      rw [this]
      exact ⟨_,f1,rfl,good1,rfl,fun _ no => by cases no⟩
  · simp only [p,ite_false]
    have : ([u x,u y] == [96,10]) = false := by
      rw [beq_eq_false_iff_ne]; intro e; simp only [List.cons.injEq] at e; exact p (x_.mpr e.1)
    rw [this]
    exact ⟨_,f1,rfl,good1,rfl,fun _ no => by cases no⟩

/-- The position after a header. -/
theorem past_run (small : b.size ≤ Std.Usize.max) (i : Std.Usize) (room : i.val+60 ≤ b.size) :
    ∃ s : Std.Usize, Usize.checked_add i 60#usize = some s ∧ s.val = i.val+60 := by
  rcases add_run i 60#usize with ⟨z,sum,zv⟩ | ⟨_,large⟩
  · exact ⟨z,sum,by simpa using zv⟩
  · exact absurd large (by simp; omega)

theorem member_run (reads : Reads inst b Good) (small : b.size ≤ Std.Usize.max) (f : L) (good : Good f) (i : Std.Usize) :
    ∃ o f', first_member inst f i = ok (o,f') ∧ Good f' ∧ Meets b o (firstMember b i.val) := by
  unfold first_member first_member_loop
  induction k : b.size - i.val using Nat.strong_induction_on generalizing i f with
  | _ k ih =>
  obtain ⟨o,f1,run,good1,is_,room⟩ := header_run reads f good i
  have stop (o : Option Std.Usize) (f' : L) (good' : Good f') (n : Option Nat) (h : Meets b o n)
      (body : first_member_loop.body inst f i = ok (done (o,f'))) (same : firstMember b i.val = n) :
      ∃ o f', loop (fun (x : L × Std.Usize) => first_member_loop.body inst x.1 x.2) (f,i) = ok (o,f') ∧ Good f' ∧ Meets b o (firstMember b i.val) := by
    refine ⟨o,f',?_,good',by rw [same]; exact h⟩
    rw [loop.eq_def]
    simp only [body,Std.bind_ok]
  cases o with
  | none =>
    refine stop none f1 good1 none rfl ?_ ?_
    · simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual]
    · rw [firstMember]
      split
      · rw [← is_]; rfl
      · rfl
  | some h =>
  have room := room h rfl
  have is_ : headerAt b i.val = some (raw h.val) := is_.symm
  obtain ⟨s,sum,sv⟩ := past_run small i room
  obtain ⟨f2,skip,good2⟩ := skipped_run reads f1 good1 h s
  have same : firstMember b i.val = (skipped b (raw h.val) s.val).bind fun q =>
      if q then (decimal (((raw h.val).drop 48).take 10)).bind fun size => firstMember b (s.val+size+size%2)
      else LinkReference.ScriptSource.contents (raw h.val) s.val := by
    rw [firstMember,dite_eq_left room,is_,sv]
    rfl
  cases q : skipped b (raw h.val) s.val with
  | none =>
    refine stop none f2 good2 none rfl ?_ (by rw [same,q]; rfl)
    simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual,
      Bool.false_eq_true,ite_false,sum,lift,skip,q]
  | some q' => cases q' with
    | false =>
      obtain ⟨o,con,meets⟩ := contents_run small h s
      refine stop o f2 good2 _ meets ?_ (by rw [same,q]; rfl)
      simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,
        Bool.false_eq_true,ite_false,sum,lift,skip,q,con]
    | true =>
      obtain ⟨o,num,size⟩ := number_run h 48#usize 58#usize (by decide) (by decide)
      change Same o (decimal (((raw h.val).drop 48).take 10)) at size
      cases o with
      | none =>
        refine stop none f2 good2 none rfl ?_ ?_
        · simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual,
            Bool.false_eq_true,ite_false,ite_true,sum,lift,skip,q,num]
        · rw [same,q]
          rcases size.2 rfl with no | ⟨k,is2,large⟩
          · rw [no]; rfl
          · rw [is2]; exact member_none _ (by omega)
      | some v =>
        obtain ⟨o,nxt,where_⟩ := next_run s v
        have same : firstMember b i.val = firstMember b (s.val+v.val+v.val%2) := by rw [same,q,size.1 v rfl]; rfl
        cases o with
        | none =>
          refine stop none f2 good2 none rfl ?_ (by rw [same]; exact member_none _ (by simp only at where_; omega))
          simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual,
            Bool.false_eq_true,ite_false,ite_true,sum,lift,skip,q,num,nxt]
        | some z =>
          simp only at where_
          obtain ⟨o,f3,again,good3,meets⟩ := ih (b.size - z.val) (by omega) f2 good2 z rfl
          refine ⟨o,f3,?_,good3,by rw [same,← where_]; exact meets⟩
          have one : first_member_loop.body inst f i = ok (cont (f2,z)) := by
            simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,
              Bool.false_eq_true,ite_false,ite_true,sum,lift,skip,q,num,nxt]
          rw [loop.eq_def]
          simp only [one,Std.bind_ok]
          exact again

#print axioms member_run
end LibraryMember
