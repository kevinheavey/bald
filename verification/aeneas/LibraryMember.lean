import LibraryFormats

/-! Bald finds the first member of an archive where the reference does. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_library_target LibraryFormats
open LinkReference.ScriptSource (digit decimal piece padded symdef isIndex bsdName skipped firstMember)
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

def more (v : Nat) (bs : List UInt8) : Nat := (bs.takeWhile digit).foldl (fun n d => 10*n + (d.toNat-48)) v
def rest (v : Nat) (bs : List UInt8) : Option Nat := if (bs.dropWhile digit).any (· != 32) then none else some (more v bs)

theorem more_le (v : Nat) (bs : List UInt8) : v ≤ more v bs := by
  unfold more
  induction bs.takeWhile digit generalizing v with
  | nil => exact le_refl _
  | cons d ds ih => exact Nat.le_trans (by dsimp only; omega) (ih _)

theorem rest_large (v : Nat) (bs : List UInt8) (h : Std.Usize.max < v) : rest v bs = none ∨ ∃ k, rest v bs = some k ∧ Std.Usize.max < k := by
  unfold rest
  split
  · exact .inl rfl
  · exact .inr ⟨_,rfl,Nat.lt_of_lt_of_le h (more_le _ _)⟩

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

theorem number_run_loop (h : Array Std.U8 60#usize) (i e v : Std.Usize) (l : i.val ≤ e.val) (le : e.val ≤ 60) :
    ∃ o, number_loop h i e v = ok o ∧ Same o (rest v.val (part h i.val e.val)) := by
  unfold number_loop
  have finish (i v : Std.Usize) (d : (part h i.val e.val).head?.all (fun c => !digit c) = true) :
      Same (if (part h i.val e.val).any (· != 32) then none else some v) (rest v.val (part h i.val e.val)) := by
    have none_ : (part h i.val e.val).takeWhile digit = [] ∧ (part h i.val e.val).dropWhile digit = part h i.val e.val := by
      cases c : part h i.val e.val with
      | nil => simp
      | cons x xs => rw [c] at d; simp at d; simp [d]
    unfold rest more
    rw [none_.1,none_.2]
    cases (part h i.val e.val).any (· != 32) with
    | true => simp [Same]
    | false => simp [Same]
  induction k : e.val - i.val generalizing i v with
  | zero =>
    have no : ¬ i < e := by scalar_tac
    refine ⟨_,?_,finish i v (by rw [part_nil h i.val e.val (by omega)]; rfl)⟩
    rw [loop.eq_def]
    simp only [number_loop.body,no,ite_false,spaces_run h i e l le,bind_ok]
    cases (part h i.val e.val).any (· != 32) <;>
      simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,Std.bind_ok]
  | succ k ih =>
    have yes : i < e := by scalar_tac
    obtain ⟨b,read,cut⟩ := part_cons h i e.val (by omega) le
    rw [loop.eq_def]
    cases d : digit (u b) with
    | false =>
      refine ⟨_,?_,finish i v (by rw [cut]; simp [d])⟩
      simp only [number_loop.body,yes,ite_true,read,digit_run,d,Bool.false_eq_true,ite_false,spaces_run h i e l le,bind_ok]
      cases (part h i.val e.val).any (· != 32) <;>
        simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,Std.bind_ok]
    | true =>
      obtain ⟨j,add,wrap,jv⟩ := step_one i (by omega)
      obtain ⟨sub,val⟩ := digit_value b d
      have next : rest v.val (part h i.val e.val) = rest (10*v.val+((u b).toNat-48)) (part h j.val e.val) := by
        rw [cut,jv]; simp [rest,more,List.takeWhile_cons,List.dropWhile_cons,d]
      rw [next]
      rcases mul_run v with ⟨w,mul,wv⟩ | ⟨mul,large⟩
      · rcases add_run w (UScalar.cast .Usize (Std.U8.wrapping_sub b 48#u8)) with ⟨z,sum,zv⟩ | ⟨sum,large⟩
        · obtain ⟨o,run,same⟩ := ih j z (by omega) (by omega)
          rw [zv,wv,val] at same
          have one : number_loop.body h e i v = ok (cont (j,z)) := by
            simp only [number_loop.body,yes,ite_true,read,digit_run,d,bind_ok,mul,sum,sub,core.option.Try.branch,pair,lift,add,wrap]
          exact ⟨o,by simp only [one,Std.bind_ok]; exact run,same⟩
        · rw [wv,val] at large
          have one : number_loop.body h e i v = ok (done none) := by
            simp only [number_loop.body,yes,ite_true,read,digit_run,d,bind_ok,mul,sum,sub,core.option.Try.branch,pair,lift,
              core.option.FromResidual.from_residual]
          exact ⟨none,by simp only [one,Std.bind_ok],by simp [Same],fun _ => rest_large _ _ large⟩
      · have one : number_loop.body h e i v = ok (done none) := by
          simp only [number_loop.body,yes,ite_true,read,digit_run,d,bind_ok,mul,core.option.Try.branch,pair,lift,
            core.option.FromResidual.from_residual]
        exact ⟨none,by simp only [one,Std.bind_ok],by simp [Same],fun _ => rest_large _ _ (by omega)⟩

theorem number_run (h : Array Std.U8 60#usize) (i e : Std.Usize) (l : i.val < e.val) (le : e.val ≤ 60) :
    ∃ o, number h i e = ok o ∧ Same o (decimal (part h i.val e.val)) := by
  obtain ⟨b,read,cut⟩ := part_cons h i e.val l le
  unfold number
  simp only [read,digit_run,bind_ok]
  cases d : digit (u b) with
  | false => exact ⟨none,by simp,by simp [Same,cut,decimal,List.takeWhile_cons,d]⟩
  | true =>
    obtain ⟨o,run,same⟩ := number_run_loop h i e 0#usize (by omega) le
    refine ⟨o,by simpa using run,?_⟩
    have : decimal (part h i.val e.val) = rest 0 (part h i.val e.val) := by
      unfold decimal rest more
      rw [cut,List.takeWhile_cons,d]
      simp
    rw [this]
    exact same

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
    ∃ o, contents h s = ok o ∧ Meets b o (if bsdName (raw h.val) then (decimal ((List.drop 3 (raw h.val)).take 13)).map (s.val + ·) else some s.val) := by
  unfold contents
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

theorem member_run (reads : Reads inst b Good) (small : b.size ≤ Std.Usize.max) (f : L) (good : Good f) (i : Std.Usize) :
    ∃ o f', first_member inst f i = ok (o,f') ∧ Good f' ∧ Meets b o (firstMember b i.val) := by
  unfold first_member first_member_loop
  induction k : b.size - i.val using Nat.strong_induction_on generalizing i f with
  | _ k ih =>
  obtain ⟨o,f1,run,good1,is_⟩ := reads.header f i good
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
    · apply member_none
      by_contra room
      unfold LinkReference.ScriptSource.piece at is_
      rw [ite_eq_left (by omega)] at is_
      cases is_
  | some h =>
  have room : i.val+60 ≤ b.size := by
    by_contra no
    rw [piece_none _ _ (by omega)] at is_
    cases is_
  have is_ : piece b i.val 60 = some (raw h.val) := is_.symm
  obtain ⟨x,readx,_,cutx⟩ := at_ h 58#usize (by decide)
  obtain ⟨y,ready,_,cuty⟩ := at_ h 59#usize (by decide)
  have ends : (raw h.val).drop 58 = [u x,u y] := by
    have none_ : (raw h.val).drop 60 = [] := List.drop_eq_nil_of_le (by simp [raw])
    change (raw h.val).drop 58 = _ :: (raw h.val).drop 59 at cutx
    change (raw h.val).drop 59 = _ :: (raw h.val).drop 60 at cuty
    rw [cutx,cuty,none_]
  have x_ : (x != 96#u8) = (u x != 96) := lit_ne x 96#u8
  have y_ : (y != 10#u8) = (u y != 10) := lit_ne y 10#u8
  by_cases good_end : (u x != 96) = false ∧ (u y != 10) = false
  swap
  · refine stop none f1 good1 none rfl ?_ ?_
    · simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,readx,ready,x_,y_]
      cases c : (u x != 96) with
      | true => simp only [ite_true]
      | false =>
        have : (u y != 10) = true := by by_contra n; exact good_end ⟨c,by simpa using n⟩
        simp only [this,Bool.false_eq_true,ite_true,ite_false]
    · rw [firstMember,dite_eq_left room,is_]
      have : ((raw h.val).drop 58 != [96,10]) = true := by
        rw [ends,bne_iff_ne]
        intro e
        simp only [List.cons.injEq,and_true] at e
        exact good_end ⟨by rw [e.1]; rfl,by rw [e.2]; rfl⟩
      simp only [Option.bind_eq_bind,Option.bind_some,this,ite_true,Option.bind_none]
  obtain ⟨xe,ye⟩ := good_end
  have ended : ((raw h.val).drop 58 != [96,10]) = false := by
    rw [bne_eq_false_iff_eq] at xe ye ⊢
    rw [ends,xe,ye]
  obtain ⟨s,sum,sv⟩ : ∃ s : Std.Usize, Usize.checked_add i 60#usize = some s ∧ s.val = i.val+60 := by
    rcases add_run i 60#usize with ⟨z,sum,zv⟩ | ⟨_,large⟩
    · exact ⟨z,sum,by simpa using zv⟩
    · exact absurd large (by simp; omega)
  obtain ⟨f2,skip,good2⟩ := skipped_run reads f1 good1 h s
  have same : firstMember b i.val = (skipped b (raw h.val) s.val).bind fun q =>
      if q then (decimal (((raw h.val).drop 48).take 10)).bind fun size => firstMember b (s.val+size+size%2)
      else if bsdName (raw h.val) then (decimal ((List.drop 3 (raw h.val)).take 13)).map (s.val + ·) else some s.val := by
    rw [firstMember,dite_eq_left room,is_,sv]
    simp only [Option.bind_eq_bind,Option.bind_some,ended,Bool.false_eq_true,ite_false]
    congr 1
    funext q
    cases q with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      split
      · cases decimal ((List.drop 3 (raw h.val)).take 13) <;> rfl
      · rfl
  cases q : skipped b (raw h.val) s.val with
  | none =>
    refine stop none f2 good2 none rfl ?_ (by rw [same,q]; rfl)
    simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual,readx,ready,x_,y_,xe,ye,
      Bool.false_eq_true,ite_false,sum,lift,skip,q]
  | some q' => cases q' with
    | false =>
      obtain ⟨o,con,meets⟩ := contents_run small h s
      refine stop o f2 good2 _ meets ?_ (by rw [same,q]; rfl)
      simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,readx,ready,x_,y_,xe,ye,
        Bool.false_eq_true,ite_false,sum,lift,skip,q,con]
    | true =>
      obtain ⟨o,num,size⟩ := number_run h 48#usize 58#usize (by decide) (by decide)
      change Same o (decimal (((raw h.val).drop 48).take 10)) at size
      cases o with
      | none =>
        refine stop none f2 good2 none rfl ?_ ?_
        · simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual,readx,ready,x_,y_,xe,ye,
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
          simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual,readx,ready,x_,y_,xe,ye,
            Bool.false_eq_true,ite_false,ite_true,sum,lift,skip,q,num,nxt]
        | some z =>
          simp only at where_
          obtain ⟨o,f3,again,good3,meets⟩ := ih (b.size - z.val) (by omega) f2 good2 z rfl
          refine ⟨o,f3,?_,good3,by rw [same,← where_]; exact meets⟩
          have one : first_member_loop.body inst f i = ok (cont (f2,z)) := by
            simp only [first_member_loop.body,run,bind_ok,core.option.Try.branch,pair,readx,ready,x_,y_,xe,ye,
              Bool.false_eq_true,ite_false,ite_true,sum,lift,skip,q,num,nxt]
          rw [loop.eq_def]
          simp only [one,Std.bind_ok]
          exact again

#print axioms member_run
end LibraryMember
