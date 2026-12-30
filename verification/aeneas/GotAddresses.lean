import OutputContentTables
import GotWords
import GotStores
import MapRun
import MutWalk
import LeFields
import LinkFields

/-! The quick way to write a GOT with many addresses, `got::write_addresses` in `bald-output-content-tables`: every word gets the number of its entry, and nothing else in the file
changes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_content_tables bald_output_content_tables.bald_got_key
open PartialLoop (Gives bound returns)
open ParseRun (same)
open core.iter.traits.iterator (IteratorEnumerate IteratorSliceIter)
namespace GotAddresses
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The bytes of the file. -/
abbrev raw (f : bald_parallel_write.image.ImageMut) : List Std.U8 := f.bytes.ptr.val

/-- The bytes of a word. -/
abbrev word (n : Std.U64) : List Std.U8 := (core.num.U64.to_le_bytes n).val

theorem word_length (n : Std.U64) : (word n).length = 8 := (core.num.U64.to_le_bytes n).property

/-- The `n` bytes from `k` on. -/
def part (l : List Std.U8) (k n : Nat) : List Std.U8 := (l.drop k).take n

theorem part_get (l : List Std.U8) (k n i : Nat) : (part l k n)[i]? = if i < n then l[k+i]? else none := by
  simp only [part,List.getElem?_take,List.getElem?_drop]

/-- `x` replaces the bytes from `k` on. -/
def store (l : List Std.U8) (k : Nat) (x : List Std.U8) : List Std.U8 := l.setSlice! k x

theorem store_length (l : List Std.U8) (k : Nat) (x : List Std.U8) : (store l k x).length = l.length := by simp [store]

theorem store_get {l : List Std.U8} {k : Nat} {x : List Std.U8} (room : k+x.length ≤ l.length) (i : Nat) :
    (store l k x)[i]? = if k ≤ i ∧ i < k+x.length then x[i-k]? else l[i]? := by
  have fits : min x.length (l.length-k) = x.length := by omega
  have t : (l.take k).length = k := by simp; omega
  simp only [store,List.setSlice!,fits,List.take_length]
  split_ifs with h
  · rw [List.append_assoc,List.getElem?_append_right (by omega),t,List.getElem?_append_left (by omega)]
  · by_cases low : i < k
    · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt low]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

/-- `all` over the numbered elements of a slice, with a test that keeps its state. -/
theorem every {T P : Type} {pred : core.ops.function.FnMut P (Std.Usize × T) Bool} {p : P} {s : Slice T} {r} (own : ∀ x b q, pred.call_mut p x = ok (b,q) → q = p)
    (run : core.iter.traits.iterator.Iterator.all.default (IteratorEnumerate (IteratorSliceIter T)) pred ⟨⟨s,0⟩,0#usize⟩ p = ok (true,r)) :
    ∀ (j : Nat) x, s.val[j]? = some x → ∃ n : Std.Usize, n.val = j ∧ pred.call_mut p (n,x) = ok (true,p) := by
  unfold core.iter.traits.iterator.Iterator.all.default core.iter.traits.iterator.Iterator.find.default at run
  obtain ⟨⟨bad,rest⟩,loops,run⟩ := bound run
  obtain ⟨none_,_⟩ := Prod.mk.inj (same run)
  replace none_ : bad = none := by cases bad <;> simp_all
  subst none_
  refine returns (inv := fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) × P => x.2 = p ∧ x.1.iter.slice = s ∧ x.1.count.val = x.1.iter.i ∧
      ∀ j < x.1.iter.i, ∀ y, s.val[j]? = some y → ∃ n : Std.Usize, n.val = j ∧ pred.call_mut p (n,y) = ok (true,p))
    (post := fun x => x.1 = none → ∀ (j : Nat) y, s.val[j]? = some y → ∃ n : Std.Usize, n.val = j ∧ pred.call_mut p (n,y) = ok (true,p)) ?_
    ⟨rfl,rfl,rfl,by simp⟩ loops rfl
  rintro ⟨it,q⟩ r ⟨rfl,rfl,count,so⟩ body
  dsimp only at count so body
  obtain ⟨⟨o,next⟩,took,body⟩ := bound body
  rcases MapRun.enumerated took with ⟨rfl,past⟩ | ⟨x,rfl,at_,iter,count'⟩
  · cases same body
    intro _ j y is
    exact so j (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp is).1 past) y is
  · obtain ⟨⟨yes,q'⟩,ask,body⟩ := bound body
    simp only [core.ops.function.FnMut.negate] at ask
    obtain ⟨⟨b,q''⟩,ran,is⟩ := bound ask
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same is)
    obtain rfl := own _ _ _ ran
    cases b with
    | false => cases same body; intro no; cases no
    | true =>
      cases same body
      refine ⟨rfl,by rw [iter],by rw [iter,count',count],fun j lt y is => ?_⟩
      rw [iter] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact so j lt y is
      · cases at_.symm.trans is
        exact ⟨_,count,ran⟩

theorem context_plain {T C : Type} {inst : core.fmt.Display C} {o : Option T} {c : C} {x} (run : core.option.Option.Insts.AnyhowContextTNever.context inst o c = ok (.Ok x)) : o = some x := by
  unfold core.option.Option.Insts.AnyhowContextTNever.context at run
  cases o <;> simp_all

/-- What `context` keeps of a borrow, and what comes back. -/
theorem context_ok {T C : Type} {inst : core.fmt.Display C} {o : Option T} {c : C} {x back} (run : core.option.Option.Insts.AnyhowContextTNever.context_mut inst o c = ok (.Ok x,back)) :
    o = some x ∧ ∀ y, back (.Ok y) = some y := by
  unfold core.option.Option.Insts.AnyhowContextTNever.context_mut core.option.Option.Insts.AnyhowContextTNever.context at run
  cases o with
  | none =>
    obtain ⟨r,one,run⟩ := bound run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same run)
    simp [bound] at one
  | some y =>
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨rfl,fun _ => rfl⟩

/-- **The bytes of `count` words** in the section, from the offset `first` on. -/
theorem slots_ok {f : bald_parallel_write.image.ImageMut} {sec : core.ops.range.Range Std.Usize} {first : Std.U64} {count : Std.Usize} {s back}
    (run : got.address_slots f sec first count = ok (.Ok s,back)) :
    sec.start.val+first.val+8*count.val ≤ sec.end.val ∧ sec.start.val+first.val+8*count.val ≤ (raw f).length ∧ s.val = part (raw f) (sec.start.val+first.val) (8*count.val) ∧
      ∀ t : Slice Std.U8, t.val.length = 8*count.val → raw (back (.Ok t)) = store (raw f) (sec.start.val+first.val) t.val := by
  unfold got.address_slots at run
  peel run with r one
  peel run with r1 two
  peel run with cf three
  rcases ParseRun.branched.mp three with ⟨n,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · dsimp only at run
    peel run with r no
    obtain ⟨rfl,_⟩ := Prod.mk.inj (same run)
    exact (ParseRun.residual no).elim
  obtain rfl := ParseRun.mapped two
  have small : n.val = first.val := by
    obtain ⟨r,conv,small,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec first)
    cases same (one.symm.trans conv)
    by_cases h : first.val ≤ Std.Usize.max
    · obtain ⟨x,is,eq⟩ := small h; cases is; exact eq
    · obtain ⟨x,is⟩ := big (by omega)
  dsimp only at run
  peel run with o sum
  peel run with r2 ctx
  peel run with cf three
  rcases ParseRun.branched.mp three with ⟨a,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · dsimp only at run
    peel run with r no
    obtain ⟨rfl,_⟩ := Prod.mk.inj (same run)
    exact (ParseRun.residual no).elim
  obtain rfl := context_plain ctx
  have start := ParseRun.added sum
  dsimp only at run
  peel run with o1 times
  peel run with o2 and_
  peel run with r3 ctx
  peel run with cf three
  rcases ParseRun.branched.mp three with ⟨b,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · dsimp only at run
    peel run with r no
    obtain ⟨rfl,_⟩ := Prod.mk.inj (same run)
    exact (ParseRun.residual no).elim
  obtain rfl := context_plain ctx
  dsimp only at run
  have stop : b.val = a.val+8*count.val := by
    cases o1 with
    | none => cases same and_
    | some m =>
      have m_ := Usize.checked_mul_bv_spec count 8#usize
      rw [same times] at m_
      have m_ := m_.2.1
      have := ParseRun.added and_
      scalar_tac
  split at run
  · peel run with a1 h1
    peel run with a2 h2
    cases same run
  rename_i inside
  obtain ⟨⟨o,back1⟩,get,run⟩ := bound run
  obtain ⟨⟨r4,back2⟩,ctx,run⟩ := bound run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same run)
  obtain ⟨rfl,gives⟩ := context_ok ctx
  unfold bald_parallel_write.image.ImageMut.get_mut core.slice.index.SliceIndexRangeUsizeSlice.get_mut at get
  dsimp only at get
  split at get
  swap
  · simp at get
  rename_i room
  simp only [bind_ok] at get
  obtain ⟨is,rfl⟩ := Prod.mk.inj (same get)
  cases is
  have room : b.val ≤ (raw f).length := room.2
  have inside : b.val ≤ sec.end.val := by scalar_tac
  have whole : b.val = sec.start.val+first.val+8*count.val := by omega
  have at_ : a.val = sec.start.val+first.val := by omega
  refine ⟨whole ▸ inside,whole ▸ room,?_,fun t len => ?_⟩
  · simp only [Slice.from_val,List.slice,part,← at_]
    congr 1
    omega
  · have fits : t.val.length = b.val-a.val := by omega
    have fits : t.length = b.val-a.val := fits
    simp only [gives,raw,fits,_root_.dite_true,Slice.from_val,store,at_]

theorem usize_small (x : Std.Usize) : x.val < 2^64 :=
  Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits]))

/-! ## The loop -/

section
variable {T : Type} (inst : core.ops.function.Fn T GotTarget (core.result.Result Std.U64 anyhow.Error)) (value : T)

/-- The word `w` is for this entry. -/
def Right (e : GotEntry × Std.U64) (w : List Std.U8) : Prop := ∃ t n, e.1 = .Addr t ∧ inst.call value t = ok (.Ok n) ∧ w = word n

/-- Every word so far is the one of its entry. -/
def Fills (entries : Slice (GotEntry × Std.U64)) (words : List (Array Std.U8 8#usize)) : Prop :=
  ∀ (j : Nat) e w, entries.val[j]? = some e → words[j]? = some w → Right inst value e w.val

theorem loop_ok {entries : Slice (GotEntry × Std.U64)} {words : Slice (Array Std.U8 8#usize)} {after} {o}
    (run : got.write_addresses_loop inst ⟨entries,0⟩ (fun im => im) value ⟨words,0⟩ = ok (o,after)) :
    (o = none → words.val.length = entries.val.length → after.slice.val.length = words.val.length ∧ Fills inst value entries after.slice.val) ∧ ∀ b, o ≠ some (.Ok b) := by
  unfold got.write_addresses_loop at run
  refine returns (inv := fun x : core.slice.iter.Iter (GotEntry × Std.U64) × (core.slice.iter.IterMut (Array Std.U8 8#usize) → core.slice.iter.IterMut (Array Std.U8 8#usize)) ×
        core.slice.iter.IterMut (Array Std.U8 8#usize) => ∃ done, MutWalk.Walk words x.2.2 x.2.1 done ∧ x.1.slice = entries ∧ x.1.i = done.length ∧ done.length ≤ words.val.length ∧
        Fills inst value entries done)
    (post := fun x => (x.1 = none → words.val.length = entries.val.length → x.2.slice.val.length = words.val.length ∧ Fills inst value entries x.2.slice.val) ∧ ∀ b, x.1 ≠ some (.Ok b)) ?_
    ⟨[],MutWalk.starts words,rfl,rfl,by simp,by intro j e w _ no; simp at no⟩ run
  rintro ⟨it,back,im⟩ r ⟨done,walk,rfl,at_,few,fills⟩ body
  dsimp only at walk at_ fills few body
  have finish : done.length = words.val.length → ∀ x : core.slice.iter.IterMut (Array Std.U8 8#usize), x.slice.val = done ++ words.val.drop done.length →
      x.slice.val.length = words.val.length ∧ Fills inst value it.slice x.slice.val := by
    intro all x is
    rw [is,all,List.drop_length,List.append_nil]
    exact ⟨all,fills⟩
  unfold got.write_addresses_loop.body at body
  peel body with o took
  obtain ⟨o,it'⟩ := o
  obtain ⟨same_slice,ended,found⟩ := PartialLoop.next_element _ took
  dsimp only at same_slice ended found body
  cases o with
  | none =>
    cases same body
    refine ⟨fun _ as_many => ?_,nofun⟩; replace as_many : words.val.length = it.slice.val.length := as_many
    have past := (ended rfl).1
    have is := walk.puts im (by rw [walk.slice])
    rw [walk.slice] at is
    exact finish (by omega) _ is
  | some e =>
    obtain ⟨here,next⟩ := found e rfl
    peel body with o1 took1
    obtain ⟨o1,im',put⟩ := o1
    try dsimp only at body
    rcases MutWalk.next_ok walk took1 with ⟨rfl,past,is⟩ | ⟨old,rfl,was,on⟩
    · cases same body
      refine ⟨fun _ as_many => ?_,nofun⟩; replace as_many : words.val.length = it.slice.val.length := as_many
      exact finish (by omega) _ is
    · obtain ⟨entry,offset⟩ := e
      cases entry
      case Addr t =>
        dsimp only [lift,bind_ok] at body
        simp only [bind_ok] at body
        peel body with r called
        peel body with cf three
        rcases ParseRun.branched.mp three with ⟨n,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
        swap
        · dsimp only at body
          peel body with r1 no
          cases same body
          refine ⟨nofun,fun b is => ?_⟩
          cases is
          exact ParseRun.residual no
        dsimp only at body
        peel body with s2 copy
        cases same body
        dsimp only
        have lt := (List.getElem?_eq_some_iff.mp was).1
        refine ⟨_,on _,same_slice,by simp [next,at_],by simp; omega,?_⟩
        intro j e w is is'
        rcases Nat.lt_trichotomy j done.length with low | rfl | high
        · rw [List.getElem?_append_left low] at is'
          exact fills j e w is is'
        · rw [List.getElem?_append_right (by omega)] at is'
          simp at is'
          subst is'
          rw [at_,is] at here
          cases here
          refine ⟨t,n,rfl,called,?_⟩
          unfold core.slice.Slice.copy_from_slice at copy
          split at copy
          · cases same copy
            have len := word_length n
            simp only [word] at len ⊢
            simp [Array.from_slice,Array.to_slice]
          · simp at copy
        · rw [List.getElem?_eq_none (by simp; omega)] at is'
          cases is'
      all_goals simp at body

/-- The test that the entries are plain addresses, one after another. -/
theorem tested {first : Std.U64} {n : Std.Usize} {e : GotEntry} {o : Std.U64} {q}
    (run : (got.write_addresses.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3PairGotEntryU64Bool inst).call_mut first (n,(e,o)) = ok (true,q)) :
    (∃ t, e = .Addr t) ∧ o.val = (first.val+8*n.val) % 2^64 := by
  unfold got.write_addresses.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3PairGotEntryU64Bool
    got.write_addresses.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3PairGotEntryU64Bool.call_mut at run
  cases e
  case Addr t =>
    refine ⟨⟨t,rfl⟩,?_⟩
    peel run with b0 is0
    obtain rfl := same is0
    try simp only [ite_true] at run
    peel run with i1 cast_
    peel run with i2 times
    peel run with i3 plus
    have eq := congrArg Prod.fst (same run)
    simp only [decide_eq_true_eq] at eq
    have c : i1.val = n.val := by rw [← same cast_]; simp
    have t : i2.val = (8*n.val) % 2^64 := by
      first
      | (have t := ParseRun.times times
         have : i2.val < 2^64 := i2.hBounds
         have e8 : (8#u64 : Std.U64).val = 8 := rfl
         rw [e8,c] at t
         omega)
      | (rw [← same times,core.num.U64.wrapping_mul_val_eq,c]
         simp [UScalar.size_def,Nat.mul_comm])
    rw [eq,← same plus,core.num.U64.wrapping_add_val_eq]
    simp only [UScalar.size_def,UScalarTy.numBits]
    omega
  all_goals simp at run

theorem keeps {first : Std.U64} {x : Std.Usize × GotEntry × Std.U64} {b q}
    (run : (got.write_addresses.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3PairGotEntryU64Bool inst).call_mut first x = ok (b,q)) : q = first := by
  obtain ⟨n,e,o⟩ := x
  unfold got.write_addresses.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3PairGotEntryU64Bool
    got.write_addresses.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared3PairGotEntryU64Bool.call_mut at run
  cases e
  case Addr t =>
    peel run with b0 is0
    obtain rfl := same is0
    try simp only [ite_true] at run
    peel run with i1 cast_
    peel run with i2 times
    peel run with i3 plus
    exact (congrArg Prod.snd (same run)).symm
  all_goals
    simp at run
    exact run.2.symm

theorem branched {A : Type} {r : core.result.Result A anyhow.Error} {cf back} (run : core.result.Result.Insts.CoreOpsTry.branch_mut r = ok (cf,back)) :
    (∃ s, r = .Ok s ∧ cf = .Continue s ∧ ∀ t, back (.Continue t) = .Ok t) ∨ ∃ e, r = .Err e ∧ cf = .Break (.Err e) := by
  unfold core.result.Result.Insts.CoreOpsTry.branch_mut at run
  cases r with
  | Ok s =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same run)
    exact .inl ⟨s,rfl,rfl,fun _ => rfl⟩
  | Err e =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same run)
    exact .inr ⟨e,rfl,rfl⟩

theorem flat_get : ∀ (ws : List (Array Std.U8 8#usize)) (j i : Nat) (w), ws[j]? = some w → i < 8 → (ws.flatMap (·.val))[8*j+i]? = w.val[i]?
  | [], j, _, _, h, _ => by simp at h
  | x :: ws, 0, i, w, h, lt => by
    have len : x.val.length = 8 := x.property
    cases h
    rw [List.flatMap_cons,List.getElem?_append_left (by omega)]
    simp
  | x :: ws, j+1, i, w, h, lt => by
    have len : x.val.length = 8 := x.property
    rw [List.flatMap_cons,List.getElem?_append_right (by omega),len,show 8*(j+1)+i-8 = 8*j+i by omega]
    exact flat_get ws j i w (by simpa using h) lt

theorem flat_length (ws : List (Array Std.U8 8#usize)) : (ws.flatMap (·.val)).length = 8*ws.length := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    have len : x.val.length = 8 := x.property
    rw [List.flatMap_cons,List.length_append,ih,len,List.length_cons]
    omega

/-- **After the quick way, each word has the number of its entry**, which is `value` of its target. The entries are all plain addresses, one after another, inside the section and the file, and
no other byte changes. -/
theorem quick_written {f after : bald_parallel_write.image.ImageMut} {sec : core.ops.range.Range Std.Usize} {entries : Slice (GotEntry × Std.U64)}
    (run : got.write_addresses inst f sec entries value = ok (.Ok true,after)) : (raw after).length = (raw f).length ∧
    (∀ e ∈ entries.val, sec.start.val+e.2.val+8 ≤ sec.end.val ∧ sec.start.val+e.2.val+8 ≤ (raw f).length ∧ Right inst value e (part (raw after) (sec.start.val+e.2.val) 8)) ∧
    ∀ i, (∀ e ∈ entries.val, i < sec.start.val+e.2.val ∨ sec.start.val+e.2.val+8 ≤ i) → (raw after)[i]? = (raw f)[i]? := by
  unfold got.write_addresses at run
  peel run with o first_
  cases o with
  | none =>
    cases same run
    have empty : entries.val = [] := by
      unfold core.slice.Slice.first at first_
      cases h : entries.val with
      | nil => rfl
      | cons x xs => simp [h] at first_
    simp [empty,raw]
  | some p =>
  obtain ⟨e0,first⟩ := p
  peel run with i1 h1
  peel run with i2 h2
  peel run with b test
  obtain ⟨b,rest⟩ := b
  cases b with
  | false => simp at run
  | true =>
  try simp only [ite_true] at run
  peel run with r cut
  obtain ⟨r,back1⟩ := r
  peel run with cf three
  obtain ⟨cf,back0⟩ := cf
  rcases branched three with ⟨s,rfl,rfl,back0⟩ | ⟨e,rfl,rfl⟩
  swap
  · try dsimp only at run
    peel run with r1 no
    obtain ⟨rfl,_⟩ := Prod.mk.inj (same run)
    exact (ParseRun.residual no).elim
  obtain ⟨inside,room,is,back⟩ := slots_ok cut
  try dsimp only at run
  peel run with parts split_
  obtain ⟨⟨chunks,rest_⟩,back2⟩ := parts
  try dsimp only at run
  peel run with it iter
  obtain ⟨it,back3⟩ := it
  try dsimp only at run
  peel run with o looped
  obtain ⟨o,back4⟩ := o
  try dsimp only at run
  obtain ⟨⟨p,b⟩,split',count,left_,_,_,_,joins⟩ := Straight.result (core.slice.Slice.as_chunks_mut.spec 8#usize s (by decide))
  cases same (split_.symm.trans split')
  have size : entries.len.val = entries.val.length := rfl
  have wide : s.val.length = 8*entries.val.length := by
    rw [is,part,List.length_take,List.length_drop]
    omega
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  have as_many : chunks.val.length = entries.val.length := by
    simp only [eight] at count
    omega
  have nothing : rest_.val = [] := List.eq_nil_of_length_eq_zero (by simp only [eight] at left_; omega)
  cases same h1
  unfold MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter core.slice.Slice.iter_mut at iter
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same iter)
  obtain ⟨all,never⟩ := loop_ok inst value looped
  cases o with
  | some r =>
    obtain ⟨rfl,_⟩ := Prod.mk.inj (same run)
    exact absurd rfl (never _)
  | none =>
  obtain ⟨many,fills⟩ := all rfl as_many
  obtain ⟨_,rfl⟩ := Prod.mk.inj (same run)
  have whole := joins back4.slice rest_ many rfl
  rw [nothing,List.append_nil] at whole
  have len : (back2 (back4.slice,rest_)).val.length = 8*entries.len.val := by rw [whole,flat_length,many,as_many,size]
  have stored := back _ len
  rw [← back0] at stored
  simp only [size] at inside room len stored
  have max := usize_small sec.end
  have room : sec.start.val+first.val+8*entries.val.length ≤ (raw f).length := room
  change raw _ = store (raw f) _ _ at stored
  have places (j : Nat) (e) (at_ : entries.val[j]? = some e) : e.2.val = first.val+8*j := by
    cases same h2
    obtain ⟨n,rfl,ran⟩ := every (own := fun x b q => keeps inst) test j e at_
    have := (tested inst ran).2
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  refine ⟨?_,?_,?_⟩
  · show (raw _).length = _
    erw [stored,store_length]
  · intro e mem
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
    have place := places j e at_
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨w,at_w⟩ : ∃ w, back4.slice.val[j]? = some w := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨t,n,kind,called,eq⟩ := fills j e w at_ at_w
    refine ⟨by omega,by omega,t,n,kind,called,?_⟩
    rw [← eq]
    apply List.ext_getElem?
    intro i
    rw [part_get]
    have w8 : w.val.length = 8 := w.property
    split
    · erw [stored]
      rw [store_get (by omega),ite_eq_left (by omega),whole,show sec.start.val+e.2.val+i-(sec.start.val+first.val) = 8*j+i by omega]
      exact flat_get _ _ _ _ at_w (by assumption)
    · rw [List.getElem?_eq_none (by omega)]
  · intro i apart
    erw [stored]
    rw [store_get (by omega)]
    split
    · rename_i within
      have lt : (i-(sec.start.val+first.val))/8 < entries.val.length := by omega
      obtain ⟨e,at_⟩ : ∃ e, entries.val[(i-(sec.start.val+first.val))/8]? = some e := ⟨_,List.getElem?_eq_getElem lt⟩
      have place := places _ e at_
      have := apart e (List.mem_of_getElem? at_)
      omega
    · rfl

/-- If the quick way doesn't fit the entries, the file stays as it is. -/
theorem quick_other {f after : bald_parallel_write.image.ImageMut} {sec : core.ops.range.Range Std.Usize} {entries : Slice (GotEntry × Std.U64)}
    (run : got.write_addresses inst f sec entries value = ok (.Ok false,after)) : raw after = raw f := by
  unfold got.write_addresses at run
  peel run with o first_
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨e0,first⟩ := p
  peel run with i1 h1
  peel run with i2 h2
  peel run with b test
  obtain ⟨b,rest⟩ := b
  cases b with
  | false =>
    simp at run
    rw [← run]
  | true =>
  exfalso
  try simp only [ite_true] at run
  peel run with r cut
  obtain ⟨r,back1⟩ := r
  peel run with cf three
  obtain ⟨cf,back0⟩ := cf
  rcases branched three with ⟨s,rfl,rfl,back0⟩ | ⟨e,rfl,rfl⟩
  swap
  · try dsimp only at run
    peel run with r1 no
    obtain ⟨rfl,_⟩ := Prod.mk.inj (same run)
    exact ParseRun.residual no
  try dsimp only at run
  peel run with parts split_
  obtain ⟨⟨chunks,rest_⟩,back2⟩ := parts
  try dsimp only at run
  peel run with it iter
  obtain ⟨it,back3⟩ := it
  try dsimp only at run
  peel run with o looped
  obtain ⟨o,back4⟩ := o
  cases o with
  | none => cases (Prod.mk.inj (same run)).1
  | some r =>
    obtain ⟨rfl,_⟩ := Prod.mk.inj (same run)
    cases same h1
    unfold MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter core.slice.Slice.iter_mut at iter
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same iter)
    exact (loop_ok inst value looped).2 _ rfl

/-! ## The words in the file

For x86-64. Later writers, and the parts of the file that the quick way leaves alone, are the business of others: `later` says that the words are still there at the end. -/
open SystemLink.Meaning SystemLink.Stages GotWords

/-- A number that is in the file, and that the loader leaves alone. -/
theorem stays_of {c : Case} {l : List Std.U8} {a p : Nat} {n : Std.U64} (own : c.bytes = LinkBytes.bytes l) (at_ : c.near a 8 = some p) (has : part l p 8 = word n)
    (free : c.view.sites[a]? = none) (still : c.file.still a 8 = true) : Stays c a n.val := by
  refine ⟨free,?_,still⟩
  have fits : p+8 ≤ l.length := by
    have := congrArg List.length has
    rw [word_length,part,List.length_take,List.length_drop] at this
    omega
  unfold Case.number
  rw [at_,Option.map_some,own,LinkFields.number_unsigned l p 8 fits]
  congr 1
  exact (congrArg Stub.unsigned has).trans (LeFields.value64 n)

/-- **The words of the quick way hold what `GotStores` and `GotFilled` ask for** (`Put`), for an entry whose word the loader leaves alone. `knows` says that the quick way asks for the numbers
of `stored`, which `GotStores.value` and `GotStores.target` prove. -/
theorem quick_put {s : GotStores.Slots σ} {c : Case} {f after : bald_parallel_write.image.ImageMut} {sec : core.ops.range.Range Std.Usize} {entries : Slice (GotEntry × Std.U64)} {l : List Std.U8}
    (run : got.write_addresses inst f sec entries value = ok (.Ok true,after)) (knows : ∀ t first second, GotStores.Gives s (.Addr t) first second → second = none ∧
      ∀ n m, inst.call value t = ok (.Ok n) → first = some m → m = n)
    (own : c.bytes = LinkBytes.bytes l) {t : GotTarget} {o : Std.U64} (mem : (.Addr t,o) ∈ entries.val) {a : Nat} (at_ : c.near a 8 = some (sec.start.val+o.val))
    (later : part l (sec.start.val+o.val) 8 = part (raw after) (sec.start.val+o.val) 8) (alone : ∀ first second, GotStores.Gives s (.Addr t) first second → first ≠ none →
      c.view.sites[a]? = none ∧ c.file.still a 8 = true) : GotStores.Put s c (.Addr t) a := by
  intro first second gives
  obtain ⟨rfl,one⟩ := knows _ _ _ gives
  refine ⟨?_,nofun⟩
  rintro m rfl
  obtain ⟨free,still⟩ := alone _ _ gives nofun
  obtain ⟨_,_,t',n,kind,called,eq⟩ := (quick_written inst value run).2.1 _ mem
  cases kind
  cases one n m called rfl
  exact stays_of own at_ (later.trans eq) free still

end

#print axioms slots_ok
#print axioms quick_written
#print axioms quick_other
#print axioms stays_of
#print axioms quick_put
end GotAddresses
