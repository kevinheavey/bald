import ParFold
import UnwindFits
import UnwindFrames

/-! `frames`: Bald reads the parts of `__eh_frame` in parallel, each by itself, and keeps one record for each address. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open bald_macho_unwind
open Relr.Elf (number)
open MachoLink.Runtime (Table)
open MachoLink.Runtime.Frames (Commons Record Run walk walk_run)
open PartialLoop (bound)
open UnwindFinish (step_eq)
open UnwindFrames
namespace UnwindListed
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! One record for each address -/

theorem put_next {T : Type} {l : List T} {k : Nat} (h : k < l.length) (x : T) : (l.set k x).take (k+1) = l.take k ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h),List.take_set,List.set_eq_of_length_le (by simp)]
  simp

/-- `l` is one record of `s` for each address in the first `k`. -/
structure One (s : List Fde) (k : Nat) (l : List Fde) : Prop where
  from_ : ∀ x ∈ l, ∃ j, ∃ h : j < s.length, j < k ∧ x = s[j]
  order : l.Pairwise fun f g => f.address.val < g.address.val
  all : ∀ j, j < k → (h : j < s.length) → ∃ x ∈ l, x.address.val = s[j].address.val

theorem One.more {s l : List Fde} {k : Nat} (one : One s k l) (h : k < s.length) (new : ∀ x ∈ l, x.address.val < s[k].address.val) : One s (k+1) (l ++ [s[k]]) := by
  refine ⟨fun x mem => ?_,List.pairwise_append.mpr ⟨one.order,List.pairwise_singleton _ _,fun a m b n => by rw [List.mem_singleton.mp n]; exact new a m⟩,fun j lt hj => ?_⟩
  · rcases List.mem_append.mp mem with m | m
    · obtain ⟨j,hj,lt,is⟩ := one.from_ x m
      exact ⟨j,hj,by omega,is⟩
    · exact ⟨k,h,by omega,List.mem_singleton.mp m⟩
  · by_cases e : j = k
    · subst e; exact ⟨_,by simp,rfl⟩
    · obtain ⟨x,m,is⟩ := one.all j (by omega) hj
      exact ⟨x,List.mem_append_left _ m,is⟩

/-- Another record of the last address takes its place, or not. -/
theorem One.last {s l : List Fde} {k : Nat} {y z : Fde} (one : One s k (l ++ [y])) (h : k < s.length) (same : y.address.val = s[k].address.val)
    (z_is : z = y ∨ z = s[k]) : One s (k+1) (l ++ [z]) := by
  have at_ : z.address.val = y.address.val := by rcases z_is with rfl | rfl <;> [rfl; exact same.symm]
  refine ⟨fun x mem => ?_,?_,fun j lt hj => ?_⟩
  · rcases List.mem_append.mp mem with m | m
    · obtain ⟨j,hj,lt,is⟩ := one.from_ x (List.mem_append_left _ m)
      exact ⟨j,hj,by omega,is⟩
    · rw [List.mem_singleton.mp m]
      rcases z_is with rfl | rfl
      · obtain ⟨j,hj,lt,is⟩ := one.from_ z (by simp)
        exact ⟨j,hj,by omega,is⟩
      · exact ⟨k,h,by omega,rfl⟩
  · obtain ⟨a,_,c⟩ := List.pairwise_append.mp one.order
    refine List.pairwise_append.mpr ⟨a,List.pairwise_singleton _ _,fun x m b n => ?_⟩
    rw [List.mem_singleton.mp n,at_]
    exact c x m y (by simp)
  · have move : ∀ x ∈ l ++ [y], ∃ x' ∈ l ++ [z], x'.address.val = x.address.val := fun x m => by
      rcases List.mem_append.mp m with m | m
      · exact ⟨x,List.mem_append_left _ m,rfl⟩
      · rw [List.mem_singleton.mp m]; exact ⟨z,by simp,at_⟩
    by_cases e : j = k
    · subst e
      obtain ⟨x,m,is⟩ := move y (by simp)
      exact ⟨x,m,is.trans same⟩
    · obtain ⟨x,m,is⟩ := one.all j (by omega) hj
      obtain ⟨x',m',is'⟩ := move x m
      exact ⟨x',m',is'.trans is⟩

theorem got {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize s i = ok x) : ∃ lt : i.val < s.val.length, x = s.val[i.val] := by
  simp only [Slice.index_usize,Slice.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · next e =>
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp e
    simp only [ok.injEq] at h
    exact ⟨lt,by rw [e,h]⟩

theorem put {T : Type} {s s' : Slice T} {i : Std.Usize} {x : T} (h : Slice.update s i x = ok s') : i.val < s.val.length ∧ s'.val = s.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · next e =>
    obtain ⟨lt,-⟩ := List.getElem?_eq_some_iff.mp (by simpa [Slice.getElem?_Usize_eq] using e)
    simp only [ok.injEq] at h
    subst h
    exact ⟨lt,by simp⟩

/-- The next number, with either treatment of overflow. -/
theorem next_val {m m' : Std.Usize} (small : m.val < Std.Usize.max) (h : m + 1#usize = ok m' ∨ lift (Std.Usize.wrapping_add m 1#usize) = ok m') : m'.val = m.val+1 := by
  obtain ⟨z,plus,wrap,zs⟩ := Straight.plusSize m 1#usize (by change _+1 ≤ _; omega)
  rcases h with h | h
  · rw [plus,ok.injEq] at h; subst h; exact zs
  · simp only [lift,wrap,ok.injEq] at h; subst h; exact zs

theorem one_run {s : Slice Fde} (sorted : s.val.Pairwise fun f g => f.address.val ≤ g.address.val) {kept : Std.Usize} {out : Slice Fde}
    (h : one_of_each s = ok (kept,out)) : One s.val s.val.length (out.val.take kept.val) := by
  have cap := s.property
  have rises : ∀ {i j : Nat} (hi : i < s.val.length) (hj : j < s.val.length), i < j → s.val[i].address.val ≤ s.val[j].address.val :=
    fun hi hj lt => List.pairwise_iff_getElem.mp sorted _ _ hi hj lt
  unfold one_of_each at h
  simp only [core.slice.Slice.is_empty,step_eq,bind_ok] at h
  split at h
  · next empty =>
    cases ParFold.same h
    have : s.val = [] := by simpa using empty
    rw [this]
    exact ⟨fun _ h => by simp at h,by simp,fun j lt h => by simp at h⟩
  next some_ =>
  have some_ : 0 < s.val.length := List.length_pos_iff.mpr (by simpa using some_)
  obtain ⟨⟨fr,last⟩,ran,h⟩ := bound h
  obtain ⟨m,sum,h⟩ := bound h
  have e := ParFold.same h
  simp only [Prod.mk.injEq] at e
  rw [← e.1,← e.2]
  suffices fr.val.length = s.val.length ∧ last.val < s.val.length ∧ One s.val s.val.length (fr.val.take (last.val+1)) by
    rw [next_val (m := last) (m' := m) (by omega) (by first | exact .inl sum | exact .inr sum)]; exact this.2.2
  refine PartialLoop.returns (body := fun x : core.ops.range.Range Std.Usize × Slice Fde × Std.Usize => one_of_each_loop.body x.1 x.2.1 x.2.2)
    (fun x => x.1.end.val = s.val.length ∧ x.1.start.val ≤ s.val.length ∧ x.2.2.val < x.1.start.val ∧ x.2.1.val.length = s.val.length ∧
      x.2.1.val.drop x.1.start.val = s.val.drop x.1.start.val ∧ One s.val x.1.start.val (x.2.1.val.take (x.2.2.val+1)))
    (fun y => y.1.val.length = s.val.length ∧ y.2.val < s.val.length ∧ One s.val s.val.length (y.1.val.take (y.2.val+1))) ?_ (x := (⟨1#usize,Slice.len s⟩,s,0#usize)) ?_ ran
  case refine_2 =>
    refine ⟨by simp,some_,Nat.zero_lt_one,rfl,rfl,?_⟩
    have := One.more (l := []) (k := 0) ⟨fun _ h => by simp at h,.nil,fun j lt => absurd lt (Nat.not_lt_zero _)⟩ some_ (fun _ h => by simp at h)
    have first : s.val.take ((0#usize : Std.Usize).val+1) = [] ++ [s.val[0]] := by
      change s.val.take (0+1) = _
      rw [List.take_succ_eq_append_getElem some_]; rfl
    simp only
    rw [first]; exact this
  rintro ⟨⟨k,e⟩,fr,m⟩ r ⟨end_,le,low,len,rest,one⟩ run
  simp only at end_ le low len rest one run
  unfold one_of_each_loop.body at run
  by_cases more : k.val < e.val
  case neg =>
    rw [LoopRounds.noNumber k e more] at run
    simp only [step_eq,bind_ok,uncurry,ok.injEq] at run
    subst run
    rw [show k.val = s.val.length by omega] at one
    exact ⟨len,by simp only; omega,one⟩
  obtain ⟨k',ks,next⟩ := LoopRounds.number k e more
  rw [next] at run
  simp only [step_eq,bind_ok,uncurry] at run
  obtain ⟨frame,item,run⟩ := bound run
  obtain ⟨lt,rfl⟩ := got item
  have lt' : k.val < s.val.length := by omega
  have here : fr.val[k.val] = s.val[k.val] := by
    have := congrArg List.head? rest
    simpa [List.head?_drop,lt,lt'] using this
  rw [here] at run
  obtain ⟨y,item,run⟩ := bound run
  obtain ⟨hm,rfl⟩ := got item
  have after (fr' : List Fde) (i : Nat) (x : Fde) (hi : i ≤ k.val) (is : fr' = fr.val.set i x) : fr'.drop k'.val = s.val.drop k'.val := by
    rw [is,List.drop_set_of_lt (by omega),ks,← List.drop_drop,rest,List.drop_drop]
  -- The records that are kept lie at or below this one.
  have below : ∀ x ∈ fr.val.take (m.val+1), x.address.val ≤ s.val[k.val].address.val := fun x mem => by
    obtain ⟨j,hj,less,rfl⟩ := one.from_ x mem
    exact rises hj lt' less
  have split_ : fr.val.take (m.val+1) = fr.val.take m.val ++ [fr.val[m.val]] := List.take_succ_eq_append_getElem hm
  split at run
  · next other =>
    obtain ⟨m',h2,run⟩ := bound run
    obtain ⟨fr',h1,run⟩ := bound run
    cases ParFold.same run
    have ms : m'.val = m.val+1 := next_val (by omega) (by first | exact .inl h2 | exact .inr h2)
    obtain ⟨room,is⟩ := put h1
    have ne : fr.val[m.val].address.val ≠ s.val[k.val].address.val := fun h => by simp [UScalar.eq_of_val_eq h] at other
    have top := below fr.val[m.val] (split_ ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl))
    refine ⟨end_,(by omega : k'.val ≤ _),(by omega : m'.val < k'.val),by simp only [is]; simpa using len,after _ _ _ (by omega) is,?_⟩
    simp only
    rw [is,put_next room,ms,ks]
    refine one.more lt' fun x mem => ?_
    have order := one.order
    rw [split_] at order mem
    rcases List.mem_append.mp mem with m | m
    · have := (List.pairwise_append.mp order).2.2 x m _ (List.mem_singleton.mpr rfl); omega
    · rw [List.mem_singleton.mp m]; omega
  · next same =>
    have same : fr.val[m.val].address.val = s.val[k.val].address.val := by
      by_contra ne
      exact same (by simpa using fun h => ne (by rw [h]))
    rw [split_] at one
    obtain ⟨b,_,run⟩ := bound run
    split at run
    · obtain ⟨fr',h1,run⟩ := bound run
      cases ParFold.same run
      obtain ⟨room,is⟩ := put h1
      refine ⟨end_,(by omega : k'.val ≤ _),(by omega : m.val < k'.val),by simp only [is]; simpa using len,after _ _ _ (by omega) is,?_⟩
      simp only
      rw [is,put_next room,ks]
      exact one.last lt' same (.inr rfl)
    · cases ParFold.same run
      refine ⟨end_,(by omega : k'.val ≤ _),(by omega : m.val < k'.val),len,?_,?_⟩
      · simp only; rw [ks,← List.drop_drop,rest,List.drop_drop]
      · simp only; rw [ks,split_]; exact one.last lt' same (.inl rfl)

/-! The parts -/

/-- Whether an object's part of the section starts at `s`. -/
def Starts (sec : bald_macho_core.OutSec) (s : Nat) : Prop := s = 0 ∨ ∃ p ∈ sec.parts.val, p.2.val = s

/-- **The reference can read the part of each object by itself.** It goes from one start to the next, or to the end of the section. -/
def Apart (b : ByteArray) (t : Table) (sec : bald_macho_core.OutSec) : Prop := ∀ s e, s < e → e ≤ t.size → Starts sec s → e = t.size ∨ Starts sec e →
  (∀ c, Starts sec c → c ≤ s ∨ e ≤ c) → ∃ rs, walk b t (t.offset+e) (t.offset+s) [] #[] = .ok rs

theorem starts_run {sec : bald_macho_core.OutSec} {size : Std.Usize} {starts : alloc.vec.Vec Std.Usize} (near : ∀ p ∈ sec.parts.val, p.2.val ≤ Std.Usize.max)
    (h : part_starts sec size = ok starts) : (∃ x ∈ starts.val, x.val = 0) ∧ (starts.val.Pairwise fun a b => a.val ≤ b.val) ∧
      (∀ s ∈ starts.val, (s.val < size.val ∨ s.val = 0) ∧ Starts sec s.val) ∧ ∀ s, s < size.val → Starts sec s → ∃ x ∈ starts.val, x.val = s := by
  unfold part_starts at h
  obtain ⟨first,push,h⟩ := bound h
  obtain ⟨iter,h1,h⟩ := bound h
  cases ParFold.same h1
  obtain ⟨list,ran,h⟩ := bound h
  obtain ⟨⟨x,back⟩,h1,h⟩ := bound h
  cases ParFold.same h1
  obtain ⟨sorted,sort,h⟩ := bound h
  cases ParFold.same h
  obtain ⟨first',push',is⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.Usize) 0#usize (by simp [alloc.vec.Vec.new]; scalar_tac))
  obtain rfl := ParFold.same (push'.symm.trans push)
  have is : first'.val = [0#usize] := by rw [is]; simp [alloc.vec.Vec.new]
  obtain ⟨sorted',sort',perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_unsigned.spec core.cmp.OrdUsize list.slice)
  obtain rfl := ParFold.same (sort'.symm.trans sort)
  have mem : ∀ x, x ∈ sorted'.val ↔ x ∈ list.val := fun x => perm.mem_iff
  suffices (∃ x ∈ list.val, x.val = 0) ∧ (∀ s ∈ list.val, (s.val < size.val ∨ s.val = 0) ∧ Starts sec s.val) ∧
      ∀ p ∈ sec.parts.val, p.2.val < size.val → ∃ x ∈ list.val, x.val = p.2.val by
    obtain ⟨⟨z,m,zero⟩,inside,every⟩ := this
    refine ⟨⟨z,(mem z).mpr m,zero⟩,order,fun s m => inside s ((mem s).mp m),fun s lt from_ => ?_⟩
    rcases from_ with rfl | ⟨p,mp,rfl⟩
    · exact ⟨z,(mem z).mpr m,zero⟩
    · obtain ⟨x,mx,is⟩ := every p mp lt
      exact ⟨x,(mem x).mpr mx,is⟩
  unfold part_starts_loop at ran
  refine PartialLoop.returns (body := fun x : core.slice.iter.Iter _ × alloc.vec.Vec Std.Usize => part_starts_loop.body size x.1 x.2)
    (fun x => x.1.slice = sec.parts.deref ∧ (∃ y ∈ x.2.val, y.val = 0) ∧ (∀ s ∈ x.2.val, (s.val < size.val ∨ s.val = 0) ∧ Starts sec s.val) ∧
      ∀ p ∈ sec.parts.val.take x.1.i, p.2.val < size.val → ∃ y ∈ x.2.val, y.val = p.2.val)
    (fun y => (∃ x ∈ y.val, x.val = 0) ∧ (∀ s ∈ y.val, (s.val < size.val ∨ s.val = 0) ∧ Starts sec s.val) ∧
      ∀ p ∈ sec.parts.val, p.2.val < size.val → ∃ x ∈ y.val, x.val = p.2.val) ?_ (x := (⟨sec.parts.deref,0⟩,first')) ?_ ran
  case refine_2 =>
    refine ⟨rfl,by rw [is]; simp,fun s m => ?_,by simp⟩
    rw [is] at m
    rw [List.mem_singleton.mp m]
    exact ⟨.inr rfl,.inl rfl⟩
  rintro ⟨⟨sl,i⟩,st⟩ r ⟨rfl,zero,inside,every⟩ run
  simp only at zero inside every run
  unfold part_starts_loop.body at run
  have view : sec.parts.deref.val = sec.parts.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  cases left : sec.parts.deref.val.drop i with
  | nil =>
    rw [LoopRounds.noItem _ i left] at run
    simp only [step_eq,bind_ok,uncurry,ok.injEq] at run
    subst run
    rw [view] at left
    have all_ : sec.parts.val.take i = sec.parts.val := List.take_of_length_le (List.drop_eq_nil_iff.mp left)
    rw [all_] at every
    exact ⟨zero,inside,every⟩
  | cons p rest =>
    obtain ⟨next,-,mp⟩ := LoopRounds.item _ i p rest left
    rw [view] at mp left
    have here : sec.parts.val.take (i+1) = sec.parts.val.take i ++ [p] := by
      have lt : i < sec.parts.val.length := by
        by_contra ge
        have := left
        rw [List.drop_eq_nil_of_le (by omega)] at this; cases this
      have at_ : sec.parts.val[i] = p := by
        have := left
        rw [List.drop_eq_getElem_cons lt] at this
        exact (List.cons.inj this).1
      rw [List.take_succ_eq_append_getElem lt,at_]
    rw [next] at run
    obtain ⟨atom,offset⟩ := p
    simp only [step_eq,bind_ok,uncurry,lift] at run
    have cast : (UScalar.cast .Usize offset : Std.Usize).val = offset.val := by
      have := near _ mp
      simp only at this
      have := UnwindPad.usize_top
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    split at run
    · next lt =>
      have lt : offset.val < size.val := by rw [← cast]; exact lt
      obtain ⟨st',push,run⟩ := bound run
      cases ParFold.same run
      have is' : st'.val = st.val ++ [UScalar.cast .Usize offset] := by
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · cases ParFold.same push; simp
        · simp at push
      refine ⟨rfl,?_,fun s m => ?_,fun q m lt' => ?_⟩
      · obtain ⟨y,m,z⟩ := zero
        exact ⟨y,by simp only [is']; exact List.mem_append_left _ m,z⟩
      · simp only [is'] at m
        rcases List.mem_append.mp m with m | m
        · exact inside s m
        · rw [List.mem_singleton.mp m,cast]
          exact ⟨.inl lt,.inr ⟨_,mp,rfl⟩⟩
      · simp only [here] at m
        rcases List.mem_append.mp m with m | m
        · obtain ⟨y,my,e⟩ := every q m lt'
          exact ⟨y,by simp only [is']; exact List.mem_append_left _ my,e⟩
        · rw [List.mem_singleton.mp m]
          exact ⟨_,by simp only [is']; exact List.mem_append_right _ (List.mem_singleton.mpr rfl),cast⟩
    · next lt =>
      cases ParFold.same run
      refine ⟨rfl,zero,inside,fun q m lt' => ?_⟩
      simp only [here] at m
      rcases List.mem_append.mp m with m | m
      · exact every q m lt'
      · rw [List.mem_singleton.mp m] at lt'
        exact absurd (show (UScalar.cast .Usize offset : Std.Usize).val < size.val by rw [cast]; exact lt') lt

theorem empty_walk (b : ByteArray) (t : Table) (p : Nat) (C : Commons) (out : Array Record) : walk b t p p C out = .ok out := by
  unfold walk; simp

theorem zeros_none {b : ByteArray} {t : Table} {p stop : Nat} (room : stop ≤ b.size) (le : p ≤ stop) (zeros : ∀ i, p ≤ i → i < stop → Relr.Elf.bytes b i = 0)
    {rs : Array Record} (read : walk b t stop p [] #[] = .ok rs) : rs = #[] := by
  obtain ⟨l,q,D,run,is,inside,-⟩ := walk_run room le read
  cases run with
  | none => simpa using is
  | some sound _ _ rest =>
    have := rest.le
    have zero : ∀ n p', p ≤ p' → p'+n ≤ stop → number b p' n = 0 := by
      intro n
      induction n with
      | zero => intro p _ _; simp [number,Relr.Store.read,Relr.value]
      | succ n ih => intro p' low fit; rw [MachoLink.Tables.number_succ,zeros p' low (by omega),ih (p'+1) (by omega) (by omega)]
    have := zero 4 p (Nat.le_refl _) (by omega)
    omega

/-- Where the part after the `k`th start ends. -/
def stop (size : Nat) (l : List Std.Usize) (k : Nat) : Nat := l[k+1]?.elim size (·.val)

/-- What the reference reads in each part, one after the other, is what it reads in the whole section. -/
theorem whole {b : ByteArray} {t : Table} (room : t.offset+t.size ≤ b.size) : ∀ (l : List Std.Usize) (s : Std.Usize) (C : Commons) (out all : Array Record),
    (s :: l).Pairwise (fun a b => a.val ≤ b.val) → (∀ x ∈ s :: l, x.val ≤ t.size) →
    (∀ k (h : k < (s :: l).length), ∃ rs, walk b t (t.offset+stop t.size (s :: l) k) (t.offset+(s :: l)[k].val) [] #[] = .ok rs) →
    walk b t (t.offset+t.size) (t.offset+s.val) C out = .ok all →
    ∃ rss : List (Array Record), rss.length = l.length+1 ∧ all.toList = out.toList ++ rss.flatMap (·.toList) ∧
      ∀ k (h : k < (s :: l).length) (h' : k < rss.length), walk b t (t.offset+stop t.size (s :: l) k) (t.offset+(s :: l)[k].val) [] #[] = .ok rss[k] := by
  intro l
  induction l with
  | nil =>
    intro s C out all _ inside each_ read
    obtain ⟨rs,part⟩ := each_ 0 (by simp)
    have le := inside s (by simp)
    have part' : walk b t (t.offset+t.size) (t.offset+s.val) [] #[] = .ok rs := part
    obtain ⟨r,q,D,run,is,fit,rest⟩ := walk_run room (by omega) part'
    have longer := run.extend C
    rw [List.nil_append] at longer
    rw [longer.walk fit,MachoLink.Runtime.Frames.walk_end rest] at read
    cases read
    refine ⟨[rs],rfl,by simp [is],fun k h h' => ?_⟩
    obtain rfl : k = 0 := by simpa using h
    exact part
  | cons e l ih =>
    intro s C out all order inside each_ read
    obtain ⟨rs,part⟩ := each_ 0 (by simp)
    have le := (List.pairwise_cons.mp order).1 e (by simp)
    have top := inside e (by simp)
    have part' : walk b t (t.offset+e.val) (t.offset+s.val) [] #[] = .ok rs := part
    obtain ⟨r,q,D,run,is,fit,rest⟩ := walk_run (by omega) (by omega) part'
    have longer := run.extend C
    rw [List.nil_append] at longer
    rw [longer.walk (by omega)] at read
    have later : ∀ k (h : k < (e :: l).length), ∃ rs, walk b t (t.offset+stop t.size (e :: l) k) (t.offset+(e :: l)[k].val) [] #[] = .ok rs :=
      fun k h => each_ (k+1) (by simpa using h)
    rcases rest with rfl | ⟨four,zeros⟩
    · obtain ⟨rss,len,is',each'⟩ := ih e _ _ all (List.pairwise_cons.mp order).2 (fun x m => inside x (List.mem_cons_of_mem _ m)) later read
      refine ⟨rs :: rss,by simp [len],by rw [is']; simp [is],fun k h h' => ?_⟩
      cases k with
      | zero => exact part
      | succ k => exact each' k (by simpa using h) (by simpa using h')
    · -- The section ends here. No later part has a record.
      have zero : number b q 4 = 0 := by
        have : ∀ n p, q ≤ p → p+n ≤ q+4 → number b p n = 0 := by
          intro n
          induction n with
          | zero => intro p _ _; simp [number,Relr.Store.read,Relr.value]
          | succ n ih' => intro p low fit; rw [MachoLink.Tables.number_succ,zeros p low (by omega),ih' (p+1) (by omega) (by omega)]
        exact this 4 q (Nat.le_refl _) (Nat.le_refl _)
      rw [walk.eq_def] at read
      simp only [show q < t.offset+t.size by omega,show q+4 ≤ t.offset+t.size by omega,zero,ite_true,CoreLink.bind_ok,CoreLink.require_ok] at read
      obtain ⟨_,all_,x⟩ := read
      cases x
      have zeros : ∀ i, q ≤ i → i < t.offset+t.size → Relr.Elf.bytes b i = 0 := fun i low high => by
        have := List.all_eq_true.mp all_ (i-q) (List.mem_range.mpr (by omega))
        rw [show q+(i-q) = i by omega] at this
        rw [← MachoLink.Runtime.Frames.get_bytes,eq_of_beq this]; rfl
      refine ⟨rs :: List.replicate (l.length+1) #[],by simp,by simp [is],fun k h h' => ?_⟩
      cases k with
      | zero => exact part
      | succ k =>
        have hk : k < (e :: l).length := by simpa using h
        obtain ⟨rs',one⟩ := later k hk
        have tail := (List.pairwise_cons.mp order).2
        have from_ : e.val ≤ (e :: l)[k].val := by
          cases k with
          | zero => exact Nat.le_refl _
          | succ k => exact (List.pairwise_cons.mp tail).1 _ (List.getElem_mem _)
        have reach : (e :: l)[k].val ≤ stop t.size (e :: l) k ∧ stop t.size (e :: l) k ≤ t.size := by
          unfold stop
          by_cases more : k+1 < (e :: l).length
          · rw [List.getElem?_eq_getElem more]
            exact ⟨List.pairwise_iff_getElem.mp tail k (k+1) hk more (by omega),inside _ (List.mem_cons_of_mem _ (List.getElem_mem _))⟩
          · rw [List.getElem?_eq_none (by omega)]
            exact ⟨inside _ (List.mem_cons_of_mem _ (List.getElem_mem _)),Nat.le_refl _⟩
        have none_ := zeros_none (by omega) (by omega) (fun i low high => zeros i (by omega) (by omega)) one
        subst none_
        refine Eq.trans ?_ (one.trans ?_)
        · rfl
        · simp

theorem part_run {b : ByteArray} {t : Table} {bytes : Slice Std.U8} {sec : bald_macho_core.OutSec} (holds : Holds b t.offset bytes.val) (size : t.size = bytes.val.length)
    (loads : sec.addr.val = t.address) (few : t.size < 2^32) (fits : t.address+t.size ≤ 2^64) {starts : Slice Std.Usize} {k : Std.Usize} (hk : k.val < starts.val.length)
    (inside : starts.val[k.val].val < t.size ∨ starts.val[k.val].val = 0)
    (low : starts.val[k.val].val ≤ stop t.size starts.val k.val) (high : stop t.size starts.val k.val ≤ t.size) {rs : Array Record}
    (read : walk b t (t.offset+stop t.size starts.val k.val) (t.offset+starts.val[k.val].val) [] #[] = .ok rs) :
    ∃ v, part_frames bytes sec.addr starts k = ok v ∧ shown v.val = listed rs.toList := by
  have cap := starts.property
  have index : Slice.index_usize starts k = ok starts.val[k.val] := by simp [Slice.index_usize,hk]
  generalize starts.val[k.val] = s at *
  obtain ⟨k',plus,wrap,ks⟩ := Straight.plusSize k 1#usize (by change _+1 ≤ _; omega)
  have ks : k'.val = k.val+1 := ks
  obtain ⟨e,copied,es⟩ : ∃ e : Std.Usize, (do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) starts k'
      let o ← core.option.Option.copied core.marker.CopyUsize o
      lift (core.option.Option.unwrap_or o (Slice.len bytes))) = ok e ∧ e.val = stop t.size starts.val k.val := by
    unfold stop
    by_cases more : k'.val < starts.val.length
    · refine ⟨starts.val[k'.val],?_,by rw [← ks,List.getElem?_eq_getElem more]; rfl⟩
      simp [core.slice.Slice.get,core.slice.index.Usize.get,more,core.option.Option.copied,core.option.Option.unwrap_or,lift]
    · refine ⟨Slice.len bytes,?_,by rw [← ks,List.getElem?_eq_none (by omega)]; simp [size]⟩
      simp [core.slice.Slice.get,core.slice.index.Usize.get,more,core.option.Option.copied,core.option.Option.unwrap_or,lift]
  rw [← es] at low high read
  obtain ⟨d,cut,ds⟩ := Stub.middle bytes s e low (by omega)
  have len : d.val.length = e.val-s.val := by rw [ds]; simp; omega
  have cast : (UScalar.cast .U64 s : Std.U64).val = s.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U64_numBits_eq]; omega)
  obtain ⟨base,add,wadd,bases⟩ := Straight.plus64 sec.addr (UScalar.cast .U64 s) (by rw [cast]; have := sec.addr.hBounds; scalar_tac)
  have part := holds.part s.val (e.val-s.val) (by omega)
  rw [← ds] at part
  obtain ⟨v,run,vs⟩ := frames_read (from_ := s) (base := base) part (by rw [bases,cast,loads]) (by omega)
    (by rw [len,show t.offset+s.val+(e.val-s.val) = t.offset+e.val by omega]; exact read)
  refine ⟨v,?_,vs⟩
  unfold part_frames
  rw [index]
  simp only [step_eq,bind_ok,plus,wrap,lift]
  obtain ⟨o,g1,copied⟩ := bound copied
  obtain ⟨o',g2,copied⟩ := bound copied
  rw [g1]; simp only [bind_ok]
  rw [g2]; simp only [bind_ok]
  rw [ParFold.same copied]
  simp only [core.slice.index.Slice.index,cut,add,wadd,bind_ok,run]

theorem vec_list {T : Type} : ∀ (l : List T) (v : alloc.vec.into_iter.IntoIter T) (acc : List T), alloc.vec.Vec.val v = l →
    alloc.vec.FromIteratorVec.iterToList (core.iter.traits.iterator.IteratorVecIntoIter T) v acc = ok (acc.reverse ++ l) := by
  intro l
  induction l with
  | nil =>
    intro v acc is
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
    have : alloc.vec.into_iter.IteratorIntoIter.next v = ok (none,v) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · next h => rw [is] at h; cases h
    simp [this]
  | cons x l ih =>
    intro v acc is
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
    obtain ⟨w,next,ws⟩ : ∃ w : alloc.vec.into_iter.IntoIter T, alloc.vec.into_iter.IteratorIntoIter.next v = ok (some x,w) ∧ alloc.vec.Vec.val w = l := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · next h => rw [is] at h; cases h
      · next h =>
        rw [is] at h
        cases h
        exact ⟨_,rfl,by simp⟩
    simp only [next,bind_ok,bind_tc_ok,uncurry]
    rw [ih w (x :: acc) ws]
    simp

/-- **What Bald knows of `__eh_frame`.** Each record is one that the reference reads, and there is one for each address with a function. -/
structure Knows (all : List Record) (v : List Fde) : Prop where
  from_ : ∀ x ∈ v, ∃ r ∈ all, ∃ f, r.frame = some f ∧ x.address.val = f.start ∧ x.offset.val = r.offset ∧ x.length.val = f.stop-f.start
  order : v.Pairwise fun f g => f.address.val < g.address.val
  all : ∀ r ∈ all, ∀ f, r.frame = some f → ∃ x ∈ v, x.address.val = f.start

theorem frames_run {par : bald_par.Par} {b : ByteArray} {t : Table} {bytes : Slice Std.U8} {sec : bald_macho_core.OutSec} (holds : Holds b t.offset bytes.val)
    (size : t.size = bytes.val.length) (loads : sec.addr.val = t.address) (few : t.size < 2^32) (fits : t.address+t.size ≤ 2^64)
    (near : ∀ p ∈ sec.parts.val, p.2.val ≤ Std.Usize.max) (apart : Apart b t sec) {all : List Record}
    (read : MachoLink.Runtime.Frames.read b t = .ok all) {v : alloc.vec.Vec Fde} (h : frames par bytes sec = ok v) : Knows all v.val := by
  have room := holds.room
  unfold frames at h
  obtain ⟨starts,cut,h⟩ := bound h
  obtain ⟨⟨z,mz,zero⟩,order,inside,every⟩ := starts_run near cut
  have len : (Slice.len bytes).val = t.size := by rw [size]; simp
  obtain ⟨range,h1,h⟩ := bound h
  cases ParFold.same h1
  obtain ⟨fmi,h1,h⟩ := bound h
  cases ParFold.same h1
  obtain ⟨list,collected,h⟩ := bound h
  obtain ⟨⟨s,back⟩,h1,h⟩ := bound h
  cases ParFold.same h1
  obtain ⟨s1,sorted,h⟩ := bound h
  obtain ⟨⟨s2,back2⟩,h1,h⟩ := bound h
  cases ParFold.same h1
  obtain ⟨⟨kept,s3⟩,one,last⟩ := bound h
  obtain ⟨s1',sorted',perm,rises⟩ := ParLaws.unstable_ok (s := list.slice) (ParLaws.order_nat (fun a : Fde => a.address.val)
    (cmp := bald_par.sort.keyed core.cmp.OrdU64 frames.closure_1.Insts.CoreOpsFunctionFnTupleShared3FdeU64 ())
    fun a _ b _ => by
      change Std.bind (ok a.address) (fun x => Std.bind (ok b.address) fun y => core.cmp.OrdU64.cmp x y) = _
      simp only [bind_ok])
  obtain rfl := ParFold.same (sorted'.symm.trans sorted)
  have rises : s1'.val.Pairwise fun f g => f.address.val ≤ g.address.val := rises.imp fun h => by simpa using h
  have ones := one_run rises one
  have outs : v.val = s3.val.take kept.val := by
    obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.truncate_spec ⟨s3⟩ kept)
    obtain rfl := ParFold.same (run.symm.trans last)
    exact is
  rw [← outs] at ones
  -- Each part by itself is what Bald reads.
  obtain ⟨s0,l,shape⟩ : ∃ s0 l, starts.val = s0 :: l := by
    cases e : starts.val with
    | nil => rw [e] at mz; simp at mz
    | cons a l => exact ⟨a,l,rfl⟩
  have first : s0.val = 0 := by
    rw [shape] at mz order
    rcases List.mem_cons.mp mz with rfl | m
    · exact zero
    · have := (List.pairwise_cons.mp order).1 z m; omega
  have small : ∀ x ∈ starts.val, x.val ≤ t.size := fun x m => by have := (inside x m).1; omega
  have reach : ∀ k (h : k < starts.val.length), starts.val[k].val ≤ stop t.size starts.val k ∧ stop t.size starts.val k ≤ t.size := fun k h => by
    unfold stop
    by_cases more : k+1 < starts.val.length
    · rw [List.getElem?_eq_getElem more]
      exact ⟨List.pairwise_iff_getElem.mp order k (k+1) h more (by omega),small _ (List.getElem_mem _)⟩
    · rw [List.getElem?_eq_none (by omega)]
      exact ⟨small _ (List.getElem_mem _),Nat.le_refl _⟩
  have parts : ∀ k (h : k < starts.val.length), ∃ rs, walk b t (t.offset+stop t.size starts.val k) (t.offset+starts.val[k].val) [] #[] = .ok rs := fun k h => by
    obtain ⟨low,high⟩ := reach k h
    rcases Nat.eq_or_lt_of_le low with e | lt
    · rw [← e]; exact ⟨_,empty_walk _ _ _ _ _⟩
    refine apart _ _ lt high (inside _ (List.getElem_mem _)).2 ?_ fun c from_ => ?_
    · unfold stop
      by_cases more : k+1 < starts.val.length
      · rw [List.getElem?_eq_getElem more]; exact .inr (inside _ (List.getElem_mem _)).2
      · rw [List.getElem?_eq_none (by omega)]; exact .inl rfl
    · by_cases big : t.size ≤ c
      · exact .inr (by omega)
      obtain ⟨x,mx,rfl⟩ := every c (by omega) from_
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mx
      by_cases before : j ≤ k
      · rcases Nat.eq_or_lt_of_le before with rfl | lt
        · exact .inl (Nat.le_refl _)
        · exact .inl (List.pairwise_iff_getElem.mp order j k hj h lt)
      · refine .inr ?_
        unfold stop
        rw [List.getElem?_eq_getElem (by omega : k+1 < starts.val.length)]
        rcases Nat.eq_or_lt_of_le (by omega : k+1 ≤ j) with rfl | lt
        · exact Nat.le_refl _
        · exact List.pairwise_iff_getElem.mp order (k+1) j (by omega) hj lt
  unfold MachoLink.Runtime.Frames.read at read
  cases array : walk b t (t.offset+t.size) t.offset [] #[] with
  | error e => rw [array] at read; cases read
  | ok all_ =>
  rw [array] at read; cases read
  rw [shape] at parts order small
  obtain ⟨rss,count,joined,each_⟩ := whole (by omega) l s0 [] #[] all_ order small parts (by rw [first]; exact array)
  rw [← shape] at each_ order small
  simp only [List.nil_append] at joined
  -- Their records come one after the other.
  have shows : shown list.val = listed all_.toList := by
    obtain ⟨items,drive,collected⟩ := bound collected
    obtain ⟨yss,flat,lists⟩ := ParFold.flat_items (ParLaws.gives_numbers par _) drive
    have list_is : list.val = items.all := by
      have collected : bald_par.vec items.all = ok list := collected
      unfold bald_par.vec at collected
      split at collected
      · cases ParFold.same collected; simp
      · simp at collected
    obtain ⟨lens,pairs⟩ := List.forall₂_iff_get.mp lists
    have number : (rayon.range.IterUsize.items ⟨0#usize,alloc.vec.Vec.len starts⟩).length = starts.val.length := by
      simp [rayon.range.IterUsize.items]
    have same : yss.map shown = rss.map (fun r => listed r.toList) := by
      apply List.ext_getElem
      · simp only [List.length_map]; rw [← lens,number,count,shape]; rfl
      · intro k h1 h2
        simp only [List.length_map] at h1 h2
        have hk : k < starts.val.length := by omega
        obtain ⟨vec,it,call,into,items_⟩ := pairs k (by omega) h1
        simp only [List.get_eq_getElem] at call items_
        have at_ : ((rayon.range.IterUsize.items ⟨0#usize,alloc.vec.Vec.len starts⟩)[k]'(by omega)).val = k := by
          simp [rayon.range.IterUsize.items]
        generalize (rayon.range.IterUsize.items ⟨0#usize,alloc.vec.Vec.len starts⟩)[k]'(by omega) = n at *
        subst at_
        have call : part_frames bytes sec.addr starts.deref n = ok vec := call
        have view : starts.deref.val = starts.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
        obtain ⟨w,run,is⟩ := part_run holds size loads few fits (starts := starts.deref) (k := n) (by rw [view]; exact hk)
          (by simp only [view]; have := (inside _ (List.getElem_mem hk)).1; rw [← len]; exact this) (by simp only [view]; exact (reach _ hk).1)
          (by simp only [view]; exact (reach _ hk).2) (by simp only [view]; exact each_ _ hk h2)
        obtain rfl := ParFold.same (run.symm.trans call)
        cases ParFold.same into
        have := (vec_list _ _ [] rfl).symm.trans items_
        simp only [List.getElem_map]
        rw [← ParFold.same this]
        exact is
    have flat_shown : ∀ l : List (List Fde), shown l.flatten = (l.map shown).flatten := fun l => by
      induction l with
      | nil => rfl
      | cons r l ih => simp only [List.flatten_cons,List.map_cons,← ih]; simp [shown]
    have flat_listed : ∀ l : List (Array Record), listed (l.flatMap (·.toList)) = (l.map fun r => listed r.toList).flatten := fun l => by
      induction l with
      | nil => rfl
      | cons r l ih => simp only [List.flatMap_cons,List.map_cons,List.flatten_cons,← ih]; simp [listed]
    rw [list_is,flat,flat_shown,same,joined,flat_listed]
  refine ⟨fun x mem => ?_,ones.order,fun r mem f is => ?_⟩
  · obtain ⟨j,hj,-,rfl⟩ := ones.from_ x mem
    have mem : s1'.val[j] ∈ list.val := perm.mem_iff.mp (List.getElem_mem _)
    have : (s1'.val[j].address.val,s1'.val[j].offset.val,s1'.val[j].length.val) ∈ listed all_.toList := by rw [← shows]; exact List.mem_map_of_mem mem
    unfold listed at this
    obtain ⟨r,mr,is⟩ := List.mem_filterMap.mp this
    obtain ⟨f,frame,is⟩ := Option.map_eq_some_iff.mp is
    simp only [Prod.mk.injEq] at is
    exact ⟨r,mr,f,frame,is.1.symm,is.2.1.symm,is.2.2.symm⟩
  · have : (f.start,r.offset,f.stop-f.start) ∈ shown list.val := by
      rw [shows]; exact List.mem_filterMap.mpr ⟨r,mem,by rw [is]; rfl⟩
    obtain ⟨y,my,is⟩ := List.mem_map.mp this
    obtain ⟨j,hj,at_⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr my)
    obtain ⟨x,mx,same⟩ := ones.all j hj hj
    simp only [Prod.mk.injEq] at is
    exact ⟨x,mx,by rw [same,at_]; exact is.1⟩

#print axioms frames_run
end UnwindListed
