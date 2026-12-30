import PeQueueNear
import PeRounds

/-! A round that only looks at the fallbacks near those that were set last, and that it sets what a round over all sets (`Rounds::visit_changed`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
namespace PeRoundsRust
open PeQueueRust (bind_ok same)
open PeRounds (Near fires pass)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem residual_err {α : Type} {e : core.result.Result Never anyhow.Error} {r : core.result.Result α anyhow.Error} {u : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) e = ok r) (is : r = .Ok u) :
    False := by
  subst is
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  cases e with
  | Ok x => exact nomatch x
  | Err e => obtain ⟨_,_,h⟩ := bind_ok.mp h; cases same h

abbrev Added := std.collections.hash.set.HashSet Std.Usize

theorem added_ok {s t : Added} {x : Std.Usize} {b : Bool} (h : std.collections.hash.set.HashSet.insert core.cmp.EqUsize s x = ok (b,t)) :
    b = !decide (x ∈ s.keys) ∧ ∀ y, y ∈ t.keys ↔ y = x ∨ y ∈ s.keys := by
  rw [std.collections.hash.set.HashSet.insert.spec _ _ _ fun y => rfl] at h
  cases same h
  refine ⟨by simp,fun y => ?_⟩
  by_cases e : x ∈ s.keys
  · simp only [e,ite_true]
    constructor
    · exact .inr
    · rintro (rfl | m)
      · exact e
      · exact m
  · simp [e]

/-- A fallback has the name. -/
def Has (p : Nat × Nat) (n : Nat) : Prop := p.1 = n ∨ p.2 = n

theorem near_has {p q : Nat × Nat} : Near q p ↔ Has p q.1 ∨ Has p q.2 := by unfold Near Has; constructor <;> omega

/-- The places in `on` of the names in `added` wait. -/
def Covers (l : List (Nat × Nat)) (added : Added) (w : Waiting) (on : Nat → Prop) : Prop :=
  ∀ n ∈ added.keys, ∀ k p, l[k]? = some p → Has p n.val → on k → k ∈ nums w

theorem reads_two {N : Std.Usize} : ForLoops.Reads (core.array.iter.IntoIter.next (T := Std.Usize) (N := N)) (fun it => it.remaining) fun _ x => x := by
  intro it o it' h
  unfold core.array.iter.IntoIter.next at h
  split at h
  · rename_i none_; cases same h; exact none_
  · rename_i a l some_; cases same h; exact some_

/-- Both names of a fallback of the last round. -/
theorem two_before {l : List (Nat × Nat)} {t : Slice (Std.Usize × Std.Usize)} (table : Table l t.val) {w w' : Waiting} {added added' : Added} {a b set : Std.Usize}
    (h : bald_pe_extract_fresh.rounds.before_loop0_loop0 ⟨[a,b]⟩ t w added set = ok (w',added')) (sorted : (nums w).Pairwise (· < ·)) (cov : Covers l added w (· < set.val)) :
    (nums w').Pairwise (· < ·) ∧ Covers l added' w' (· < set.val) ∧ a ∈ added'.keys ∧ b ∈ added'.keys ∧ ∀ k ∈ nums w, k ∈ nums w' := by
  unfold bald_pe_extract_fresh.rounds.before_loop0_loop0 at h
  have := ForLoops.over (rem := fun it : core.array.iter.IntoIter Std.Usize 2#usize => it.remaining)
    (inv := fun seen x => (nums x.1).Pairwise (· < ·) ∧ Covers l x.2 x.1 (· < set.val) ∧ (∀ k ∈ nums w, k ∈ nums x.1) ∧ ∀ n ∈ seen, n ∈ x.2.keys)
    (post := fun x => (nums x.1).Pairwise (· < ·) ∧ Covers l x.2 x.1 (· < set.val) ∧ (∀ k ∈ nums w, k ∈ nums x.1) ∧ ∀ n ∈ [a,b], n ∈ x.2.keys) h ⟨sorted,cov,fun _ m => m,by simp⟩ ?_
  · obtain ⟨x,y,u,z⟩ := this
    exact ⟨x,y,z a (by simp),z b (by simp),u⟩
  rintro seen jt ⟨u,ad⟩ r cut ⟨so,cov,keep0,all⟩ run
  unfold bald_pe_extract_fresh.rounds.before_loop0_loop0.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := reads_two _ _ _ next
  cases o with
  | none => cases same run; exact ⟨next,fun x => x⟩
  | some n =>
    dsimp only at so cov all keep0
    obtain ⟨⟨new,ad'⟩,ins,run⟩ := bind_ok.mp run
    obtain ⟨new_,mem⟩ := added_ok ins
    change (if new = true then _ else _) = ok r at run
    split at run
    · obtain ⟨i,cutp,run⟩ := bind_ok.mp run
      obtain ⟨s1,tail,run⟩ := bind_ok.mp run
      have tail : s1.val = t.val.drop i.val := by
        simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at tail
        split at tail
        · cases same tail; simp [Slice.drop]
        · simp at tail
      obtain ⟨_,c,run⟩ := bind_ok.mp run
      cases same c
      obtain ⟨u',ran,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨so',keep,got⟩ := earlier_ok table cutp tail ran so
      refine ⟨n,next,so',fun m mm k p at_ has lt => ?_,fun k m => keep k (keep0 k m),fun m mm => ?_⟩
      · rcases (mem m).mp mm with rfl | mm
        · exact got k p at_ has lt
        · exact keep k (cov m mm k p at_ has lt)
      · rcases List.mem_append.mp mm with mm | mm
        · exact (mem m).mpr (.inr (all m mm))
        · simp only [List.mem_singleton] at mm; exact (mem m).mpr (.inl mm)
    · rename_i old
      cases same run
      have old : n ∈ ad.keys := by rw [new_] at old; simpa using old
      refine ⟨n,next,so,fun m mm k p at_ has lt => ?_,keep0,fun m mm => ?_⟩
      · rcases (mem m).mp mm with rfl | mm
        · exact cov m old k p at_ has lt
        · exact cov m mm k p at_ has lt
      · rcases List.mem_append.mp mm with mm | mm
        · exact (mem m).mpr (.inr (all m mm))
        · simp only [List.mem_singleton] at mm; exact (mem m).mpr (.inl mm)

/-- Both names of a fallback that this round sets. -/
theorem two_later {l : List (Nat × Nat)} {t : alloc.vec.Vec (Std.Usize × Std.Usize)} (table : Table l t.val) {w w' : Waiting} {added added' : Added} {a b at_ : Std.Usize}
    (h : bald_pe_extract_fresh.rounds.Rounds.visit_changed_loop0_loop0 ⟨[a,b]⟩ t w added at_ = ok (w',added')) (sorted : (nums w).Pairwise (· < ·)) (cov : Covers l added w (at_.val < ·)) :
    (nums w').Pairwise (· < ·) ∧ Covers l added' w' (at_.val < ·) ∧ a ∈ added'.keys ∧ b ∈ added'.keys ∧ (∀ k ∈ nums w', k ∈ nums w ∨ at_.val < k) ∧ (∀ k ∈ nums w, k ∈ nums w') ∧ ∀ n ∈ added.keys, n ∈ added'.keys := by
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_changed_loop0_loop0 at h
  have := ForLoops.over (rem := fun it : core.array.iter.IntoIter Std.Usize 2#usize => it.remaining)
    (inv := fun seen x => (nums x.1).Pairwise (· < ·) ∧ Covers l x.2 x.1 (at_.val < ·) ∧ (∀ k ∈ nums x.1, k ∈ nums w ∨ at_.val < k) ∧ (∀ k ∈ nums w, k ∈ nums x.1) ∧ (∀ n ∈ added.keys, n ∈ x.2.keys) ∧ ∀ n ∈ seen, n ∈ x.2.keys)
    (post := fun x => (nums x.1).Pairwise (· < ·) ∧ Covers l x.2 x.1 (at_.val < ·) ∧ (∀ k ∈ nums x.1, k ∈ nums w ∨ at_.val < k) ∧ (∀ k ∈ nums w, k ∈ nums x.1) ∧ (∀ n ∈ added.keys, n ∈ x.2.keys) ∧ ∀ n ∈ [a,b], n ∈ x.2.keys)
    h ⟨sorted,cov,fun _ m => .inl m,fun _ m => m,fun _ m => m,by simp⟩ ?_
  · obtain ⟨x,y,u,v,g,z⟩ := this
    exact ⟨x,y,z a (by simp),z b (by simp),u,v,g⟩
  rintro seen jt ⟨u,ad⟩ r cut ⟨so,cov,from_,keep0,grew,all⟩ run
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_changed_loop0_loop0.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := reads_two _ _ _ next
  cases o with
  | none => cases same run; exact ⟨next,fun x => x⟩
  | some n =>
    dsimp only at so cov all from_ keep0 grew
    obtain ⟨⟨new,ad'⟩,ins,run⟩ := bind_ok.mp run
    obtain ⟨new_,mem⟩ := added_ok ins
    change (if new = true then _ else _) = ok r at run
    split at run
    · obtain ⟨u',ran,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨so',back,keep,got⟩ := later_ok (t := t.deref) (by simpa [alloc.vec.Vec.deref] using table) ran so
      refine ⟨n,next,so',fun m mm k p at_ has lt => ?_,fun k m => (back k m).elim (from_ k) .inr,fun k m => keep k (keep0 k m),fun m mm => (mem m).mpr (.inr (grew m mm)),fun m mm => ?_⟩
      · rcases (mem m).mp mm with rfl | mm
        · exact got k p at_ has lt
        · exact keep k (cov m mm k p at_ has lt)
      · rcases List.mem_append.mp mm with mm | mm
        · exact (mem m).mpr (.inr (all m mm))
        · simp only [List.mem_singleton] at mm; exact (mem m).mpr (.inl mm)
    · rename_i old
      cases same run
      have old : n ∈ ad.keys := by rw [new_] at old; simpa using old
      refine ⟨n,next,so,fun m mm k p at_ has lt => ?_,from_,keep0,fun m mm => (mem m).mpr (.inr (grew m mm)),fun m mm => ?_⟩
      · rcases (mem m).mp mm with rfl | mm
        · exact cov m old k p at_ has lt
        · exact cov m mm k p at_ has lt
      · rcases List.mem_append.mp mm with mm | mm
        · exact (mem m).mpr (.inr (all m mm))
        · simp only [List.mem_singleton] at mm; exact (mem m).mpr (.inl mm)

/-- **`before`** -/
theorem before_ok {l : Slice Alternate} {t : Slice (Std.Usize × Std.Usize)} (table : Table (plain l.val) t.val) {last : Slice Std.Usize} {w : Waiting}
    (h : bald_pe_extract_fresh.rounds.before l t last = ok w) (up : (last.val.map (·.val)).Pairwise (· < ·)) :
    (nums w).Pairwise (· < ·) ∧ ∀ j ∈ last.val.map (·.val), ∀ k p q, k < j → (plain l.val)[k]? = some p → (plain l.val)[j]? = some q → Near q p → k ∈ nums w := by
  unfold bald_pe_extract_fresh.rounds.before at h
  obtain ⟨w0,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨a0,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨_,c,h⟩ := bind_ok.mp h
  cases same c
  unfold bald_pe_extract_fresh.rounds.before_loop0 at h
  let Done : Nat → Waiting → Prop := fun j w => ∀ k p q, k < j → (plain l.val)[k]? = some p → (plain l.val)[j]? = some q → Near q p → k ∈ nums w
  refine PartialLoop.returns (fun x => x.1.iter.i = 0 ∧ ∃ done_, last.val = x.1.iter.slice.val ++ done_ ∧ (nums x.2.1).Pairwise (· < ·) ∧
      (∀ j ∈ x.1.iter.slice.val, Covers (plain l.val) x.2.2 x.2.1 (· < j.val)) ∧ ∀ j ∈ done_, Done j.val x.2.1)
    (fun w => (nums w).Pairwise (· < ·) ∧ ∀ j ∈ last.val.map (·.val), Done j w) ?_ ?_ h
  rotate_left
  · exact ⟨rfl,[],by simp,by simp [nums],fun j _ n m => by simp at m,by simp⟩
  rintro ⟨⟨⟨s1,i1⟩⟩,u,ad⟩ r ⟨zero,done_,cut,so,cov,all⟩ run
  dsimp only at zero cut so cov all
  subst zero
  unfold bald_pe_extract_fresh.rounds.before_loop0.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at next
  obtain ⟨⟨o1,it1⟩,back,next⟩ := bind_ok.mp next
  cases same next
  replace back : core.slice.iter.IteratorSliceIter.next_back ⟨s1,0⟩ = ok (o,it1) := back
  by_cases more : 0 < s1.val.length
  · obtain ⟨⟨o2,it2⟩,run2,o_,s_,i_⟩ := Straight.result (core.slice.iter.IteratorSliceIter.next_back.spec ⟨s1,0⟩ more)
    rw [run2] at back
    cases same back
    have cut1 : s1.val = s1.val.dropLast ++ [s1.val.getLast (List.ne_nil_of_length_pos more)] := (List.dropLast_append_getLast _).symm
    rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos more)] at o_
    subst o_
    generalize s1.val.getLast (List.ne_nil_of_length_pos more) = set at cut1 run
    rw [← List.dropLast_eq_take] at s_
    obtain ⟨⟨key,a,b⟩,look,run⟩ := bind_ok.mp run
    have look := PeQueueRust.index_slice look
    obtain ⟨_,c,run⟩ := bind_ok.mp run
    cases same c
    obtain ⟨⟨u',ad'⟩,ran,run⟩ := bind_ok.mp run
    cases same run
    have mine : set ∈ s1.val := by rw [cut1]; simp
    obtain ⟨so',cov',ma,mb,keep⟩ := two_before table ran so (cov set mine)
    have less : ∀ j ∈ s1.val.dropLast, j.val < set.val := by
      intro j m
      rw [cut,cut1,List.map_append,List.map_append] at up
      exact (List.pairwise_append.mp (List.pairwise_append.mp up).1).2.2 _ (List.mem_map_of_mem m) _ (by simp)
    refine ⟨i_,set::done_,by rw [cut,s_]; conv => lhs; rw [cut1]
                             simp,so',fun j m n mn k p at_ has lt => ?_,fun j m => ?_⟩
    · rw [s_] at m
      exact cov' n mn k p at_ has (Nat.lt_trans lt (less j m))
    · rcases List.mem_cons.mp m with rfl | m
      · intro k p q lt pk qj near
        have q_ : q = (a.val,b.val) := by
          unfold plain at qj
          rw [List.getElem?_map,look] at qj
          simpa using qj.symm
        subst q_
        rcases near_has.mp near with h | h
        · exact cov' a ma k p pk h lt
        · exact cov' b mb k p pk h lt
      · intro k p q lt pk qj near
        exact keep k (all j m k p q lt pk qj near)
  · have nil : s1.val = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [core.slice.iter.IteratorSliceIter.next_back,nil,List.length_nil,Nat.lt_irrefl,_root_.dite_false] at back
    cases same back
    cases same run
    refine ⟨so,fun j m => ?_⟩
    rw [cut,nil,List.nil_append] at m
    obtain ⟨j',m2,rfl⟩ := List.mem_map.mp m
    exact all j' m2

/-! ## The rounds -/

section
variable {S : Type} {cond : S → Nat × Nat → Bool} {act : S → Nat × Nat → S} {C : Type} {set : core.ops.function.FnMut C (Std.Usize × Std.Usize) (core.result.Result Bool anyhow.Error)}

/-- `P` says what holds after the fallbacks seen, where the state was `s` at first and a fallback is set where `cond` holds. -/
structure Says (cond : S → Nat × Nat → Bool) (act : S → Nat × Nat → S) (set : core.ops.function.FnMut C (Std.Usize × Std.Usize) (core.result.Result Bool anyhow.Error)) (s : S)
    (P : List (Nat × Nat) → Bool → C → Prop) : Prop where
  step : ∀ {seen f c c' v} {a b : Std.Usize}, P seen f c → set.call_mut c (a,b) = ok (.Ok v,c') →
    P (seen ++ [(a.val,b.val)]) (f || v) c' ∧ v = cond (pass cond act s seen) (a.val,b.val)
  skip : ∀ {seen f c p}, P seen f c → cond (pass cond act s seen) p = false → P (seen ++ [p]) f c

theorem Says.skips {s : S} {P : List (Nat × Nat) → Bool → C → Prop} (tells : Says cond act set s P) {l : List (Nat × Nat)} {f c} {a : Nat} (h : P (l.take a) f c) :
    ∀ {b : Nat}, a ≤ b → b ≤ l.length → (∀ k, a ≤ k → k < b → ¬fires cond act s l k) → P (l.take b) f c := by
  intro b le
  induction b, le using Nat.le_induction with
  | base => exact fun _ _ => h
  | succ b le ih =>
    intro lt none_
    have lt : b < l.length := lt
    rw [List.take_succ_eq_append_getElem lt]
    refine tells.skip (ih (by omega) fun k x y => none_ k x (by omega)) ?_
    by_contra on
    exact none_ b le (Nat.lt_succ_self _) ⟨l[b],List.getElem?_eq_getElem lt,by simpa using on⟩

/-- What the loop knows: everything before `pos` is as after a full round, and whatever this round can still set waits. -/
structure Inside (cond : S → Nat × Nat → Bool) (act : S → Nat × Nat → S) (s : S) (l : List (Nat × Nat)) (last : List Nat) (P : List (Nat × Nat) → Bool → C → Prop)
    (pos : Nat) (w : Waiting) (done_ : alloc.vec.Vec Std.Usize) (c : C) (added : Added) : Prop where
  within : pos ≤ l.length
  holds : P (l.take pos) (!done_.val.isEmpty) c
  sorted : (nums w).Pairwise (· < ·)
  ahead : ∀ k ∈ nums w, pos ≤ k
  old : ∀ j ∈ last, ∀ k p q, pos ≤ k → k < j → l[k]? = some p → l[j]? = some q → Near q p → k ∈ nums w
  new : Covers l added w (pos ≤ ·)
  set : ∀ j, fires cond act s l j → j < pos → j ∈ done_.val.map (·.val) ∧ ∀ q, l[j]? = some q → (∃ n ∈ added.keys, n.val = q.1) ∧ ∃ n ∈ added.keys, n.val = q.2
  up : (done_.val.map (·.val)).Pairwise (· < ·) ∧ ∀ j ∈ done_.val.map (·.val), j < pos

theorem Inside.quiet {Ok : S → Prop} (loc : PeRounds.Local cond act Ok) {s : S} (good : Ok s) {l : List (Nat × Nat)} {last : List Nat} (fresh : PeRounds.Fresh cond s l last)
    {P : List (Nat × Nat) → Bool → C → Prop} {pos : Nat} {w : Waiting} {done_ c added} (h : Inside cond act s l last P pos w done_ c added) {b : Nat} (none_ : ∀ k, pos ≤ k → k < b → k ∉ nums w) :
    ∀ k, pos ≤ k → k < b → ¬fires cond act s l k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro le lt on
    rcases PeRounds.fires_near loc good fresh on with ⟨j,m,kj,p,q,pk,qj,near⟩ | ⟨j,jk,f,p,q,pk,qj,near⟩
    · exact none_ k le lt (h.old j m k p q le kj pk qj near)
    · by_cases before : j < pos
      · obtain ⟨_,both⟩ := h.set j f before
        obtain ⟨⟨n,nm,n_⟩,m,mm,m_⟩ := both q qj
        rcases near_has.mp near with x | x
        · exact none_ k le lt (h.new n nm k p pk (n_ ▸ x) le)
        · exact none_ k le lt (h.new m mm k p pk (m_ ▸ x) le)
      · exact ih j jk (by omega) (by omega) f

/-- **`Rounds::visit_changed`** does what a round over all fallbacks does. -/
theorem visit_changed_ok (wide : System.Platform.numBits = 64) {Ok : S → Prop} (loc : PeRounds.Local cond act Ok) {s : S} (good : Ok s)
    {rounds rounds' : bald_pe_extract_fresh.rounds.Rounds} {c0 c : C} {v} {P : List (Nat × Nat) → Bool → C → Prop} (tells : Says cond act set s P) (start : P [] false c0)
    (h : bald_pe_extract_fresh.rounds.Rounds.visit_changed set rounds c0 = ok (.Ok v,rounds',c))
    (table : rounds.by_name.val ≠ [] → Table (plain rounds.declared.val) rounds.by_name.val) (up : (rounds.set.val.map (·.val)).Pairwise (· < ·))
    (fresh : PeRounds.Fresh cond s (plain rounds.declared.val) (rounds.set.val.map (·.val))) :
    rounds'.declared = rounds.declared ∧ rounds'.quiet = rounds.quiet ∧ P (plain rounds.declared.val) v c ∧ Table (plain rounds.declared.val) rounds'.by_name.val ∧
      (rounds'.set.val.map (·.val)).Pairwise (· < ·) ∧ ∀ k, fires cond act s (plain rounds.declared.val) k → k ∈ rounds'.set.val.map (·.val) := by
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_changed at h
  obtain ⟨⟨last,emptied⟩,took,h⟩ := bind_ok.mp h
  have took : last = rounds.set ∧ emptied.val = [] := by
    unfold core.mem.take at took
    obtain ⟨_,d,took⟩ := bind_ok.mp took
    cases same took
    exact ⟨rfl,by cases same d; rfl⟩
  obtain ⟨rfl,nil⟩ := took
  obtain ⟨b,none_,h⟩ := bind_ok.mp h
  obtain ⟨t,made,h⟩ := bind_ok.mp h
  have table : Table (plain rounds.declared.val) t.val := by
    split at made
    · simpa [alloc.vec.Vec.deref] using by_name_ok wide made
    · rename_i no
      cases same made
      refine table fun e => no ?_
      unfold alloc.vec.Vec.is_empty at none_
      rw [← same none_]; simp [e]
  obtain ⟨w,found,h⟩ := bind_ok.mp h
  obtain ⟨sorted,old⟩ := before_ok (l := rounds.declared.deref) (t := t.deref) (last := rounds.set.deref) (by simpa [alloc.vec.Vec.deref] using table) found (by simpa [alloc.vec.Vec.deref] using up)
  obtain ⟨ad,c1,h⟩ := bind_ok.mp h
  have ad_ : ad.keys = [] := by rw [← same c1]
  obtain ⟨⟨r1,set1,c2⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  have deref_ : ∀ {T : Type} (v : alloc.vec.Vec T), v.deref.val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  rw [deref_,deref_] at old
  generalize hl : plain rounds.declared.val = l at *
  generalize hlast : rounds.set.val.map (·.val) = last at *
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_changed_loop0 at ran
  suffices ∀ v', core.result.Result.Ok v = core.result.Result.Ok (E := anyhow.Error) v' → P l v' c ∧ (set1.val.map (·.val)).Pairwise (· < ·) ∧ ∀ k, fires cond act s l k → k ∈ set1.val.map (·.val) by
    obtain ⟨x,y,z⟩ := this v rfl
    exact ⟨rfl,rfl,x,table,y,z⟩
  refine PartialLoop.returns (fun x => ∃ pos, Inside cond act s l last P pos x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => ∀ v, x.1 = .Ok v → P l v x.2.2 ∧ (x.2.1.val.map (·.val)).Pairwise (· < ·) ∧ ∀ k, fires cond act s l k → k ∈ x.2.1.val.map (·.val)) ?_ ?_ ran
  rotate_left
  · refine ⟨0,Nat.zero_le _,by simpa [nil] using start,sorted,fun _ _ => Nat.zero_le _,fun j m k p q _ => old j m k p q,fun n m => ?_,fun _ _ lt => absurd lt (Nat.not_lt_zero _),by simp [nil]⟩
    rw [ad_] at m; cases m
  rintro ⟨w,done_,c,added⟩ r ⟨pos,inside⟩ run
  dsimp only at inside
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_changed_loop0.body at run
  obtain ⟨⟨o,w1⟩,pop,run⟩ := bind_ok.mp run
  cases same pop
  have quiet_ : ∀ {b : Nat}, b ≤ l.length → pos ≤ b → (∀ k, pos ≤ k → k < b → k ∉ nums w) → P (l.take b) (!done_.val.isEmpty) c ∧ ∀ k, pos ≤ k → k < b → ¬fires cond act s l k :=
    fun lt le none_ => ⟨tells.skips inside.holds le lt (inside.quiet loc good fresh none_),inside.quiet loc good fresh none_⟩
  cases w with
  | nil =>
    obtain ⟨b,emp,run⟩ := bind_ok.mp run
    cases same run
    have b_ : b = done_.val.isEmpty := by
      unfold alloc.vec.Vec.is_empty at emp
      rw [← same emp]; cases e : done_.val <;> simp [e]
    obtain ⟨x,y⟩ := quiet_ (Nat.le_refl _) inside.within (fun k _ _ m => by simp [nums] at m)
    rw [List.take_length] at x
    intro v' e
    have v_ : v' = !done_.val.isEmpty := by
      have := core.result.Result.Ok.inj e
      rw [← this,b_]; cases done_.val.isEmpty <;> rfl
    subst v_
    refine ⟨x,inside.up.1,fun k f => ?_⟩
    by_cases lt : k < pos
    · exact (inside.set k f lt).1
    · obtain ⟨p,pk,on⟩ := f
      exact absurd ⟨p,pk,on⟩ (y k (Nat.le_of_not_lt lt) (List.getElem?_eq_some_iff.mp pk).1)
  | cons at_ w =>
    dsimp only [List.head?_cons,List.tail_cons] at run
    have ord := inside.sorted
    simp only [nums,List.map_cons,List.pairwise_cons] at ord
    have from_ : pos ≤ at_.val := inside.ahead at_.val (by simp [nums])
    obtain ⟨⟨key,a,b⟩,look,run⟩ := bind_ok.mp run
    have look := PeQueueRust.index_vec look
    have here : l[at_.val]? = some (a.val,b.val) := by rw [← hl]; unfold plain; rw [List.getElem?_map,look]; rfl
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨p1,y⟩ := quiet_ (Nat.le_of_lt lt) from_ (fun k _ less m => by
      simp only [nums,List.map_cons,List.mem_cons] at m
      rcases m with rfl | m
      · exact Nat.lt_irrefl _ less
      · exact Nat.lt_asymm less (ord.1 k m))
    obtain ⟨⟨r1,c1⟩,call,run⟩ := bind_ok.mp run
    obtain ⟨cf,br,run⟩ := bind_ok.mp run
    cases r1 with
    | Err e =>
      cases same br
      obtain ⟨r2,res,run⟩ := bind_ok.mp run
      cases same run
      intro v' is
      exact (residual_err res is).elim
    | Ok v1 =>
      cases same br
      replace run : (if v1 = true then _ else _) = ok r := run
      obtain ⟨p2,v1_⟩ := tells.step p1 call
      have taken : l.take at_.val ++ [(a.val,b.val)] = l.take (at_.val+1) := by
        rw [List.take_succ_eq_append_getElem lt,(List.getElem?_eq_some_iff.mp here).2]
      rw [taken] at p2
      have earlier : ∀ j, fires cond act s l j → j < at_.val → j < pos := fun j f less => by
        by_contra no
        exact y j (Nat.le_of_not_lt no) less f
      split at run
      · rename_i yes
        obtain ⟨d2,push,run⟩ := bind_ok.mp run
        have push := PartialLoop.pushed _ push
        obtain ⟨_,c3,run⟩ := bind_ok.mp run
        cases same c3
        obtain ⟨⟨w2,ad2⟩,more,run⟩ := bind_ok.mp run
        cases same run
        have cov : Covers l added w (at_.val < ·) := fun n m k p pk has less => by
          have := inside.new n m k p pk has (by omega)
          simp only [nums,List.map_cons,List.mem_cons] at this
          rcases this with e | m
          · omega
          · exact m
        obtain ⟨so,cov2,ma,mb,from2,keep,grew⟩ := two_later table (by simpa using more) ord.2 cov
        refine ⟨at_.val+1,lt,by rw [push]; simpa [yes] using p2,so,fun k m => ?_,fun j m k p q le kj pk qj near => ?_,fun n m k p pk has le => cov2 n m k p pk has le,fun j f less => ?_,?_⟩
        · rcases from2 k m with m | m
          · exact ord.1 k m
          · exact m
        · have := inside.old j m k p q (by omega) kj pk qj near
          simp only [nums,List.map_cons,List.mem_cons] at this
          rcases this with e | m
          · omega
          · exact keep k m
        · by_cases e : j = at_.val
          · subst e
            refine ⟨by rw [push]; simp,fun q qj => ?_⟩
            rw [here] at qj
            cases qj
            exact ⟨⟨a,ma,rfl⟩,b,mb,rfl⟩
          · obtain ⟨m,both⟩ := inside.set j f (earlier j f (by omega))
            refine ⟨by rw [push,List.map_append]; exact List.mem_append_left _ m,fun q qj => ?_⟩
            obtain ⟨⟨n,nm,n_⟩,n2,nm2,n2_⟩ := both q qj
            exact ⟨⟨n,grew n nm,n_⟩,n2,grew n2 nm2,n2_⟩
        · rw [push,List.map_append]
          refine ⟨List.pairwise_append.mpr ⟨inside.up.1,by simp,fun x mx z mz => ?_⟩,fun x mx => ?_⟩
          · have := inside.up.2 x mx
            simp at mz; omega
          · rcases List.mem_append.mp mx with m | m
            · have := inside.up.2 x m; omega
            · simp at m; omega
      · rename_i no
        have no : v1 = false := by simpa using no
        cases same run
        refine ⟨at_.val+1,lt,by simpa [no] using p2,ord.2,fun k m => ord.1 k m,fun j m k p q le kj pk qj near => ?_,fun n m k p pk has le => ?_,fun j f less => ?_,inside.up.1,fun x m => ?_⟩
        · have := inside.old j m k p q (by omega) kj pk qj near
          simp only [nums,List.map_cons,List.mem_cons] at this
          rcases this with e | m
          · omega
          · exact m
        · have := inside.new n m k p pk has (by omega)
          simp only [nums,List.map_cons,List.mem_cons] at this
          rcases this with e | m
          · omega
          · exact m
        · by_cases e : j = at_.val
          · subst e
            obtain ⟨p,pk,on⟩ := f
            rw [here] at pk
            cases pk
            rw [← v1_,no] at on
            cases on
          · exact inside.set j f (earlier j f (by omega))
        · have := inside.up.2 x m; omega
/-- **`Rounds::visit_all`** -/
theorem visit_all_ok {s : S} {rounds rounds' : bald_pe_extract_fresh.rounds.Rounds} {c0 c : C} {v} {P : List (Nat × Nat) → Bool → C → Prop} (tells : Says cond act set s P)
    (start : P [] false c0) (h : bald_pe_extract_fresh.rounds.Rounds.visit_all set rounds c0 = ok (.Ok v,rounds',c)) :
    rounds'.declared = rounds.declared ∧ rounds'.by_name = rounds.by_name ∧ rounds'.quiet = rounds.quiet ∧ P (plain rounds.declared.val) v c ∧
      (rounds'.set.val.map (·.val)).Pairwise (· < ·) ∧ ∀ k, fires cond act s (plain rounds.declared.val) k → k ∈ rounds'.set.val.map (·.val) := by
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_all at h
  obtain ⟨v0,clear,h⟩ := bind_ok.mp h
  have clear : v0.val = [] := by rw [← same clear]; rfl
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨⟨r1,set1,c2⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  generalize hd : rounds.declared.val = d
  have whole : ForLoops.numbered (⟨⟨rounds.declared.deref,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Alternate)) = d.zipIdx := by
    simp [ForLoops.numbered,ForLoops.left,alloc.vec.Vec.deref,← hd]
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_all_loop at ran
  suffices ∀ v', core.result.Result.Ok v = core.result.Result.Ok (E := anyhow.Error) v' → P (plain d) v' c ∧ (set1.val.map (·.val)).Pairwise (· < ·) ∧
      ∀ k, fires cond act s (plain d) k → k ∈ set1.val.map (·.val) from ⟨rfl,rfl,rfl,this v rfl⟩
  refine ForLoops.over_early (rem := ForLoops.numbered)
    (inv := fun seen x => P ((plain d).take seen.length) (!x.1.val.isEmpty) x.2 ∧ (x.1.val.map (·.val)).Pairwise (· < ·) ∧ (∀ k ∈ x.1.val.map (·.val), k < seen.length) ∧
      ∀ k, k < seen.length → fires cond act s (plain d) k → k ∈ x.1.val.map (·.val))
    (post := fun x => ∀ v, x.1 = .Ok v → P (plain d) v x.2.2 ∧ (x.2.1.val.map (·.val)).Pairwise (· < ·) ∧ ∀ k, fires cond act s (plain d) k → k ∈ x.2.1.val.map (·.val))
    ran ⟨by simpa [clear] using start,by simp [clear],by simp [clear],by simp⟩ ?_
  rintro seen jt ⟨w,cl⟩ r cut ⟨now,up,small,all⟩ run
  unfold bald_pe_extract_fresh.rounds.Rounds.visit_all_loop.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := ForLoops.reads_numbered _ _ _ next
  cases o with
  | none =>
    obtain ⟨b,emp,run⟩ := bind_ok.mp run
    cases same run
    have b_ : b = w.val.isEmpty := by
      unfold alloc.vec.Vec.is_empty at emp
      rw [← same emp]; cases e : w.val <;> simp [e]
    refine .inl ⟨next,fun ⟨now,up,_,all⟩ v' e => ?_⟩
    have v_ : v' = !w.val.isEmpty := by
      have := core.result.Result.Ok.inj e
      rw [← this,b_]; cases w.val.isEmpty <;> rfl
    subst v_
    have len : (plain d).length = d.zipIdx.length := by simp [plain]
    rw [whole,← len,List.take_length] at now
    refine ⟨now,up,fun k f => all k ?_ f⟩
    obtain ⟨p,pk,_⟩ := f
    rw [whole,← len]
    exact (List.getElem?_eq_some_iff.mp pk).1
  | some x =>
    obtain ⟨at_,key,a,b⟩ := x
    dsimp only at next now up small all
    have item : d.zipIdx[seen.length]? = some ((key,a,b),at_.val) := by rw [← whole,cut,next]; simp
    rw [List.getElem?_zipIdx] at item
    obtain ⟨x,dx,item⟩ := Option.map_eq_some_iff.mp item
    obtain ⟨rfl,at'⟩ := Prod.mk.inj item
    have at' : at_.val = seen.length := by omega
    have here : (plain d)[seen.length]? = some (a.val,b.val) := by unfold plain; rw [List.getElem?_map,dx]; rfl
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have taken : (plain d).take seen.length ++ [(a.val,b.val)] = (plain d).take (seen.length+1) := by
      rw [List.take_succ_eq_append_getElem lt,(List.getElem?_eq_some_iff.mp here).2]
    obtain ⟨⟨r1,c1⟩,call,run⟩ := bind_ok.mp run
    obtain ⟨cf,br,run⟩ := bind_ok.mp run
    cases r1 with
    | Err e =>
      cases same br
      obtain ⟨r2,res,run⟩ := bind_ok.mp run
      cases same run
      exact .inr fun v' is => (residual_err res is).elim
    | Ok v1 =>
      cases same br
      replace run : (if v1 = true then _ else _) = ok r := run
      obtain ⟨p2,v1_⟩ := tells.step now call
      rw [taken] at p2
      have old : ∀ k, k < seen.length + 1 → k ≠ seen.length → k < seen.length := fun k _ _ => by omega
      split at run
      · rename_i yes
        obtain ⟨d2,push,run⟩ := bind_ok.mp run
        have push := PartialLoop.pushed _ push
        cases same run
        refine ⟨_,next,by rw [push,List.length_append]; simpa [yes] using p2,?_,fun k m => ?_,fun k less f => ?_⟩
        · rw [push,List.map_append]
          refine List.pairwise_append.mpr ⟨up,by simp,fun x mx z mz => ?_⟩
          have := small x mx
          simp at mz; omega
        · rw [push,List.map_append] at m
          rw [List.length_append]
          rcases List.mem_append.mp m with m | m
          · have := small k m; simp; omega
          · simp at m; simp; omega
        · rw [push,List.map_append]
          rw [List.length_append,List.length_singleton] at less
          by_cases e : k = seen.length
          · exact List.mem_append_right _ (by simp [e,at'])
          · exact List.mem_append_left _ (all k (old k less e) f)
      · rename_i no
        have no : v1 = false := by simpa using no
        cases same run
        refine ⟨_,next,by rw [List.length_append]; simpa [no] using p2,up,fun k m => by rw [List.length_append]; exact Nat.lt_succ_of_lt (small k m),fun k less f => ?_⟩
        rw [List.length_append,List.length_singleton] at less
        by_cases e : k = seen.length
        · subst e
          obtain ⟨p,pk,on⟩ := f
          rw [here] at pk
          cases pk
          rw [← v1_,no] at on
          cases on
        · exact all k (old k less e) f

/-- What Bald keeps for the next round. -/
structure Kept (cond : S → Nat × Nat → Bool) (rounds : bald_pe_extract_fresh.rounds.Rounds) (s : S) : Prop where
  table : rounds.by_name.val ≠ [] → Table (plain rounds.declared.val) rounds.by_name.val
  up : (rounds.set.val.map (·.val)).Pairwise (· < ·)
  fresh : rounds.quiet = true → PeRounds.Fresh cond s (plain rounds.declared.val) (rounds.set.val.map (·.val))

/-- **`Rounds::next`** does a round over all fallbacks, whichever way it takes. -/
theorem next_ok (wide : System.Platform.numBits = 64) {Ok : S → Prop} (loc : PeRounds.Local cond act Ok) {s : S} (good : Ok s)
    {rounds rounds' : bald_pe_extract_fresh.rounds.Rounds} {c0 c : C} {v} {P : List (Nat × Nat) → Bool → C → Prop} (tells : Says cond act set s P) (start : P [] false c0)
    (h : bald_pe_extract_fresh.rounds.Rounds.next set rounds c0 = ok (.Ok v,rounds',c)) (kept : Kept cond rounds s) :
    rounds'.declared = rounds.declared ∧ rounds'.quiet = rounds.quiet ∧ P (plain rounds.declared.val) v c ∧
      ∀ quiet, Kept cond {rounds' with quiet} (pass cond act s (plain rounds.declared.val)) := by
  have all : bald_pe_extract_fresh.rounds.Rounds.visit_all set rounds c0 = ok (.Ok v,rounds',c) → rounds'.declared = rounds.declared ∧ rounds'.quiet = rounds.quiet ∧
      P (plain rounds.declared.val) v c ∧ ∀ quiet, Kept cond {rounds' with quiet} (pass cond act s (plain rounds.declared.val)) := by
    intro h
    obtain ⟨a,b,b',c,d,e⟩ := visit_all_ok tells start h
    exact ⟨a,b',c,fun quiet => ⟨by dsimp only; rw [a,b]; exact kept.table,d,fun _ => by dsimp only; rw [a]; exact PeRounds.fresh_after loc good e⟩⟩
  unfold bald_pe_extract_fresh.rounds.Rounds.next at h
  split at h
  · rename_i quiet
    dsimp only at h
    split at h
    · exact all h
    · obtain ⟨a,b,c,t,d,e⟩ := visit_changed_ok wide loc good tells start h kept.table kept.up (kept.fresh quiet)
      exact ⟨a,b,c,fun quiet => ⟨by dsimp only; rw [a]; exact fun _ => t,d,fun _ => by dsimp only; rw [a]; exact PeRounds.fresh_after loc good e⟩⟩
  · exact all h
end
#print axioms next_ok

end PeRoundsRust
