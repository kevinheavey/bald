import EdgeStage
import OrdinaryStage

/-! The image of an ordinary link has the order that the proofs about `_etext`, `_edata` and `__bss_start` assume (`EdgeStage.Usual`): its code is one run, and
nothing with bytes in the file follows `.bss`. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
namespace LayoutEnds
open LoadStage LayoutStage OrdinaryStage RankFits

theorem late (n : Name) (h : 38 ≤ (kind n).rw) : n = str ".ldata" := by
  by_cases m : n ∈ words
  · have all : ∀ w ∈ words, 38 ≤ (kind w).rw → w = str ".ldata" := by decide +kernel
    exact all n m h
  · exfalso
    have : (kind n).rw = 37 := by
      show Rust.rw n = 37
      unfold Rust.rw
      exact rows n _ _ (by decide) m
    omega

/-- Writable data with bytes in the file comes before `.bss`, if none of it is large. -/
theorem early {now : Bool} {s : Step.Section} (o : Ordinary now s) (l : loaded s) (w : s.flags.val.testBit 0 = true) (stored : s.sh_type.val ≠ 8)
    (small : s.flags.val.testBit 28 = false) (name_ : bytes s.name ≠ str ".ldata") (other : bytes s.name ≠ str ".bss") :
    RelroOrder.place (OrderStage.sorted s) < 160 := by
  have rk : s.rank.val = rank (kind (bytes s.name)) (s.flags.val.testBit 1) (s.flags.val.testBit 2) (s.flags.val.testBit 10)
      (s.flags.val.testBit 28) (s.sh_type.val == 8) now := by rw [o.ranked,ranking,rank_is _ _ _ _ w]
  have no : ¬RelroOrder.orphan (OrderStage.sorted s) := fun h => stored (by
    have : s.sh_type = 8#u32 := (SortLevels.orphan_tail h).1
    rw [this]; rfl)
  have high : (kind (bytes s.name)).rw ≤ 37 := by
    by_contra h
    exact name_ (late _ (by omega))
  have bss : (kind (bytes s.name)).bss = false := by
    show (bytes s.name == str ".bss") = false
    simpa using other
  have z : (s.sh_type.val == 8) = false := by simpa using stored
  unfold RelroOrder.place
  rw [ite_eq_right no]
  show s.rank.val * 4 < 160
  rw [rk]
  unfold rank
  simp only [(allocated_bit s).mp l,small,bss,z,Bool.not_true,Bool.false_eq_true,ite_false,Bool.false_and,and_false]
  repeat' split
  all_goals omega

/-- `.bss` comes at rank 40. -/
theorem bss_place {now : Bool} {s : Step.Section} (o : Ordinary now s) (l : loaded s) (w : s.flags.val.testBit 0 = true) (zero : s.sh_type.val = 8)
    (thread : s.flags.val.testBit 10 = false) (small : s.flags.val.testBit 28 = false) (name_ : bytes s.name = str ".bss") :
    160 ≤ RelroOrder.place (OrderStage.sorted s) := by
  have rk : s.rank.val = rank (kind (bytes s.name)) (s.flags.val.testBit 1) (s.flags.val.testBit 2) (s.flags.val.testBit 10)
      (s.flags.val.testBit 28) (s.sh_type.val == 8) now := by rw [o.ranked,ranking,rank_is _ _ _ _ w]
  have k : kind (str ".bss") = ⟨false,false,false,false,false,false,false,(kind (str ".bss")).tail,true,40,37⟩ := by decide +kernel
  unfold RelroOrder.place
  split
  · omega
  show 160 ≤ s.rank.val * 4
  rw [rk,name_,k,(allocated_bit s).mp l,small,thread,zero]
  cases s.flags.val.testBit 2 <;> cases now <;> simp [rank]

/-- The sections with memory of their own. -/
noncomputable def image (after : List Out.Section) : List Out.Section := by
  classical exact after.filter fun o => decide (Lives o)

theorem is_image (after : List Out.Section) : EdgeStage.Image after (image after) := by
  classical
  refine ⟨List.filter_sublist,fun o m a b c => List.mem_filter.mpr ⟨m,decide_eq_true (⟨a,b,c⟩ : Lives o)⟩⟩

theorem usual {now : Bool} {ss ss' : List Step.Section} (R : Row now ss)
    (keeps : ss'.length = ss.length ∧ ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' → s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ s.size.val ≤ s'.size.val)
    (names : ∀ (i : Nat) s s', ss[i]? = some s → ss'[i]? = some s' → s'.name = s.name)
    (small : ∀ s ∈ ss, s.flags &&& 0x10000000#u64 = 0#u64 ∧ bytes s.name ≠ str ".ldata")
    (bss : ∀ s ∈ ss, bytes s.name = str ".bss" → s.sh_type.val = 8 ∧ s.flags.val.testBit 10 = false) : EdgeStage.Usual (image (ss'.map staged)) := by
  classical
  -- A place in the image, in the order of the link.
  have sub : (image (ss'.map staged)).Sublist (ss'.map staged) := List.filter_sublist
  obtain ⟨f,at_⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp sub
  have find {k : Nat} {o : Out.Section} (h : (image (ss'.map staged))[k]? = some o) : ∃ s s', ss[f k]? = some s ∧ ss'[f k]? = some s' ∧ staged s' = o ∧
      s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ s'.name = s.name ∧ loaded s := by
    have live : Lives o := by simpa using (List.mem_filter.mp (List.mem_of_getElem? h)).2
    rw [at_] at h
    obtain ⟨s',g,rfl⟩ : ∃ s', ss'[f k]? = some s' ∧ staged s' = o := by simpa using h
    obtain ⟨s,g'⟩ : ∃ s, ss[f k]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [← keeps.1]; exact (List.getElem?_eq_some_iff.mp g).1)⟩
    obtain ⟨a,b,-⟩ := keeps.2 _ s s' g' g
    exact ⟨s,s',g',g,rfl,a,b,names _ s s' g' g,by rw [allocated_bit,← a]; exact live.1⟩
  have large (s : Step.Section) (m : s ∈ ss) : s.flags.val.testBit 28 = false := by
    have e := congrArg UScalar.val (small s m).1
    rw [UScalar.val_and] at e
    have e : s.flags.val &&& 2^28 = 0 := e
    have := Nat.and_two_pow s.flags.val 28
    cases x : s.flags.val.testBit 28 with
    | false => rfl
    | true => rw [x,e] at this; simp at this
  have wrote (s : Step.Section) : s.flags &&& 1#u64 ≠ 0#u64 ↔ s.flags.val.testBit 0 = true := by
    rw [ne_eq,UScalar.eq_equiv,UScalar.val_and]
    show ¬ s.flags.val &&& 1 = 0 ↔ _
    rw [(bits s.flags.val).1]; cases s.flags.val.testBit 0 <;> decide
  have readonly {s : Step.Section} (m : s ∈ ss) (l : loaded s) (c : s.flags &&& 4#u64 ≠ 0#u64) : Coded s := by
    refine ⟨l,?_,c⟩
    by_contra w
    exact c (R.usual.split s m l (by unfold SectionLoads.writable; exact bne_iff_ne.mpr w))
  refine ⟨fun o m => ?_,fun o m => ?_,fun i j o p lt h h' b => ?_,fun i j k o p q lo hi h h' g c c' => ?_⟩
  · have live : Lives o := by simpa using (List.mem_filter.mp m).2
    exact live
  · obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨s,s',g,-,rfl,a,-⟩ := find h
    show s'.flags &&& _ = _
    rw [a]; exact (small s (List.mem_of_getElem? g)).1
  · obtain ⟨s,s',g,g₁,rfl,a,b₁,n,l⟩ := find h
    obtain ⟨t,t',g',g₁',rfl,a',b',n',l'⟩ := find h'
    have ms := List.mem_of_getElem? g
    have mt := List.mem_of_getElem? g'
    have name_ : bytes s.name = str ".bss" := by
      have b : bytes s'.name = LinkReserved.ascii ".bss" := b
      rw [← n,b]; decide
    obtain ⟨z,th⟩ := bss s ms name_
    show t'.sh_type = 8#u32
    rw [b']
    by_contra stored
    have stored : t.sh_type.val ≠ 8 := fun e => stored (UScalar.eq_of_val_eq e)
    have w := R.usual.zeros s ms l ((zero_bits s).mpr z)
    have w : s.flags &&& 1#u64 ≠ 0#u64 := by unfold SectionLoads.writable at w; exact bne_iff_ne.mp w
    have less : f i < f j := f.lt_iff_lt.mpr lt
    have w' := R.after _ _ s t less g g' w l'
    have one := bss_place (R.ordinary s ms) l ((wrote s).mp w) z th (large s ms) name_
    have two := early (R.ordinary t mt) l' ((wrote t).mp w') stored (large t mt) (small t mt).2 fun e => stored (bss t mt e).1
    have := R.places _ _ s t less g g' w w'
    omega
  · obtain ⟨s,s',x,-,rfl,a,-,-,l⟩ := find h
    obtain ⟨t,t',x',-,rfl,a',-,-,l'⟩ := find h'
    obtain ⟨u,u',y,-,rfl,e,-⟩ := find g
    have c : s'.flags &&& 4#u64 ≠ 0#u64 := c
    have c' : t'.flags &&& 4#u64 ≠ 0#u64 := c'
    show u'.flags &&& 4#u64 ≠ 0#u64
    rw [a] at c; rw [a'] at c'; rw [e]
    exact (R.code _ _ _ s u t (f.lt_iff_lt.mpr lo) (f.lt_iff_lt.mpr hi) x y x' (readonly (List.mem_of_getElem? x) l c)
      (readonly (List.mem_of_getElem? x') l' c')).2.2

/-- After a writable section of the image all are writable (`EdgeStage.last_written`). -/
theorem writes_late {now : Bool} {ss ss' : List Step.Section} (R : Row now ss)
    (keeps : ss'.length = ss.length ∧ ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' → s'.flags = s.flags) (i j : Nat) (o p : Out.Section) (lt : i < j)
    (h : (image (ss'.map staged))[i]? = some o) (h' : (image (ss'.map staged))[j]? = some p) (w : EdgeStage.writes o) : EdgeStage.writes p := by
  classical
  rw [EdgeStage.writes_iff] at w ⊢
  have sub : (image (ss'.map staged)).Sublist (ss'.map staged) := List.filter_sublist
  obtain ⟨f,at_⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp sub
  have find {k : Nat} {o : Out.Section} (h : (image (ss'.map staged))[k]? = some o) : ∃ s, ss[f k]? = some s ∧ o.flags = s.flags ∧ loaded s := by
    have live : Lives o := by simpa using (List.mem_filter.mp (List.mem_of_getElem? h)).2
    rw [at_] at h
    obtain ⟨s',g,rfl⟩ : ∃ s', ss'[f k]? = some s' ∧ staged s' = o := by simpa using h
    obtain ⟨s,g'⟩ : ∃ s, ss[f k]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [← keeps.1]; exact (List.getElem?_eq_some_iff.mp g).1)⟩
    have a := keeps.2 _ s s' g' g
    exact ⟨s,g',a,by rw [allocated_bit,← a]; exact live.1⟩
  obtain ⟨s,g,a,-⟩ := find h
  obtain ⟨t,g',a',l⟩ := find h'
  rw [a']; rw [a] at w
  exact R.after _ _ s t (f.lt_iff_lt.mpr lt) g g' w l

#print axioms writes_late
#print axioms is_image
#print axioms usual
end LayoutEnds
