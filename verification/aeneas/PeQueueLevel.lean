import PeQueueTake
import PeQueueProvide

/-! Taking many files together does what taking them one after another does (`bald_pe_extract_level::take`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
namespace PeLevelRust
open PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_pe_extract_level (What Job Turn Event PartFound)
open PeLevel (Act Fetch Names Before Cut Taken Idle)
open bald_pe_extract_level.providers (Providers)

/-- All that happens in some jobs, the first of which has the number `n`. -/
def happens : Nat → List (List Raw × List Raw) → List PeLevel.Event
  | _, [] => []
  | n, x::xs => placed n 0 (x.1 ++ x.2) ++ happens (n+1) xs

theorem JobsOf.parts {known : Nat → Bool} {ts js xs} (h : JobsOf known ts js xs) (k : Nat) : ∀ n,
    ((js.zipIdx n).flatMap fun x => (cutOf x.1 k).map (eventOf x.2)) = (happens n xs).filter fun e => keep known e && decide (e.id / 2^16 = k) := by
  induction h with
  | nil => exact fun _ => rfl
  | cons one _ ih =>
    intro n
    simp only [List.zipIdx_cons,List.flatMap_cons,happens,List.filter_append,ih (n+1),one.parts]

theorem placed_raw (job n : Nat) (raws : List Raw) : (placed job n raws).map PeLevel.Event.raw = raws := by
  simp only [placed,List.map_map]
  have : (PeLevel.Event.raw ∘ fun x : Raw × Nat => ⟨(job,x.2),x.1.1,x.1.2⟩) = Prod.fst := rfl
  rw [this,List.zipIdx_map_fst]

theorem placed_mem {job n : Nat} {raws : List Raw} {e : PeLevel.Event} (h : e ∈ placed job n raws) : e.raw ∈ raws ∧ e.place.1 = job ∧ n < e.place.2 ∧ e.place.2 ≤ n + raws.length := by
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  have := List.mem_zipIdx m
  refine ⟨?_,rfl,by dsimp only; omega,by dsimp only; omega⟩
  show x.1 ∈ raws
  rw [this.2.2]; exact List.getElem_mem _

theorem placed_idle {job n : Nat} {raws : List Raw} (h : ∀ x ∈ raws, x.2 = Act.claim) : ∀ e ∈ placed job n raws, Idle e.raw := by
  intro e m
  have := h _ (placed_mem m).1
  unfold Idle
  rw [this]; simp

theorem Listed.cut {ts raws ends} (h : Listed ts raws ends) (job : Nat) : ∀ {us es E}, Cut us es E →
    Cut (ts.map doesOf ++ us) (ends.map (fun e => (job,e)) ++ es) (placed job 0 raws ++ E) := by
  induction h with
  | nil => intro us es E rest; exact rest
  | @snoc ts raws ends t gap mine before idle does_ ih =>
    intro us es E rest
    obtain ⟨front,last,rfl,loads,final⟩ := does_
    have := ih (Cut.cons (t := doesOf t) (end_ := (job,(raws ++ gap ++ (front ++ doesOf t ++ [last])).length)) (front := placed job raws.length (gap ++ front))
      (mine := placed job (raws.length + (gap ++ front).length) (doesOf t)) (last := ⟨(job,(raws ++ gap ++ (front ++ doesOf t ++ [last])).length),last.1,last.2⟩)
      (fun e m => by
        rcases List.mem_append.mp (placed_mem m).1 with m | m
        · unfold Idle; rw [idle _ m]; simp
        · unfold Idle; rw [loads _ m]; simp) (placed_raw ..) (by unfold Idle PeLevel.Event.raw; rcases final with h | h <;> simp [h]) rfl rest)
    have whole : placed job 0 (raws ++ gap ++ (front ++ doesOf t ++ [last])) = placed job 0 raws ++ (placed job raws.length (gap ++ front) ++
        placed job (raws.length + (gap ++ front).length) (doesOf t) ++ [⟨(job,(raws ++ gap ++ (front ++ doesOf t ++ [last])).length),last.1,last.2⟩]) := by
      rw [show raws ++ gap ++ (front ++ doesOf t ++ [last]) = raws ++ ((gap ++ front) ++ doesOf t ++ [last]) by simp,placed_append,placed_append,placed_append,Nat.zero_add]
      simp only [placed,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,List.length_append,List.length_singleton,Nat.add_assoc]
    rw [whole]
    simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using this

theorem JobsOf.cut {known : Nat → Bool} {ts js xs} (h : JobsOf known ts js xs) : ∀ n,
    Cut (ts.map doesOf) ((js.zipIdx n).flatMap fun x => x.1.ends.val.map fun e => (x.2,e.val)) (happens n xs) := by
  induction h with
  | nil => exact fun _ => .nil (by simp [happens])
  | @cons ts j raws gap us js xs one _ ih =>
    intro n
    have := one.listed.cut n ((ih (n+1)).idle (placed_idle (job := n) (n := 0 + raws.length) one.idle))
    simp only [happens,placed_append,List.zipIdx_cons,List.flatMap_cons,List.map_append,List.append_assoc]
    simpa only [List.map_map,Function.comp_def] using this

theorem happens_at (xs : List (List Raw × List Raw)) : ∀ n, ∀ e ∈ happens n xs, n ≤ e.place.1 := by
  induction xs with
  | nil => intro n e m; cases m
  | cons x xs ih =>
    intro n e m
    rcases List.mem_append.mp m with m | m
    · have := (placed_mem m).2.1; omega
    · have := ih _ e m; omega

theorem happens_order (xs : List (List Raw × List Raw)) : ∀ n, ((happens n xs).map (·.place)).Pairwise Before := by
  induction xs with
  | nil => exact fun _ => .nil
  | cons x xs ih =>
    intro n
    simp only [happens,List.map_append]
    refine List.pairwise_append.mpr ⟨?_,ih _,fun a ma b mb => ?_⟩
    · have : (placed n 0 (x.1 ++ x.2)).map (·.place) = (List.range' 1 (x.1 ++ x.2).length).map fun i => (n,i) := by
        rw [← List.zipIdx_map_snd 1 (x.1 ++ x.2),List.map_map,placed,List.map_map]
        rfl
      rw [this,List.pairwise_map]
      exact (List.pairwise_lt_range' ..).imp fun h => .inr ⟨rfl,h⟩
    · obtain ⟨e,m,rfl⟩ := List.mem_map.mp ma
      obtain ⟨f,m',rfl⟩ := List.mem_map.mp mb
      have := (placed_mem m).2.1
      have := happens_at xs _ f m'
      exact .inl (by omega)

theorem JobsOf.inside {known : Nat → Bool} {ts js xs} (h : JobsOf known ts js xs) : ∀ n, ∀ e ∈ happens n xs, ∃ j ∈ js, e.id ≤ j.last.val := by
  induction h with
  | nil => intro n e m; cases m
  | cons one _ ih =>
    intro n e m
    rcases List.mem_append.mp m with m | m
    · exact ⟨_,List.mem_cons_self,one.names _ (placed_mem m).1⟩
    · obtain ⟨j,jm,le⟩ := ih _ e m
      exact ⟨j,List.mem_cons_of_mem _ jm,le⟩

theorem JobsOf.small {known : Nat → Bool} {ts js xs} (h : JobsOf known ts js xs) : ∀ j ∈ js, j.last.val < 2^32 - 1 := by
  induction h with
  | nil => simp
  | cons one _ ih => intro j m; rcases List.mem_cons.mp m with rfl | m; exacts [one.last,ih j m]

/-- What Bald's tables know of the names. -/
structure Knows (state : bald_archive_extract.IdState) (lazy : Providers) (g : Names) : Prop where
  defined : ∀ id, g.defined id = decide (bits state.bits.val id &&& 1 ≠ 0)
  needed : ∀ id, g.needed id = decide (bits state.bits.val id &&& 2 ≠ 0)
  settled : ∀ id, g.settled id = settledAt lazy id
  sound : Sound lazy

theorem state_grow_ok {l m : bald_archive_extract.IdState} {n : Std.Usize} (h : bald_archive_extract.IdState.grow l n = ok m) :
    (∀ id, bits m.bits.val id = bits l.bits.val id) ∧ n.val ≤ m.bits.val.length := by
  unfold bald_archive_extract.IdState.grow at h
  dsimp only at h
  split at h
  · rename_i more
    have more : l.bits.val.length < n.val := by simpa using more
    obtain ⟨v,resize,h⟩ := bind_ok.mp h
    cases same h
    have is : v.val = l.bits.val.resize n 0#u8 := by
      unfold alloc.vec.Vec.resize at resize
      split at resize
      · rename_i less; simp at less; omega
      · obtain ⟨_,c,resize⟩ := bind_ok.mp resize
        cases same c; cases same resize; simp
    refine ⟨fun id => by dsimp only; rw [is,grown_bits _ (by omega)],?_⟩
    dsimp only
    rw [is]; simp
  · rename_i less
    cases same h
    exact ⟨fun _ => rfl,by simpa using less⟩

/-- The first items of a table, and the table with others in their place. -/
theorem first_items {α : Type} {v : alloc.vec.Vec α} {n : Std.Usize} {s back} (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice α) v ⟨n⟩ = ok (s,back)) :
    n.val ≤ v.val.length ∧ s.val = v.val.take n.val ∧ ∀ t : Slice α, t.val.length = n.val → (back t).val = t.val ++ v.val.drop n.val := by
  simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at h
  obtain ⟨⟨s1,b1⟩,c,h⟩ := bind_ok.mp h
  split at c
  · rename_i le
    have le : n.val ≤ v.val.length := le
    cases same c
    cases same h
    refine ⟨le,?_,fun t len => ?_⟩
    · rw [Slice.from_val]; exact List.take_eq_take_iff.mpr (by simp)
    · refine (Slice.from_val _ _).trans ?_
      change List.setSlice! v.val 0 t.val = _
      generalize v.val = l at le
      simp only [List.setSlice!,Nat.sub_zero,List.take_zero,List.nil_append,Nat.zero_add]
      rw [List.take_of_length_le (by omega),Nat.min_eq_left (by omega),len]
  · simp at c

/-- **`take`**: the files' names are defined, referred to and fetched as if they were taken one after another. -/
theorem take_ok (wide : System.Platform.numBits = 64) {par} {state state' : bald_archive_extract.IdState} {lazy lazy' : Providers} {line : Slice Bool} {turns : Slice Turn}
    {repeats : Slice (Std.Usize × Std.Usize)} {f} (h : bald_pe_extract_level.take par (state,lazy) line turns repeats = ok (f,state',lazy')) {g : Names} (knows : Knows state lazy g) :
    ∃ g', Knows state' lazy' g' ∧ (∀ id, offers lazy' id = offers lazy id) ∧
      Taken (offers lazy) g (turns.val.map doesOf) (f.ends.val.map fun e => (e.1.val,e.2.val)) (f.fetches.val.map fetchOf) g' := by
  unfold bald_pe_extract_level.take at h
  dsimp only at h
  obtain ⟨jobs,listed,h⟩ := bind_ok.mp h
  obtain ⟨xs,listed⟩ := list_all_ok wide listed knows.defined
  obtain ⟨n0,names_,h⟩ := bind_ok.mp h
  obtain ⟨few,below_⟩ := names_of_ok wide names_ (by rw [deref_part]; exact listed.small)
  rw [deref_part] at few below_
  obtain ⟨st1,grow1,h⟩ := bind_ok.mp h
  obtain ⟨bits1,long1⟩ := state_grow_ok grow1
  obtain ⟨lz1,grow2,h⟩ := bind_ok.mp h
  obtain ⟨sp1,words1,long2⟩ := grow_ok grow2
  obtain ⟨a,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨b,c,h⟩ := bind_ok.mp h
  cases same c
  obtain ⟨n,c,h⟩ := bind_ok.mp h
  have n_ : n.val = min st1.bits.val.length lz1.words.val.length := by
    cases same c
    unfold core.cmp.impls.OrdUsize.min
    split <;> scalar_tac
  obtain ⟨⟨s2,back1⟩,cut1,h⟩ := bind_ok.mp h
  unfold bald_archive_extract.IdState.first at cut1
  obtain ⟨⟨s2',b1⟩,cutA,c⟩ := bind_ok.mp cut1
  cases same c
  obtain ⟨le1,s2_,put1⟩ := first_items cutA
  obtain ⟨⟨⟨s3,s4⟩,back2⟩,cut2,h⟩ := bind_ok.mp h
  unfold bald_pe_extract_level.providers.Providers.first at cut2
  obtain ⟨⟨s3',b2⟩,cutB,c⟩ := bind_ok.mp cut2
  cases same c
  obtain ⟨le2,s3_,put2⟩ := first_items cutB
  obtain ⟨⟨found,s5,s6⟩,went,h⟩ := bind_ok.mp h
  obtain ⟨ends,ends_,h⟩ := bind_ok.mp h
  obtain ⟨f1,joined,h⟩ := bind_ok.mp h
  cases same h
  have bits_ : ∀ i, i < n.val → bits s2.val i = bits state.bits.val i := fun i lt => by
    rw [← bits1]; unfold bits; rw [s2_,List.getElem?_take_of_lt lt]
  have word_ : ∀ i, i < n.val → wordAt s3.val i = word lazy i := fun i lt => by
    rw [← words1]; unfold wordAt word; rw [s3_,List.getElem?_take_of_lt lt]
  have cells : Cells 0 n.val s2.val s3.val lz1.spilled.deref.val (offers lazy) g := by
    refine ⟨⟨by rw [s2_,List.length_take]; omega,by rw [s3_,List.length_take]; omega⟩,fun i lt => ?_,fun i lt => ?_,fun i lt => ?_,fun i lt => ?_,fun i lt => ?_⟩ <;> rw [Nat.zero_add]
    · rw [bits_ i lt]; exact knows.defined i
    · rw [bits_ i lt]; exact knows.needed i
    · rw [word_ i lt]; exact knows.settled i
    · rw [word_ i lt,deref_part,sp1]; rfl
    · rw [word_ i lt]; exact knows.sound i
  let E := happens 0 xs
  let K := E.filter (keep g.defined)
  have ids : ∀ e ∈ E, e.id < n.val := fun e m => by
    obtain ⟨j,jm,le⟩ := listed.inside 0 e m
    have := below_ j jm
    omega
  have small : n.val < 2^64 := by have := n.hBounds; simpa [UScalarTy.numBits,wide] using this
  obtain ⟨cells',perm⟩ := go_all_ok wide went (K := K) (by rw [deref_part]; exact few) (fun k => by
      rw [deref_part]
      unfold partOf
      rw [listed.parts k 0,List.filter_filter]
      congr 1
      funext e
      exact Bool.and_comm ..) cells (fun e m => ids e (List.mem_filter.mp m).1) small
  obtain ⟨after_,fetches_⟩ := PeLevel.known_same (offers lazy) g.defined (keep g.defined) (fun e no => by
    unfold keep at no
    cases a : e.act <;> simp_all) E (g := g) fun _ h => h
  rw [after_] at cells'
  rw [fetches_] at perm
  have order : ((g.fetches (offers lazy) E).map (·.1)).Pairwise Before := (happens_order xs 0).sublist (PeLevel.fetches_places _ g E)
  obtain ⟨fetched,ends1⟩ := join_ok wide joined perm order
  have taken := (listed.cut 0).taken (offers lazy) (happens_order xs 0) g
  have ends_ := ends_of_ok ends_ (by rw [deref_part]; exact few)
  rw [deref_part] at ends_
  have new1 := put1 s5 cells'.long.1
  have new2 := put2 s6 cells'.long.2
  have bitsN : ∀ i, bits (b1 s5).val i = if i < n.val then bits s5.val i else bits state.bits.val i := fun i => by
    rw [← bits1]
    unfold bits
    rw [new1]
    split
    · rw [List.getElem?_append_left (by rw [cells'.long.1]; assumption)]
    · rw [List.getElem?_append_right (by rw [cells'.long.1]; omega),List.getElem?_drop,cells'.long.1]
      congr 3; omega
  have wordN : ∀ i, ((((b2 s6).val[i]?).map (·.val)).getD (2^63-1)) = if i < n.val then wordAt s6.val i else word lazy i := fun i => by
    rw [← words1]
    unfold wordAt word
    rw [new2]
    split
    · rw [List.getElem?_append_left (by rw [cells'.long.2]; assumption)]
    · rw [List.getElem?_append_right (by rw [cells'.long.2]; omega),List.getElem?_drop,cells'.long.2]
      congr 3; omega
  have others : ∀ i, ¬i < n.val → (g.after (offers lazy) E).defined i = g.defined i ∧ (g.after (offers lazy) E).needed i = g.needed i ∧ (g.after (offers lazy) E).settled i = g.settled i := by
    intro i no
    have := (PeLevel.part_same (offers lazy) (fun x => decide (x = i)) E (g := g) (h := g) fun _ _ => ⟨rfl,rfl,rfl⟩).1 i (by simp)
    have none_ : E.filter (fun e => decide (e.id = i)) = [] := List.filter_eq_nil_iff.mpr fun e m => by
      have := ids e m
      simp only [decide_eq_true_eq]; omega
    rw [none_] at this
    exact this
  have offered : ∀ i, offers { words := b2 s6, spilled := lz1.spilled } i = offers lazy i := fun i => by
    unfold offers
    dsimp only
    have : word { words := b2 s6, spilled := lz1.spilled } i = if i < n.val then wordAt s6.val i else word lazy i := wordN i
    rw [this]
    split
    · rename_i lt; have := cells'.provider i lt; rw [Nat.zero_add,deref_part] at this; exact this.symm
    · rw [sp1]
  refine ⟨g.after (offers lazy) E,⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩,offered,?_⟩
  · dsimp only
    rw [bitsN]
    split
    · rename_i lt; have := cells'.defined i lt; rwa [Nat.zero_add] at this
    · rename_i no; rw [(others i no).1]; exact knows.defined i
  · dsimp only
    rw [bitsN]
    split
    · rename_i lt; have := cells'.needed i lt; rwa [Nat.zero_add] at this
    · rename_i no; rw [(others i no).2.1]; exact knows.needed i
  · unfold settledAt word
    dsimp only
    rw [wordN]
    split
    · rename_i lt; have := cells'.settled i lt; rwa [Nat.zero_add] at this
    · rename_i no; rw [(others i no).2.2]; exact knows.settled i
  · dsimp only
    rw [offered i]
    unfold provided
    have : word { words := b2 s6, spilled := lz1.spilled } i = if i < n.val then wordAt s6.val i else word lazy i := wordN i
    rw [this]
    split
    · rename_i lt; have := cells'.sound i lt; rwa [Nat.zero_add] at this
    · exact knows.sound i
  · rw [fetched,ends1,ends_]; exact taken

end PeLevelRust
