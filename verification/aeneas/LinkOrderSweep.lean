import GcMark
import PartialLoop
import ScanFrames

/-! A section with SHF_LINK_ORDER goes with the one that it describes: the sweep drops exactly those whose chain of owners reaches a
dropped section. A chain that comes back to itself stays. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_state
open PartialLoop
namespace LinkOrderSweep
set_option linter.unusedSimpArgs false

/-- The section that this one describes, by its flag. Index zero is none. -/
def owner (sections : List bald_elf_abi.Shdr) (n : Nat) : Option Nat :=
  (sections[n]?).bind fun h => if h.sh_flags.val &&& 0x80 ≠ 0 ∧ h.sh_link.val ≠ 0 ∧ h.sh_link.val < sections.length then some h.sh_link.val else none

/-- What goes if the sections of `gone` do. -/
inductive Goes (sections : List bald_elf_abi.Shdr) (gone : Nat → Prop) : Nat → Prop
  | first {n} : gone n → Goes sections gone n
  | follows {n o} : owner sections n = some o → Goes sections gone o → Goes sections gone n

def Has (mask : List Bool) (n : Nat) : Prop := mask[n]? = some true

/-- The owners from `a` on up to `b`, without `b`. -/
inductive Way (sections : List bald_elf_abi.Shdr) : Nat → List Nat → Nat → Prop
  | here {a} : Way sections a [] a
  | step {a c b ps} : owner sections a = some c → Way sections c ps b → Way sections a (a :: ps) b

variable {sections : List bald_elf_abi.Shdr} {gone : Nat → Prop}

private theorem Way.snoc {a b c : Nat} {ps : List Nat} (w : Way sections a ps b) (next : owner sections b = some c) : Way sections a (ps ++ [b]) c := by
  induction w with
  | here => exact .step next .here
  | step one _ ih => exact .step one (ih next)

private theorem Way.goes {a b : Nat} {ps : List Nat} (w : Way sections a ps b) (last : Goes sections gone b) : ∀ p ∈ ps, Goes sections gone p := by
  induction w with
  | here => simp
  | step one rest ih =>
    have more := ih last
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine .follows one ?_
      cases rest with
      | here => exact last
      | step => exact more _ (by simp)
    · exact more p mem

/-- Nothing in a set goes that `gone` misses and that holds each owner that could go. -/
private theorem stays {S : Nat → Prop} (out : ∀ n, S n → ¬gone n) (closed : ∀ n o, S n → owner sections n = some o → S o ∨ ¬Goes sections gone o) :
    ∀ n, S n → ¬Goes sections gone n := by
  intro n mem goes
  induction goes with
  | first h => exact out _ mem h
  | follows one rest ih =>
    rcases closed _ _ mem one with next | no
    · exact ih next
    · exact no rest

private theorem Way.next {a b : Nat} {ps : List Nat} (w : Way sections a ps b) : ∀ p ∈ ps, ∃ o, owner sections p = some o ∧ (o ∈ ps ∨ o = b) := by
  induction w with
  | here => simp
  | @step a c b ps one rest ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨c,one,?_⟩
      cases rest with
      | here => exact .inr rfl
      | step => exact .inl (by simp)
    · obtain ⟨o,next,at_⟩ := ih p mem
      exact ⟨o,next,at_.imp (List.mem_cons_of_mem _) id⟩

private theorem got_slice {α : Type} {s : Slice α} {i : Std.Usize} : Gives (Slice.index_usize s i) fun x => s.val[i.val]? = some x :=
  fun _ ran => ScanFrames.indexed ran

private theorem put {s : Slice Bool} {i : Std.Usize} {b : Bool} : Gives (Slice.update s i b) fun t => i.val < s.val.length ∧ t.val = s.val.set i.val b := by
  intro t ran
  unfold Slice.update at ran
  split at ran
  · simp at ran
  · rename_i x some_
    have := (show _ = t by simpa using ran)
    subst this
    exact ⟨(List.getElem?_eq_some_iff.mp (by simpa using some_)).choose,by simp⟩

private theorem has_set {m : List Bool} {i n : Nat} (inside : i < m.length) : Has (m.set i true) n ↔ n = i ∨ Has m n := by
  unfold Has
  by_cases same : i = n
  · subst same; simp [inside]
  · rw [List.getElem?_set_ne same]; simp [Ne.symm same]

private theorem flag : bald_elf_types.SHF_LINK_ORDER = ok 128#u64 := by
  unfold bald_elf_types.SHF_LINK_ORDER
  rw [Straight.shl _ _ (by decide)]; rfl

/-- One chain: it ends at a dropped section, or none of its sections goes. `ps` are the sections that it adds to `seen`. -/
private theorem owner_lost_exact (all : Slice bald_elf_abi.Shdr) (mask seen : Slice Bool) (start : Std.Usize)
    (known : ∀ n, Has seen.val n → ¬Has mask.val n → ¬Goes all.val (Has mask.val) n) :
    Gives (owner_lost all mask seen start) fun r => r.2.val.length = seen.val.length ∧ ∃ ps last, Way all.val start.val ps last ∧ ps.Nodup ∧
      (∀ p ∈ ps, ¬Has mask.val p) ∧ (∀ n, Has r.2.val n → Has seen.val n ∨ n ∈ ps) ∧
      if r.1 = true then Has mask.val last else ¬Goes all.val (Has mask.val) last ∧ ∀ p ∈ ps, ¬Goes all.val (Has mask.val) p := by
  unfold owner_lost owner_lost_loop
  refine .loops (fun x => x.1.val.length = seen.val.length ∧ ∃ ps, Way all.val start.val ps x.2.val ∧ ps.Nodup ∧ (∀ p ∈ ps, ¬Has mask.val p) ∧
    ∀ n, Has x.1.val n ↔ Has seen.val n ∨ n ∈ ps) (fun x here => ?_) ⟨rfl,[],.here,.nil,by simp,by simp⟩
  obtain ⟨now,at_⟩ := x
  obtain ⟨size,ps,way,once,clear,has⟩ := here
  dsimp only at size way clear has
  unfold owner_lost_loop.body
  -- The chain ends here if nothing that this section describes goes.
  have ends (no : ¬Has mask.val at_.val) (last : at_.val ∈ ps ∨ ¬Goes all.val (Has mask.val) at_.val) : ¬Goes all.val (Has mask.val) at_.val ∧
      ∀ p ∈ ps, ¬Goes all.val (Has mask.val) p := by
    have inner := stays (sections := all.val) (gone := Has mask.val) (S := (· ∈ ps)) clear (by
      intro n o mem next
      obtain ⟨o',next',at_'⟩ := way.next n mem
      obtain rfl := Option.some.inj (next.symm.trans next')
      rcases at_' with mem | rfl
      · exact .inl mem
      · rcases last with mem | no
        · exact .inl mem
        · exact .inr no)
    exact ⟨last.elim (inner _) id,inner⟩
  have stop {r : Bool × Slice Bool} (value : r.1 = false) (table : r.2 = now) (no : ¬Has mask.val at_.val)
      (last : at_.val ∈ ps ∨ ¬Goes all.val (Has mask.val) at_.val) : r.2.val.length = seen.val.length ∧ ∃ ps last, Way all.val start.val ps last ∧ ps.Nodup ∧
        (∀ p ∈ ps, ¬Has mask.val p) ∧ (∀ n, Has r.2.val n → Has seen.val n ∨ n ∈ ps) ∧
        if r.1 = true then Has mask.val last else ¬Goes all.val (Has mask.val) last ∧ ∀ p ∈ ps, ¬Goes all.val (Has mask.val) p :=
    ⟨by rw [table]; exact size,ps,_,way,once,clear,fun n h => (has n).mp (table ▸ h),by simp only [value,Bool.false_eq_true,ite_false]; exact ends no last⟩
  refine .step fun b load => ?_
  have load := got_slice b load
  split
  · rename_i yes
    exact .ret ⟨size,ps,_,way,once,clear,fun n h => (has n).mp h,by simpa [Has,yes] using load⟩
  rename_i no
  have no : ¬Has mask.val at_.val := by unfold Has; rw [load]; simpa using no
  refine .step fun s row => ?_
  have row := got_slice s row
  simp only [lift,bind_ok]
  refine .step fun b1 load1 => ?_
  have load1 := got_slice b1 load1
  have wide : (UScalar.cast .Usize s.sh_link : Std.Usize).val = s.sh_link.val := by simp
  split
  · rename_i yes
    refine .ret (stop rfl rfl no ?_)
    rcases (has at_.val).mp (by simpa [Has,yes] using load1) with old | mem
    · exact .inr (known _ old no)
    · exact .inl mem
  rename_i fresh
  have fresh : ¬Has now.val at_.val := by unfold Has; rw [load1]; simpa using fresh
  have alone (none_ : owner all.val at_.val = none) : ¬Goes all.val (Has mask.val) at_.val := by
    intro goes
    cases goes with
    | first h => exact no h
    | follows next _ => rw [none_] at next; cases next
  have clear_ : s.sh_flags &&& 128#u64 = 0#u64 ↔ s.sh_flags.val &&& 0x80 = 0 := by
    rw [UScalar.eq_equiv,UScalar.val_and]; rfl
  have zero : UScalar.cast .Usize s.sh_link = 0#usize ↔ s.sh_link.val = 0 := by rw [UScalar.eq_equiv,wide]; rfl
  have beyond : UScalar.cast .Usize s.sh_link ≥ Slice.len all ↔ all.val.length ≤ s.sh_link.val := by
    change (Slice.len all).val ≤ (UScalar.cast .Usize s.sh_link : Std.Usize).val ↔ _
    rw [wide]; rfl
  simp only [flag,bind_ok,clear_,zero,beyond]
  split
  · rename_i off
    exact .ret (stop rfl rfl no (.inr (alone (by simp [owner,row,off]))))
  rename_i on
  split
  · rename_i off
    exact .ret (stop rfl rfl no (.inr (alone (by simp [owner,row,off]))))
  rename_i some_
  split
  · rename_i off
    exact .ret (stop rfl rfl no (.inr (alone (by simp [owner,row,off]))))
  rename_i inside
  refine .step fun now' write => .ret ?_
  obtain ⟨room,is⟩ := put now' write
  dsimp only
  rw [wide]
  refine ⟨by rw [is,List.length_set]; exact size,ps ++ [at_.val],way.snoc (by simp [owner,row,on,some_]; omega),?_,?_,fun n => ?_⟩
  · rw [List.nodup_append]
    refine ⟨once,by simp,fun x mx y my => ?_⟩
    obtain rfl := List.mem_singleton.mp my
    rintro rfl
    exact fresh ((has _).mpr (.inr mx))
  · intro p mem
    rcases List.mem_append.mp mem with mem | mem
    · exact clear p mem
    · obtain rfl := List.mem_singleton.mp mem
      exact no
  · rw [is,has_set room,has]
    simp only [List.mem_append,List.mem_singleton]
    tauto

/-- Dropping one chain that ends at a dropped section adds just that chain. -/
private theorem drop_exact (file : bald_input_types.FileId) (all : Slice bald_elf_abi.Shdr) (live : Live) (mask : Slice Bool)
    (lost : alloc.vec.Vec bald_input_types.InputSectionId) (start : Std.Usize) {ps : List Nat} {last : Nat} (way : Way all.val start.val ps last)
    (once : ps.Nodup) (clear : ∀ p ∈ ps, ¬Has mask.val p) (ends : Has mask.val last) :
    Gives (drop_followers_loop0_loop0 file all mask live lost start) fun r => r.1.val.length = mask.val.length ∧
      ∀ n, Has r.1.val n ↔ Has mask.val n ∨ n ∈ ps := by
  unfold drop_followers_loop0_loop0
  refine .loops (fun x => x.1.val.length = mask.val.length ∧ ∃ before after, ps = before ++ after ∧ Way all.val x.2.2.val after last ∧
    ∀ n, Has x.1.val n ↔ Has mask.val n ∨ n ∈ before) (fun x here => ?_) ⟨rfl,[],ps,rfl,way,by simp⟩
  obtain ⟨now,lost,at_⟩ := x
  obtain ⟨size,before,after,rfl,way,has⟩ := here
  dsimp only at size way has
  unfold drop_followers_loop0_loop0.body
  refine .step fun b load => ?_
  have load := got_slice b load
  cases way with
  | here =>
    have : b = true := by
      have := (has at_.val).mpr (.inl ends)
      unfold Has at this
      rw [load] at this
      exact Option.some.inj this
    simp only [this,ite_true]
    exact .ret ⟨size,by simpa using has⟩
  | @step _ c _ rest next way =>
    have : b = false := by
      rw [Bool.eq_false_iff]
      rintro rfl
      rcases (has at_.val).mp load with old | mem
      · exact clear _ (by simp) old
      · exact (List.nodup_append.mp once).2.2 _ mem _ (by simp) rfl
    simp only [this,Bool.false_eq_true,ite_false]
    refine .step fun now' write => .step fun si _ => .step fun id _ => .step fun s row => .step fun i _ => ?_
    have row := got_slice s row
    obtain ⟨room,is⟩ := put now' write
    simp only [lift,bind_ok]
    refine .step fun lost' _ => .ret ?_
    have wide : (UScalar.cast .Usize s.sh_link : Std.Usize).val = s.sh_link.val := by simp
    dsimp only
    refine ⟨by rw [is,List.length_set]; exact size,before ++ [at_.val],rest,by simp,?_,fun n => ?_⟩
    · rw [wide]
      unfold owner at next
      rw [row] at next
      simp only [Option.bind_some] at next
      split at next
      · rw [Option.some.inj next]; exact way
      · cases next
    · rw [is,has_set room,has]
      simp only [List.mem_append,List.mem_singleton]
      tauto

private theorem Goes.mono {a c : Nat → Prop} (sub : ∀ n, a n → Goes sections c n) {n : Nat} (h : Goes sections a n) : Goes sections c n := by
  induction h with
  | first h => exact sub _ h
  | follows one _ ih => exact .follows one ih

private theorem step_range {r : core.ops.range.Range Std.Usize} : Gives (core.iter.range.IteratorRange.next core.iter.range.StepUsize r) fun x =>
    (x.1 = none → r.«end».val ≤ r.start.val) ∧ ∀ i, x.1 = some i → i = r.start ∧ x.2.start.val = r.start.val + 1 ∧ x.2.«end» = r.«end» := by
  intro x ran
  by_cases more : r.start.val < r.«end».val
  · obtain ⟨⟨a,b⟩,run,rfl,v,last⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec r more)
    obtain rfl := ok_injective (run.symm.trans ran)
    exact ⟨by simp,fun i h => ⟨(Option.some.inj h).symm,v,last⟩⟩
  · have : core.iter.range.IteratorRange.next core.iter.range.StepUsize r = ok (none,r) := by
      simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,more]
    obtain rfl := ok_injective (this.symm.trans ran)
    exact ⟨fun _ => by omega,by simp⟩

/-- The sweep drops a section exactly if it was dropped, or if it describes one that goes. -/
theorem drop_followers_exact (file : bald_input_types.FileId) (all : Slice bald_elf_abi.Shdr) (mask : Slice Bool) (live : Live)
    (sized : mask.val.length = all.val.length) : Gives (drop_followers file all mask live) fun r => r.2.val.length = mask.val.length ∧
      ∀ n, Has r.2.val n ↔ Goes all.val (Has mask.val) n := by
  unfold drop_followers
  refine .step fun seen fill => ?_
  have empty : ∀ n, ¬Has seen.val n := by
    obtain ⟨start,fill',same⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (Slice.len all) (by simp))
    obtain rfl := ok_injective (fill'.symm.trans fill)
    have same : start.val = List.replicate all.val.length false := same.1
    intro n h
    unfold Has at h
    rw [same] at h
    exact absurd (List.eq_of_mem_replicate (List.mem_of_getElem? h)) (by simp)
  unfold drop_followers_loop0
  refine .loops (fun x => x.1.«end».val = all.val.length ∧ x.2.1.val.length = mask.val.length ∧ (∀ n, Has mask.val n → Has x.2.1.val n) ∧
    (∀ n, Has x.2.1.val n → Goes all.val (Has mask.val) n) ∧ (∀ n, Has x.2.2.2.val n → ¬Has x.2.1.val n → ¬Goes all.val (Has x.2.1.val) n) ∧
    ∀ n < x.1.start.val, Goes all.val (Has mask.val) n → Has x.2.1.val n) (fun x here => ?_)
    ⟨by simp,rfl,fun _ h => h,fun _ h => .first h,fun n h => absurd h (empty n),fun n h => by simp at h⟩
  obtain ⟨range,now,lost,seen⟩ := x
  obtain ⟨stop,size,old,new,known,done_⟩ := here
  dsimp only at stop size old new known done_
  unfold drop_followers_loop0.body
  refine .step fun r next => ?_
  obtain ⟨o,range'⟩ := r
  obtain ⟨ended,goes⟩ := step_range _ next
  dsimp only at ended goes
  cases o with
  | none =>
    refine .ret ⟨size,fun n => ⟨new n,fun h => ?_⟩⟩
    by_cases inside : n < all.val.length
    · exact done_ n (by have := ended rfl; omega) h
    · cases h with
      | first h => exact old n h
      | follows next _ => simp [owner,List.getElem?_eq_none (Nat.le_of_not_lt inside)] at next
  | some start =>
    obtain ⟨rfl,on,same⟩ := goes start rfl
    simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry]
    refine .step fun r walk => ?_
    obtain ⟨b,s1⟩ := r
    obtain ⟨len,ps,last,way,once,clear,has,ends⟩ := owner_lost_exact all now _ _ known _ walk
    dsimp only at len has ends
    -- What goes with the old mask goes with the new one, and the other way round.
    have up {n} (h : Goes all.val (Has mask.val) n) : Goes all.val (Has now.val) n := h.mono fun n h => .first (old n h)
    cases b with
    | true =>
      simp only [ite_true] at ends ⊢
      refine .step fun r drop => .ret ?_
      obtain ⟨now',lost'⟩ := r
      obtain ⟨size',has'⟩ := drop_exact file all live now lost _ way once clear ends _ drop
      dsimp only at size' has' ⊢
      have way_goes := way.goes (new _ ends)
      have same_ {n} (h : Goes all.val (Has now'.val) n) : Goes all.val (Has now.val) n := h.mono fun n h => by
        rcases (has' n).mp h with h | mem
        · exact .first h
        · exact way.goes (.first ends) n mem
      refine ⟨by rw [same]; exact stop,size'.trans size,fun n h => (has' n).mpr (.inl (old n h)),fun n h => ?_,fun n seen_ no goes => ?_,fun n lt h => ?_⟩
      · rcases (has' n).mp h with h | mem
        · exact new n h
        · exact way_goes n mem
      · rcases has n seen_ with h | mem
        · exact known n h (fun h => no ((has' n).mpr (.inl h))) (same_ goes)
        · exact no ((has' n).mpr (.inr mem))
      · by_cases before : n < range.start.val
        · exact (has' n).mpr (.inl (done_ n before h))
        · obtain rfl : n = range.start.val := by change n < range'.start.val at lt; omega
          cases way with
          | here => exact (has' _).mpr (.inl ends)
          | step => exact (has' _).mpr (.inr (by simp))
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ends ⊢
      refine .ret ?_
      obtain ⟨end_,none_⟩ := ends
      refine ⟨by rw [same]; exact stop,size,old,new,fun n seen_ no => ?_,fun n lt h => ?_⟩
      · rcases has n seen_ with h | mem
        · exact known n h no
        · exact none_ n mem
      · by_cases before : n < range.start.val
        · exact done_ n before h
        · obtain rfl : n = range.start.val := by change n < range'.start.val at lt; omega
          cases way with
          | here => exact absurd (up h) end_
          | step => exact absurd (up h) (none_ _ (by simp))

#print axioms drop_followers_exact
end LinkOrderSweep
