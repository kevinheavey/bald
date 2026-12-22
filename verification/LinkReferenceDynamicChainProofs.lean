import LinkReferenceDynamicChainRun
import LinkReferenceDynamicCompareGotProofs

/-! Replace all predictions at once by actual loaded observations.
The execution relation quantifies separately over histories at each
instruction. The two programs need neither a common bias nor a common
history, code address, PLT position or dynamic symbol index. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Dynamic Relr.Elf

variable {j : Job} {b : ByteArray} {g : Group j b}

abbrev History (g : Group j b) := Member g → List Request

def live (g : Group j b) (h : History g) : View g :=
  ⟨fun o => fetch o.val (g.after o.val (h o)).mem,
   fun o e _ _ _ => e.readAt g o.val (h o),
   fun o p n _ => peek n (g.after o.val (h o)).mem p⟩

theorem dataAfter (g : Group j b) (o : Member g) (calls : List Request)
    {p n : Nat} (clean : Clean o.val p n) :
    peek n (g.after o.val calls).mem p = peek n o.val.mem p := by
  have valid := (((Lazy.group_sound g).2.2 o.val o.property).2.2.2.2 calls).1
  apply congrArg Relr.value
  apply List.map_congr_left
  intro i hi
  apply valid.outside
  intro r hr
  have lt := List.mem_range.mp hi
  have h := clean r hr
  omega

/-- A jump observes dispatch, a GOT load observes the actual word,
and instruction fetch and scalar reads recover their original bytes. -/
theorem loadedView (g : Group j b) (h : History g) : live g h = initial g := by
  unfold live initial
  congr 1
  · funext o
    exact fetchObjectAfter g o.property (h o)
  · funext o e site v resolved
    exact readObjectAfter o.property site resolved (h o)
  · funext o p n clean
    exact dataAfter g o (h o) clean

inductive Run (g : Group j b) : Cpu g → List Event → Nat → Prop where
  | halt {c n} (endOfRun : ∀ h, step (live g h) c = .ok (.halt n)) : Run g c [] n
  | next {c es t rest n} (one : ∀ h, step (live g h) c = .ok (.more es t))
      (later : Run g t rest n) : Run g c (es++rest) n

private theorem walkSound {fuel : Nat} {c : Cpu g} {es acc n}
    (ok : walk (initial g) fuel c acc = .ok (es,n)) :
    ∃ rest, es = acc.reverse ++ rest ∧ Run g c rest n := by
  induction fuel generalizing c acc with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk,refresh_eq] at ok
    split at ok
    · contradiction
    · rename_i k step
      cases ok
      exact ⟨[],by simp,.halt (fun h => by rw [loadedView]; exact step)⟩
    · rename_i xs t step
      obtain ⟨ys,eq,tail⟩ := ih ok
      exact ⟨xs++ys,by simp [eq],.next (fun h => by rw [loadedView]; exact step) tail⟩

theorem sound {fuel : Nat} {c : Cpu g} {es n}
    (ok : run (initial g) fuel c = .ok (es,n)) : Run g c es n := by
  obtain ⟨xs,eq,ran⟩ := walkSound ok
  simpa [eq] using ran

def Exits (g : Group j b) (es : List Event) (status : Nat) :=
  ∃ c, (∀ h, start g (live g h) = .ok c) ∧ Run g c es status

theorem exits {fuel es n} (ok : observe g fuel = .ok (es,n)) : Exits g es n := by
  unfold observe at ok
  obtain ⟨c,entry,exec⟩ := Dir.bound ok
  exact ⟨c,fun h => by rw [loadedView]; exact entry,sound exec⟩

/-- Every finite derivation has an exact instruction count. All
smaller budgets report exhaustion and every larger one gives the
same trace and status. The relation itself has no fuel parameter. -/
theorem duration {c : Cpu g} {es n} (h : Run g c es n) :
    ∃ steps, ∀ fuel rev, walk (initial g) fuel c rev =
      if steps ≤ fuel then .ok (rev.reverse ++ es,n) else .error exhausted := by
  induction h with
  | halt step =>
    have last := step (fun _ => [])
    rw [loadedView] at last
    refine ⟨1,fun fuel rev => ?_⟩
    cases fuel <;> simp [walk,refresh_eq,last]
  | next step _ ih =>
    obtain ⟨k,hk⟩ := ih
    have one := step (fun _ => [])
    rw [loadedView] at one
    refine ⟨k+1,fun fuel rev => ?_⟩
    cases fuel <;> simp [walk,refresh_eq,one,hk]

theorem timing {es n} (h : Exits g es n) :
    ∃ limit, ∀ fuel, observe g fuel =
      if limit ≤ fuel then .ok (es,n) else .error exhausted := by
  obtain ⟨c,entry,ran⟩ := h
  have beginAt := entry (fun _ => [])
  rw [loadedView] at beginAt
  obtain ⟨k,hk⟩ := duration ran
  exact ⟨k,fun fuel => by simp [observe,beginAt,run,bind,Except.bind,hk]⟩

theorem complete {es n} (h : Exits g es n) :
    ∃ limit, ∀ fuel ≥ limit, observe g fuel = .ok (es,n) := by
  obtain ⟨k,hk⟩ := timing h
  exact ⟨k,fun fuel ok => by rw [hk,ite_eq_left ok]⟩

theorem terminating {es n} : Exits g es n ↔ ∃ fuel, observe g fuel = .ok (es,n) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := complete h
    exact ⟨k,hk k (Nat.le_refl _)⟩
  · rintro ⟨_,ok⟩
    exact exits ok

theorem unique {es n xs m} (a : Exits g es n) (b : Exits g xs m) : es = xs ∧ n = m := by
  obtain ⟨i,hi⟩ := complete a
  obtain ⟨k,hk⟩ := complete b
  exact Prod.mk.inj (Except.ok.inj ((hi (max i k) (Nat.le_max_left ..)).symm.trans
    (hk (max i k) (Nat.le_max_right ..))))

private theorem matched {libs es n fuel} (a : Scope.Agreement j b libs)
    (called : es.any Event.called) (l : observe a.left fuel = .ok (es,n))
    (r : observe a.right fuel = .ok (es,n)) :
    ∃ cert, certify a n fuel = .ok cert ∧ cert.trace = es := by
  refine ⟨⟨a,es,called,l,r⟩,?_,rfl⟩
  unfold certify
  split <;> try grind
  rename_i xs u ys v hx hy
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (hx.symm.trans l))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (hy.symm.trans r))
  simp only [dite_eq_left called]
  rfl

/-- The executions can have different instruction counts. A common
budget can always be found when the terminating traces agree. -/
theorem certifyComplete {libs es n} (a : Scope.Agreement j b libs)
    (called : es.any Event.called) (left : Exits a.left es n) (right : Exits a.right es n) :
    ∃ limit, ∀ fuel ≥ limit, ∃ cert, certify a n fuel = .ok cert ∧ cert.trace = es := by
  obtain ⟨i,hi⟩ := complete left
  obtain ⟨k,hk⟩ := complete right
  exact ⟨max i k,fun fuel ok => matched a called (hi fuel (by omega)) (hk fuel (by omega))⟩

private theorem firstBudget (n : Nat) :
    ∃ i, n ≤ budget i ∧ ∀ k < i, budget k < n := by
  have enough : n ≤ budget n := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < defaultFuel))
  obtain ⟨i,enough⟩ : ∃ i, n ≤ budget i := ⟨_,enough⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ k < i, n ≤ budget k
    · obtain ⟨k,lt,hk⟩ := earlier
      exact ih k lt hk
    exact ⟨i,enough,fun k lt => Nat.lt_of_not_le fun hk => earlier ⟨k,lt,hk⟩⟩

/-- The unbounded driver's first sufficient attempt succeeds. Every
earlier attempt reports just the retryable budget error. -/
theorem searchComplete {libs es n} (a : Scope.Agreement j b libs)
    (called : es.any Event.called) (left : Exits a.left es n) (right : Exits a.right es n) :
    ∃ i, (∀ k < i, certify a n (budget k) = .error exhausted) ∧
      ∃ cert, certify a n (budget i) = .ok cert ∧ cert.trace = es := by
  obtain ⟨x,hx⟩ := timing left
  obtain ⟨y,hy⟩ := timing right
  obtain ⟨i,sufficient,short⟩ := firstBudget (max x y)
  refine ⟨i,?_,matched a called (by rw [hx,ite_eq_left (by omega)])
    (by rw [hy,ite_eq_left (by omega)])⟩
  intro k lt
  have less := short k lt
  have l := hx (budget k)
  have r := hy (budget k)
  unfold certify
  split <;> split at l <;> split at r <;> try grind
  all_goals change Except.error _ = Except.error exhausted
  all_goals grind

theorem sameExitAt {libs n fuel} (a : AgreementAt j b libs n fuel) :
    a.trace.any Event.called ∧ Exits a.left a.trace n ∧ Exits a.right a.trace n :=
  ⟨a.called,exits a.first,exits a.second⟩

theorem sameExit {libs n} (a : Agreement j b libs n) :
    a.trace.any Event.called ∧ Exits a.left a.trace n ∧ Exits a.right a.trace n :=
  sameExitAt a

end LinkReference.Dynamic.Compare.Chain
