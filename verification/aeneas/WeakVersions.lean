import RequiredVersions

/-! Which versions of `.gnu.version_r` the loader may miss. LLD marks a version weak if only weak imports have it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_dynsym
open PartialLoop (Gives)
open RequiredVersions (Library Version Table)
open core.slice.iter (IterMut)
namespace WeakVersions
set_option linter.unusedSimpArgs false

/-- A loop that puts `g x` in the place of each element `x`, and gathers `e`. -/
private theorem mutated {T E β : Type} (ls : Slice T) (g : T → T) (acc : E → T → E) (fin : IterMut T → (IterMut T → IterMut T) → E → β)
    {body : IterMut T → (IterMut T → IterMut T) → E → Result (ControlFlow (IterMut T × (IterMut T → IterMut T) × E) β)}
    (more : ∀ k back e x, ls.val[k]? = some x → Gives (body ⟨ls,k⟩ back e) fun r =>
      ∃ next, r = cont (⟨ls,k + 1⟩,next,acc e x) ∧ ∀ im, next im = back { im with slice := im.slice.setAtNat k (g x) })
    (stop : ∀ k back e, ls.val.length ≤ k → Gives (body ⟨ls,k⟩ back e) fun r => r = done (fin ⟨ls,k⟩ back e)) (e : E) :
    Gives (loop (fun (it,back,e) => body it back e) (⟨ls,0⟩,fun im => im,e)) fun out => ∃ k back, out = fin ⟨ls,k⟩ back (ls.val.foldl acc e) ∧
      ∀ im : IterMut T, im.slice.val.length = ls.val.length → (back im).slice.val = ls.val.map g := by
  refine Gives.loops (fun s => s.1.slice = ls ∧ s.1.i ≤ ls.val.length ∧ s.2.2 = (ls.val.take s.1.i).foldl acc e ∧ ∀ im : IterMut T,
    im.slice.val.length = ls.val.length → (s.2.1 im).slice.val = (ls.val.take s.1.i).map g ++ im.slice.val.drop s.1.i) ?_
    ⟨rfl,Nat.zero_le _,rfl,fun im _ => by simp⟩
  rintro ⟨⟨slice,k⟩,back,e'⟩ ⟨rfl,few,gathered,known⟩
  dsimp only at few known gathered ⊢
  subst gathered
  by_cases lt : k < slice.val.length
  · refine (more k back _ _ (List.getElem?_eq_getElem lt)).imp fun r ⟨next,is,put⟩ => ?_
    subst is
    refine ⟨rfl,lt,?_,fun im len => ?_⟩
    · dsimp only; rw [List.take_succ_eq_append_getElem lt,List.foldl_append]; rfl
    · dsimp only
      have is : ∀ x : T, (im.slice.setAtNat k x).val = im.slice.val.set k x := fun x => by simp [Slice.setAtNat]
      rw [put,known _ (by simp [is,len])]
      dsimp only
      rw [is,List.take_succ_eq_append_getElem lt,List.map_append,List.append_assoc]
      congr 1
      have in_ : k < (im.slice.val.set k (g slice.val[k])).length := by simp [len,lt]
      rw [List.drop_eq_getElem_cons in_,List.getElem_set_self,List.drop_set_of_lt (by omega)]
      rfl
  · refine (stop k back _ (Nat.le_of_not_lt lt)).imp fun r is => ?_
    subst is
    refine ⟨k,back,by dsimp only; rw [List.take_of_length_le (by omega)],fun im len => ?_⟩
    rw [known im len,List.take_of_length_le (by omega),List.drop_eq_nil_of_le (by omega),List.append_nil]

/-- The next element of a loop that changes them in place. -/
private theorem next_some {T : Type} (ls : Slice T) (k : Nat) {x : T} (h : ls.val[k]? = some x) :
    core.slice.iter.IteratorIterMut.next ⟨ls,k⟩ = ok (some x,⟨ls,k + 1⟩,fun im o => match o with | none => im | some y => { im with slice := im.slice.setAtNat k y }) := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  unfold core.slice.iter.IteratorIterMut.next
  rw [dite_eq_left (show k < ls.len by simpa using lt)]
  subst is; rfl

private theorem next_none {T : Type} (ls : Slice T) (k : Nat) (h : ls.val.length ≤ k) :
    core.slice.iter.IteratorIterMut.next ⟨ls,k⟩ = ok (none,⟨ls,k⟩,fun im _ => im) := by
  unfold core.slice.iter.IteratorIterMut.next
  rw [dite_eq_right (show ¬ k < ls.len by simpa using h)]

variable (bare strong : std.collections.hash.set.HashSet Std.U16)

/-- The flags of a version: a strong import has it, only weak ones do, or the link requires it of itself. -/
def flags (v : Version) : Std.U16 :=
  if v.index &&& 32767#u16 ∈ bare.keys then v.flags
  else if v.index &&& 32767#u16 ∈ strong.keys then v.flags &&& ~~~2#u16 else v.flags ||| 2#u16

theorem flags_rule (v : Version) : (flags bare strong v).bv =
    Relr.Dynamic.Incremental.Mir.flags v.flags.bv (decide (v.index &&& 32767#u16 ∈ bare.keys)) (decide (v.index &&& 32767#u16 ∈ strong.keys)) := by
  unfold flags Relr.Dynamic.Incremental.Mir.flags
  by_cases a : v.index &&& 32767#u16 ∈ bare.keys <;> by_cases b : v.index &&& 32767#u16 ∈ strong.keys <;> simp [a,b]

def marked (v : Version) : Version := { v with flags := flags bare strong v }
def marks (l : Library) : Library := { l with versions := .from (l.versions.val.map (marked bare strong)) (by simp) }

private theorem has (s : std.collections.hash.set.HashSet Std.U16) (n : Std.U16) :
    std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket Std.U16) core.cmp.EqU16 s n = ok (decide (n ∈ s.keys)) := by
  have := std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket Std.U16) core.cmp.EqU16 s n id (fun _ _ => rfl)
    fun x => (show core.cmp.EqU16.partialEqInst.eq x n = ok (decide (x = n)) by simp)
  simpa using this

private theorem versions_exact (vs : alloc.vec.Vec Version) (b : Bool) :
    Gives (imports.Requirements.weaken_loop0_loop0 ⟨vs.slice,0⟩ (fun im => im) b bare strong) fun r =>
      r.1 = vs.val.foldl (fun b v => b || flags bare strong v != v.flags) b ∧ (r.2.2 r.2.1).slice.val = vs.val.map (marked bare strong) := by
  unfold imports.Requirements.weaken_loop0_loop0
  refine (mutated vs.slice (marked bare strong) (fun b v => b || flags bare strong v != v.flags) (fun it back b => (b,it,fun im => back im)) ?_ ?_ b).imp ?_
  · intro k back e v at_
    unfold imports.Requirements.weaken_loop0_loop0.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value ((next_some _ _ at_).symm.trans got)
    simp only [lift,bind_ok,bind_tc_ok,has]
    show Gives (if decide (v.index &&& 32767#u16 ∈ bare.keys) = true then _ else _) _
    by_cases own : v.index &&& 32767#u16 ∈ bare.keys
    · have same : flags bare strong v = v.flags := by simp only [flags,own,ite_true]
      rw [ite_eq_left (by simpa using own)]
      refine Gives.ret ⟨_,by rw [same]; simp; rfl,fun im => ?_⟩
      rw [show marked bare strong v = v by simp only [marked,same]]
    · rw [ite_eq_right (by simpa using own)]
      by_cases used : v.index &&& 32767#u16 ∈ strong.keys
      · have is : flags bare strong v = v.flags &&& ~~~2#u16 := by simp only [flags,own,used,ite_true,ite_false]
        rw [ite_eq_left (by simpa using used)]
        refine Gives.step fun p e => ?_
        obtain rfl := YieldLoop.same_value e
        exact Gives.ret ⟨_,by rw [is],fun im => by dsimp only [marked]; rw [is]⟩
      · have is : flags bare strong v = v.flags ||| 2#u16 := by simp only [flags,own,used,ite_false]
        rw [ite_eq_right (by simpa using used)]
        refine Gives.step fun p e => ?_
        obtain rfl := YieldLoop.same_value e
        exact Gives.ret ⟨_,by rw [is],fun im => by dsimp only [marked]; rw [is]⟩
  · intro k back e past
    unfold imports.Requirements.weaken_loop0_loop0.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value ((next_none _ _ past).symm.trans got)
    exact Gives.ret rfl
  · rintro r ⟨k,back,rfl,all_⟩
    exact ⟨rfl,all_ _ rfl⟩

private theorem same_vec {T : Type} {v w : alloc.vec.Vec T} (h : v.val = w.val) : v = w := by
  cases v with | mk a => cases w with | mk b => rw [Slice.ext a b h]

private theorem gathers {T : Type} (p : T → Bool) (xs : List T) (b : Bool) : xs.foldl (fun b x => b || p x) b = (b || xs.any p) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,List.any_cons,Bool.or_assoc]

/-- **Weak versions.** Each version is weak exactly if no strong import has it, but for those that the link requires of itself. Nothing
else changes, and the patch notices if anything does. -/
theorem weaken_exact (t : Table) : Gives (t.weaken strong) fun after =>
    after.next = t.next ∧ after.libraries.val = t.libraries.val.map (marks t.bare strong) ∧
      (after.changed = false → t.changed = false ∧ after.libraries.val = t.libraries.val) := by
  unfold imports.Requirements.weaken
  refine Gives.step fun ⟨it,out⟩ e => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value (show ok _ = _ from e))
  refine Gives.step fun ⟨b,back⟩ ran => ?_
  let odd (l : Library) : Bool := l.versions.val.any fun v => flags t.bare strong v != v.flags
  have all_ : b = t.libraries.val.foldl (fun b l => b || odd l) t.changed ∧ back.slice.val = t.libraries.val.map (marks t.bare strong) := by
    revert ran
    refine (show Gives _ (fun r : Bool × IterMut Library => r.1 = t.libraries.val.foldl (fun b l => b || odd l) t.changed ∧
      r.2.slice.val = t.libraries.val.map (marks t.bare strong)) from ?_) (b,back)
    unfold imports.Requirements.weaken_loop0
    refine (mutated t.libraries.slice (marks t.bare strong) (fun b l => b || odd l) (fun it back b => (b,back it)) ?_ ?_ t.changed).imp ?_
    · intro k back e l at_
      unfold imports.Requirements.weaken_loop0.body
      refine Gives.step fun r got => ?_
      obtain rfl := YieldLoop.same_value ((next_some _ _ at_).symm.trans got)
      dsimp only
      refine Gives.step fun ⟨it,out⟩ e => ?_
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value (show ok _ = _ from e))
      refine Gives.step fun ⟨b,im,put⟩ ran => ?_
      obtain ⟨one,two⟩ := versions_exact _ _ _ _ _ ran
      dsimp only at one two ⊢
      refine Gives.ret ⟨_,by rw [one,gathers],fun im => ?_⟩
      dsimp only [marks]
      congr 3
      exact congrArg (fun v => ({ l with versions := v } : Library)) (same_vec (v := ⟨(put _).slice⟩) (two.trans (alloc.vec.Vec.from_val _ _).symm))
    · intro k back e past
      unfold imports.Requirements.weaken_loop0.body
      refine Gives.step fun r got => ?_
      obtain rfl := YieldLoop.same_value ((next_none _ _ past).symm.trans got)
      exact Gives.ret rfl
    · rintro r ⟨k,back,rfl,all_⟩
      exact ⟨rfl,all_ _ rfl⟩
  obtain ⟨one,two⟩ := all_
  refine Gives.ret ⟨rfl,two,fun quiet => ?_⟩
  dsimp only at quiet
  rw [one,gathers,Bool.or_eq_false_iff] at quiet
  refine ⟨quiet.1,two.trans ?_⟩
  refine (List.map_congr_left fun l m => ?_).trans (List.map_id _)
  have none_ := List.any_eq_false.mp quiet.2 l m
  have same : l.versions.val.map (marked t.bare strong) = l.versions.val := by
    refine (List.map_congr_left fun v mv => ?_).trans (List.map_id _)
    have := List.any_eq_false.mp (show (l.versions.val.any fun v => flags t.bare strong v != v.flags) = false from Bool.eq_false_of_ne_true none_) v mv
    have : flags t.bare strong v = v.flags := UScalar.eq_of_val_eq (by simpa using this)
    show marked t.bare strong v = v
    simp only [marked,this]
  have versions : (marks t.bare strong l).versions = l.versions := same_vec ((alloc.vec.Vec.from_val _ _).trans same)
  exact (show marks t.bare strong l = { l with versions := (marks t.bare strong l).versions } from rfl).trans (by rw [versions]; rfl)

#print axioms weaken_exact
#print axioms flags_rule
end WeakVersions
