import PeDirectoryMerge
import PartialLoop
import EachMut
import PeLinkRoom

/-! New offsets for all that moves to another output section, where the place behind that section is worse aligned. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_directory_merge PartialLoop EachMut
open PeLink.Meaning
namespace PePack
-- Each overflow mode has its own spelling of a difference.
set_option linter.unusedSimpArgs false

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- After `?` the value is there, or the function returns `None`. -/
private theorem went_on {α : Type} {o : Option α} {x : α} (h : core.option.Try.branch o = ok (.Continue x)) : o = some x := by
  cases o <;> simp_all [core.option.Try.branch]

private theorem gave_up {β : Type} {e : Option Never} {r : Option β} (h : core.option.FromResidual.from_residual β e = ok r) (x : β) : r ≠ some x := by
  cases e with
  | some n => cases n
  | none => rintro rfl; simp [core.option.FromResidual.from_residual] at h

/-- A multiple of the alignment from `v` on. -/
private theorem aligned (v a : Std.U64) :
    Gives (bald_arithmetic.checked_align_up v a) fun r => ∀ x : Std.U64, r = some x → a.val ∣ x.val ∧ v.val ≤ x.val := by
  unfold bald_arithmetic.checked_align_up
  split
  · exact Gives.ret (by simp)
  rename_i some_
  have pos : 0 < a.val := Nat.pos_of_ne_zero fun h => some_ (by scalar_tac)
  refine Gives.step fun m hm => ?_
  obtain ⟨m',hm',mv⟩ := Straight.result (Std.U64.rem_spec v (y := a) (by omega))
  obtain rfl : m = m' := by simpa using hm.symm.trans hm'
  split
  · refine Gives.ret fun x e => ?_
    obtain rfl : v = x := by simpa using e
    exact ⟨Nat.dvd_of_mod_eq_zero (mv.symm.trans rfl),Nat.le_refl _⟩
  · have less := Nat.mod_lt v.val pos
    obtain ⟨i,one,two,iv⟩ := Straight.minus64 a m (by omega)
    intro r hr x e
    subst e
    have add : Std.U64.checked_add v i = some x := by simp_all [lift]
    have s := Std.U64.checked_add_bv_spec v i
    rw [add] at s
    have xv : x.val = v.val+i.val := s.2.1
    have := Nat.mod_add_div v.val a.val
    exact ⟨⟨v.val/a.val+1,by rw [Nat.mul_add,Nat.mul_one]; omega⟩,by omega⟩

/-- `ts` is `cs` with new offsets from `e` on, one after another, and `last` is where they end. -/
inductive Packs : Nat → List Chunk → List Chunk → Nat → Prop
  | nil {e} : Packs e [] [] e
  | cons {e c t cs ts last} (same : t = {c with new := t.new}) (aligned : c.align.val ∣ t.new.val) (after : e ≤ t.new.val) (rest : Packs (t.new.val+c.size.val) cs ts last) :
      Packs e (c::cs) (t::ts) last

/-- **Every chunk gets room of its own.** -/
theorem pack_ok (chunks : Slice Chunk) (e raw : Std.U64) :
    Gives (pack chunks e raw) fun r => ∀ last raw_, r.1 = some (last,raw_) → Packs e.val chunks.val r.2.val last.val := by
  unfold pack
  refine Gives.step fun ⟨it,into⟩ hit => ?_
  obtain ⟨rfl,rfl⟩ : it = ⟨chunks,0⟩ ∧ into = fun x => x.slice := by
    have := hit.symm
    simp only [MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,core.slice.Slice.iter_mut] at this
    simpa using this
  refine Gives.step fun ⟨r,back⟩ hr => Gives.ret ?_
  revert hr
  unfold pack_loop
  generalize hp : (r,back) = p
  intro hr
  -- Whatever completes the rest completes the whole.
  have := Gives.loops (post := fun (p : Option (Std.U64 × Std.U64) × core.slice.iter.IterMut Chunk) => ∀ last raw_, p.1 = some (last,raw_) →
      Packs e.val chunks.val p.2.slice.val last.val)
    (fun (x : core.slice.iter.IterMut Chunk × (core.slice.iter.IterMut Chunk → core.slice.iter.IterMut Chunk) × Std.U64 × Std.U64) => x.1.slice = chunks ∧
      ∃ done : List Chunk, (∀ ts last, Packs x.2.2.1.val (chunks.val.drop x.1.i) ts last → Packs e.val chunks.val (done ++ ts) last) ∧
        ∀ t : core.slice.iter.IterMut Chunk, t.slice.val.length = chunks.val.length → (x.2.1 t).slice.val = done ++ t.slice.val.drop x.1.i)
    ?_ ⟨rfl,[],fun _ _ h => by simpa using h,by simp⟩ _ hr
  · subst hp; exact this
  rintro ⟨it,back,e1,raw1⟩ ⟨rfl,done,whole,returns⟩
  unfold pack_loop.body
  dsimp only at whole returns ⊢
  refine Gives.step fun ⟨o,it1,put⟩ hn => ?_
  obtain ⟨s,i⟩ := it
  rw [next_mut] at hn
  dsimp only at whole returns
  cases here : s.val[i]? with
  | none =>
    rw [here] at hn
    cases ok_inj hn
    have past : s.val.length ≤ i := List.getElem?_eq_none_iff.mp here
    refine Gives.ret fun last raw_ h => ?_
    cases h
    dsimp only
    rw [returns _ rfl]
    exact whole _ _ (by rw [List.drop_eq_nil_of_le past]; exact .nil)
  | some c =>
    rw [here] at hn
    cases ok_inj hn
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    dsimp only
    refine Gives.step fun o1 ho1 => Gives.step fun cf went => ?_
    split
    rotate_left
    · exact Gives.step fun _ up => Gives.ret fun _ _ h => (gave_up up _ h).elim
    rename_i a
    cases went_on went
    obtain ⟨dvd,from_⟩ := aligned _ _ _ ho1 _ rfl
    refine Gives.step fun o2 ho2 => Gives.step fun cf went2 => ?_
    split
    rotate_left
    · exact Gives.step fun _ up => Gives.ret fun _ _ h => (gave_up up _ h).elim
    rename_i b
    cases went_on went2
    have sum := Std.U64.checked_add_bv_spec a c.size
    have add : Std.U64.checked_add a c.size = some b := by simpa [lift] using ho2
    rw [add] at sum
    have bv : b.val = a.val+c.size.val := sum.2.1
    have next_ : ∃ done' : List Chunk, (∀ ts last, Packs b.val (s.val.drop (i+1)) ts last → Packs e.val s.val (done' ++ ts) last) ∧
        ∀ t : core.slice.iter.IterMut Chunk, t.slice.val.length = s.val.length → (back (EachMut.put i t (some {c with new := a}))).slice.val = done' ++ t.slice.val.drop (i+1) := by
      refine ⟨done ++ [{c with new := a}],fun ts last h => ?_,fun t len => ?_⟩
      · rw [List.append_assoc]
        refine whole _ _ ?_
        rw [List.drop_eq_getElem_cons lt,at_]
        exact .cons (t := {c with new := a}) rfl dvd from_ (bv ▸ h)
      · rw [returns _ (by simpa [EachMut.put,Slice.setAtNat] using len)]
        simp [EachMut.put,Slice.setAtNat,drop_set _ _ _ (len ▸ lt)]
    split
    · exact Gives.step fun _ _ => Gives.ret ⟨rfl,next_⟩
    · exact Gives.ret ⟨rfl,next_⟩

theorem Packs.length {e last : Nat} {cs ts : List Chunk} (h : Packs e cs ts last) : cs.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem Packs.at_ {e last : Nat} {cs ts : List Chunk} (h : Packs e cs ts last) :
    e ≤ last ∧ (∀ (i : Nat) (c : Chunk), cs[i]? = some c → ∃ t : Chunk, ts[i]? = some t ∧ c.align.val ∣ t.new.val ∧ e ≤ t.new.val ∧ t.new.val+c.size.val ≤ last) ∧
    ∀ (i j : Nat) (c t u : Chunk), i < j → cs[i]? = some c → ts[i]? = some t → ts[j]? = some u → t.new.val+c.size.val ≤ u.new.val := by
  induction h with
  | nil => simp
  | @cons e c t cs ts last _ dvd after rest ih =>
    obtain ⟨le,each_,order⟩ := ih
    refine ⟨by omega,?_,?_⟩
    · intro i d hd
      cases i with
      | zero => cases hd; exact ⟨t,rfl,dvd,after,le⟩
      | succ i =>
        obtain ⟨u,hu,du,eu,lu⟩ := each_ i d hd
        exact ⟨u,hu,du,by omega,lu⟩
    · intro i j d u v lt hd hu hv
      obtain ⟨j,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
      cases i with
      | zero =>
        cases hd; cases hu
        replace hv : ts[j]? = some v := by simpa using hv
        have len : j < cs.length := by rw [rest.length]; exact (List.getElem?_eq_some_iff.mp hv).1
        obtain ⟨w,hw,_,ew,_⟩ := each_ j _ (List.getElem?_eq_getElem len)
        cases hw.symm.trans hv
        exact ew
      | succ i => exact order i j d u v (by omega) hd hu hv

/-- In the words of the claim. `chunk` finds the chunk of each thing in section `s`, whose copies that ICF folded have the same. -/
theorem Packs.step {e last : Nat} {cs ts : List Chunk} (h : Packs e cs ts last) {y : Packed} {need : Key → Need} {s d n g f g' : Nat} {o : Nat × Nat} (chunk : Key → Nat)
    (ne : s ≠ d) (hs : y.outs[s]? = some (n,g)) (hd : y.outs[d]? = some (e,f)) (keeps : f ∣ g') (sorted : cs.Pairwise fun (a b : Chunk) => a.old.val ≤ b.old.val)
    (known : ∀ k p, y.spot k = some (s,p) → ∃ c : Chunk, cs[chunk k]? = some c ∧ c.old.val = p ∧ (need k).size ≤ c.size.val ∧ (need k).align ∣ c.align.val ∧ c.align.val ∣ g') :
    Packed.Step need y {outs := (y.outs.set d (last,g')).set s o, spot := fun j => (y.spot j).map fun (i,p) => if i = s then (d,((ts[chunk j]?).map (·.new.val)).getD 0) else (i,p)} := by
  obtain ⟨le,each_,order⟩ := h.at_
  refine .repack (fun j => ((ts[chunk j]?).map (·.new.val)).getD 0) ne hs hd ?_ le keeps ?_
  · intro k p hk
    obtain ⟨c,hc,_,size,align,wide⟩ := known k p hk
    obtain ⟨t,ht,dvd,from_,fits⟩ := each_ _ _ hc
    simp only [ht,Option.map_some,Option.getD_some]
    exact ⟨from_,by omega,Nat.dvd_trans align dvd,Nat.dvd_trans align wide⟩
  · intro k k' p p' hk hk' full _ apart
    obtain ⟨c,hc,old,size,_⟩ := known k p hk
    obtain ⟨c',hc',old',_⟩ := known k' p' hk'
    obtain ⟨t,ht,_⟩ := each_ _ _ hc
    obtain ⟨t',ht',_⟩ := each_ _ _ hc'
    simp only [ht,ht',Option.map_some,Option.getD_some]
    have lt : chunk k < chunk k' := by
      rcases Nat.lt_trichotomy (chunk k) (chunk k') with h | h | h
      · exact h
      · rw [h] at hc; cases hc.symm.trans hc'; omega
      · obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp hc
        obtain ⟨l',e'⟩ := List.getElem?_eq_some_iff.mp hc'
        have := List.pairwise_iff_getElem.mp sorted _ _ l' l h
        rw [e,e'] at this
        omega
    have := order _ _ c t t' lt hc ht ht'
    omega

#print axioms pack_ok
#print axioms Packs.step
end PePack
