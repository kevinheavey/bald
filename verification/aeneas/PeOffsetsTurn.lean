import PeOffsets
import PartialLoop
import PeLinkRoom

/-! The offsets of input sections where their output sections alternate, or where some start later than the one before ends. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_section_offsets PartialLoop
open bald_pe_write_plan (OutSec)
open OffsetRuns PeOffsets PeLink.Meaning
namespace PeOffsetsTurn
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedSimpArgs false

/-- One contribution at `v`, behind all that is in the section. `late` is how much later than there it may start. -/
structure Put (late : Nat) (n : Needs) (os os' : OutSec) (v : Std.U64) : Prop where
  after : os.size.val ≤ v.val
  offset : 2^n.align.val ∣ v.val
  size : os'.size.val = v.val+n.reserved.val
  keeps : os.align.val ∣ os'.align.val
  power : ∃ k < 64, os'.align.val = 2^k
  near : late = 0 → n.group.val = 0 → v.val = (piece n).at_ os.size.val

inductive Turns (late : Nat) : List Row → List Needs → List OutSec → List Std.U64 → List OutSec → Prop
  | nil {ns oss} : Turns late [] ns oss [] oss
  | cons {c cs n ns oss os os' v vs oss'} (here : oss[out c]? = some os) (put : Put late n os os' v) (rest : Turns late cs ns (oss.set (out c) os') vs oss') :
      Turns late (c::cs) (n::ns) oss (v::vs) oss'

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- The most room that a contribution can take. -/
def cost (late word : Nat) (n : Needs) : Nat := (piece n).most+word+late

private theorem got_slice {α : Type} {s : Slice α} {i : Std.Usize} : Gives (Slice.index_usize s i) fun x => s.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

private theorem got_slice_mut {α : Type} {s : Slice α} {i : Std.Usize} :
    Gives (Slice.index_mut_usize s i) fun r => s.val[i.val]? = some r.1 ∧ ∀ y, (r.2 y).val = s.val.set i.val y := by
  unfold Slice.index_mut_usize
  refine Gives.step fun x ran => Gives.ret ⟨got_slice x ran,fun y => ?_⟩
  simp

/-- The next element and its number. -/
private theorem next_numbered {α : Type} (s : Slice α) (i : Nat) (count : Std.Usize) (cv : count.val = i) :
    match s.val[i]? with
    | some x => ∃ next_ : Std.Usize, next_.val = i+1 ∧ core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,i⟩,count⟩ =
        ok (some (count,x),⟨⟨s,i+1⟩,next_⟩)
    | none => core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,i⟩,count⟩ = ok (none,⟨⟨s,i⟩,count⟩) := by
  cases here : s.val[i]? with
  | none =>
    have := LoopRounds.noItem s i (List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp here))
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,this]
  | some x =>
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have cap : s.val.length ≤ Std.Usize.max := s.property
    obtain ⟨step,_⟩ := LoopRounds.item s i x (s.val.drop (i+1)) (by rw [List.drop_eq_getElem_cons lt,is])
    obtain ⟨next_,plus,_,nv⟩ := Straight.plusSize count 1#usize (show count.val+1 ≤ _ by omega)
    exact ⟨next_,by rw [nv,cv]; rfl,by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,plus]⟩

theorem in_turn {T : Type} (inst : core.ops.function.FnMut T (Std.Usize × bald_pe_write_types.OutputSectionId × Std.U64) Std.U64) (cs : Slice Row) (ns : Slice Needs)
    (oss : Slice OutSec) (word : Std.U64) (t : T) (late : Nat)
    (start : ∀ t i o e, Gives (inst.call_mut t (i,o,e)) fun r => e.val ≤ r.1.val ∧ r.1.val ≤ e.val+late) (wide : ∃ k < 64, word.val = 2^k)
    (small : ∀ n ∈ ns.val, n.align.val < 64) (aligns : ∀ s ∈ oss.val, ∃ k < 64, s.align.val = 2^k)
    (room : ∀ s ∈ oss.val, s.size.val+(ns.val.map (cost late word.val)).sum < 2^64) :
    Gives (offsets_in_turn inst cs ns oss word t) fun r => Turns late cs.val ns.val oss.val r.1.val r.2.val := by
  unfold offsets_in_turn
  refine Gives.step fun it hit => Gives.step fun it' hit' => ?_
  obtain rfl : it = ⟨cs,0⟩ := by simpa [core.slice.Slice.iter] using hit.symm
  obtain rfl : it' = ⟨⟨cs,0⟩,0#usize⟩ := by
    have : ok (⟨⟨cs,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Row)) = ok it' := hit'
    simpa using this.symm
  unfold offsets_in_turn_loop
  -- Whatever completes the rest completes the whole.
  refine Gives.loops (fun (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Row) × Slice OutSec × T × Std.U8 × alloc.vec.Vec Std.U64) =>
    x.1.iter.slice = cs ∧ x.1.count.val = x.1.iter.i ∧ (∀ s ∈ x.2.1.val, ∃ k < 64, s.align.val = 2^k) ∧
    (∀ s ∈ x.2.1.val, s.size.val+((ns.val.drop x.1.iter.i).map (cost late word.val)).sum < 2^64) ∧
    ∀ vs oss', Turns late (cs.val.drop x.1.iter.i) (ns.val.drop x.1.iter.i) x.2.1.val vs oss' → Turns late cs.val ns.val oss.val (x.2.2.2.2.val ++ vs) oss') ?_
    ⟨rfl,rfl,aligns,by simpa using room,fun vs _ h => by simpa [alloc.vec.Vec.with_capacity] using h⟩
  rintro ⟨⟨⟨s,i0⟩,count⟩,os1,t,begun,vs1⟩ ⟨rfl,cv,aligns,room,whole⟩
  dsimp only at cv aligns room whole ⊢
  unfold offsets_in_turn_loop.body
  have next_ := next_numbered s i0 count cv
  cases at_ : s.val[i0]? with
  | none =>
    rw [at_] at next_
    rw [next_,bind_ok]
    refine Gives.ret ?_
    have := whole [] os1.val (by rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp at_)]; exact .nil)
    simpa using this
  | some c =>
    rw [at_] at next_
    obtain ⟨count1,c1,next_⟩ := next_
    rw [next_,bind_ok]
    obtain ⟨r1,out_,r3⟩ := c
    dsimp only
    refine Gives.step fun n hneed => Gives.step fun i hi => ?_
    have hneed := got_slice _ hneed
    have iv : i.val = out (r1,out_,r3) := by
      have : UScalar.cast .Usize out_ = i := by simpa [bald_pe_write_types.OutputSectionId.index] using hi
      exact this ▸ rfl
    refine Gives.step fun ⟨os,back⟩ hg => ?_
    obtain ⟨here,back_⟩ := got_slice_mut _ hg
    dsimp only at here back_ ⊢
    refine Gives.step fun ⟨from_,t1⟩ hf => ?_
    obtain ⟨lo,hi_⟩ := start _ _ _ _ _ hf
    dsimp only at lo hi_ ⊢
    rw [cv] at hneed
    obtain ⟨nlt,nis⟩ := List.getElem?_eq_some_iff.mp hneed
    have mem : n ∈ ns.val := nis ▸ List.getElem_mem nlt
    have osmem : os ∈ os1.val := List.mem_of_getElem? here
    have bound_ := room os osmem
    rw [List.drop_eq_getElem_cons nlt,nis,List.map_cons,List.sum_cons] at bound_
    obtain ⟨p,shl,shl',pv⟩ := shifted n.align (small n mem)
    refine Gives.step fun al hal => ?_
    have hal : al = p := by simp_all [lift]
    subst hal
    obtain ⟨j,jl,jv⟩ := aligns os osmem
    obtain ⟨w,wl,wv⟩ := wide
    -- The alignment that the contribution gets.
    refine Gives.step fun ⟨t2,begun2,it3,i1,al1⟩ hg2 => ?_
    have key : t2 = t1 ∧ it3 = ⟨⟨s,i0+1⟩,count1⟩ ∧ (∃ k < 64, al1.val = 2^k ∧ n.align.val ≤ k ∧ 2^k ≤ 2^n.align.val+word.val) ∧ os.align.val ∣ i1.val ∧ (∃ k < 64, i1.val = 2^k) ∧
        (n.group.val = 0 → al1 = al) := by
      have old : ∃ k < 64, al.val = 2^k ∧ n.align.val ≤ k ∧ 2^k ≤ 2^n.align.val+word.val := ⟨n.align.val,small n mem,pv,Nat.le_refl _,by omega⟩
      split at hg2
      · rename_i group
        obtain ⟨b,_,hg2⟩ := bound hg2
        obtain ⟨⟨x1,x2,x3⟩,hx,hg2⟩ := bound hg2
        obtain ⟨e1,_,e3,e4,e5⟩ : t1 = t2 ∧ x1 = begun2 ∧ (⟨⟨s,i0+1⟩,count1⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Row)) = it3 ∧ x2 = i1 ∧ x3 = al1 := by
          simpa using hg2
        have no : ¬n.group.val = 0 := fun h => by
          have : n.group = 0#u8 := UScalar.eq_of_val_eq (h.trans rfl)
          simp [this] at group
        split at hx
        · obtain ⟨b2,_,hx⟩ := bound hx
          obtain ⟨m1,hm1,hx⟩ := bound hx
          obtain ⟨m2,hm2,hx⟩ := bound hx
          obtain ⟨_,e6,e7⟩ : b2 = x1 ∧ m2 = x2 ∧ m1 = x3 := by simpa using hx
          obtain rfl := e6.trans e4
          obtain rfl := e7.trans e5
          have m1v : m1.val = max al.val word.val := by
            have : core.cmp.impls.OrdU64.max al word = m1 := by simpa [lift] using hm1
            rw [← this]; simp
          have m2v : m2.val = max os.align.val m1.val := by
            have : core.cmp.impls.OrdU64.max os.align m1 = m2 := by simpa [lift] using hm2
            rw [← this]; simp
          have m1p : ∃ k < 64, m1.val = 2^k ∧ n.align.val ≤ k ∧ 2^k ≤ 2^n.align.val+word.val := by
            rcases Nat.le_total al.val word.val with le | le
            · refine ⟨w,wl,by omega,?_,by omega⟩
              rw [pv,wv] at le
              exact (Nat.pow_le_pow_iff_right (by omega)).mp le
            · exact ⟨n.align.val,small n mem,by omega,Nat.le_refl _,by omega⟩
          obtain ⟨k,kl,kv,_⟩ := id m1p
          refine ⟨e1.symm,e3.symm,m1p,?_,?_,fun h => (no h).elim⟩
          · rcases Nat.le_total os.align.val m1.val with le | le
            · rw [show m2.val = m1.val by omega,jv,kv]
              rw [jv,kv] at le
              exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by omega)).mp le)
            · rw [show m2.val = os.align.val by omega]
          · rcases Nat.le_total os.align.val m1.val with le | le
            · exact ⟨k,kl,by omega⟩
            · exact ⟨j,jl,by omega⟩
        · obtain ⟨_,e6,e7⟩ : begun = x1 ∧ os.align = x2 ∧ al = x3 := by simpa using hx
          obtain rfl := e6.trans e4
          obtain rfl := e7.trans e5
          exact ⟨e1.symm,e3.symm,old,Nat.dvd_refl _,⟨j,jl,jv⟩,fun _ => rfl⟩
      · cases ok_inj hg2
        exact ⟨rfl,rfl,old,Nat.dvd_refl _,⟨j,jl,jv⟩,fun _ => rfl⟩
    obtain ⟨rfl,rfl,⟨k,kl,kv,kn,km⟩,keeps,power,plain⟩ := key
    -- Its room.
    obtain ⟨kb,kbv⟩ : ∃ b : Std.U8, b.val = k := ⟨⟨BitVec.ofNat 8 k⟩,by change k % 256 = k; omega⟩
    have most_ : (piece {n with align := kb}).most ≤ (piece n).most+word.val := by simp only [Piece.most,piece,kbv]; omega
    obtain ⟨off,os2,run,offv,rfl_,sizev,_⟩ := give_ok {os with align := i1} from_ al1 {n with align := kb} (by simpa [kbv] using kl) (by simpa [kbv] using kv) (by
      unfold cost at bound_; omega)
    have run : give_room {os with align := i1} from_ al1 n = ok (off,os2) := run
    refine Gives.step (m := give_room {os with align := i1} from_ al1 n) fun ⟨off',os2'⟩ e => ?_
    cases ok_inj (run.symm.trans e)
    refine Gives.step fun vs2 hv => Gives.ret ?_
    have hv := pushed _ hv
    obtain ⟨from_le,dvd,_⟩ := Piece.spec (piece {n with align := kb}) from_.val
    have after_le := after_most (piece {n with align := kb}) from_.val
    have at_off : off.val = (piece {n with align := kb}).at_ from_.val := offv
    have align2 : os2.align.val = i1.val := by rw [rfl_]
    have put : Put late n os os2 off := by
      refine ⟨?_,?_,?_,align2 ▸ keeps,align2 ▸ power,?_⟩
      · rw [at_off]; omega
      · rw [at_off]
        exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by simpa [piece,kbv] using kn)) dvd
      · rw [sizev,at_off]; rfl
      · intro z group
        have e1 : from_.val = os.size.val := by omega
        have e2 : kb.val = n.align.val := by
          have := congrArg UScalar.val (plain group)
          rw [kv,pv] at this
          rw [kbv]
          exact Nat.pow_right_injective (Nat.le_refl 2) this
        rw [at_off,e1]
        unfold piece Piece.at_
        rw [e2]
    have len := (List.getElem?_eq_some_iff.mp at_)
    have set_ := back_ os2
    refine ⟨rfl,c1,?_,?_,fun vs oss' h => ?_⟩
    · intro z hs
      rw [set_] at hs
      rcases List.mem_or_eq_of_mem_set hs with h | rfl
      · exact aligns z h
      · exact align2 ▸ power
    · intro z hs
      rw [set_] at hs
      change z.size.val+((ns.val.drop (i0+1)).map (cost late word.val)).sum < 2^64
      have own : cost late word.val n = (piece n).most+word.val+late := rfl
      rcases List.mem_or_eq_of_mem_set hs with h | rfl
      · have := room z h
        rw [List.drop_eq_getElem_cons nlt,nis,List.map_cons,List.sum_cons] at this
        omega
      · have : z.size.val ≤ os.size.val+(piece n).most+word.val+late := by rw [sizev]; omega
        omega
    · rw [set_] at h
      rw [hv,List.append_assoc]
      refine whole _ _ ?_
      rw [List.drop_eq_getElem_cons len.1,len.2,List.drop_eq_getElem_cons nlt,nis]
      exact .cons (iv ▸ here) put (iv ▸ h)

/-! ## In the words of the claim -/

/-- The output sections as the claim sees them. -/
def sections (oss : List OutSec) : List (Nat × Nat) := oss.map fun os => (os.size.val,os.align.val)

/-- **Each contribution gets a place behind all that is there.** `key` is what a contribution is. -/
theorem Turns.steps {late : Nat} {cs : List Row} {ns : List Needs} {oss oss' : List OutSec} {vs : List Std.U64} (h : Turns late cs ns oss vs oss') {need : Key → Need} :
    ∀ (key : Nat → Key) (y : Packed), y.outs = sections oss → (∀ i j, i < cs.length → j < cs.length → key i = key j → i = j) →
    (∀ (j : Nat) (n : Needs), j < cs.length → ns[j]? = some n → (need (key j)).size ≤ n.reserved.val ∧ (need (key j)).align ∣ 2^n.align.val) →
    (∀ (j : Nat) (c : Row) (n : Needs) (os : OutSec), cs[j]? = some c → ns[j]? = some n → oss[out c]? = some os → 2^n.align.val ∣ os.align.val) →
    ∃ z, Packed.Steps need y z ∧ z.outs = sections oss' ∧ (∀ (j : Nat) (c : Row) (v : Std.U64), cs[j]? = some c → vs[j]? = some v → z.spot (key j) = some (out c,v.val)) ∧
      ∀ k, (∀ j < cs.length, key j ≠ k) → z.spot k = y.spot k := by
  induction h with
  | nil => exact fun _ y hy _ _ _ => ⟨y,.none y,hy,by simp,fun _ _ => rfl⟩
  | @cons c cs n ns oss os os' v vs oss' here put _ ih =>
    intro key y hy once known room
    obtain ⟨size,align⟩ := known 0 n (by simp) rfl
    have at_ : y.outs[out c]? = some (os.size.val,os.align.val) := by rw [hy]; simp [sections,here]
    have dvd := Nat.dvd_trans align (Nat.dvd_trans (room 0 c n os rfl rfl here) put.keeps)
    have first : Packed.Step need y _ := .give (k := key 0) (n' := os'.size.val) (g' := os'.align.val) at_ put.after (by rw [put.size]; omega) (Nat.dvd_trans align put.offset) dvd put.keeps
    obtain ⟨z,steps,outs,own,others⟩ := ih (fun j => key (j+1))
      {outs := y.outs.set (out c) (os'.size.val,os'.align.val), spot := fun j => if j = key 0 then some (out c,v.val) else y.spot j} (by simp [hy,sections,List.map_set])
      (fun i j hi hj e => by have := once (i+1) (j+1) (by simpa using hi) (by simpa using hj) e; omega)
      (fun j m lt hm => known (j+1) m (by simpa using lt) hm) (fun j d m s hd hm hs => by
        by_cases e : out c = out d
        · rw [← e] at hs
          have lt := (List.getElem?_eq_some_iff.mp here).1
          rw [List.getElem?_set_self lt] at hs
          cases hs
          exact Nat.dvd_trans (room (j+1) d m os hd hm (e ▸ here)) put.keeps
        · rw [List.getElem?_set_ne e] at hs
          exact room (j+1) d m s hd hm hs)
    refine ⟨z,.step first steps,outs,?_,?_⟩
    · intro j d w hd hw
      cases j with
      | zero =>
        cases hd; cases hw
        rw [others (key 0) fun j lt e => by have := once (j+1) 0 (by simpa using lt) (by simp) e; omega]
        simp
      | succ j => exact own j d w hd hw
    · intro k no
      rw [others k fun j lt => no (j+1) (by simpa using lt)]
      have := no 0 (by simp)
      simp [Ne.symm this]

#print axioms in_turn
#print axioms Turns.steps
end PeOffsetsTurn
