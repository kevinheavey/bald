import PeStays
import EachMut
import LowCount

/-! Where an object's placements have that of a section: Bald counts the bits before it. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_placements PartialLoop
open LowestBit (ones)
open PeStays (sections)
open LowCount (count_low shl_one has_bit wide)
namespace PeSlots
-- The two overflow modes take different branches of some proofs.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

abbrev Blocks := List (Std.U64 × Std.U32)

/-- Each block has the number of sections with a placement in those before it. -/
def Counted (blocks : Blocks) : Prop := ∀ (b : Nat) (x : Std.U64 × Std.U32), blocks[b]? = some x → x.2.val = (sections 0 (blocks.take b)).length

theorem sections_append (at_ : Nat) (a b : Blocks) : sections at_ (a++b) = sections at_ a ++ sections (at_+a.length) b := by
  induction a generalizing at_ with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append,sections,ih,List.append_assoc,List.length_cons,show at_+1+a.length = at_+(a.length+1) by omega]

theorem sections_within {at_ n : Nat} {blocks : Blocks} (h : n ∈ sections at_ blocks) : 64*at_ ≤ n ∧ n < 64*(at_+blocks.length) := by
  induction blocks generalizing at_ with
  | nil => cases h
  | cons x blocks ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp (List.mem_filter.mp hz).1
      simp only [List.length_cons]; omega
    · have := ih h
      simp only [List.length_cons]; omega

private theorem idx_at {l a b : List Nat} {n : Nat} (is : l = a ++ n :: b) (new : n ∉ a) : l.idxOf? n = some a.length := by
  subst is
  induction a with
  | nil => simp [List.idxOf?_cons]
  | cons x a ih =>
    obtain ⟨ne,rest⟩ := not_or.mp (mt List.mem_cons.mpr new)
    simp [List.idxOf?_cons,ih rest,Ne.symm ne]

/-- The set bits below a set one come first. -/
private theorem ones_split {w z : Nat} (small : z < 64) (set_ : w.testBit z = true) : ∃ rest, ones w = (List.range z).filter w.testBit ++ z :: rest := by
  refine ⟨((List.range (63-z)).map (z+1+·)).filter w.testBit,?_⟩
  unfold ones
  rw [show List.range 64 = List.range z ++ z :: (List.range (63-z)).map (z+1+·) by
    rw [show 64 = z+(1+(63-z)) by omega,List.range_add,List.range_add]
    simp [Function.comp_def,Nat.add_assoc],List.filter_append,List.filter_cons_of_pos set_]

/-- **The place of a section among the placements.** None if it has no placement of its own. -/
theorem get_ok (s : Slots) (n : Std.Usize) (counted : Counted s.blocks.val) (room : (sections 0 s.blocks.val).length ≤ Std.Usize.max) :
    Gives (s.get n) fun r => r.map (·.val) = (sections 0 s.blocks.val).idxOf? n.val := by
  unfold Slots.get
  dsimp only
  refine Gives.step fun i hi => ?_
  have iv : i.val = n.val/64 := by
    obtain ⟨q,run,qv⟩ := Straight.result (Std.Usize.div_spec n (y := 64#usize) (by simp))
    obtain rfl := SliceParts.ok_same (hi.symm.trans run)
    simpa using qv
  refine Gives.step fun o ho => ?_
  have ho : o = s.blocks.val[i.val]? := by
    have := SliceParts.ok_same (show ok _ = ok o from ho)
    rw [← this]
    simp [core.slice.index.SliceIndexUsizeSlice,alloc.vec.Vec.deref]
  -- No block beyond the last one.
  cases at_ : s.blocks.val[i.val]? with
  | none =>
    rw [ho,at_]
    have past := List.getElem?_eq_none_iff.mp at_
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
    refine Gives.ret ?_
    rw [List.idxOf?_eq_none_iff.mpr fun h => by have := sections_within h; omega]
    rfl
  | some x =>
    rw [ho,at_]
    obtain ⟨own,before⟩ := x
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have bv : before.val = (sections 0 (s.blocks.val.take i.val)).length := counted _ _ at_
    simp only [core.option.Try.branch,bind_ok]
    refine Gives.step fun z hz => ?_
    have zv : z.val = n.val%64 := by
      obtain ⟨q,run,qv⟩ := Straight.result (Std.Usize.rem_spec n (y := 64#usize) (by simp))
      obtain rfl := SliceParts.ok_same (hz.symm.trans run)
      simpa using qv
    have zl : z.val < 64 := by omega
    refine Gives.step fun bit hbit => ?_
    obtain ⟨p,shl,shl',bitv⟩ := shl_one z zl
    have : p = bit := by first | exact SliceParts.ok_same (shl.symm.trans hbit) | exact shl'.symm.trans (SliceParts.ok_same hbit)
    subst this
    refine Gives.step fun masked hm => ?_
    obtain rfl := SliceParts.ok_same (show ok _ = ok masked from hm)
    have cut : s.blocks.val = s.blocks.val.take i.val ++ (own,before) :: s.blocks.val.drop (i.val+1) := by
      rw [← (List.getElem?_eq_some_iff.mp at_).2,← List.drop_eq_getElem_cons lt,List.take_append_drop]
    have parts : sections 0 s.blocks.val = sections 0 (s.blocks.val.take i.val) ++ ((ones own.val).map (64*i.val+·) ++ sections (i.val+1) (s.blocks.val.drop (i.val+1))) := by
      conv_lhs => rw [cut,sections_append]
      simp only [sections,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt),Nat.zero_add]
    have nv : n.val = 64*i.val+z.val := by omega
    have fresh : n.val ∉ sections 0 (s.blocks.val.take i.val) := fun h => by
      have := sections_within h
      simp only [List.length_take] at this
      omega
    have test : ((own &&& p) != 0#u64) = own.val.testBit z.val := has_bit own p z.val bitv
    rw [test]
    unfold core.bool.Bool.then
    cases set_ : own.val.testBit z.val with
    | false =>
      refine Gives.ret ?_
      rw [List.idxOf?_eq_none_iff.mpr fun h => ?_]
      · rfl
      rw [parts] at h
      rcases List.mem_append.mp h with h | h
      · exact fresh h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨y,hy,e⟩ := List.mem_map.mp h
          obtain rfl : y = z.val := by omega
          have := (List.mem_filter.mp hy).2
          rw [set_] at this; cases this
        · have := sections_within h
          omega
    | true =>
      obtain ⟨rest,split_⟩ := ones_split zl set_
      have at' := idx_at (l := sections 0 s.blocks.val) (n := n.val) (a := sections 0 (s.blocks.val.take i.val) ++ ((List.range z.val).filter own.val.testBit).map (64*i.val+·))
        (b := rest.map (64*i.val+·) ++ sections (i.val+1) (s.blocks.val.drop (i.val+1))) (by rw [parts,split_,nv]; simp) (fun h => by
          rcases List.mem_append.mp h with h | h
          · exact fresh h
          · obtain ⟨y,hy,e⟩ := List.mem_map.mp h
            have := List.mem_range.mp (List.mem_filter.mp hy).1
            omega)
      rw [at']
      refine Gives.step (m := Slots.get.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once (before,own,p) ()) fun k hk => Gives.ret ?_
      have pos : 1 ≤ p.val := by rw [bitv]; exact Nat.one_le_two_pow
      obtain ⟨low,sub,sub',lv⟩ := Straight.minus64 p 1#u64 (by simpa using pos)
      have cnt : (core.num.U64.count_ones (own &&& low)).val = ((List.range z.val).filter own.val.testBit).length := count_low own low z.val zl (by rw [lv,bitv]; rfl)
      have total := congrArg List.length parts
      rw [split_] at total
      simp only [List.length_append,List.length_map,List.length_cons] at total
      obtain ⟨sum,add,add',sv⟩ := Straight.plusSize (UScalar.cast .Usize before) (UScalar.cast .Usize (core.num.U64.count_ones (own &&& low))) (by rw [wide,wide,cnt,bv]; omega)
      have : sum = k := by
        simp only [Slots.get.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once,uncurry_apply_pair,sub,sub',lift,bind_ok,add,add'] at hk
        exact SliceParts.ok_same hk
      subst this
      simp only [Option.map_some,sv,wide,cnt,bv,List.length_append,List.length_map]

/-! ## The numbers -/

/-- The blocks matter only by their bits. -/
theorem sections_bits {at_ : Nat} {a b : Blocks} (h : a.map (·.1) = b.map (·.1)) : sections at_ a = sections at_ b := by
  induction a generalizing at_ b with
  | nil => cases b with | nil => rfl | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [sections,h.1,ih h.2]

private theorem counts (w : Std.U64) : (core.num.U64.count_ones w).val = (ones w.val).length := by
  rw [← wide,Wasm.Marks.scalarOnes]; rfl

/-- **Bald counts the sections before each block.** -/
theorem count_ok (s : Slots) (room : (sections 0 s.blocks.val).length ≤ Std.U32.max) : Gives s.count fun r => r.blocks.val.map (·.1) = s.blocks.val.map (·.1) ∧ Counted r.blocks.val := by
  unfold Slots.count
  refine Gives.step fun ⟨it,back0⟩ h => ?_
  obtain ⟨rfl,rfl⟩ : it = ⟨s.blocks.slice,0⟩ ∧ back0 = fun it => ⟨it.slice⟩ := by
    have : ok ((⟨s.blocks.slice,0⟩ : core.slice.iter.IterMut (Std.U64 × Std.U32)),fun (it : core.slice.iter.IterMut (Std.U64 × Std.U32)) => (⟨it.slice⟩ : alloc.vec.Vec (Std.U64 × Std.U32))) = ok (it,back0) := h
    simpa [eq_comm] using this
  dsimp only
  have same : s.blocks.slice.val = s.blocks.val := rfl
  refine Gives.step fun back hback => Gives.ret ?_
  revert hback back
  unfold Slots.count_loop
  refine Gives.loops (fun (x : core.slice.iter.IterMut (Std.U64 × Std.U32) × (core.slice.iter.IterMut (Std.U64 × Std.U32) → core.slice.iter.IterMut (Std.U64 × Std.U32)) × Std.U32) =>
    x.1.slice = s.blocks.slice ∧ ∃ out : Blocks, out.map (·.1) = (s.blocks.val.take x.1.i).map (·.1) ∧ EachMut.Ahead x.2.1 x.1.i s.blocks.val.length out ∧ Counted out ∧ x.2.2.val = (sections 0 out).length)
    ?_ ⟨rfl,[],by simp,EachMut.Ahead.start _,fun b x h => by simp at h,rfl⟩
  rintro ⟨⟨v,i⟩,back,count⟩ ⟨rfl,out,bits,ahead,counted,cv⟩
  dsimp only at bits ahead cv ⊢
  unfold Slots.count_loop.body
  rw [EachMut.next_mut]
  cases here : s.blocks.slice.val[i]? with
  | none =>
    simp only [bind_ok]
    refine Gives.ret ?_
    have past := List.getElem?_eq_none_iff.mp here
    have e := ahead ⟨s.blocks.slice,i⟩ rfl
    rw [List.drop_eq_nil_of_le past,List.append_nil] at e
    rw [List.take_of_length_le (same ▸ past)] at bits
    change (back ⟨s.blocks.slice,i⟩).slice.val.map _ = _ ∧ Counted (back ⟨s.blocks.slice,i⟩).slice.val
    rw [e]
    exact ⟨bits,counted⟩
  | some x =>
    obtain ⟨own,old⟩ := x
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    have next_ : (s.blocks.val.take (i+1)).map (·.1) = (out++[(own,count)]).map (·.1) := by
      rw [List.take_succ_eq_append_getElem (same ▸ lt),List.map_append,List.map_append,bits]
      congr 1
      change [(s.blocks.slice.val[i]).1] = [own]
      rw [at_]
    have long : out.length = i := by
      have := congrArg List.length bits
      simp only [List.length_map,List.length_take] at this
      have : i < s.blocks.val.length := same ▸ lt
      omega
    have more : (sections 0 (out++[(own,count)])).length = (sections 0 out).length + (ones own.val).length := by
      rw [sections_append]; simp [sections]
    have fits : count.val + (core.num.U64.count_ones own).val ≤ Std.U32.max := by
      rw [counts,cv,← more,← sections_bits next_]
      refine Nat.le_trans ?_ room
      conv_rhs => rw [← List.take_append_drop (i+1) s.blocks.val,sections_append,List.length_append]
      omega
    simp only [bind_ok]
    refine Gives.step fun c hc => Gives.step fun count1 h1 => Gives.ret ?_
    obtain rfl := SliceParts.ok_same (show ok _ = ok c from hc)
    obtain ⟨sum,add,add',sv⟩ := Straight.plus32 count (core.num.U64.count_ones own) fits
    have : sum = count1 := by first | exact SliceParts.ok_same (add.symm.trans h1) | exact add'.symm.trans (SliceParts.ok_same h1)
    subst this
    refine ⟨rfl,out++[(own,count)],next_.symm,ahead.more (same ▸ lt) (own,count),?_,by rw [sv,counts,cv,more]⟩
    intro b x hb
    rcases Nat.lt_trichotomy b out.length with l | e | g
    · rw [List.getElem?_append_left l] at hb
      rw [List.take_append_of_le_length (Nat.le_of_lt l)]
      exact counted b x hb
    · subst e
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hb
      cases hb
      rw [List.take_left' rfl]
      exact cv
    · rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb

#print axioms get_ok
#print axioms count_ok
end PeSlots
