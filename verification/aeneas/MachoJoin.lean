import MachoGather

/-! `join` in `bald-macho-section-merge` puts the groups of all threads into output sections, those with the same names behind each other. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got rounds indexed)
open MachoSteps (pushed next_is)
open MachoAppend (Holds)
open MachoRoutes (Bears inserted names_law)
open MachoSettle (kind picked output_is)
open MachoGather
open bald_macho_ids (AtomId)
namespace MachoJoin
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {rules : parallel.Rules} {all : List (AtomId × Sec)}

/-- **An output section without atoms yet**, and the groups that go into it. They have its names and type. -/
structure Ready (rules : parallel.Rules) (all : List (AtomId × Sec)) (t : bald_macho_core.OutSec) (gs : List parallel.Group) (count : Nat) : Prop where
  names : ∃ n, Bears t n ∧ ∀ g ∈ gs, Grouped rules all n g ∧ kind g.flags = kind t.flags
  empty : Holds t []
  zero : bald_macho_types.is_zerofill_type t.flags = ok t.zerofill
  count : count = total gs

/-- **All output sections**, with their groups and numbers of atoms. -/
structure Joins (rules : parallel.Rules) (all : List (AtomId × Sec)) (most : Nat) (os : List bald_macho_core.OutSec) (ms : List (alloc.vec.Vec parallel.Group)) (cs : List Std.Usize) : Prop where
  members : ms.length = os.length
  counts : cs.length = os.length
  /-- No section has more atoms than there are. -/
  most : ∀ c ∈ cs, c.val ≤ most
  ready : ∀ (k : Nat) t m c, os[k]? = some t → ms[k]? = some m → cs[k]? = some c → Ready rules all t m.val c.val

/-- The group `g` is in the section `p.1`, behind `p.2` atoms. -/
def Sits (ms : List (alloc.vec.Vec parallel.Group)) (g : parallel.Group) (p : Std.Usize × Std.Usize) : Prop :=
  ∃ m, ms[p.1.val]? = some m ∧ ∃ pre post, m.val = pre ++ g :: post ∧ p.2.val = total pre

/-- Sections only get more groups at their ends. -/
def Longer (old new : List (alloc.vec.Vec parallel.Group)) : Prop := ∀ (k : Nat) m, old[k]? = some m → ∃ m', new[k]? = some m' ∧ m.val <+: m'.val

theorem Longer.rfl {l : List (alloc.vec.Vec parallel.Group)} : Longer l l := fun _ m h => ⟨m,h,List.prefix_rfl⟩
theorem Longer.trans {a b c : List (alloc.vec.Vec parallel.Group)} (h : Longer a b) (k : Longer b c) : Longer a c := fun i m e => by
  obtain ⟨m1,e1,p1⟩ := h i m e
  obtain ⟨m2,e2,p2⟩ := k i m1 e1
  exact ⟨m2,e2,p1.trans p2⟩
theorem Sits.grow {old new : List (alloc.vec.Vec parallel.Group)} (h : Longer old new) {g p} : Sits old g p → Sits new g p := by
  rintro ⟨m,m_,pre,post,e,s⟩
  obtain ⟨m',m1,rest,e1⟩ := h _ m m_
  exact ⟨m',m1,pre,post++rest,by rw [← e1,e]; simp,s⟩

theorem owned {s : Str} {t : String} (run : Str.Insts.AllocBorrowToOwnedString.to_owned s = ok t) : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow t = ok s := by
  by_cases valid : s.utf8.IsValidUTF8
  · obtain ⟨t',h,k⟩ := Str.owned_borrow s valid
    obtain rfl := got (h.symm.trans run); exact k
  · unfold Str.utf8 at valid
    simp only [Str.Insts.AllocBorrowToOwnedString.to_owned,alloc.string.String.Insts.CoreConvertFromShared0Str.from,String.fromUTF8?] at run
    rw [dite_eq_right valid] at run
    simp at run

theorem bears_same {t : bald_macho_core.OutSec} {n m : Str × Str} (h : Bears t n) (k : Bears t m) : n = m :=
  Prod.ext (got ((owned h.1).symm.trans (owned k.1))) (got ((owned h.2).symm.trans (owned k.2)))

/-- **One group.** -/
theorem admit_is {j j' : parallel.Joined} {index : Std.Usize} {g : parallel.Group} {first : Sec} {n : Str × Str} {p : Std.Usize × Std.Usize} {most : Nat}
    (few : most+g.rows.val.length ≤ Std.Usize.max) (h : Joins rules all most j.output.val j.members.val j.counts.val) (group : Grouped rules all n g)
    (at_ : (∃ t, j.output.val[index.val]? = some t ∧ Bears t n) ∨ index.val = j.output.val.length) (run : parallel.admit j index g first n = ok (some p,j')) :
    Joins rules all (most+g.rows.val.length) j'.output.val j'.members.val j'.counts.val ∧ p.1 = index ∧ Sits j'.members.val g p ∧ Longer j.members.val j'.members.val ∧ j'.spans = j.spans ∧
      j.output.val <+: j'.output.val ∧ ∃ t, j'.output.val[index.val]? = some t ∧ Bears t n := by
  unfold parallel.admit at run
  obtain ⟨⟨v,v1,v2⟩,start,run1⟩ := step run
  have begin_ : Joins rules all most v.val v1.val v2.val ∧ Longer j.members.val v1.val ∧ j.output.val <+: v.val ∧ ∃ t, v.val[index.val]? = some t ∧ Bears t n := by
    by_cases new : index.val = j.output.val.length
    · rw [ite_eq_left (show index = alloc.vec.Vec.len j.output from UScalar.eq_of_val_eq new)] at start
      obtain ⟨t,t_,start⟩ := step start
      obtain ⟨w,w_,start⟩ := step start
      obtain ⟨w1,w1_,start⟩ := step start
      obtain ⟨w2,w2_,start⟩ := step start
      obtain ⟨rfl,rfl,rfl⟩ : w = v ∧ w1 = v1 ∧ w2 = v2 := by simpa using got start
      obtain ⟨b,empty,zero⟩ := output_is t_
      have old {α : Type} {l : List α} {a b : α} {k : Nat} (e : (l ++ [a])[k]? = some b) : (k < l.length ∧ l[k]? = some b) ∨ (k = l.length ∧ a = b) := by
        rcases Nat.lt_trichotomy k l.length with h | h | h
        · rw [List.getElem?_append_left h] at e; exact .inl ⟨h,e⟩
        · subst h; exact .inr ⟨rfl,by simpa using e⟩
        · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by simp; omega)] at e; simp at e
      have m1 := h.members
      have m2 := h.counts
      rw [pushed w_,pushed w1_,pushed w2_]
      refine ⟨⟨by simp [m1],by simp [m2],fun c m => ?_,fun k t' m c a1 a2 a3 => ?_⟩,fun k m e => ⟨m,?_,List.prefix_rfl⟩,List.prefix_append ..,t,by rw [new]; simp,b⟩
      · rcases List.mem_append.mp m with m | m
        · exact h.most c m
        · rw [List.mem_singleton.mp m]; exact Nat.zero_le _
      · rcases old a1 with ⟨l1,a1⟩ | ⟨l1,rfl⟩ <;> rcases old a2 with ⟨l2,a2⟩ | ⟨l2,rfl⟩ <;> rcases old a3 with ⟨l3,a3⟩ | ⟨l3,rfl⟩ <;> try omega
        · exact h.ready k t' m c a1 a2 a3
        · exact ⟨⟨n,b,by simp⟩,empty,zero,by simp [total]⟩
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
    · rw [ite_eq_right (show ¬ index = alloc.vec.Vec.len j.output from fun e => new (congrArg UScalar.val e))] at start
      obtain ⟨rfl,rfl,rfl⟩ : j.output = v ∧ j.members = v1 ∧ j.counts = v2 := by simpa using got start
      exact ⟨h,.rfl,List.prefix_rfl,at_.resolve_right new⟩
  obtain ⟨h1,longer,prefix_,t,t_,bears⟩ := begin_
  obtain ⟨t1,t1_,run2⟩ := step run1
  obtain rfl := Option.some.inj (t_.symm.trans (indexed (show Slice.index_usize v.slice index = ok t1 from t1_)))
  obtain ⟨x,x_,run3⟩ := step run2
  obtain rfl := got x_
  obtain ⟨y,y_,run4⟩ := step run3
  obtain rfl := got y_
  split at run4
  · simp at run4
  rename_i same
  have same : kind g.flags = kind t.flags := kinds (by simpa only [bne_iff_ne,ne_eq,Decidable.not_not] using same)
  obtain ⟨s,s_,run5⟩ := step run4
  have s_ := indexed (show Slice.index_usize v2.slice index = ok s from s_)
  obtain ⟨sum,sum_,run6⟩ := step run5
  obtain ⟨⟨s',back⟩,pick,run7⟩ := step run6
  obtain ⟨_,back_⟩ := picked pick
  obtain ⟨⟨m,back1⟩,pick1,run8⟩ := step run7
  obtain ⟨m_,back1_⟩ := picked pick1
  obtain ⟨w,w_,run9⟩ := step run8
  obtain ⟨rfl,rfl⟩ : (index,s) = p ∧ _ = j' := by simpa using got run9
  have ready := h1.ready index.val t m s t_ m_ s_
  have less := (List.getElem?_eq_some_iff.mp m_).1
  have less' : index.val < v2.val.length := (List.getElem?_eq_some_iff.mp s_).1
  have w_ := pushed w_
  have sum_ : sum.val = s.val+g.rows.val.length := by
    have := h1.most s (List.mem_of_getElem? s_)
    obtain ⟨z,z1,z2,z3⟩ := Straight.plusSize s (alloc.vec.Vec.len g.rows) (by show s.val+g.rows.val.length ≤ _; omega)
    obtain rfl : z = sum := by
      first
      | exact got (z1.symm.trans sum_)
      | exact z2.symm.trans (got sum_)
    exact z3
  refine ⟨⟨?_,?_,?_,fun k t' m' c a1 a2 a3 => ?_⟩,rfl,⟨w,?_,m.val,[],w_,ready.count⟩,longer.trans fun k m' e => ?_,rfl,prefix_,t,t_,bears⟩
  · show (back1 w).val.length = _
    rw [back1_,List.length_set]; exact h1.members
  · show (back sum).val.length = _
    rw [back_,List.length_set]; exact h1.counts
  · show ∀ c ∈ (back sum).val, _
    rw [back_]
    intro c m
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · have := h1.most c m; omega
    · have := h1.most s (List.mem_of_getElem? s_); omega
  · change (back1 w).val[k]? = _ at a2
    change (back sum).val[k]? = _ at a3
    rw [back1_] at a2
    rw [back_] at a3
    by_cases k_ : k = index.val
    · subst k_
      rw [List.getElem?_set_self less] at a2
      rw [List.getElem?_set_self less'] at a3
      obtain rfl := Option.some.inj a2
      obtain rfl := Option.some.inj a3
      obtain rfl := Option.some.inj (t_.symm.trans a1)
      obtain ⟨n',b',each⟩ := ready.names
      refine ⟨⟨n,bears,fun g' m' => ?_⟩,ready.empty,ready.zero,?_⟩
      · rw [w_] at m'
        rcases List.mem_append.mp m' with m' | m'
        · have same_ : n' = n := bears_same b' bears
          exact same_ ▸ each g' m'
        · obtain rfl := List.mem_singleton.mp m'; exact ⟨group,same⟩
      · rw [sum_,ready.count,w_]; simp [total]
    · rw [List.getElem?_set_ne (Ne.symm k_)] at a2 a3
      exact h1.ready k t' m' c a1 a2 a3
  · show (back1 w).val[index.val]? = _
    rw [back1_]; exact List.getElem?_set_self less
  · show ∃ x, (back1 w).val[k]? = _ ∧ _
    rw [back1_]
    by_cases k_ : k = index.val
    · subst k_
      obtain rfl := Option.some.inj (m_.symm.trans e)
      exact ⟨w,List.getElem?_set_self less,by rw [w_]; exact List.prefix_append ..⟩
    · exact ⟨m',by rw [List.getElem?_set_ne (Ne.symm k_)]; exact e,List.prefix_rfl⟩

/-- What the map from names to sections says. -/
def Known (by_name : std.collections.hash.map.HashMap (Str × Str) Std.Usize) (os : List bald_macho_core.OutSec) : Prop :=
  ∀ n i, (n,i) ∈ by_name.entries → ∃ t, os[i.val]? = some t ∧ Bears t n

theorem Known.grow {by_name} {old new : List bald_macho_core.OutSec} (h : Known by_name old) (more : old <+: new) : Known by_name new := by
  intro n i m
  obtain ⟨t,t_,b⟩ := h n i m
  obtain ⟨rest,rfl⟩ := more
  exact ⟨t,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp t_).1]; exact t_,b⟩

/-- **The groups of a thread.** -/
theorem groups_is {objects : Slice bald_macho_input.MachoObject} {groups : alloc.vec.Vec parallel.Group} {ns : List (Str × Str)} {j j' : parallel.Joined} {m m'} {own' : alloc.vec.Vec (Std.Usize × Std.Usize)}
    {most : Nat} (few : most+total groups.val ≤ Std.Usize.max) (real : ∀ x ∈ all, input objects x.1 = ok x.2) (gs : List.Forall₂ (Grouped rules all) ns groups.val)
    (h : Joins rules all most j.output.val j.members.val j.counts.val) (known : Known m j.output.val)
    (run : parallel.join_loop0_loop0 rules ⟨groups.slice,0⟩ objects rules.separate_cstrings rules.routing.sections rules.routing.segments j m (alloc.vec.Vec.new _) = ok (j',m',own',none)) :
    Joins rules all (most+total groups.val) j'.output.val j'.members.val j'.counts.val ∧ Known m' j'.output.val ∧ Longer j.members.val j'.members.val ∧ j'.spans = j.spans ∧
      List.Forall₂ (Sits j'.members.val) groups.val own'.val := by
  unfold parallel.join_loop0_loop0 at run
  have part (i : Nat) (g) (at_ : groups.val[i]? = some g) : total (groups.val.take (i+1)) = total (groups.val.take i)+g.rows.val.length := by
    rw [List.take_add_one,at_]; simp [total]
  have upto (i : Nat) : total (groups.val.take i) ≤ total groups.val := by
    conv_rhs => rw [← List.take_append_drop i groups.val]
    unfold total; rw [List.map_append,List.sum_append]; omega
  refine rounds (left := fun x => groups.val.length-x.1.i)
    (keeps := fun x => x.1.slice = groups.slice ∧ Joins rules all (most+total (groups.val.take x.1.i)) x.2.1.output.val x.2.1.members.val x.2.1.counts.val ∧ Known x.2.2.1 x.2.1.output.val ∧
      Longer j.members.val x.2.1.members.val ∧ x.2.1.spans = j.spans ∧ List.Forall₂ (Sits x.2.1.members.val) (groups.val.take x.1.i) x.2.2.2.val)
    (post := fun r => r.2.2.2 = none → Joins rules all (most+total groups.val) r.1.output.val r.1.members.val r.1.counts.val ∧ Known r.2.1 r.1.output.val ∧
      Longer j.members.val r.1.members.val ∧ r.1.spans = j.spans ∧ List.Forall₂ (Sits r.1.members.val) groups.val r.2.2.1.val) ?_ ?_ _ _
    ⟨rfl,by simpa [total] using h,known,.rfl,rfl,by simp⟩ run rfl
  · rintro ⟨it,j1,m1,own⟩ ⟨it',j2,m2,own2⟩ ⟨sl,h1,k1,l1,s1,f1⟩ one
    change parallel.join_loop0_loop0.body _ _ _ _ _ _ _ _ _ = _ at one
    unfold parallel.join_loop0_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl h1 k1 l1 s1 f1
    rcases next_is next with ⟨rfl,_⟩ | ⟨g,rfl,g_,sl',i'⟩
    · simp at one1
    rw [sl] at g_
    have g_ : groups.val[it.i]? = some g := g_
    have less := (List.getElem?_eq_some_iff.mp g_).1
    obtain ⟨r,r_,one2⟩ := step one1
    obtain ⟨first,first_,one3⟩ := step one2
    obtain ⟨⟨a,b⟩,names,one4⟩ := step one3
    obtain ⟨⟨e,back⟩,entry,one5⟩ := step one4
    obtain ⟨⟨index,back'⟩,insert,one6⟩ := step one5
    obtain ⟨⟨o1,j3⟩,admit,one7⟩ := step one6
    cases o1 with
    | none => simp [core.option.Try.branch] at one7
    | some p =>
    simp only [uncurry,core.option.Try.branch,bind_ok] at one7
    obtain ⟨own1,own1_,one8⟩ := step one7
    obtain ⟨rfl,rfl,rfl,rfl⟩ : it1 = it' ∧ j3 = j2 ∧ _ = m2 ∧ own1 = own2 := by simpa using got one8
    obtain ⟨n,n_⟩ : ∃ n, ns[it.i]? = some n := ⟨_,List.getElem?_eq_getElem (by rw [gs.length_eq]; exact less)⟩
    have group := MachoSteps.both_at gs n_ g_
    have r_ := indexed (show Slice.index_usize g.rows.slice 0#usize = ok r from r_)
    obtain ⟨sec,mem,_,_,name_,_⟩ := group.rows r (List.mem_of_getElem? r_)
    obtain rfl := got ((real _ mem).symm.trans first_)
    obtain rfl := got (name_.symm.trans names)
    have place : (∃ t, j1.output.val[index.val]? = some t ∧ Bears t (a,b)) ∨ index.val = j1.output.val.length := by
      rcases inserted names_law entry insert with ⟨mem,_⟩ | ⟨rfl,_⟩
      · exact .inl (k1 _ _ mem)
      · exact .inr rfl
    have most_ := upto (it.i+1)
    have part_ := part _ _ g_
    obtain ⟨h2,p_,sits,l2,s2,pre,t,t_,bears⟩ := admit_is (by omega) h1 group place admit
    refine ⟨⟨sl'.trans sl,?_,?_,l1.trans l2,s2.trans s1,?_⟩,by dsimp only; omega⟩
    · dsimp only; rw [i',part_,← Nat.add_assoc]; exact h2
    · intro n i m
      rcases inserted names_law entry insert with ⟨mem,same⟩ | ⟨rfl,same⟩
      · exact (k1.grow pre) n i (same ▸ m)
      · rcases List.mem_cons.mp (same ▸ m) with m | m
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj m; exact ⟨t,t_,bears⟩
        · exact (k1.grow pre) n i m
    · dsimp only
      rw [i',List.take_add_one,g_,pushed own1_]
      exact List.rel_append (f1.imp fun _ _ s => s.grow l2) (.cons sits .nil)
  · rintro ⟨it,j1,m1,own⟩ ⟨j2,m2,own2,o2⟩ ⟨sl,h1,k1,l1,s1,f1⟩ one fine
    obtain rfl : o2 = none := fine
    change parallel.join_loop0_loop0.body _ _ _ _ _ _ _ _ _ = _ at one
    unfold parallel.join_loop0_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    dsimp only at sl h1 k1 l1 s1 f1
    rcases next_is next with ⟨rfl,past⟩ | ⟨g,rfl,_⟩
    · obtain ⟨rfl,rfl,rfl⟩ : j1 = j2 ∧ m1 = m2 ∧ own = own2 := by simpa using got one1
      have past : groups.val.length ≤ it.i := by rw [sl] at past; exact past
      rw [List.take_of_length_le past] at h1 f1
      exact ⟨h1,k1,l1,s1,f1⟩
    · obtain ⟨_,_,one2⟩ := step one1
      obtain ⟨_,_,one3⟩ := step one2
      obtain ⟨⟨_,_⟩,_,one4⟩ := step one3
      obtain ⟨⟨_,_⟩,_,one5⟩ := step one4
      obtain ⟨⟨_,_⟩,_,one6⟩ := step one5
      obtain ⟨⟨o1,_⟩,_,one7⟩ := step one6
      cases o1 with
      | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at one7
      | some p =>
        simp only [uncurry,core.option.Try.branch,bind_ok] at one7
        obtain ⟨_,_,one8⟩ := step one7
        simp at one8

end MachoJoin
