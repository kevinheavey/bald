import TraceOwn
import TraceStarts

/-! What Bald adds to the joined table for its own code, and how large the table is. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable TraceOwn TraceMove
namespace TracePlan
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A row that Bald may add: its place in the section, its size, how to read its steps, and the steps. -/
abbrev Item := Std.U64 × Std.U32 × Std.U8 × Std.U8 × Slice Std.U8
abbrev Items := core.array.iter.IntoIter Item 2#usize

def rowOf (section_ : bald_layout_merge_types.OutputSectionId) (x : Item) : Synthetic := ⟨section_,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩

/-- Bytes of the steps of these rows. -/
def stepBytes (rows : List Synthetic) : Nat := (rows.map fun f => f.fres.val.length).sum

/-- What one round of either loop does. -/
def Adds (section_ : bald_layout_merge_types.OutputSectionId)
    (body : Items → alloc.vec.Vec Synthetic → Std.U64 → Result (ControlFlow (Items × alloc.vec.Vec Synthetic × Std.U64) (alloc.vec.Vec Synthetic × Std.U64))) : Prop :=
  (∀ v i, body ⟨[]⟩ v i = ok (.done (v,i))) ∧
  ∀ x xs v i c, i.val+x.2.2.2.2.val.length < 2^64 → body ⟨x::xs⟩ v i = ok c →
    c = .cont (⟨xs⟩,v,i) ∨ ∃ v1 i1, v1.val = v.val++[rowOf section_ x] ∧ i1.val = i.val+x.2.2.2.2.val.length ∧ c = .cont (⟨xs⟩,v1,i1)

/-- Some of these rows follow, and their bytes count. -/
theorem adds_all {section_ : bald_layout_merge_types.OutputSectionId} {body} (adds : Adds section_ body) : ∀ (xs : List Item) (v v' : alloc.vec.Vec Synthetic) (i i' : Std.U64),
    i.val+(xs.map fun x => x.2.2.2.2.val.length).sum < 2^64 → loop (fun (x : Items × alloc.vec.Vec Synthetic × Std.U64) => body x.1 x.2.1 x.2.2) (⟨xs⟩,v,i) = ok (v',i') →
      ∃ new, v'.val = v.val++new ∧ i'.val = i.val+stepBytes new ∧ new.Sublist (xs.map (rowOf section_)) := by
  intro xs
  induction xs with
  | nil =>
    intro v v' i i' _ ran
    rw [LoopRounds.last (adds.1 v i)] at ran
    cases ok_inj ran
    exact ⟨[],by simp,by simp [stepBytes],by simp⟩
  | cons x xs ih =>
    intro v v' i i' small ran
    simp only [List.map_cons,List.sum_cons] at small
    rcases round ran with body_ | ⟨z,body_,rest⟩
    · rcases adds.2 x xs v i _ (by omega) body_ with no | ⟨_,_,_,_,no⟩ <;> cases no
    · rcases adds.2 x xs v i _ (by omega) body_ with is | ⟨v1,i1,h1,h2,is⟩
      · cases is
        obtain ⟨new,a,b,c⟩ := ih v v' i i' (by omega) rest
        exact ⟨new,a,b,c.cons _⟩
      · cases is
        obtain ⟨new,a,b,c⟩ := ih v1 v' i1 i' (by omega) rest
        exact ⟨rowOf section_ x::new,by rw [a,h1]; simp,by rw [b,h2]; simp [stepBytes,rowOf]; omega,c.cons_cons _⟩

theorem lazy_adds (section_ : bald_layout_merge_types.OutputSectionId) : Adds section_ (Plan.add_x86_64_ibt_lazy_loop.body section_) := by
  refine ⟨fun v i => ?_,fun x xs v i c small ran => ?_⟩
  · unfold Plan.add_x86_64_ibt_lazy_loop.body
    rw [show core.array.iter.IntoIter.next (⟨[]⟩ : Items) = ok (none,⟨[]⟩) from rfl,bind_ok]; rfl
  · unfold Plan.add_x86_64_ibt_lazy_loop.body at ran
    replace ran := peel (show core.array.iter.IntoIter.next (⟨x::xs⟩ : Items) = ok (some x,⟨xs⟩) from rfl) ran
    obtain ⟨offset,size,info,rep,fres⟩ := x
    simp only [uncurry] at ran
    dsimp only at ran small
    split at ran
    · replace ran := peel (m := lift _) rfl ran
      have cast : (UScalar.cast .U64 (Slice.len fres)).val = fres.val.length := by rw [TraceKeep.size64,Slice.len_val]
      obtain ⟨i3,s,w,sum_⟩ := Straight.plus64 i (UScalar.cast .U64 (Slice.len fres)) (by rw [cast]; scalar_tac)
      take ran as s w
      obtain ⟨v1,push,ran⟩ := bound ran
      exact .inr ⟨v1,i3,TraceTable.pushed push,by rw [sum_,cast],(ok_inj ran).symm⟩
    · exact .inl (ok_inj ran).symm

theorem plt_adds (section_ : bald_layout_merge_types.OutputSectionId) : Adds section_ (Plan.add_x86_64_plt_loop.body section_) := by
  refine ⟨fun v i => ?_,fun x xs v i c small ran => ?_⟩
  · unfold Plan.add_x86_64_plt_loop.body
    rw [show core.array.iter.IntoIter.next (⟨[]⟩ : Items) = ok (none,⟨[]⟩) from rfl,bind_ok]; rfl
  · unfold Plan.add_x86_64_plt_loop.body at ran
    replace ran := peel (show core.array.iter.IntoIter.next (⟨x::xs⟩ : Items) = ok (some x,⟨xs⟩) from rfl) ran
    obtain ⟨offset,size,info,rep,fres⟩ := x
    simp only [uncurry] at ran
    dsimp only at ran small
    split at ran
    · exact .inl (ok_inj ran).symm
    · replace ran := peel (m := lift _) rfl ran
      have cast : (UScalar.cast .U64 (Slice.len fres)).val = fres.val.length := by rw [TraceKeep.size64,Slice.len_val]
      obtain ⟨i3,s,w,sum_⟩ := Straight.plus64 i (UScalar.cast .U64 (Slice.len fres)) (by rw [cast]; scalar_tac)
      take ran as s w
      obtain ⟨v1,push,ran⟩ := bound ran
      exact .inr ⟨v1,i3,TraceTable.pushed push,by rw [sum_,cast],(ok_inj ran).symm⟩

/-- These are the only steps that Bald makes, and all of them have one byte for the distance and three in all. -/
def Known (x : Item) : Prop := (x.2.2.1 = 0#u8 ∨ x.2.2.1 = FDE_PCMASK) ∧
  (x.2.2.2.2 = Plan.add_x86_64_ibt_lazy.HEADER ∨ x.2.2.2.2 = Plan.add_x86_64_ibt_lazy.ENTRY ∨ x.2.2.2.2 = Plan.add_x86_64_plt.PLT0 ∨ x.2.2.2.2 = Plan.add_x86_64_plt.IBT_PLT0 ∨
    x.2.2.2.2 = Plan.add_x86_64_plt.PLTN ∨ x.2.2.2.2 = Plan.add_x86_64_plt.IBT_PLTN)

theorem known_proper {x : Item} (known : Known x) (version : Nat) (section_ : bald_layout_merge_types.OutputSectionId) : Proper version (rowOf section_ x) := by
  obtain ⟨offset,size,info,rep,fres⟩ := x
  obtain ⟨info_,fres_⟩ := known
  dsimp only at info_ fres_
  have wide : width (own version (rowOf section_ (offset,size,info,rep,fres))) = some 1 := by
    have : info.val%16 = 0 := by rcases info_ with rfl | rfl <;> [skip; unfold FDE_PCMASK] <;> decide
    unfold own rowOf
    dsimp only
    split <;> (rw [info_width,this]; rfl)
  have steps : fres.val.length < 65536 ∧ SystemLink.Traces.stepsEnd (LinkBytes.bytes fres.val) 1 fres.val.length (fres.val.length/3) 0 = some fres.val.length := by
    rcases fres_ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [unfold Plan.add_x86_64_ibt_lazy.HEADER; unfold Plan.add_x86_64_ibt_lazy.ENTRY; unfold Plan.add_x86_64_plt.PLT0; unfold Plan.add_x86_64_plt.IBT_PLT0; unfold Plan.add_x86_64_plt.PLTN;
        unfold Plan.add_x86_64_plt.IBT_PLTN] <;> unfold CFA_SP <;> decide +kernel
  exact ⟨⟨1,wide,steps.2⟩,steps.1⟩

theorem known_short {x : Item} (known : Known x) : x.2.2.2.2.val.length ≤ 9 := by
  obtain ⟨offset,size,info,rep,fres⟩ := x
  obtain ⟨_,fres_⟩ := known
  dsimp only at fres_ ⊢
  rcases fres_ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    [unfold Plan.add_x86_64_ibt_lazy.HEADER; unfold Plan.add_x86_64_ibt_lazy.ENTRY; unfold Plan.add_x86_64_plt.PLT0; unfold Plan.add_x86_64_plt.IBT_PLT0; unfold Plan.add_x86_64_plt.PLTN;
      unfold Plan.add_x86_64_plt.IBT_PLTN] <;> decide

/-- What Bald does to the joined table when it adds rows for its own code: it appends rows, and counts their bytes. -/
structure More (p q : Plan) (n : Nat) : Prop where
  fdes : q.fdes = p.fdes
  version : q.version = p.version
  abi : q.abi = p.abi
  pointer : q.frame_pointer = p.frame_pointer
  order : q.big_endian = p.big_endian
  rows : ∃ new, q.synthetic.val = p.synthetic.val++new ∧ q.fre_bytes.val = p.fre_bytes.val+stepBytes new ∧ new.length ≤ 2*n ∧ stepBytes new ≤ 9*new.length ∧
    ∀ version, ∀ f ∈ new, Proper version f

theorem More.refl (p : Plan) : More p p 0 := ⟨rfl,rfl,rfl,rfl,rfl,[],by simp,by simp [stepBytes],by simp,by simp [stepBytes],by simp⟩

theorem steps_append (a b : List Synthetic) : stepBytes (a++b) = stepBytes a+stepBytes b := by simp [stepBytes]

theorem More.trans {p q r : Plan} {n m : Nat} (a : More p q n) (b : More q r m) : More p r (n+m) := by
  obtain ⟨new,h1,h2,h3,h4,h5⟩ := a.rows
  obtain ⟨new',g1,g2,g3,g4,g5⟩ := b.rows
  refine ⟨b.fdes.trans a.fdes,b.version.trans a.version,b.abi.trans a.abi,b.pointer.trans a.pointer,b.order.trans a.order,new++new',by rw [g1,h1]; simp,?_,by simp; omega,?_,?_⟩
  · rw [g2,h2,steps_append]; omega
  · rw [steps_append]; simp; omega
  · intro version f mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h5 version f mem
    · exact g5 version f mem

theorem steps_few : ∀ {rows : List Synthetic}, (∀ f ∈ rows, f.fres.val.length ≤ 9) → stepBytes rows ≤ 9*rows.length
  | [],_ => by simp [stepBytes]
  | f::rows,h => by
    have a := h f (by simp)
    have b := steps_few (rows := rows) fun g mem => h g (by simp [mem])
    unfold stepBytes at *
    simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

/-- The loop adds rows that are known. -/
theorem more_of {section_ : bald_layout_merge_types.OutputSectionId} {body} (adds : Adds section_ body) {x y : Item} (hx : Known x) (hy : Known y) {p : Plan} (small : p.fre_bytes.val < 2^63)
    {v : alloc.vec.Vec Synthetic} {i : Std.U64} (ran : loop (fun (x : Items × alloc.vec.Vec Synthetic × Std.U64) => body x.1 x.2.1 x.2.2) (⟨[x,y]⟩,p.synthetic,p.fre_bytes) = ok (v,i)) :
    More p {p with synthetic := v, fre_bytes := i} 1 := by
  have a := known_short hx
  have b := known_short hy
  obtain ⟨new,h1,h2,h3⟩ := adds_all adds [x,y] _ _ _ _ (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ran
  have own_ : ∀ f ∈ new, f = rowOf section_ x ∨ f = rowOf section_ y := fun f mem => by simpa using h3.subset mem
  refine ⟨rfl,rfl,rfl,rfl,rfl,new,h1,h2,by simpa using h3.length_le,steps_few fun f mem => ?_,fun version f mem => ?_⟩
  · rcases own_ f mem with rfl | rfl
    · exact a
    · exact b
  · rcases own_ f mem with rfl | rfl
    · exact known_proper hx version section_
    · exact known_proper hy version section_

theorem lazy_more {p q : Plan} {section_ : bald_layout_merge_types.OutputSectionId} {size : Std.U64} (small : p.fre_bytes.val < 2^63) (ran : Plan.add_x86_64_ibt_lazy p section_ size = ok q) :
    More p q 1 := by
  unfold Plan.add_x86_64_ibt_lazy at ran
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨r,_,ran⟩ := bound ran
  cases r with
  | Err e =>
    cases ok_inj ran
    have := More.refl p
    exact ⟨rfl,rfl,rfl,rfl,rfl,[],by simp,by simp [stepBytes],by simp,by simp [stepBytes],by simp⟩
  | Ok entries =>
    dsimp only at ran
    obtain ⟨it,isIt,ran⟩ := bound ran
    cases ok_inj isIt
    obtain ⟨⟨v,i⟩,looped,ran⟩ := bound ran
    cases ok_inj ran
    exact more_of (lazy_adds section_) ⟨.inl rfl,.inl rfl⟩ ⟨.inr rfl,.inr (.inl rfl)⟩ small looped

theorem plt_more {p q : Plan} {section_ : bald_layout_merge_types.OutputSectionId} {size header entry : Std.U64} {ibt : Bool} (small : p.fre_bytes.val < 2^63)
    (ran : Plan.add_x86_64_plt p section_ size header entry ibt = ok q) : More p q 1 := by
  have same : ∀ {q}, ok p = ok q → More p q 1 := fun h => by
    cases ok_inj h
    exact ⟨rfl,rfl,rfl,rfl,rfl,[],by simp,by simp [stepBytes],by simp,by simp [stepBytes],by simp⟩
  unfold Plan.add_x86_64_plt at ran
  obtain ⟨r,_,ran⟩ := bound ran
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨r1,_,ran⟩ := bound ran
  obtain ⟨r2,_,ran⟩ := bound ran
  cases r with
  | Err e => exact same ran
  | Ok head =>
    cases r1 with
    | Err e => exact same ran
    | Ok entries =>
      cases r2 with
      | Err e => exact same ran
      | Ok rep =>
        dsimp only at ran
        cases ibt
        all_goals
          obtain ⟨⟨plt0,pltn⟩,isP,ran⟩ := bound ran
          cases ok_inj isP
          obtain ⟨it,isIt,ran⟩ := bound ran
          cases ok_inj isIt
          obtain ⟨⟨v,i⟩,looped,ran⟩ := bound ran
          cases ok_inj ran
        · exact more_of (plt_adds section_) ⟨.inl rfl,by simp⟩ ⟨.inr rfl,by simp⟩ small looped
        · exact more_of (plt_adds section_) ⟨.inl rfl,by simp⟩ ⟨.inr rfl,by simp⟩ small looped

/-- The table that Bald has after `n` calls that add rows for its own code. -/
inductive Made (p : Plan) : Plan → Nat → Prop
  | none : Made p p 0
  | lazily {q r n section_ size} : Made p q n → Plan.add_x86_64_ibt_lazy q section_ size = ok r → Made p r (n+1)
  | plt {q r n section_ size header entry ibt} : Made p q n → Plan.add_x86_64_plt q section_ size header entry ibt = ok r → Made p r (n+1)

/-- **Bald's functions for its own code only append rows that are well formed**, and count their bytes. -/
theorem made_more {p : Plan} (small : p.fre_bytes.val < 2^62) : ∀ {q : Plan} {n : Nat}, Made p q n → n ≤ 2^32 → More p q n := by
  have low : ∀ {q : Plan} {n : Nat}, More p q n → n ≤ 2^32 → q.fre_bytes.val < 2^63 := fun more few => by
    obtain ⟨new,_,h2,h3,h4,_⟩ := more.rows
    omega
  intro q n made
  induction made with
  | none => intro _; exact .refl p
  | lazily made ran ih => intro few; have := ih (by omega); exact this.trans (lazy_more (low this (by omega)) ran)
  | plt made ran ih => intro few; have := ih (by omega); exact this.trans (plt_more (low this (by omega)) ran)

/-- The bytes of all rows: those of the inputs, and those that Bald makes. -/
theorem bytes_are {version front : Nat} {stride : Std.Usize} (shape : TraceTable.Shape version stride front) {plan : Plan} (isVer : plan.version = if version = 3 then .V3 else .V2)
    (big64 : 2^40+2^39 ≤ Std.Usize.max) (few : plan.synthetic.val.length ≤ 2^34) (small : plan.fre_bytes.val < 2^63) {b : Std.U64} (ran : Plan.row_bytes plan = ok b) :
    b.val = plan.fre_bytes.val+plan.synthetic.val.length*front := by
  unfold Plan.row_bytes at ran
  obtain ⟨q,isQ,ran⟩ := bound ran
  obtain ⟨n,isN,ran⟩ := bound ran
  replace ran := peel (m := lift _) rfl ran
  have big : (UScalar.cast .U64 n).val = n.val := TraceKeep.size64 n
  have five : V3_ATTR.val = 5 := by unfold V3_ATTR; rfl
  have count : n.val = plan.synthetic.val.length*front := by
    rcases shape with ⟨e1,_,e2⟩ | ⟨e1,_,e2⟩ <;> subst e1 e2 <;> rw [isVer] at isQ
    · have : q = false := by rw [← ok_inj isQ]; rfl
      subst this
      rw [ite_eq_right (by decide)] at isN
      rw [← ok_inj isN]; simp
    · have : q = true := by rw [← ok_inj isQ]; rfl
      subst this
      rw [ite_eq_left rfl] at isN
      dsimp only at isN
      obtain ⟨z,s1,w1,v1⟩ := Straight.timesSize (alloc.vec.Vec.len plan.synthetic) V3_ATTR (by
        rw [five]; have : (alloc.vec.Vec.len plan.synthetic).val = plan.synthetic.val.length := by simp
        omega)
      have : z = n := by first | exact ok_inj (s1.symm.trans isN) | exact w1.symm.trans (ok_inj isN)
      rw [← this,v1,five]; simp
  have front5 : front ≤ 5 := by rcases shape with ⟨_,_,e⟩ | ⟨_,_,e⟩ <;> omega
  have : plan.synthetic.val.length*front ≤ 2^34*5 := Nat.mul_le_mul few front5
  obtain ⟨z,s1,w1,v1⟩ := Straight.plus64 plan.fre_bytes (UScalar.cast .U64 n) (by rw [big,count]; scalar_tac)
  have : z = b := by first | exact ok_inj (s1.symm.trans ran) | exact w1.symm.trans (ok_inj ran)
  rw [← this,v1,big,count]

/-- **The size that Bald gives the section is the one of the table.** -/
theorem size_ok {version front : Nat} {stride : Std.Usize} (shape : TraceTable.Shape version stride front) {plan : Plan} (isVer : plan.version = if version = 3 then .V3 else .V2)
    (big64 : 2^40+2^39 ≤ Std.Usize.max) (few : plan.fdes.val.length+plan.synthetic.val.length ≤ 2^34) (few' : plan.synthetic.val.length ≤ 2^34) (small : plan.fre_bytes.val < 2^63) {n : Std.U64}
    (ran : Plan.size plan = ok n) :
    n.val = 28+(plan.fdes.val.length+plan.synthetic.val.length)*stride.val+plan.fre_bytes.val+plan.synthetic.val.length*front := by
  unfold Plan.size at ran
  obtain ⟨b,isB,ran⟩ := bound ran
  obtain ⟨s,isS,ran⟩ := bound ran
  have isS : s = stride := by
    rcases shape with ⟨e1,e3,e2⟩ | ⟨e1,e3,e2⟩ <;> subst e1 <;> rw [isVer] at isB
    · have : b = false := by rw [← ok_inj isB]; rfl
      subst this
      rw [ite_eq_right (by decide)] at isS
      rw [← ok_inj isS,e3]; unfold FDE; rfl
    · have : b = true := by rw [← ok_inj isB]; rfl
      subst this
      rw [ite_eq_left rfl] at isS
      rw [← ok_inj isS,e3]; unfold V3_INDEX; rfl
  subst isS
  have wide : s.val ≤ 20 := by rcases shape with ⟨_,e,_⟩ | ⟨_,e,_⟩ <;> subst e <;> decide
  have l1 : (alloc.vec.Vec.len plan.fdes).val = plan.fdes.val.length := by simp
  have l2 : (alloc.vec.Vec.len plan.synthetic).val = plan.synthetic.val.length := by simp
  have most : (plan.fdes.val.length+plan.synthetic.val.length)*s.val ≤ 2^34*20 := Nat.mul_le_mul few wide
  dsimp only at ran
  obtain ⟨a,s1,w1,v1⟩ := Straight.plusSize (alloc.vec.Vec.len plan.fdes) (alloc.vec.Vec.len plan.synthetic) (by rw [l1,l2]; omega)
  rw [l1,l2] at v1
  take ran as s1 w1
  obtain ⟨m,s2,w2,v2⟩ := Straight.timesSize a s (by rw [v1]; omega)
  rw [v1] at v2
  take ran as s2 w2
  have head : HEADER.val = 28 := by unfold HEADER; rfl
  obtain ⟨h,s3,w3,v3⟩ := Straight.plusSize HEADER m (by rw [v2,head]; omega)
  rw [v2,head] at v3
  take ran as s3 w3
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨r,isR,ran⟩ := bound ran
  have rowed := bytes_are shape isVer big64 few' small isR
  have cast : (UScalar.cast .U64 h).val = h.val := TraceKeep.size64 h
  have front5 : front ≤ 5 := by rcases shape with ⟨_,_,e⟩ | ⟨_,_,e⟩ <;> omega
  have : plan.synthetic.val.length*front ≤ 2^34*5 := Nat.mul_le_mul few' front5
  obtain ⟨z,s4,w4,v4⟩ := Straight.plus64 (UScalar.cast .U64 h) r (by rw [cast,v3,rowed]; scalar_tac)
  have : z = n := by first | exact ok_inj (s4.symm.trans ran) | exact w4.symm.trans (ok_inj ran)
  rw [← this,v4,cast,v3,rowed]; omega

#print axioms lazy_adds
#print axioms plt_adds
#print axioms known_proper
#print axioms made_more
#print axioms size_ok
end TracePlan
