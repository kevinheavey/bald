import TraceStarts

/-! The plan of the joined table has the rows of all inputs. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable TraceStarts
namespace TraceJoin
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def bytesOf (fs : List Fde) : Nat := (fs.map (·.fre_len.val)).sum

theorem bytes_loop {fs : Slice Fde} {b : Std.U64} : ∀ (n k : Nat) (t : Std.U64), fs.val.length = k+n → t.val+bytesOf (fs.val.drop k) < 2^64 →
    loop (fun (x : core.slice.iter.Iter Fde × Std.U64) => fre_bytes_loop.body x.1 x.2) (⟨fs,k⟩,t) = ok b → b.val = t.val+bytesOf (fs.val.drop k) := by
  intro n
  induction n with
  | zero =>
    intro k t len _ ran
    have body : fre_bytes_loop.body ⟨fs,k⟩ t = ok (.done t) := by
      unfold fre_bytes_loop.body
      rw [slice_step,List.getElem?_eq_none (by omega),bind_ok]; rfl
    rw [LoopRounds.last body] at ran
    cases ok_inj ran
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro k t len small ran
    have lt : k < fs.val.length := by omega
    rw [List.drop_eq_getElem_cons lt] at small ⊢
    simp only [bytesOf,List.map_cons,List.sum_cons] at small ⊢
    have one : ∀ c, fre_bytes_loop.body ⟨fs,k⟩ t = ok c → ∃ t' : Std.U64, c = .cont (⟨fs,k+1⟩,t') ∧ t'.val = t.val+fs.val[k].fre_len.val := by
      intro c body
      unfold fre_bytes_loop.body at body
      replace body := peel (slice_step fs k) body
      rw [List.getElem?_eq_getElem lt,ite_eq_left lt] at body
      replace body := peel (m := lift _) rfl body
      obtain ⟨t',s1,w1,v1⟩ := Straight.plus64 t (UScalar.cast .U64 fs.val[k].fre_len) (by rw [TraceKeep.size64]; scalar_tac)
      rw [TraceKeep.size64] at v1
      take body as s1 w1
      exact ⟨t',(ok_inj body).symm,v1⟩
    rcases round ran with body | ⟨⟨it2,t2⟩,body,rest⟩ <;> obtain ⟨t',is,v⟩ := one _ body
    · cases is
    cases is
    have := ih (k+1) t2 (by omega) (by rw [v]; unfold bytesOf; omega) rest
    rw [this,v]; unfold bytesOf; omega

theorem bytes_ok {fs : Slice Fde} {b : Std.U64} (small : bytesOf fs.val < 2^64) (ran : fre_bytes fs = ok b) : b.val = bytesOf fs.val := by
  unfold fre_bytes at ran
  obtain ⟨it,isIt,ran⟩ := bound ran
  have isIt : it = ⟨fs,0⟩ := by rw [← ok_inj isIt]
  subst isIt
  unfold fre_bytes_loop at ran
  have := bytes_loop fs.val.length 0 0#u64 (by omega) (by simpa using small) ran
  simpa using this

theorem iter_step {T : Type} (it : alloc.vec.into_iter.IntoIter T) : ∃ (o : Option T) (it' : alloc.vec.into_iter.IntoIter T),
    alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it') ∧ o = it.val.head? ∧ it'.val = it.val.tail := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i h; exact ⟨_,_,rfl,by simp [h],by simp [h]⟩
  · rename_i x xs h; exact ⟨_,_,rfl,by simp [h],by simp [h]⟩

theorem version_same {a b : Version} (h : core.cmp.PartialEq.ne.trait_default Version.Insts.CoreCmpPartialEqVersion a b = ok false) : a = b := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  obtain ⟨c,eq,h⟩ := bound h
  have eq : Version.Insts.CoreCmpPartialEqVersion.eq a b = ok c := eq
  have yes : c = true := by simpa using ok_inj h
  subst yes
  unfold Version.Insts.CoreCmpPartialEqVersion.eq at eq
  have eq := ok_inj eq
  cases a <;> cases b <;> first | rfl | (exfalso; revert eq; decide)

theorem extended {v w : alloc.vec.Vec Fde} {s : Slice Fde} (h : alloc.vec.Vec.extend_from_slice Fde.Insts.CoreCloneClone v s = ok w) : w.val = v.val++s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨c,run,same⟩ := Straight.result (List.clone_spec (clone := Fde.Insts.CoreCloneClone.clone) (l := s.val) (fun _ _ => rfl))
    obtain ⟨c',run',h⟩ := bound h
    rw [← ok_inj h]
    have : c' = c := ok_inj (run'.symm.trans run)
    subst this
    simp [same]
  · simp at h

/-- What the plan has from these inputs. -/
structure Joins (ins : List Input) (plan : Plan) : Prop where
  rows : plan.fdes.val = ins.flatMap (·.fdes.val)
  own : plan.synthetic.val = []
  each : ∀ i ∈ ins, i.version = plan.version ∧ i.abi = plan.abi ∧ i.big_endian = plan.big_endian
  pointers : plan.frame_pointer = ins.all (·.frame_pointer)
  bytes : plan.fre_bytes.val = bytesOf plan.fdes.val

theorem Joins.more {ins : List Input} {plan : Plan} (h : Joins ins plan) {i : Input} (same : i.version = plan.version ∧ i.abi = plan.abi ∧ i.big_endian = plan.big_endian)
    {fdes : alloc.vec.Vec Fde} {b : Std.U64} (rows : fdes.val = plan.fdes.val++i.fdes.val) (bytes : b.val = plan.fre_bytes.val+bytesOf i.fdes.val) :
    Joins (ins++[i]) {plan with fdes := fdes, frame_pointer := plan.frame_pointer && i.frame_pointer, fre_bytes := b} := by
  refine ⟨by dsimp only; rw [rows,h.rows]; simp,h.own,fun x mem => ?_,by dsimp only; rw [h.pointers]; simp,?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.each x mem
    · rw [List.mem_singleton.mp mem]; exact same
  · dsimp only; rw [bytes,h.bytes,rows]; simp [bytesOf]

abbrev Rest := core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter (core.result.Result Input String))

/-- The loop over the inputs behind the first. -/
theorem join_loop_ok {files : Slice bald_input_types.ObjectFile} {inputs : Slice bald_input_types.InputSectionId} {version : Version} {v : alloc.vec.Vec Synthetic} {abi : Array Std.U8 3#usize} {big : Bool}
    {plan : Plan} : ∀ (n : Nat) (it : Rest) (fdes : alloc.vec.Vec Fde) (fp : Bool) (b : Std.U64) (ins : List Input), it.iter.val.length = n → it.count.val+n ≤ Std.Usize.max →
      Joins ins ⟨version,fdes,v,abi,fp,b,big⟩ →
      bytesOf fdes.val+(it.iter.val.map fun r => match r with | .Ok i => bytesOf i.fdes.val | .Err _ => 0).sum < 2^64 →
      loop (fun (x : Rest × alloc.vec.Vec Fde × Bool × Std.U64) => join_loop.body files inputs version v abi big x.1 x.2.1 x.2.2.1 x.2.2.2) (it,fdes,fp,b) = ok (.Ok plan) →
      ∃ more, it.iter.val = more.map .Ok ∧ Joins (ins++more) plan := by
  intro n
  induction n with
  | zero =>
    intro it fdes fp b ins len _ joins _ ran
    have empty : it.iter.val = [] := List.length_eq_zero_iff.mp len
    have body : join_loop.body files inputs version v abi big it fdes fp b = ok (.done (.Ok ⟨version,fdes,v,abi,fp,b,big⟩)) := by
      obtain ⟨o,it',step,isO,_⟩ := iter_step it.iter
      rw [empty] at isO
      have isO : o = none := isO
      subst isO
      unfold join_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next
      change (alloc.vec.into_iter.IteratorIntoIter.next it.iter >>= _) >>= _ = _
      rw [step]; simp
    rw [LoopRounds.last body] at ran
    cases core.result.Result.Ok.inj (ok_inj ran)
    exact ⟨[],by rw [empty]; rfl,by simpa using joins⟩
  | succ n ih =>
    intro it fdes fp b ins len most joins small ran
    obtain ⟨r,rs,some_⟩ : ∃ r rs, it.iter.val = r::rs := List.exists_cons_of_length_eq_add_one len
    have one : ∀ c, join_loop.body files inputs version v abi big it fdes fp b = ok c → (∃ e, c = .done (.Err e)) ∨
        ∃ (i : Input) (it' : Rest) (fdes' : alloc.vec.Vec Fde) (b' : Std.U64), r = .Ok i ∧ c = .cont (it',fdes',fp && i.frame_pointer,b') ∧ it'.iter.val = rs ∧ it'.count.val = it.count.val+1 ∧
          fdes'.val = fdes.val++i.fdes.val ∧ b'.val = b.val+bytesOf i.fdes.val ∧ i.version = version ∧ i.abi = abi ∧ i.big_endian = big := by
      intro c body
      unfold join_loop.body at body
      obtain ⟨⟨o,it'⟩,step,body'⟩ := bound body
      clear body; rename' body' => body
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next at step
      obtain ⟨⟨x,rest⟩,took,step⟩ := bound step
      obtain ⟨o2,rest2,took2,isO,tail⟩ := iter_step it.iter
      have same_ := ok_inj (took.symm.trans took2)
      simp only [Prod.mk.injEq] at same_
      obtain ⟨e1,e2⟩ := same_
      subst e1 e2
      rw [some_] at isO tail
      have isO : x = some r := isO
      subst isO
      obtain ⟨k,plus,step⟩ := bound step
      obtain ⟨z,s1,_,vz⟩ := Straight.plusSize it.count 1#usize (by show _+1 ≤ _; omega)
      have isK : k.val = it.count.val+1 := by rw [ok_inj (s1.symm.trans plus)] at vz; exact vz
      cases ok_inj step
      cases r with
      | Err e =>
        obtain ⟨_,cf,body⟩ := bound body
        have cf := ok_inj cf
        subst cf
        exact .inl (broken body)
      | Ok i =>
        obtain ⟨_,cf,body'⟩ := bound body
        clear body; rename' body' => body
        have cf := ok_inj cf
        subst cf
        obtain ⟨d,ver,body'⟩ := bound body
        clear body; rename' body' => body
        cases d
        case true =>
          rw [ite_eq_left rfl] at body
          repeat (obtain ⟨_,_,body'⟩ := bound body; clear body; rename' body' => body)
          exact .inl ⟨_,(ok_inj body).symm⟩
        rw [ite_eq_right (by decide)] at body
        obtain ⟨d,ab,body'⟩ := bound body
        clear body; rename' body' => body
        cases d
        case true =>
          rw [ite_eq_left rfl] at body
          obtain ⟨e,_,body⟩ := bound body
          exact .inl ⟨e,(ok_inj body).symm⟩
        rw [ite_eq_right (by decide)] at body
        split at body
        · obtain ⟨e,_,body⟩ := bound body
          exact .inl ⟨e,(ok_inj body).symm⟩
        rename_i bigs
        have bigs : i.big_endian = big := by simpa using bigs
        obtain ⟨b1,sum_,body'⟩ := bound body
        clear body; rename' body' => body
        rw [some_] at small
        simp only [List.map_cons,List.sum_cons] at small
        have isB := bytes_ok (by rw [deref_val]; omega) sum_
        rw [deref_val] at isB
        have old := joins.bytes
        dsimp only at old
        obtain ⟨b2,s2,w2,v2⟩ := Straight.plus64 b b1 (by scalar_tac)
        take body as s2 w2
        obtain ⟨f2,more,body'⟩ := bound body
        have grown := extended more
        rw [deref_val] at grown
        exact .inr ⟨i,_,f2,b2,rfl,(ok_inj body').symm,tail,isK,grown,by omega,version_same ver,TraceSection.same_bytes _ _ ab,bigs⟩
    rcases round ran with body | ⟨⟨it2,f2,fp2,b2⟩,body,rest⟩ <;> rcases one _ body with ⟨_,no⟩ | ⟨i,it3,f3,b3,isR,is,left,counts,grown,bytes,same⟩
    · cases no
    · cases is
    · cases no
    cases is
    rw [some_] at small
    subst isR
    simp only [List.map_cons,List.sum_cons] at small
    have next := joins.more same grown bytes
    obtain ⟨more,a1,a2⟩ := ih it2 f2 _ b2 (ins++[i]) (by rw [left]; rw [some_] at len; simpa using len) (by omega) next
      (by rw [left,grown]; simp only [bytesOf,List.map_append,List.sum_append] at small ⊢; omega) rest
    exact ⟨i::more,by rw [some_,← left,a1]; rfl,by simpa using a2⟩

/-- If Bald joins the tables, then no input is refused, all have the same format, and the plan has the rows of each in order. -/
theorem join_ok {files : Slice bald_input_types.ObjectFile} {inputs : Slice bald_input_types.InputSectionId} {parsed : alloc.vec.Vec (core.result.Result Input String)} {plan : Plan}
    (small : (parsed.val.map fun r => match r with | .Ok i => bytesOf i.fdes.val | .Err _ => 0).sum < 2^64) (ran : join files inputs parsed = ok (.Ok plan)) :
    ∃ ins, ins ≠ [] ∧ parsed.val = ins.map .Ok ∧ Joins ins plan := by
  unfold join at ran
  obtain ⟨it,is,ran⟩ := bound ran
  obtain rfl : parsed = it := ok_inj is
  obtain ⟨⟨o,rest⟩,took,ran⟩ := bound ran
  obtain ⟨o2,rest2,took2,isO,tail⟩ := iter_step parsed
  have same_ := ok_inj (took.symm.trans took2)
  simp only [Prod.mk.injEq] at same_
  obtain ⟨e1,e2⟩ := same_
  subst e1 e2
  cases o with
  | none =>
    obtain ⟨_,_,ran⟩ := bound ran
    cases ok_inj ran
  | some r =>
  obtain ⟨rs,some_⟩ : ∃ rs, parsed.val = r::rs := by
    cases h : parsed.val with
    | nil => rw [h] at isO; cases isO
    | cons a l => rw [h] at isO; cases isO; exact ⟨l,rfl⟩
  rw [some_] at tail
  obtain ⟨i,is,ran'⟩ := tried ran fun _ => residual_err
  clear ran; rename' ran' => ran
  subst is
  rw [some_] at small
  simp only [List.map_cons,List.sum_cons] at small
  obtain ⟨b,sum_,ran⟩ := bound ran
  have isB := bytes_ok (by rw [deref_val]; omega) sum_
  rw [deref_val] at isB
  obtain ⟨en,isEn,ran⟩ := bound ran
  have isEn : en = ⟨rest,0#usize⟩ := (ok_inj isEn).symm
  subst isEn
  unfold join_loop at ran
  have start_ : Joins [i] ⟨i.version,i.fdes,alloc.vec.Vec.new Synthetic,i.abi,i.frame_pointer,b,i.big_endian⟩ :=
    ⟨by simp,by simp,by simp,by simp,isB⟩
  have whole : parsed.val.length ≤ Std.Usize.max := parsed.property
  rw [some_] at whole
  obtain ⟨more,a1,a2⟩ := join_loop_ok rs.length ⟨rest,0#usize⟩ i.fdes i.frame_pointer b [i] (by dsimp only; rw [tail]; rfl) (by simp at whole ⊢; omega) start_
    (by dsimp only; rw [tail]; exact small) ran
  dsimp only at a1
  exact ⟨i::more,by simp,by rw [some_,← show rest.val = rs from tail,a1]; rfl,a2⟩

#print axioms join_loop_ok
#print axioms join_ok
end TraceJoin
