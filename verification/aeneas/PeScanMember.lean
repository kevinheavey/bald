import PeScanAsk

/-! What the walk for GNU ld does with a member that it has loaded: each new name that the member asks for goes into the queue, and the name
that it was loaded for does so again if it still has no definition. -/
open Aeneas Aeneas.Std Result bald_pe_extract_scan
namespace PeScanRust
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]
variable {D C A R : Type} {di : core.ops.function.FnMut D Std.Usize (Option (Std.Usize × Std.U64))}
  {ci : core.ops.function.FnMut C ((Std.Usize × Std.U64) × Std.Usize) Std.U64} {ai : core.ops.function.FnMut A (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}
  {ri : core.ops.function.FnMut R (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}

theorem add_checked {ty : UScalarTy} {x y z : UScalar ty} (h : (x + y : Result (UScalar ty)) = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  exact this.2.1

theorem add_usize (wide : System.Platform.numBits = 64) {x y z : Std.Usize} (h : lift (Std.Usize.wrapping_add x y) = ok z) (small : x.val + y.val < 2^64) : z.val = x.val + y.val := by
  cases same h
  refine (UScalar.wrapping_add_val_eq ..).trans ?_
  exact Nat.mod_eq_of_lt (by simpa [Usize.size,Usize.numBits,wide] using small)

/-- The place of member `n` for a name, after the look at `m` in this sweep of this visit. `here` says whether it is in the same library. -/
def placed (event : Std.U64) (pass : Std.Usize) (m : Std.Usize × Std.U64) (visit : Std.U64) (here : Prop) [Decidable here] (n : Std.Usize × Std.U64) (id : Std.Usize) (e : Entry) : Prop :=
  e.1 = visit ∧ e.2.1.val = (if visit = event ∧ here then pass.val + (if n.2.val < m.2.val then 1 else 0) else 0) ∧ e.2.2 = (n.1,n.2,id)

/-- The member that a name of the member `m` waits for: the next one behind `m` in the same visit, if the first one lies before it. -/
def Answers.next (x : Answers) (event : Std.U64) (m : Std.Usize × Std.U64) (id : Std.Usize) (n : Std.Usize × Std.U64) : Std.Usize × Std.U64 :=
  if x.arrival n id = event ∧ n.1 = m.1 ∧ n.2.val < m.2.val then (x.after id m).getD n else n

/-- As `News`, for entries that a relation describes. -/
structure Placed (s : bald_archive_extract.IdState) (ids : List Std.Usize) (at_ : Std.Usize → Entry → Prop) (found : Std.Usize → Prop) (new : List Entry) : Prop where
  all : ∀ id, Fresh s ids id → found id → ∃ e ∈ new, at_ id e
  just : ∀ e ∈ new, ∃ id, Fresh s ids id ∧ at_ id e

theorem Placed.nil (s : bald_archive_extract.IdState) (at_ found) : Placed s [] at_ found [] := ⟨fun _ f => by simp [Fresh] at f,by simp⟩

theorem Placed.same {s t : bald_archive_extract.IdState} {ids : List Std.Usize} {id : Std.Usize} {at_ found} {new : List Entry} (h : Placed s ids at_ found new) (a : Asked s t ids)
    (old : isAsked t id.val = true ∨ isDefined t id.val = true ∨ ¬found id) : Placed s (ids ++ [id]) at_ found new := by
  refine ⟨fun i f k => ?_,fun e m => ?_⟩
  · obtain ⟨m,no,un⟩ := f
    rcases List.mem_append.mp m with m | m
    · exact h.all i ⟨m,no,un⟩ k
    · cases List.mem_singleton.mp m
      rcases old with old | old | old
      · rw [a.asked,no,Bool.or_false,decide_eq_true_iff] at old
        obtain ⟨j,mj,e'⟩ := List.mem_map.mp old
        cases UScalar.eq_of_val_eq e'
        exact h.all _ ⟨mj,no,un⟩ k
      · rw [a.defined,un] at old; cases old
      · exact absurd k old
  · obtain ⟨i,f,k⟩ := h.just e m
    exact ⟨i,⟨by simp [f.1],f.2⟩,k⟩

theorem Placed.snoc {s t : bald_archive_extract.IdState} {ids : List Std.Usize} {id : Std.Usize} {at_ found} {new : List Entry} (h : Placed s ids at_ found new) (a : Asked s t ids)
    (no : isAsked t id.val = false) (un : isDefined t id.val = false) {e : Entry} (k : at_ id e) : Placed s (ids ++ [id]) at_ found (e :: new) := by
  have no' : isAsked s id.val = false := by rw [a.asked] at no; exact (Bool.or_eq_false_iff.mp no).2
  refine ⟨fun i f k' => ?_,fun e' m => ?_⟩
  · rcases List.mem_append.mp f.1 with m | m
    · obtain ⟨e',me,k'⟩ := h.all i ⟨m,f.2⟩ k'; exact ⟨e',List.mem_cons_of_mem _ me,k'⟩
    · cases List.mem_singleton.mp m; exact ⟨e,List.mem_cons_self,k⟩
  · rcases List.mem_cons.mp m with rfl | m
    · exact ⟨id,⟨by simp,no',by rw [← a.defined]; exact un⟩,k⟩
    · obtain ⟨i,f,k⟩ := h.just e' m
      exact ⟨i,⟨by simp [f.1],f.2⟩,k⟩

theorem gives_iter : Gives (core.slice.iter.IteratorSliceIter.next (T := Std.Usize)) (fun it => names (it.slice.val.drop it.i)) := by
  intro it o it' h
  have := gives_slice (·.val) h
  cases o <;> exact this

/-- What the closures say of a name that a member asks for. -/
def asks (x : Answers) (event : Std.U64) (pass : Std.Usize) (m : Std.Usize × Std.U64) (id : Std.Usize) (e : Entry) : Prop :=
  ∃ n, x.pick id = some n ∧ placed event pass m (x.arrival n id) (n.1 = m.1) (x.next event m id n) id e

theorem member_loop_pulled {event : Std.U64} {pass : Std.Usize} {m : Std.Usize × Std.U64} {it : core.slice.iter.Iter Std.Usize} {a a' : A} {s t : bald_archive_extract.IdState} {d d' : D} {c c' : C} {b early}
    {q r : bald_archive_extract.member_order.ScheduledMembers}
    (h : walk.extend_with_retry_loop0_loop0 di ci ai it a q s d c event pass m.1 m.2 = ok (a',b,r,t,d',c',early)) : r.pulled = q.pulled := by
  unfold walk.extend_with_retry_loop0_loop0 at h
  refine PartialLoop.returns_any
    (fun y : core.slice.iter.Iter Std.Usize × A × bald_archive_extract.member_order.ScheduledMembers × bald_archive_extract.IdState × D × C => y.2.2.1.pulled = q.pulled)
    (fun r : A × core.result.Result Bool anyhow.Error × bald_archive_extract.member_order.ScheduledMembers × bald_archive_extract.IdState × D × C × Bool => r.2.2.1.pulled = q.pulled) ?_ rfl h
  rintro ⟨i,a1,q1,s1,d1,c1⟩ out pulled one
  dsimp only at one pulled
  unfold walk.extend_with_retry_loop0_loop0.body at one
  obtain ⟨⟨o,i'⟩,_,one⟩ := bind_ok.mp one
  cases o with
  | none => cases same one; exact pulled
  | some id =>
    obtain ⟨⟨r,s2⟩,_,one⟩ := bind_ok.mp one
    cases r with
    | Err e =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      cases same one; exact pulled
    | Ok b =>
      obtain ⟨_,go,one⟩ := bind_ok.mp one
      cases same go
      dsimp only at one
      split at one
      · obtain ⟨b1,_,one⟩ := bind_ok.mp one
        split at one
        · cases same one; exact pulled
        · obtain ⟨⟨o1,d2⟩,_,one⟩ := bind_ok.mp one
          cases o1 with
          | none => cases same one; exact pulled
          | some n =>
            obtain ⟨_,_,one⟩ := bind_ok.mp one
            obtain ⟨_,_,one⟩ := bind_ok.mp one
            obtain ⟨_,_,one⟩ := bind_ok.mp one
            obtain ⟨_,_,one⟩ := bind_ok.mp one
            cases same one; exact pulled
      · cases same one; exact pulled

theorem member_loop_ok (x : Answers) (of : x.Of di ci) (then_ : ∀ a id m o a', ai.call_mut a (id,m) = ok (o,a') → o = x.after id m)
    {event : Std.U64} {pass : Std.Usize} {m : Std.Usize × Std.U64} (wide : System.Platform.numBits = 64) (few : pass.val + 1 < 2^64) {it : core.slice.iter.Iter Std.Usize} {a a' : A} {s t : bald_archive_extract.IdState} {d d' : D} {c c' : C} {b early}
    {q r : bald_archive_extract.member_order.ScheduledMembers} (good : Good q)
    (h : walk.extend_with_retry_loop0_loop0 di ci ai it a q s d c event pass m.1 m.2 = ok (a',b,r,t,d',c',early)) (fine : early = true → ∃ v, b = .Ok v) :
    early = false ∧ ∃ new, Asked s t (it.slice.val.drop it.i) ∧ Placed s (it.slice.val.drop it.i) (asks x event pass m) (fun id => (x.pick id).isSome) new ∧ Good r ∧ (waits r).Perm (waits q ++ new) ∧
      r.pulled = q.pulled := by
  unfold walk.extend_with_retry_loop0_loop0 at h
  let Out := A × core.result.Result Bool anyhow.Error × bald_archive_extract.member_order.ScheduledMembers × bald_archive_extract.IdState × D × C × Bool
  have start : it.slice.val.drop it.i = [] ++ it.slice.val.drop it.i := rfl
  refine PartialLoop.returns_any
    (fun y : core.slice.iter.Iter Std.Usize × A × bald_archive_extract.member_order.ScheduledMembers × bald_archive_extract.IdState × D × C =>
      ∃ seen new, it.slice.val.drop it.i = seen ++ y.1.slice.val.drop y.1.i ∧ Asked s y.2.2.2.1 seen ∧ Placed s seen (asks x event pass m) (fun id => (x.pick id).isSome) new ∧
        Good y.2.2.1 ∧ (waits y.2.2.1).Perm (waits q ++ new) ∧ y.2.2.1.pulled = q.pulled)
    (fun r : Out => (r.2.2.2.2.2.2 = true → ∃ v, r.2.1 = .Ok v) → r.2.2.2.2.2.2 = false ∧ ∃ new, Asked s r.2.2.2.1 (it.slice.val.drop it.i) ∧
      Placed s (it.slice.val.drop it.i) (asks x event pass m) (fun id => (x.pick id).isSome) new ∧ Good r.2.2.1 ∧ (waits r.2.2.1).Perm (waits q ++ new) ∧ r.2.2.1.pulled = q.pulled)
    ?_ ⟨[],[],rfl,.nil _,.nil _ _ _,good,by simp,rfl⟩ h fine
  rintro ⟨i,a1,q1,s1,d1,c1⟩ out ⟨seen,new,all,ask,news,good,perm,pulled⟩ one
  dsimp only at one all ask news good perm pulled
  unfold walk.extend_with_retry_loop0_loop0.body at one
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice,none_,some_⟩ := PartialLoop.next_element _ next
  dsimp only at slice none_ some_ one
  cases o with
  | none =>
    cases same one
    intro _
    rw [List.drop_of_length_le (none_ rfl).1,List.append_nil] at all
    exact ⟨rfl,new,by rw [all]; exact ask,by rw [all]; exact news,good,perm,pulled⟩
  | some id =>
    obtain ⟨at_,step⟩ := some_ id rfl
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    have rest : it.slice.val.drop it.i = (seen ++ [id]) ++ i'.slice.val.drop i'.i := by
      rw [all,List.drop_eq_getElem_cons lt,is,slice,step]; simp
    obtain ⟨⟨r,s2⟩,ref,one⟩ := bind_ok.mp one
    cases r with
    | Err e =>
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same b
      obtain ⟨_,b,one⟩ := bind_ok.mp one
      cases same one
      intro h; obtain ⟨v,h⟩ := h rfl; exact absurd h (residual_err b rfl _)
    | Ok b =>
      obtain ⟨_,go,one⟩ := bind_ok.mp one
      cases same go
      obtain ⟨ask',is⟩ := ask.snoc ref
      dsimp only at one
      split at one
      · rename_i fresh
        have no : isAsked s1 id.val = false := by simpa [is] using fresh
        obtain ⟨b1,def_,one⟩ := bind_ok.mp one
        have def_ : b1 = isDefined s2 id.val := is_defined_ok def_
        have same_ : isDefined s2 id.val = isDefined s1 id.val := (ask'.defined _).trans (ask.defined _).symm
        split at one
        · rename_i yes
          cases same one
          exact ⟨_,_,rest,ask',news.same ask (.inr (.inl (by rw [← same_,← def_]; exact yes))),good,perm,pulled⟩
        · rename_i un
          have un : isDefined s1 id.val = false := by rw [← same_,← def_]; simpa using un
          obtain ⟨⟨o1,d2⟩,pick,one⟩ := bind_ok.mp one
          have pick := of.pick _ _ _ _ pick
          cases o1 with
          | none =>
            cases same one
            exact ⟨_,_,rest,ask',news.same ask (.inr (.inr (by simp [← pick]))),good,perm,pulled⟩
          | some n =>
            obtain ⟨⟨visit,c2⟩,arr,one⟩ := bind_ok.mp one
            have arr := of.arrival _ _ _ _ _ arr
            obtain ⟨⟨a2,d3,c3,i2,⟨n1,n2⟩,p2⟩,where_,one⟩ := bind_ok.mp one
            have ⟨same_i,at__⟩ : i2 = i' ∧ placed event pass m visit (n.1 = m.1) (x.next event m id n) id (visit,p2,n1,n2,id) := by
              subst arr
              unfold placed Answers.next
              split at where_
              · rename_i now_
                obtain ⟨⟨a4,d4,c4,i4,k1,k2,p4⟩,inner,where_⟩ := bind_ok.mp where_
                cases same where_
                split at inner
                · rename_i here
                  obtain ⟨⟨a5,d5,c5,i5,⟨k3,k4⟩⟩,deep,inner⟩ := bind_ok.mp inner
                  obtain ⟨u,less,inner⟩ := bind_ok.mp inner
                  cases same less
                  obtain ⟨p5,sum,inner⟩ := bind_ok.mp inner
                  cases same inner
                  have which : (n1,n2) = (if n.2.val < m.2.val then (x.after id m).getD n else n) ∧ i2 = i' := by
                    split at deep
                    · rename_i before_
                      obtain ⟨⟨o2,a6⟩,ran,deep⟩ := bind_ok.mp deep
                      have answer := then_ _ _ _ _ _ ran
                      obtain ⟨n',got,deep⟩ := bind_ok.mp deep
                      cases same deep
                      rw [ite_eq_left (by scalar_tac),← answer]
                      cases o2 <;> cases same got <;> exact ⟨rfl,rfl⟩
                    · rename_i before_
                      cases same deep
                      rw [ite_eq_right (by scalar_tac)]
                      exact ⟨rfl,rfl⟩
                  have sum : p2.val = pass.val + (if n2.val < m.2.val then 1 else 0) := by
                    have small : (core.convert.num.FromUsizeBool.from (decide (n2 < m.2))).val = if n2.val < m.2.val then 1 else 0 := by
                      by_cases lt : n2.val < m.2.val
                      · simp [core.convert.num.FromUsizeBool.from,lt]
                      · simp [core.convert.num.FromUsizeBool.from,lt]
                    rw [← small]
                    first
                    | exact add_checked sum
                    | exact add_usize wide sum (by rw [small]; split <;> omega)
                  have shape : (if x.arrival n id = event ∧ n.1 = m.1 ∧ n.2.val < m.2.val then (x.after id m).getD n else n) = (n1,n2) := by
                    simp only [now_,here,true_and]; exact which.1.symm
                  rw [shape]
                  exact ⟨which.2,rfl,by rw [ite_eq_left ⟨now_,here⟩]; exact sum,rfl⟩
                · rename_i there
                  cases same inner
                  exact ⟨rfl,rfl,by simp [there],by simp [there]⟩
              · rename_i other
                cases same where_
                exact ⟨rfl,rfl,by simp [other],by simp [other]⟩
            rw [same_i] at one
            obtain ⟨g,push,one⟩ := bind_ok.mp one
            obtain ⟨v,_,one⟩ := bind_ok.mp one
            cases same one
            obtain ⟨up,perm'⟩ := push_ok push
            refine ⟨_,_,rest,ask',news.snoc (e := (visit,p2,n1,n2,id)) ask no un ⟨n,pick.symm,by rw [← arr]; exact at__⟩,⟨up,good.roots⟩,?_,pulled⟩
            refine .trans (perm'.append_right _) (.trans (perm.cons _) ?_)
            exact List.perm_middle.symm
      · rename_i old
        cases same one
        exact ⟨_,_,rest,ask',news.same ask (.inl (by simpa [is] using old)),good,perm,pulled⟩

/-- What the closures say of a name that `m` was loaded for and doesn't define. `again` finds the next file for it. -/
def again (x : Answers) (event : Std.U64) (pass : Std.Usize) (m : Std.Usize × Std.U64) (n : Option (Std.Usize × Std.U64)) (id : Std.Usize) (e : Entry) : Prop :=
  ∃ k, n = some k ∧ placed event pass m (x.arrival k id) (k.1 = m.1) k id e

theorem retry_pulled {event : Std.U64} {pass : Std.Usize} {m : Std.Usize × Std.U64}
    {q r : bald_archive_extract.member_order.ScheduledMembers} {s t : bald_archive_extract.IdState} {id : Std.Usize} {c c' : C} {f f' : R}
    (h : bald_archive_extract.member_order.ScheduledMembers.claim_or_retry ri ci q s id m (event,pass) f c = ok (r,t,f',c')) : r.pulled = q.pulled := by
  unfold bald_archive_extract.member_order.ScheduledMembers.claim_or_retry at h
  obtain ⟨⟨o,f1⟩,_,h⟩ := bind_ok.mp h
  cases o with
  | none =>
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h; rfl
  | some n =>
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h; rfl

/-- **`claim_or_retry`** -/
theorem retry_ok (x : Answers) (of : x.Of di ci) (wide : System.Platform.numBits = 64) {event : Std.U64} {pass : Std.Usize} {m : Std.Usize × Std.U64} (few : pass.val + 1 < 2^64)
    {q r : bald_archive_extract.member_order.ScheduledMembers} {s t : bald_archive_extract.IdState} {id : Std.Usize} {c c' : C} {f f' : R} (good : Good q)
    (h : bald_archive_extract.member_order.ScheduledMembers.claim_or_retry ri ci q s id m (event,pass) f c = ok (r,t,f',c')) :
    ∃ n new, ri.call_mut f (id,m) = ok (n,f') ∧ t.bits = s.bits ∧ r.pulled = q.pulled ∧ Good r ∧ (waits r).Perm (waits q ++ new) ∧
      (n = none ∧ new = [] ∨ ∃ e, new = [e] ∧ again x event pass m n id e) := by
  unfold bald_archive_extract.member_order.ScheduledMembers.claim_or_retry at h
  obtain ⟨⟨o,f1⟩,ran,h⟩ := bind_ok.mp h
  cases o with
  | none =>
    obtain ⟨s1,claim,h⟩ := bind_ok.mp h
    obtain ⟨v,_,claim⟩ := bind_ok.mp claim
    cases same claim
    cases same h
    exact ⟨none,[],ran,rfl,rfl,good,by simp,.inl ⟨rfl,rfl⟩⟩
  | some n =>
    obtain ⟨⟨visit,c1⟩,arr,h⟩ := bind_ok.mp h
    have arr := of.arrival _ _ _ _ _ arr
    obtain ⟨⟨f2,c2,⟨n1,n2⟩,p⟩,where_,h⟩ := bind_ok.mp h
    have ⟨same_,at_⟩ : f2 = f1 ∧ placed event pass m visit (n.1 = m.1) n id (visit,p,n1,n2,id) := by
      unfold placed
      split at where_
      · rename_i now_
        obtain ⟨p1,inner,where_⟩ := bind_ok.mp where_
        cases same where_
        split at inner
        · rename_i here
          obtain ⟨u,less,sum⟩ := bind_ok.mp inner
          cases same less
          have small : (core.convert.num.FromUsizeBool.from (decide (n2 < m.2))).val = if n2.val < m.2.val then 1 else 0 := by
            by_cases lt : n2.val < m.2.val <;> simp [core.convert.num.FromUsizeBool.from,lt]
          have sum : p.val = pass.val + (if n2.val < m.2.val then 1 else 0) := by
            rw [← small]
            first
            | exact add_checked sum
            | exact add_usize wide sum (by rw [small]; split <;> omega)
          exact ⟨rfl,rfl,by rw [ite_eq_left ⟨now_,here⟩]; exact sum,rfl⟩
        · rename_i there
          cases same inner
          exact ⟨rfl,rfl,by rw [ite_eq_right (by simp [there])]; rfl,rfl⟩
      · rename_i other
        cases same where_
        exact ⟨rfl,rfl,by rw [ite_eq_right (by simp [other])]; rfl,rfl⟩
    obtain ⟨g,push,h⟩ := bind_ok.mp h
    cases same h
    obtain ⟨up,perm⟩ := push_ok push
    refine ⟨some n,[(visit,p,n1,n2,id)],same_ ▸ ran,rfl,rfl,⟨up,good.roots⟩,?_,.inr ⟨_,rfl,n,rfl,by rw [← arr]; exact at_⟩⟩
    refine .trans (perm.append_right _) ?_
    exact (List.perm_append_comm (l₁ := [_]))

end PeScanRust
