import WasmLinkValid

/-! What the checker knows about the operands of one instruction, compared
with the typing rules. The rules name every operand that unreachable code
takes, and the checker does not, so it may know a stack only in part. -/
namespace WasmLink
open CoreLink

/-! ## Operands -/

theorem allFit_length : ∀ {ts : List Ty} {us : List ValType}, allFit C ts us → ts.length = us.length
  | [], [], _ => rfl
  | [], _::_, h => by simp [allFit] at h
  | _::_, [], h => by simp [allFit] at h
  | _::ts, _::us, h => by
    simp only [allFit,Bool.and_eq_true] at h
    simp [allFit_length h.2]

theorem take_length : ∀ {n : Nat} {top ts rest : List Ty}, take loose n top = some (ts,rest) → ts.length = n
  | 0, _, _, _, h => by simp [take] at h; simp [h.1.symm]
  | n+1, t::top, ts, rest, h => by
    simp only [take,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at h
    obtain ⟨us,r,h,rfl,rfl⟩ := h
    simp [take_length h]
  | n+1, [], ts, rest, h => by
    simp only [take] at h
    split at h <;> simp at h
    simp [h.1.symm]

/-- Whatever lies below the remainder, some operands explain the take. -/
theorem take_sound (low : List Ty) (hl : loose = false → low = []) :
    ∀ {n : Nat} {top ts rest : List Ty}, take loose n top = some (ts,rest) →
      ∃ low', (loose = false → low' = []) ∧ top ++ low' = ts ++ (rest ++ low)
  | 0, top, ts, rest, h => by
    simp only [take,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨low,hl,rfl⟩
  | n+1, t::top, ts, rest, h => by
    simp only [take,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at h
    obtain ⟨us,r,h,rfl,rfl⟩ := h
    obtain ⟨low',hl',e⟩ := take_sound low hl h
    exact ⟨low',hl',by simp [e]⟩
  | n+1, [], ts, rest, h => by
    simp only [take] at h
    split at h <;> simp at h
    rename_i yes
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨List.replicate (n+1) .bot ++ low,by simp [yes],by simp⟩

/-- `a.below b`: the checker may know `b` only as `a`. -/
def Ty.below (a b : Ty) : Prop := a = .bot ∨ a = b ∨ (a = .botRef ∧ ∃ t, b = .val t ∧ t.isRef)

inductive Below : List Ty → List Ty → Prop
  | nil : Below [] []
  | cons : a.below b → Below as bs → Below (a::as) (b::bs)

theorem Below.refl : ∀ ts, Below ts ts
  | [] => .nil
  | _::ts => .cons (.inr (.inl rfl)) (refl ts)

theorem Below.nil_inv (h : Below as []) : as = [] := by
  cases h
  rfl

theorem Below.cons_inv (h : Below as (b::bs)) : ∃ x xs, as = x::xs ∧ x.below b ∧ Below xs bs := by
  cases h with
  | cons x k => exact ⟨_,_,rfl,x,k⟩

theorem Below.append (h : Below a b) (k : Below c d) : Below (a++c) (b++d) := by
  induction h with
  | nil => exact k
  | cons x _ ih => exact .cons x ih

theorem Below.bots : ∀ ts, Below (List.replicate ts.length .bot) ts
  | [] => .nil
  | _::ts => .cons (.inl rfl) (bots ts)

theorem Ty.below_fits {a b : Ty} (h : a.below b) (k : b.fits C t) : a.fits C t := by
  rcases h with rfl | rfl | ⟨rfl,v,rfl,r⟩
  · rfl
  · exact k
  · cases v <;> simp [ValType.isRef] at r
    cases t <;> simp_all [Ty.fits,ValType.fits,ValType.isRef]

theorem Below.allFit (h : Below as bs) : ∀ {ts : List ValType}, allFit C bs ts → allFit C as ts := by
  induction h with
  | nil => exact fun h => h
  | cons x _ ih =>
    intro ts k
    cases ts with
    | nil => simp [WasmLink.allFit] at k
    | cons t ts =>
      simp only [WasmLink.allFit,Bool.and_eq_true] at k ⊢
      exact ⟨Ty.below_fits x k.1,ih k.2⟩

theorem Below.length (h : Below as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Ty.below_isRef {a b : Ty} (h : a.below b) (k : b.isRef) : a.isRef := by
  rcases h with rfl | rfl | ⟨rfl,_⟩ <;> first | rfl | exact k

theorem Ty.below_nonNull {a b : Ty} (h : a.below b) (k : b.isRef) : a.nonNull.below b.nonNull := by
  rcases h with rfl | rfl | ⟨rfl,v,rfl,r⟩
  · cases b with
    | bot => exact .inr (.inl rfl)
    | botRef => exact .inr (.inl rfl)
    | val v =>
      cases v <;> simp [Ty.isRef,ValType.isRef] at k
      exact .inr (.inr ⟨rfl,_,rfl,rfl⟩)
  · exact .inr (.inl rfl)
  · cases v <;> simp [ValType.isRef] at r
    exact .inr (.inr ⟨rfl,_,rfl,rfl⟩)

/-- What the checker knows is true of the stack `s`. -/
def Covers (loose : Bool) (top s : List Ty) : Prop :=
  ∃ a low, s = a ++ low ∧ Below top a ∧ (loose = false → low = [])

theorem Covers.refl (loose : Bool) (s : List Ty) : Covers loose s s :=
  ⟨s,[],by simp,.refl s,fun _ => rfl⟩

theorem Covers.start : Covers (Stack.mk ts false).loose (Stack.mk ts false).top ts := .refl false ts

theorem Covers.push (h : Covers loose top s) (k : Below a b) : Covers loose (a++top) (b++s) := by
  obtain ⟨c,low,rfl,x,y⟩ := h
  exact ⟨b++c,low,by simp,k.append x,y⟩

theorem take_complete : ∀ {ts : List Ty} {top rest : List Ty}, Covers loose top (ts ++ rest) →
    ∃ us rem, take loose ts.length top = some (us,rem) ∧ Below us ts ∧ Covers loose rem rest
  | [], top, rest, h => ⟨[],top,rfl,.nil,h⟩
  | t::ts, [], rest, ⟨a,low,e,x,y⟩ => by
    cases x
    cases loose with
    | false => simp [y rfl] at e
    | true => exact ⟨_,[],rfl,.bots (t::ts),[],rest,rfl,.nil,by simp⟩
  | t::ts, x::top, rest, ⟨a,low,e,b,y⟩ => by
    cases b with
    | cons x b =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      obtain ⟨us,rem,h,k,z⟩ := take_complete (ts := ts) (rest := rest) ⟨_,low,e,b,y⟩
      exact ⟨_::us,rem,by simp [take,h],.cons x k,z⟩

/-! ## Instructions -/

theorem choose_sound (h : choose a b = some t) :
    t.isPlain ∧ (a = .bot ∨ a = t) ∧ (b = .bot ∨ b = t) := by
  unfold choose at h
  split at h
  · rename_i k
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at k
    obtain ⟨⟨ha,hb⟩,k⟩ := k
    split at h <;> simp only [Option.some.injEq,beq_iff_eq] at * <;> subst h
    · simp_all
    · rcases k with (k | k) | k <;> simp_all
  · simp at h

theorem choose_complete (p : t.isPlain) (ha : a = .bot ∨ a = t) (hb : b = .bot ∨ b = t) :
    ∃ u, choose a b = some u ∧ u.below t := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨.bot,by simp [choose,Ty.isPlain],.inl rfl⟩
  · refine ⟨b,?_,.inr (.inl rfl)⟩
    simp only [choose,p]
    simp [Ty.isPlain]
  · refine ⟨a,?_,.inr (.inl rfl)⟩
    simp only [choose,p]
    cases a <;> simp [Ty.isPlain]
  · refine ⟨b,?_,.inr (.inl rfl)⟩
    simp [choose,p]

theorem fixedPlan_some (h : fixedPlan C ins outs = (n,act)) (k : act ts = some r) :
    allFit C ts ins.reverse ∧ r = outs.map stack := by
  simp only [fixedPlan,Prod.mk.injEq] at h
  obtain ⟨_,rfl⟩ := h
  simp only at k
  split at k <;> simp_all

theorem refPlan_some (h : refPlan f = (n,act)) (len : ts.length = n) (k : act ts = some r) :
    ∃ t, ts = [t] ∧ t.isRef ∧ r = some [f t] := by
  cases h
  match ts, len with
  | [t], _ =>
    replace k : (if _ then _ else _) = some r := k
    split at k <;> simp at k
    exact ⟨t,rfl,‹_›,k.symm⟩

theorem plan_sound (h : plan C known op = some (n,act)) (len : ts.length = n) (k : act ts = some r) :
    match r with
    | some outs => Effect C known op ts outs
    | none => Final C op ts := by
  unfold plan at h
  split at h
  · cases h
    match ts, len with
    | [t], _ => cases k; exact .drop
  · cases h
    match ts, len with
    | [c,b,a], _ =>
      replace k : (if _ then _ else _) = some r := k
      split at k <;> simp at k
      rename_i hc
      obtain ⟨t,ht,rfl⟩ := k
      obtain ⟨p,x,y⟩ := choose_sound ht
      exact .select hc p x y
  · obtain ⟨t,rfl,k,rfl⟩ := refPlan_some (Option.some.inj h) len k
    exact .isNull ‹_›
  · obtain ⟨t,rfl,k,rfl⟩ := refPlan_some (Option.some.inj h) len k
    exact .asNonNull ‹_›
  · obtain ⟨goal,hg,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    match ts, len with
    | t::ts, _ =>
      replace k : (if _ then _ else _) = some r := k
      split at k <;> simp at k
      rename_i c
      simp only [Bool.and_eq_true] at c
      subst k
      exact .brOnNull c.1 hg c.2
  · obtain ⟨goal,hg,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · rename_i last others e
      cases h
      match ts, len with
      | t::ts, _ =>
        replace k : (if _ then _ else _) = some r := k
        split at k <;> simp at k
        rename_i c
        simp only [Bool.and_eq_true] at c
        subst k
        exact .brOnNonNull c.1.1.1 hg e c.1.1.2 c.1.2 c.2
  · obtain ⟨goal,hg,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    match ts, len with
    | t::ts, _ =>
      replace k : (if _ then _ else _) = some r := k
      split at k <;> simp at k
      rename_i c
      simp only [Bool.and_eq_true,List.all_eq_true] at c
      subst k
      refine .brTable c.1 fun l m => ?_
      have := c.2 l m
      cases e : C.labels[l]? with
      | none => simp [e] at this
      | some goal => exact ⟨goal,rfl,by simpa [e] using this⟩
  · split at h
    · rename_i e
      obtain ⟨f,rfl⟩ := fixedPlan_some (Option.some.inj h) k
      exact .fixed e f
    · obtain ⟨⟨ins,outs⟩,e,h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨f,rfl⟩ := fixedPlan_some h k
      exact .fixed e f

theorem plan_fixed (h : signature C known op = some (ins,outs)) :
    plan C known op = some (fixedPlan C ins (some outs)) := by
  cases op <;> simp_all [signature,plan,finalSignature]
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem plan_final (h : finalSignature C op = some ins) :
    plan C known op = some (fixedPlan C ins none) := by
  cases op <;> simp_all [plan,finalSignature]

theorem fixedPlan_act (h : allFit C ts ins.reverse) :
    (fixedPlan C ins outs).2 ts = some (outs.map stack) := by
  simp [fixedPlan,h]

theorem plan_effect (h : Effect C known op ins outs) (b : Below ts ins) :
    ∃ act us, plan C known op = some (ins.length,act) ∧ act ts = some (some us) ∧ Below us outs := by
  cases h with
  | @fixed _ wanted given _ s f =>
    refine ⟨(fixedPlan C wanted (some given)).2,_,?_,fixedPlan_act (b.allFit f),.refl _⟩
    simp [plan_fixed s,fixedPlan,allFit_length f]
  | drop => exact ⟨_,_,rfl,rfl,.nil⟩
  | select hc p x y =>
    obtain ⟨_,_,rfl,bc,b⟩ := b.cons_inv
    obtain ⟨_,_,rfl,bb,b⟩ := b.cons_inv
    obtain ⟨_,_,rfl,ba,b⟩ := b.cons_inv
    cases b.nil_inv
    have low : ∀ {u v t : Ty}, u.below v → (v = .bot ∨ v = t) → t.isPlain → (u = .bot ∨ u = t) := by
      intro u v t h k p
      rcases h with rfl | rfl | ⟨rfl,w,rfl,r⟩
      · exact .inl rfl
      · exact k
      · rcases k with k | rfl
        · cases k
        · simp [Ty.isPlain,r] at p
    obtain ⟨u,hu,k⟩ := choose_complete p (low ba x p) (low bb y p)
    exact ⟨_,[u],rfl,by simp [Ty.below_fits bc hc,hu],.cons k .nil⟩
  | isNull r =>
    obtain ⟨_,_,rfl,k,e⟩ := b.cons_inv
    cases e.nil_inv
    exact ⟨_,_,rfl,ite_eq_left (Ty.below_isRef k r),.refl _⟩
  | asNonNull r =>
    obtain ⟨_,_,rfl,k,e⟩ := b.cons_inv
    cases e.nil_inv
    exact ⟨_,_,rfl,ite_eq_left (Ty.below_isRef k r),.cons (Ty.below_nonNull k r) .nil⟩
  | @brOnNull _ goal _ _ r hg f =>
    obtain ⟨_,_,rfl,b,bs⟩ := b.cons_inv
    refine ⟨(onNullPlan C goal.types).2,_,?_,?_,.cons (Ty.below_nonNull b r) (.refl _)⟩
    · simp [plan,hg,onNullPlan,allFit_length f]
    · exact ite_eq_left (by simp [Ty.below_isRef b r,bs.allFit f])
  | @brOnNonNull _ goal last others _ _ r hg e k l f =>
    obtain ⟨_,_,rfl,b,bs⟩ := b.cons_inv
    refine ⟨(onNonNullPlan C last others).2,_,?_,?_,.refl _⟩
    · simp [plan,hg,e,onNonNullPlan,allFit_length f]
    · exact ite_eq_left (by simp [Ty.below_isRef b r,bs.allFit f,Ty.below_fits (Ty.below_nonNull b r) k,l])

theorem plan_stop (h : Final C op ins) (b : Below ts ins) :
    ∃ act, plan C known op = some (ins.length,act) ∧ act ts = some none := by
  cases h with
  | @fixed _ wanted _ s f =>
    refine ⟨(fixedPlan C wanted none).2,?_,fixedPlan_act (b.allFit f)⟩
    simp [plan_final s,fixedPlan,allFit_length f]
  | @brTable last ls _ _ hc k =>
    obtain ⟨_,_,rfl,b,bs⟩ := b.cons_inv
    obtain ⟨goal,hg,f⟩ := k _ (List.mem_cons_self ..)
    refine ⟨(tablePlan C (last::ls) goal.types.length).2,?_,?_⟩
    · simp [plan,hg,tablePlan,allFit_length f]
    · refine ite_eq_left ?_
      simp only [Ty.below_fits b hc,Bool.true_and,List.all_eq_true]
      intro l m
      obtain ⟨goal,hg,f⟩ := k l m
      rw [hg]
      exact bs.allFit f

theorem step_sound (h : step C known op s = some s') :
    (∃ ins outs rest, s' = {top := outs ++ rest, loose := s.loose} ∧ Effect C known op ins outs ∧
      take s.loose ins.length s.top = some (ins,rest)) ∨
    (∃ ins rest, s' = {top := [], loose := true} ∧ Final C op ins ∧
      take s.loose ins.length s.top = some (ins,rest)) := by
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨n,act,hp,ts,rest,ht,r,hr,h⟩ := h
  have len := take_length ht
  have e := plan_sound hp len hr
  subst len
  cases r with
  | some outs => simp at h; exact .inl ⟨ts,outs,rest,h.symm,e,ht⟩
  | none => simp at h; exact .inr ⟨ts,rest,h.symm,e,ht⟩

theorem step_effect (h : Effect C known op ins outs) (c : Covers s.loose s.top (ins ++ below)) :
    ∃ s', step C known op s = some s' ∧ Covers s'.loose s'.top (outs ++ below) := by
  obtain ⟨ts,rest,ht,b,c⟩ := take_complete c
  obtain ⟨act,us,hp,ha,k⟩ := plan_effect h b
  exact ⟨{top := us ++ rest, loose := s.loose},by simp [step,hp,ht,ha],c.push k⟩

theorem step_final (h : Final C op ins) (c : Covers s.loose s.top (ins ++ below)) :
    step C known op s = some {top := [], loose := true} := by
  obtain ⟨ts,rest,ht,b,c⟩ := take_complete c
  obtain ⟨act,hp,ha⟩ := plan_stop (known := known) h b
  simp [step,hp,ht,ha]

end WasmLink
