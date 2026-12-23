import WasmLinkValidSteps

/-! The checker accepts exactly the valid modules (`validate_exact`).

The checker knows less about a stack than the typing rules do, since the
rules name every operand that unreachable code takes. For soundness, those
operands can be chosen from the end of a block backwards. For completeness,
what the checker knows always covers the real stack. -/
namespace WasmLink
open CoreLink

/-! ## Sequences -/

theorem finish_sound (h : finish C s outs) :
    ∃ low, (s.loose = false → low = []) ∧ allFit C (s.top ++ low) outs.reverse := by
  unfold finish at h
  split at h
  · rename_i ts ht
    obtain ⟨low,hl,e⟩ := take_sound (loose := s.loose) [] (fun _ => rfl) ht
    exact ⟨low,hl,by simpa [e] using h⟩
  · simp at h

theorem finish_complete (h : allFit C t outs.reverse) (c : Covers s.loose s.top t) :
    finish C s outs := by
  have c : Covers s.loose s.top (t ++ []) := by simpa using c
  obtain ⟨ts,rest,ht,b,a,low,e,k,_⟩ := take_complete c
  have len := allFit_length h
  simp only [List.length_reverse] at len
  rw [len] at ht
  have : a = [] := (List.append_eq_nil_iff.mp e.symm).1
  subst this
  cases k
  simp [finish,ht,b.allFit h]

theorem enter_sound (h : enter C t extra s = some ((ps,rs),s')) :
    blockSig C t = some (ps,rs) ∧ s'.loose = s.loose ∧
    ∀ low, (s.loose = false → low = []) → ∃ ins low', (s.loose = false → low' = []) ∧
      allFit C ins (ps ++ extra).reverse ∧ s.top ++ low' = ins ++ (s'.top ++ low) := by
  simp only [enter,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨p,r,hb,ts,rest,ht,h⟩ := h
  split at h <;> simp at h
  rename_i f
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  refine ⟨hb,rfl,fun low hl => ?_⟩
  obtain ⟨low',hl',e⟩ := take_sound low hl ht
  exact ⟨ts,low',hl',f,e⟩

theorem enter_complete (hb : blockSig C t = some (ps,rs)) (f : allFit C ins (ps ++ extra).reverse)
    (c : Covers s.loose s.top (ins ++ below)) :
    ∃ s', enter C t extra s = some ((ps,rs),s') ∧
      Covers (s'.push rs).loose (s'.push rs).top (stack rs ++ below) := by
  obtain ⟨ts,rest,ht,b,c⟩ := take_complete c
  have len := allFit_length f
  simp only [List.length_reverse] at len
  rw [len] at ht
  exact ⟨{s with top := rest},by
    simp only [enter,hb,Option.bind_eq_bind,Option.bind_some,ht]
    rw [ite_eq_left (b.allFit f)]
    rfl,c.push (.refl _)⟩

/-- The checker's stack, with operands below it that explain unreachable
code. -/
def Explained (C : Context) (known : List Nat) (code : Code) (s : Stack) (outs : List ValType) : Prop :=
  ∃ low, (s.loose = false → low = []) ∧ Typed C known code (s.top ++ low) outs

theorem Explained.body (h : Explained C known code {top := ts} outs) : Typed C known code ts outs := by
  obtain ⟨low,hl,h⟩ := h
  simpa [hl rfl] using h

/-- Put a block in front of code that is explained. -/
theorem Explained.after (h : Explained C known rest (s'.push rs) outs)
    (e : enter C t extra s = some ((ps,rs),s'))
    (f : ∀ {ins below}, allFit C ins (ps ++ extra).reverse →
      Typed C known rest (stack rs ++ below) outs → Typed C known code (ins ++ below) outs) :
    Explained C known code s outs := by
  obtain ⟨low,hl,h⟩ := h
  obtain ⟨_,hs,e⟩ := enter_sound e
  obtain ⟨ins,low',hl',a,e⟩ := e low (by simpa [Stack.push,hs] using hl)
  refine ⟨low',hl',?_⟩
  rw [e]
  exact f a (by simpa [Stack.push] using h)

mutual

theorem check_sound : ∀ {code : Code} {C : Context} {known : List Nat} {s : Stack} {outs : List ValType},
    check C known code s outs = .ok () → Explained C known code s outs
  | .nil, C, known, s, outs, h => by
    unfold check at h
    split at h <;> first | (simp at h; done) | skip
    obtain ⟨low,hl,f⟩ := finish_sound ‹_›
    exact ⟨low,hl,.nil f⟩
  | .op op rest, C, known, s, outs, h => by
    unfold check at h
    split at h <;> first | (simp at h; done) | skip
    rename_i s' hs
    obtain ⟨low,hl,k⟩ := check_sound h
    rcases step_sound hs with ⟨ins,mid,rem,rfl,e,ht⟩ | ⟨ins,rem,rfl,e,ht⟩
    · obtain ⟨low',hl',t⟩ := take_sound low hl ht
      exact ⟨low',hl',by rw [t]; exact .op e (by simpa using k)⟩
    · obtain ⟨low',hl',t⟩ := take_sound (loose := s.loose) [] (fun _ => rfl) ht
      exact ⟨low',hl',by rw [t]; exact .final e k⟩
  | .block t body rest, C, known, s, outs, h => by
    unfold check at h
    split at h <;> first | (simp at h; done) | skip
    rename_i he
    split at h <;> first | (simp at h; done) | skip
    rename_i hb
    exact (check_sound h).after he fun f k =>
      .block (enter_sound he).1 (by simpa using f) (check_sound hb).body k
  | .loop t body rest, C, known, s, outs, h => by
    unfold check at h
    split at h <;> first | (simp at h; done) | skip
    rename_i he
    split at h <;> first | (simp at h; done) | skip
    rename_i hb
    exact (check_sound h).after he fun f k =>
      .loop (enter_sound he).1 (by simpa using f) (check_sound hb).body k
  | .cond t yes no rest, C, known, s, outs, h => by
    unfold check at h
    split at h <;> first | (simp at h; done) | skip
    rename_i he
    split at h <;> first | (simp at h; done) | skip
    rename_i hy
    split at h <;> first | (simp at h; done) | skip
    rename_i hn
    exact (check_sound h).after he fun f k =>
      .cond (enter_sound he).1 f (check_sound hy).body (check_sound hn).body k
  | .tryTable t catches body rest, C, known, s, outs, h => by
    unfold check at h
    split at h <;> first | (simp at h; done) | skip
    rename_i he
    split at h <;> first | (simp at h; done) | skip
    rename_i hc
    split at h <;> first | (simp at h; done) | skip
    rename_i hb
    exact (check_sound h).after he fun f k =>
      .tryTable (enter_sound he).1 (by simpa using f) (List.all_eq_true.mp hc) (check_sound hb).body k
  | .tryCatch t body handlers rest, C, known, s, outs, h => by
    unfold check at h
    split at h <;> first | (simp at h; done) | skip
    rename_i he
    split at h <;> first | (simp at h; done) | skip
    rename_i hb
    split at h <;> first | (simp at h; done) | skip
    rename_i hh
    exact (check_sound h).after he fun f k =>
      .tryCatch (enter_sound he).1 (by simpa using f) (check_sound hb).body (checkHandlers_sound hh) k
  | .tryDelegate t body l rest, C, known, s, outs, h => by
    unfold check at h
    split at h <;> first | (simp at h; done) | skip
    rename_i he
    split at h <;> first | (simp at h; done) | skip
    rename_i hc
    split at h <;> first | (simp at h; done) | skip
    rename_i hb
    exact (check_sound h).after he fun f k =>
      .tryDelegate (enter_sound he).1 (by simpa using f) (check_sound hb).body hc k

theorem checkHandlers_sound : ∀ {hs : Handlers} {C : Context} {known : List Nat} {rs : List ValType},
    checkHandlers C known hs rs = .ok () → Handled C known hs rs
  | .nil, _, _, _, _ => .nil
  | .on tag body rest, C, known, rs, h => by
    unfold checkHandlers at h
    split at h <;> first | (simp at h; done) | skip
    rename_i hc
    split at h <;> first | (simp at h; done) | skip
    rename_i hb
    exact .on hc (check_sound hb).body (checkHandlers_sound h)

end

mutual

theorem check_complete : ∀ {code : Code} {C : Context} {known : List Nat} {t : List Ty}
    {outs : List ValType}, Typed C known code t outs →
    ∀ {s : Stack}, Covers s.loose s.top t → check C known code s outs = .ok ()
  | .nil, _, _, _, _, .nil f, _, c => by simp [check,finish_complete f c]
  | .op .., _, _, _, _, .op e k, _, c => by
    obtain ⟨s',hs,c⟩ := step_effect e c
    simp only [check,hs]
    exact check_complete k c
  | .op .., _, _, _, _, .final (any := any) e k, _, c => by
    simp only [check,step_final e c]
    exact check_complete k ⟨[],any,rfl,.nil,by simp⟩
  | .block .., _, _, _, _, .block b f y k, _, c => by
    obtain ⟨s',hs,c⟩ := enter_complete (extra := []) b (by simpa using f) c
    simp only [check,hs,check_complete y .start]
    exact check_complete k c
  | .loop .., _, _, _, _, .loop b f y k, _, c => by
    obtain ⟨s',hs,c⟩ := enter_complete (extra := []) b (by simpa using f) c
    simp only [check,hs,check_complete y .start]
    exact check_complete k c
  | .cond .., _, _, _, _, .cond b f y n k, _, c => by
    obtain ⟨s',hs,c⟩ := enter_complete b f c
    simp only [check,hs,check_complete y .start,check_complete n .start]
    exact check_complete k c
  | .tryTable .., _, _, _, _, .tryTable b f v y k, _, c => by
    obtain ⟨s',hs,c⟩ := enter_complete (extra := []) b (by simpa using f) c
    simp only [check,hs,List.all_eq_true.mpr v,ite_true,check_complete y .start]
    exact check_complete k c
  | .tryCatch .., _, _, _, _, .tryCatch b f y h k, _, c => by
    obtain ⟨s',hs,c⟩ := enter_complete (extra := []) b (by simpa using f) c
    simp only [check,hs,check_complete y .start,checkHandlers_complete h]
    exact check_complete k c
  | .tryDelegate .., _, _, _, _, .tryDelegate b f y l k, _, c => by
    obtain ⟨s',hs,c⟩ := enter_complete (extra := []) b (by simpa using f) c
    simp only [check,hs,l,ite_true,check_complete y .start]
    exact check_complete k c

theorem checkHandlers_complete : ∀ {hs : Handlers} {C : Context} {known : List Nat}
    {rs : List ValType}, Handled C known hs rs → checkHandlers C known hs rs = .ok ()
  | .nil, _, _, _, _ => rfl
  | .on .., _, _, _, .on c y h => by
    simp only [checkHandlers,c,check_complete y .start]
    exact checkHandlers_complete h

end

/-- Checking the code of a block or function decides whether it is typed. -/
theorem check_exact : check C known code {top := s} outs = .ok () ↔ Typed C known code s outs :=
  ⟨fun h => (check_sound h).body,fun h => check_complete h .start⟩

/-! ## Modules -/

theorem unit_exact {p : Unit → Prop} : (∃ x, p x) ↔ p () :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨_,h⟩⟩

theorem every_exact {f : α → Result Unit} : ∀ {xs : List α} {i : Nat},
    every what f xs i = .ok () ↔ ∀ x ∈ xs, f x = .ok ()
  | [], _ => by simp [every]
  | x::xs, i => by
    unfold every
    cases h : f x <;> simp [h,every_exact (xs := xs)]

theorem checkConst_exact : checkConst C n e t = .ok () ↔ ConstExpr C n e t := by
  simp only [checkConst,bind_ok,unit_exact,require_ok,check_exact,ConstExpr]

theorem checkFunction_exact : checkFunction C f = .ok () ↔ f.Valid C := by
  unfold checkFunction Function.Valid
  cases C.types[f.type]? with
  | none => simp
  | some t =>
    simp only [bind_ok,unit_exact,require_ok,check_exact,Prod.exists,Option.some.injEq]
    constructor
    · rintro ⟨l,c,h⟩; exact ⟨t,l,c,rfl,h⟩
    · rintro ⟨_,l,c,rfl,h⟩; exact ⟨l,c,h⟩

theorem checkGlobal_exact : checkGlobal C p = .ok () ↔ p.1.Valid C p.2 := by
  simp only [checkGlobal,bind_ok,unit_exact,require_ok,checkConst_exact,Global.Valid]

theorem checkElement_exact : checkElement C e = .ok () ↔ e.Valid C := by
  simp only [checkElement,Element.Valid,bind_ok,unit_exact,require_ok,every_exact,checkConst_exact,
    Bool.and_eq_true,and_assoc]
  cases e.placement with
  | active i offset =>
    cases h : C.tables[i]? <;> simp [h,bind_ok,require_ok,checkConst_exact]
  | passive => simp
  | declared => simp

theorem checkData_exact : checkData C d = .ok () ↔ d.Valid C := by
  unfold checkData Data.Valid
  cases d.placement with
  | active i offset => cases h : C.memories[i]? <;> simp [h,checkConst_exact]
  | passive => simp
  | declared => simp

theorem checkStart_exact : checkStart C start = .ok () ↔
    ∀ f ∈ start, C.funcType f = some {params := [], results := []} := by
  cases start <;> simp [checkStart,require_ok]

theorem distinct_exact : ∀ {names : List String} {seen : Std.HashSet String},
    distinct names seen ↔ names.Nodup ∧ ∀ n ∈ names, n ∉ seen
  | [], _ => by simp [distinct]
  | n::names, seen => by
    simp only [distinct,Bool.and_eq_true,distinct_exact (names := names),Std.HashSet.mem_insert,
      List.nodup_cons,List.mem_cons,forall_eq_or_imp]
    simp only [Bool.not_eq_true',← Bool.not_eq_true,Std.HashSet.contains_iff_mem,beq_iff_eq,not_or]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨⟨fun m => (c n m).1 rfl,b⟩,a,fun x m => (c x m).2⟩
    · rintro ⟨⟨a,b⟩,c,d⟩
      exact ⟨c,b,fun x m => ⟨fun e => a (e ▸ m),d x m⟩⟩

/-- The checker accepts a module exactly when it is valid. -/
theorem validate_exact : validate m counted = .ok () ↔ Valid m counted := by
  simp only [validate,bind_ok,unit_exact,every_exact,require_ok,checkStart_exact,checkGlobal_exact,
    checkElement_exact,checkData_exact,checkFunction_exact,distinct_exact,Std.HashSet.not_mem_empty,
    not_false_eq_true,implies_true,and_true]
  constructor
  · rintro ⟨n,a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨n,a,b,l,c,d,e,f,g,h,i,j,k⟩
  · rintro ⟨n,a,b,l,c,d,e,f,g,h,i,j,k⟩
    exact ⟨n,a,b,c,d,e,f,g,h,i,j,k,l⟩

end WasmLink
