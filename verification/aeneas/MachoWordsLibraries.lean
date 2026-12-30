import MachoWordsRead

/-! Files, libraries and frameworks. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open bald_args_state bald_args_common bald_args_macho
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]
variable {I : Type} [Ends I] (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

theorem Asked.move {passed up passed' up' : List Std.Usize} {n : Nat} {x : Input} {l : MachoLink.Loading} {w : Bool} (h : Asked passed up n x l w)
    (a : (∃ i ∈ passed', i.val = n) ↔ ∃ i ∈ passed, i.val = n) (b : (∃ i ∈ up', i.val = n) ↔ ∃ i ∈ up, i.val = n) : Asked passed' up' n x l w :=
  ⟨h.weak,a.trans h.reexport,b.trans h.upward,h.whole,h.ordinary⟩

theorem Same.move {passed up passed' up' : List Std.Usize} {n : Nat} {x : Input} {r : MachoLink.Request} (h : Same passed up n x r)
    (a : (∃ i ∈ passed', i.val = n) ↔ ∃ i ∈ passed, i.val = n) (b : (∃ i ∈ up', i.val = n) ↔ ∃ i ∈ up, i.val = n) : Same passed' up' n x r := by
  cases r with
  | path p w l => exact ⟨h.1,h.2.move a b⟩
  | named p w l => exact ⟨h.1,h.2.move a b⟩
  | framework p l => exact ⟨h.1,h.2.move a b⟩

/-- One more input for one more request. -/
theorem request_ok {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : Input} {r : MachoLink.Request} {v : alloc.vec.Vec Input}
    {needed passed up : alloc.vec.Vec Std.Usize} (e : v.val = s.input.inputs.val ++ [x]) (new : Same passed.val up.val s.input.inputs.val.length x r)
    (a : ∀ n < s.input.inputs.val.length, (∃ i ∈ passed.val, i.val = n) ↔ ∃ i ∈ s.macho.reexport_inputs.val, i.val = n)
    (b : ∀ n < s.input.inputs.val.length, (∃ i ∈ up.val, i.val = n) ↔ ∃ i ∈ s.macho.upward_inputs.val, i.val = n)
    (a' : ∀ i ∈ passed.val, i.val < s.input.inputs.val.length+1) (b' : ∀ i ∈ up.val, i.val < s.input.inputs.val.length+1) :
    Means m0 { s with input := { s.input with inputs := v }, macho := { s.macho with needed_inputs := needed, reexport_inputs := passed, upward_inputs := up } } (o.request r) := by
  have size := M.size
  refine { M with size := ?_, requests := ?_, early := ⟨fun i m => ?_,fun i m => ?_⟩ }
  · simp [MachoLink.Options.request,e,size]
  · intro n y q h1 h2
    simp only [e] at h1
    simp only [MachoLink.Options.request] at h2
    rcases Nat.lt_trichotomy n s.input.inputs.val.length with l | rfl | l
    · rw [List.getElem?_append_left l] at h1
      rw [Array.getElem?_push_lt (by omega)] at h2
      exact (M.requests n y q h1 (by rw [Array.getElem?_eq_getElem (by omega)]; exact h2)).move (a n l) (b n l)
    · rw [List.getElem?_append_right (Nat.le_refl _)] at h1
      rw [size,Array.getElem?_push_size] at h2
      simp at h1
      cases h2; subst h1; exact new
    · rw [List.getElem?_eq_none (by simp; omega)] at h1; cases h1
  · have := a' i m; simp [MachoLink.Options.request]; omega
  · have := b' i m; simp [MachoLink.Options.request]; omega

theorem input_ok {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {direct : Bool} {k : InputKind} {x : Input}
    (run : InputState.input direct s.input k = ok x) : x.kind = k ∧ x.weak = false ∧ x.whole_archive = false ∧
      x.script_applied = false ∧ x.lazy = false ∧ x.binary = false ∧ x.link_static = false := by
  obtain ⟨p1,p2,p3,p4,g,p5⟩ := M.plain
  unfold InputState.input at run
  simp only [p4,p5,bind_ok,bind_tc_ok] at run
  rw [← given run]
  exact ⟨rfl,rfl,p1,rfl,rfl,p2,p3⟩

/-- A list of inputs with one more, at the end of all inputs. -/
theorem listed {l l' : alloc.vec.Vec Std.Usize} {n : Nat} {i : Std.Usize} (e : l'.val = l.val ++ [i]) (at_ : i.val = n) (small : ∀ i ∈ l.val, i.val < n) :
    (∀ k < n, (∃ i ∈ l'.val, i.val = k) ↔ ∃ i ∈ l.val, i.val = k) ∧ (∀ i ∈ l'.val, i.val < n+1) ∧ ∃ i ∈ l'.val, i.val = n := by
  refine ⟨fun k lt => ⟨?_,?_⟩,?_,⟨i,by rw [e]; simp,at_⟩⟩
  · rintro ⟨x,m,rfl⟩
    rw [e,List.mem_append,List.mem_singleton] at m
    rcases m with m | rfl
    · exact ⟨x,m,rfl⟩
    · omega
  · rintro ⟨x,m,h⟩; exact ⟨x,by rw [e]; exact List.mem_append_left _ m,h⟩
  · intro x m
    rw [e,List.mem_append,List.mem_singleton] at m
    rcases m with m | rfl
    · have := small x m; omega
    · omega

theorem unlisted {l : alloc.vec.Vec Std.Usize} {n : Nat} (small : ∀ i ∈ l.val, i.val < n) : ¬ ∃ i ∈ l.val, i.val = n := by
  rintro ⟨x,m,h⟩; have := small x m; omega

/-- One more input without a list. -/
theorem push_ok {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : Input} {r : MachoLink.Request} {v : alloc.vec.Vec Input}
    (e : alloc.vec.Vec.push s.input.inputs x = ok v) {l : MachoLink.Loading} {w : Bool} (ll : l = .weak ∨ l = .regular)
    (x1 : x.weak = (l == .weak)) (x2 : x.whole_archive = w) (x3 : x.script_applied = false ∧ x.lazy = false ∧ x.binary = false ∧ x.link_static = false)
    (same : ∀ passed up n, Asked passed up n x l w → Same passed up n x r) : Means m0 { s with input := { s.input with inputs := v } } (o.request r) := by
  have early := M.early
  rw [← M.size] at early
  refine request_ok s M (pushed e) (same _ _ _ ⟨x1,?_,?_,x2,x3⟩) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun i m => Nat.lt_succ_of_lt (early.1 i m)) (fun i m => Nat.lt_succ_of_lt (early.2 i m))
  · exact ⟨fun k => absurd k (unlisted early.1),fun k => by rcases ll with rfl | rfl <;> cases k⟩
  · exact ⟨fun k => absurd k (unlisted early.2),fun k => by rcases ll with rfl | rfl <;> cases k⟩

open bald_args_macho_settings.library in
theorem use_ok {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {how : Use} {l : MachoLink.Loading}
    (pair : (how,l) ∈ [(Use.Weak,.weak),(Use.Needed,.regular),(Use.Reexport,.reexport),(Use.Upward,.upward)]) {k : InputKind} {r : MachoLink.Request}
    (same : ∀ passed up n x, x.kind = k → Asked passed up n x l false → Same passed up n x r) {q} (run : Use.push how s.input s.macho k = ok q) :
    Means m0 { s with input := q.1, macho := q.2 } (o.request r) := by
  have early := M.early
  rw [← M.size] at early
  have len : (alloc.vec.Vec.len s.input.inputs).val = s.input.inputs.val.length := by simp
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pair
  unfold Use.push at run
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only at run
  · peel run with x xe
    peel run with v ve
    rw [← given run]
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    exact push_ok s M ve (.inl rfl) rfl x3 x4 fun _ _ _ a => same _ _ _ _ x1 a
  · peel run with nd ne
    peel run with y ye
    unfold InputState.push at ye
    peel ye with x xe
    peel ye with v ve
    obtain rfl := given ye
    rw [← given run]
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    refine request_ok s M (pushed ve) (same _ _ _ _ x1 ⟨x2,?_,?_,x3,x4⟩) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun i m => Nat.lt_succ_of_lt (early.1 i m)) (fun i m => Nat.lt_succ_of_lt (early.2 i m))
    · exact ⟨fun k => absurd k (unlisted early.1),fun k => by cases k⟩
    · exact ⟨fun k => absurd k (unlisted early.2),fun k => by cases k⟩
  · peel run with nd ne
    peel run with y ye
    unfold InputState.push at ye
    peel ye with x xe
    peel ye with v ve
    obtain rfl := given ye
    rw [← given run]
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    obtain ⟨a,b,c⟩ := listed (pushed ne) len early.1
    refine request_ok s M (pushed ve) (same _ _ _ _ x1 ⟨x2,?_,?_,x3,x4⟩) a (fun _ _ => Iff.rfl) b (fun i m => Nat.lt_succ_of_lt (early.2 i m))
    · exact ⟨fun _ => rfl,fun _ => c⟩
    · exact ⟨fun k => absurd k (unlisted early.2),fun k => by cases k⟩
  · peel run with nd ne
    peel run with y ye
    unfold InputState.push at ye
    peel ye with x xe
    peel ye with v ve
    obtain rfl := given ye
    rw [← given run]
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    obtain ⟨a,b,c⟩ := listed (pushed ne) len early.2
    refine request_ok s M (pushed ve) (same _ _ _ _ x1 ⟨x2,?_,?_,x3,x4⟩) (fun _ _ => Iff.rfl) a (fun i m => Nat.lt_succ_of_lt (early.1 i m)) b
    · exact ⟨fun k => absurd k (unlisted early.1),fun k => by cases k⟩
    · exact ⟨fun _ => rfl,fun _ => c⟩

open bald_args_macho_settings.library

/-- Only an ASCII character has its byte first. -/
theorem first_byte {w : String} {k : Char} (small_ : k.val.toNat < 128) (h : (bytes w).head? = (bytes (String.singleton k)).head?) :
    ∃ x, w = String.singleton k ++ x := by
  have v (c : Char) : bytes (String.singleton c) = (String.utf8EncodeChar c).map fun b => ⟨b.toBitVec⟩ := by
    simp [bytes,String.toByteArray_singleton,List.utf8Encode_singleton]
  have num (n m : Nat) (b : n < 256) (b' : m < 256) (e : (⟨(UInt8.ofNat n).toBitVec⟩ : Std.U8) = ⟨(UInt8.ofNat m).toBitVec⟩) : n = m := by
    have := congrArg UScalar.val e
    simp only [UScalar.val] at this
    have q (n : Nat) (b : n < 256) : (UInt8.ofNat n).toBitVec.toNat = n := by simp; omega
    rw [q n b,q m b'] at this; exact this
  have right : (bytes (String.singleton k)).head? = some ⟨(UInt8.ofNat k.val.toNat).toBitVec⟩ := by
    rw [v]
    unfold String.utf8EncodeChar
    simp only
    rw [ite_eq_left (by omega)]
    rfl
  rw [right] at h
  cases e : w.toList with
  | nil =>
    have : w = "" := String.toList_inj.mp e
    subst this; cases h
  | cons c cs =>
    have e' : w = String.singleton c ++ String.ofList cs := String.toList_inj.mp (by simp [e])
    rw [e',bytes_append,v] at h
    have : c.val.toNat = k.val.toNat := by
      unfold String.utf8EncodeChar at h
      simp only at h
      split at h
      · simp only [List.map_cons,List.cons_append,List.head?_cons,Option.some.injEq] at h
        exact num _ _ (by omega) (by omega) h
      split at h
      · simp only [List.map_cons,List.cons_append,List.head?_cons,Option.some.injEq] at h
        have := num _ _ (by omega) (by omega) h; omega
      split at h
      · simp only [List.map_cons,List.cons_append,List.head?_cons,Option.some.injEq] at h
        have := num _ _ (by omega) (by omega) h; omega
      · simp only [List.map_cons,List.cons_append,List.head?_cons,Option.some.injEq] at h
        have := num _ _ (by omega) (by omega) h; omega
    have : c = k := Char.ext (UInt32.toNat_inj.mp this)
    subst this
    exact ⟨_,e'⟩

theorem ascii_prefix : ∀ {p : List Char} {w : String}, (∀ c ∈ p, c.val.toNat < 128) → (bytes (String.ofList p)).isPrefixOf (bytes w) = true → p.isPrefixOf w.toList = true
  | [], _, _, _ => by simp
  | c::cs, w, a, h => by
    have e : String.ofList (c::cs) = String.singleton c ++ String.ofList cs := String.toList_inj.mp (by simp)
    obtain ⟨r,h⟩ := List.isPrefixOf_iff_prefix.mp h
    have one : bytes (String.singleton c) ≠ [] := fun k => by
      have : String.singleton c = "" := bytes_inj (k.trans rfl)
      have := congrArg String.toList this
      simp at this
    have hd : (bytes w).head? = (bytes (String.singleton c)).head? := by
      rw [← h,e,bytes_append,List.append_assoc]
      cases q : bytes (String.singleton c) with
      | nil => exact absurd q one
      | cons => rfl
    obtain ⟨x,rfl⟩ := first_byte (a c List.mem_cons_self) hd
    rw [e,bytes_append,bytes_append,List.append_assoc,List.append_cancel_left_eq] at h
    have := ascii_prefix (fun c m => a c (List.mem_cons_of_mem _ m)) (List.isPrefixOf_iff_prefix.mpr ⟨r,h⟩)
    simp [this]

/-- Only a dash has its byte first. -/
theorem dash_first {w : String} (h : (bytes w).head? = some 45#u8) : "-".toList.isPrefixOf w.toList = true := by
  obtain ⟨x,rfl⟩ := first_byte (k := '-') (by decide) (h.trans (by decide +kernel))
  simp

theorem file_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {w : String} (n : w ≠ "") (h : "-".toList.isPrefixOf w.toList = false)
    {a : Str} (t : Text a w) {ws : List String} (c : Sees it i ws) {r : Out σ I} (run : s.on it a i d = ok r) :
    Reads it m0 (o.request (.path w false .regular)) ws r := by
  have p := t.full n
  have no : (45#u8 : Std.U8) ∉ (Slice.val a).head? := by
    intro k
    rw [text_iff.mp t] at k
    rw [dash_first k] at h; cases h
  have q : core.str.Str.starts_with core.str.pattern.PatternChar a '-' = ok false := by
    rw [CliText.startsChar,show core.str.pattern.character '-' = [45#u8] by decide +kernel]
    cases z : Slice.val a with
    | nil => simp [CliText.bytes,z]
    | cons y ys =>
      have : ¬ 45#u8 = y := fun k => no (by rw [z,← k]; rfl)
      simp only [CliText.bytes,z,List.isPrefixOf,ok.injEq,Bool.and_true]
      simpa using this
  have q' : core.str.traits.PartialEqStr.eq a (toStr "-") = ok false := by
    simp only [core.str.traits.PartialEqStr.eq,ok.injEq,decide_eq_false_iff_not]
    rintro rfl
    exact no (by rw [toStr_bytes]; decide +kernel)
  simp only [State.on,word,p,q,q',bind_ok,bind_tc_ok,Bool.false_eq_true,↓reduceIte] at run
  peel run with y ye
  unfold InputState.push_file at ye
  peel ye with z ze
  peel ye with x xe
  peel ye with v ve
  obtain rfl := given ye
  rw [← given run]
  obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
  refine .inl ⟨rfl,push_ok s M ve (.inr rfl) (by rw [x2]; rfl) x3 x4 fun _ _ _ b => ⟨⟨z,x1,?_⟩,b⟩,c⟩
  rw [← given ze]
  exact t

/-- Which option for a library this is. -/
theorem parse_use {a : Str} {w x p : String} {how : Use} (m : (p,how) ∈ [("-weak",Use.Weak),("-needed",Use.Needed),("-reexport",Use.Reexport),("-upward",Use.Upward)])
    (t : Text a w) (e : w = p ++ x) : ∃ r, Use.parse a = ok (some (how,r)) ∧ Text r x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  unfold Use.parse
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨r,c,u⟩ := cut (h := small (by decide +kernel)) t e
    exact ⟨r,by simp only [c,bind_ok,bind_tc_ok],u⟩
  · obtain ⟨r,c,u⟩ := cut (h := small (by decide +kernel)) t e
    refine ⟨r,?_,u⟩
    simp only [uncut t e (p := "-weak") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),c,bind_ok,bind_tc_ok]
  · obtain ⟨r,c,u⟩ := cut (h := small (by decide +kernel)) t e
    refine ⟨r,?_,u⟩
    simp only [uncut t e (p := "-weak") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),uncut t e (p := "-needed") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),c,bind_ok,bind_tc_ok]
  · obtain ⟨r,c,u⟩ := cut (h := small (by decide +kernel)) t e
    refine ⟨r,?_,u⟩
    simp only [uncut t e (p := "-weak") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),uncut t e (p := "-needed") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),
      uncut t e (p := "-reexport") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),c,bind_ok,bind_tc_ok]

/-- What `library::take` returns after `push`. -/
def used (how : Use) (k : InputKind) (j : I) : Result (core.result.Result Bool anyhow.Error × InputState × I × MachoArgs (σ := σ)) := do
  let (input1,macho1) ← Use.push how s.input s.macho k
  ok (core.result.Result.Ok true,input1,j,macho1)

theorem run_use {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {how : Use} {l : MachoLink.Loading}
    (pair : (how,l) ∈ [(Use.Weak,.weak),(Use.Needed,.regular),(Use.Reexport,.reexport),(Use.Upward,.upward)]) {k : InputKind} {r' : MachoLink.Request}
    (same : ∀ passed up n x, x.kind = k → Asked passed up n x l false → Same passed up n x r') {j : I} {ws : List String} (c : Sees it j ws)
    {q : core.result.Result Bool anyhow.Error × InputState × I × MachoArgs (σ := σ)} (e : used s how k j = ok q) {r : Out σ I}
    (yes : q.1 = .Ok true → r = (.Ok true,q.2.1,s.common,s.versions,q.2.2.1,s.link,s.dynamic,q.2.2.2)) : Reads it m0 (o.request r') ws r := by
  unfold used at e
  peel e with z ze
  obtain ⟨z1,z2⟩ := z
  rw [← given e] at yes
  rw [yes rfl]
  exact .inl ⟨rfl,use_ok s M pair same ze,c⟩

/-- The options with a name or path as their argument. -/
theorem library_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {w x : String} {f : String → MachoLink.Request}
    (k : (w,f) ∈ MachoLink.Options.libraries_) {a : Str} (t : Text a w) {ws : List String} (c : Sees it i (x::ws)) {r : Out σ I}
    (run : s.on it a i d = ok r) : Reads it m0 (o.request (f x)) ws r := by
  obtain ⟨b,j,n,u,c⟩ := c
  simp only [MachoLink.Options.libraries_,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
  rcases k with ⟨rfl,rfl⟩ | k
  · word_is t
    obtain ⟨q,e,yes,no⟩ := ran_library it i d s t (option (by decide +kernel)) (by decide) (by decide) (by decide)
      (optimize_skips t (String.append_empty).symm (by decide +kernel) (by decide +kernel) _ _) run
    unfold bald_args_macho_settings.library.take at e
    simp [↓eq_bind,↓branch_ok,LiteralText.toStr_inj,taken it i n,u.owned] at e
    peel e with y ye
    unfold InputState.push at ye
    peel ye with x' xe
    peel ye with v ve
    obtain rfl := given ye
    settling
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    exact .inl ⟨rfl,push_ok s M ve (.inr rfl) (by rw [x2]; rfl) x3 x4 fun _ _ _ b => ⟨x1,b⟩,c⟩
  · have path (y : String) (l : MachoLink.Loading) : ∀ passed up n x', x'.kind = .File (.Borrowed b) → Asked passed up n x' l false →
        Same passed up n x' (.path x false l) := fun _ _ _ _ e a => ⟨⟨_,e,u⟩,a⟩
    have frame (y : String) (l : MachoLink.Loading) : ∀ passed up n x', x'.kind = .Framework x → Asked passed up n x' l false →
        Same passed up n x' (.framework x l) := fun _ _ _ _ e a => ⟨e,a⟩
    -- The eight options that start with how the library is loaded.
    have go {p y : String} {how : Use} (m : (p,how) ∈ [("-weak",Use.Weak),("-needed",Use.Needed),("-reexport",Use.Reexport),("-upward",Use.Upward)])
        (e : w = p ++ y) (yy : y = "_library" ∨ y = "_framework") (opt : Option_ w) (h1 : w ∉ sharedNames) (h2 : w ∉ versionNames)
        (h3 : w ∉ switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames) (h4 : w ∉ libraryNames)
        (h5 : (bytes "-O").isPrefixOf (bytes w) = false ∧ (bytes w).isPrefixOf (bytes "-O") = false) :
        ∃ q, used s how (if y = "_library" then .File (.Borrowed b) else .Framework x) j = ok q ∧
          (q.1 = .Ok true → r = (.Ok true,q.2.1,s.common,s.versions,q.2.2.1,s.link,s.dynamic,q.2.2.2)) := by
      obtain ⟨z,c1,c2⟩ := parse_use m t e
      obtain ⟨q,f,yes,no⟩ := ran_library it i d s t opt h1 h2 h3 (optimize_skips t (String.append_empty).symm h5.1 h5.2 _ _) run
      refine ⟨q,?_,yes⟩
      have h4 := t.not h4
      simp only [libraryNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h4
      unfold bald_args_macho_settings.library.take at f
      have bare : core.str.Str.strip_prefix core.str.pattern.PatternStr z (toStr "-l" (small (by decide +kernel))) = ok none := by
        rcases yy with rfl | rfl <;> exact uncut c2 (String.append_empty).symm (by decide +kernel) (by decide +kernel)
      have shown : ¬ how = Use.Hidden := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
        rcases m with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
      rcases yy with rfl | rfl
      · have is := c2.lit (small (by decide +kernel)); subst is
        simp [↓eq_bind,↓branch_ok,LiteralText.toStr_inj,h4,c1,bare,taken it i n] at f
        cases how <;> first | exact absurd rfl shown | (simpa [core.convert.IntoFrom.into,alloc.borrow.CowStr.FromStr,alloc.borrow.CowStr.from,used] using f)
      · have is := c2.lit (small (by decide +kernel)); subst is
        simp [↓eq_bind,↓branch_ok,LiteralText.toStr_inj,h4,c1,bare,taken it i n,u.owned] at f
        cases how <;> first | exact absurd rfl shown | (simpa [used] using f)
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨q,e,yes⟩ := go (p := "-needed") (y := "_library") (how := .Needed) (by simp) rfl (.inl rfl) (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) ⟨by decide +kernel,by decide +kernel⟩
      exact run_use it s M (l := .regular) (by simp) (path x _) c e yes
    · obtain ⟨q,e,yes⟩ := go (p := "-needed") (y := "_framework") (how := .Needed) (by simp) rfl (.inr rfl) (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) ⟨by decide +kernel,by decide +kernel⟩
      exact run_use it s M (l := .regular) (by simp) (frame x _) c e yes
    · obtain ⟨q,e,yes⟩ := go (p := "-weak") (y := "_library") (how := .Weak) (by simp) rfl (.inl rfl) (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) ⟨by decide +kernel,by decide +kernel⟩
      exact run_use it s M (l := .weak) (by simp) (path x _) c e yes
    · obtain ⟨q,e,yes⟩ := go (p := "-weak") (y := "_framework") (how := .Weak) (by simp) rfl (.inr rfl) (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) ⟨by decide +kernel,by decide +kernel⟩
      exact run_use it s M (l := .weak) (by simp) (frame x _) c e yes
    · obtain ⟨q,e,yes⟩ := go (p := "-reexport") (y := "_library") (how := .Reexport) (by simp) rfl (.inl rfl) (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) ⟨by decide +kernel,by decide +kernel⟩
      exact run_use it s M (l := .reexport) (by simp) (path x _) c e yes
    · obtain ⟨q,e,yes⟩ := go (p := "-reexport") (y := "_framework") (how := .Reexport) (by simp) rfl (.inr rfl) (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) ⟨by decide +kernel,by decide +kernel⟩
      exact run_use it s M (l := .reexport) (by simp) (frame x _) c e yes
    · obtain ⟨q,e,yes⟩ := go (p := "-upward") (y := "_library") (how := .Upward) (by simp) rfl (.inl rfl) (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) ⟨by decide +kernel,by decide +kernel⟩
      exact run_use it s M (l := .upward) (by simp) (path x _) c e yes
    · obtain ⟨q,e,yes⟩ := go (p := "-upward") (y := "_framework") (how := .Upward) (by simp) rfl (.inr rfl) (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide) ⟨by decide +kernel,by decide +kernel⟩
      exact run_use it s M (l := .upward) (by simp) (frame x _) c e yes

theorem force_load {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : String} {a : Str} (t : Text a "-force_load") {ws : List String}
    (c : Sees it i (x::ws)) {r : Out σ I} (run : s.on it a i d = ok r) : Reads it m0 (o.request (.path x true .regular)) ws r := by
  obtain ⟨b,j,n,u,c⟩ := c
  word_is t
  obtain ⟨q,e,yes,no⟩ := ran_library it i d s t (option (by decide +kernel)) (by decide) (by decide) (by decide)
    (optimize_skips t (String.append_empty).symm (by decide +kernel) (by decide +kernel) _ _) run
  unfold bald_args_macho_settings.library.take at e
  have bare : bald_native_argv.Parse.operand s.input.native_argv b = ok (.Ok none,s.input.native_argv) := by
    simp [bald_native_argv.Parse.operand,bald_native_argv.Parse.word_bytes,M.native,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.map,core.option.OptionResult.transpose]
  simp [↓eq_bind,↓branch_ok,LiteralText.toStr_inj,taken it i n,bare,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,core.convert.IntoFrom.into,alloc.borrow.CowStr.FromStr,alloc.borrow.CowStr.from] at e
  peel e with v ve
  peel e with v' ve'
  settling
  obtain ⟨x1,x2,x3,x4⟩ := input_ok s M ve
  exact .inl ⟨rfl,push_ok s M ve' (.inr rfl) (by rw [x2]; rfl) rfl x4 fun _ _ _ e => ⟨⟨_,x1,u⟩,e⟩,c⟩

theorem apart {p x : String} {names : List String} (other : p ++ x ∉ MachoLink.Options.quietPair)
    (h : ∀ n ∈ names, p.toList.isPrefixOf n.toList = false ∨ n ∈ MachoLink.Options.quietPair) : p ++ x ∉ names := by
  intro m
  rcases h _ m with h | h
  · rw [String.toList_append,List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)] at h
    cases h
  · exact other h

/-- What is left for `joined`. -/
theorem ran_last {a : Str} {w : String} (t : Text a w) (e : Option_ w) (h : w ∉ sharedNames) (k : w ∉ versionNames)
    (l : w ∉ switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames)
    (no : bald_args_macho_settings.setting.optimize a s.common s.macho = ok (false,s.macho))
    (no' : bald_args_macho_settings.library.take it a i s.input s.macho = ok (.Ok false,s.input,i,s.macho))
    {r : Out σ I} (run : s.on it a i d = ok r) :
    ∃ q, joined a s.input s.common s.dynamic s.macho = ok q ∧ r = (.Ok q.1,q.2.1,q.2.2.1,s.versions,i,s.link,q.2.2.2.1,q.2.2.2.2) := by
  obtain ⟨x,n,e⟩ := e
  obtain ⟨p,q,u⟩ := dashed (e ▸ t) n
  simp only [State.on,word] at run
  simp only [p,q,u,bind_ok,bind_tc_ok,shared_skips it i a d s (t.not h)] at run
  simp [core.result.Result.Insts.CoreOpsTry.branch,versions_skip it i a s.versions (t.not k),setting_skips it i a s.common s.macho (t.not l),no,no'] at run
  peel run with z ze
  exact ⟨_,ze,(given run).symm⟩

theorem ran_joined {a : Str} {w : String} (t : Text a w) (e : Option_ w) (h : w ∉ sharedNames) (k : w ∉ versionNames)
    (l : w ∉ switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames) (b : w ∉ libraryNames)
    (no : bald_args_macho_settings.setting.optimize a s.common s.macho = ok (false,s.macho)) (none_ : Use.parse a = ok none)
    {r : Out σ I} (run : s.on it a i d = ok r) :
    ∃ q, joined a s.input s.common s.dynamic s.macho = ok q ∧ r = (.Ok q.1,q.2.1,q.2.2.1,s.versions,i,s.link,q.2.2.2.1,q.2.2.2.2) :=
  ran_last it i d s t e h k l no (library_skips it i a s (t.not b) none_) run

theorem dashes {p x : String} (h : ("-".toList.isPrefixOf p.toList && decide (p ≠ "-")) = true) : Option_ (p ++ x) := by
  obtain ⟨y,n,e⟩ := option h
  refine ⟨y ++ x,fun k => n ?_,by rw [e,String.append_assoc]⟩
  have := congrArg String.toList k
  simp at this
  exact String.toList_inj.mp (by simpa using this.1)

theorem lazy_ascii : ∀ c ∈ ['-','l','a','z','y'], c.val.toNat < 128 := by
  intro c m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl <;> decide

/-- The options with a library's name in the same word. -/
theorem named_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {p x : String} {l : MachoLink.Loading} (k : (p,l) ∈ MachoLink.Options.joinedLibraries)
    (n1 : p ++ x ∉ MachoLink.Options.quietPair) (n2 : "-lazy".toList.isPrefixOf (p ++ x).toList = false) (n3 : p ++ x ≠ "-load_hidden")
    {a : Str} (t : Text a (p ++ x)) {ws : List String} (c : Sees it i ws) {r : Out σ I} (run : s.on it a i d = ok r) :
    Reads it m0 (o.request (.named x false l)) ws r := by
  have same {y : String} (e : y = x) (l : MachoLink.Loading) : ∀ passed up n x', x'.kind = .Lib y → Asked passed up n x' l false →
      Same passed up n x' (.named x false l) := fun _ _ _ _ k a => ⟨k.trans (by rw [e]),a⟩
  have go {q y : String} {how : Use} (m : (q,how) ∈ [("-weak",Use.Weak),("-needed",Use.Needed),("-reexport",Use.Reexport),("-upward",Use.Upward)])
      (e : p = q ++ "-l") (opt : Option_ (p ++ x)) (h1 : p ++ x ∉ sharedNames) (h2 : p ++ x ∉ versionNames)
      (h3 : p ++ x ∉ switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames) (h4 : p ++ x ∉ libraryNames)
      (h5 : (bytes "-O").isPrefixOf (bytes p) = false ∧ (bytes p).isPrefixOf (bytes "-O") = false) :
      ∃ z, used s how (.Lib x) i = ok z ∧ (z.1 = .Ok true → r = (.Ok true,z.2.1,s.common,s.versions,z.2.2.1,s.link,s.dynamic,z.2.2.2)) := by
    obtain ⟨z,c1,c2⟩ := parse_use m t (x := "-l" ++ x) (by rw [e,String.append_assoc])
    obtain ⟨v,c3,c4⟩ := cut (p := "-l") (h := small (by decide +kernel)) c2 rfl
    obtain ⟨q,e,yes,no⟩ := ran_library it i d s t opt h1 h2 h3 (optimize_skips t rfl h5.1 h5.2 _ _) run
    refine ⟨q,?_,yes⟩
    have h4 := t.not h4
    simp only [libraryNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h4
    unfold bald_args_macho_settings.library.take at e
    simp [↓eq_bind,↓branch_ok,LiteralText.toStr_inj,h4,c1,c3,c4.owned] at e
    simpa [used] using e
  simp only [MachoLink.Options.joinedLibraries,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
  rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨q,e,yes⟩ := go (q := "-needed") (y := "") (how := .Needed) (by simp) rfl (dashes (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) ⟨by decide +kernel,by decide +kernel⟩
    exact run_use it s M (l := .regular) (by simp) (same rfl _) c e yes
  · obtain ⟨q,e,yes⟩ := go (q := "-weak") (y := "") (how := .Weak) (by simp) rfl (dashes (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) ⟨by decide +kernel,by decide +kernel⟩
    exact run_use it s M (l := .weak) (by simp) (same rfl _) c e yes
  · obtain ⟨q,e,yes⟩ := go (q := "-reexport") (y := "") (how := .Reexport) (by simp) rfl (dashes (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) ⟨by decide +kernel,by decide +kernel⟩
    exact run_use it s M (l := .reexport) (by simp) (same rfl _) c e yes
  · obtain ⟨q,e,yes⟩ := go (q := "-upward") (y := "") (how := .Upward) (by simp) rfl (dashes (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) ⟨by decide +kernel,by decide +kernel⟩
    exact run_use it s M (l := .upward) (by simp) (same rfl _) c e yes
  · have apart_ : ∀ p ∈ ["-weak","-needed","-reexport","-upward","-hidden"], (bytes p).isPrefixOf (bytes "-l") = false ∧ (bytes "-l").isPrefixOf (bytes p) = false := by decide +kernel
    obtain ⟨q,e,rfl⟩ := ran_joined it i d s t (dashes (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel)) (apart n1 (by decide +kernel))
      (optimize_skips t rfl (by decide +kernel) (by decide +kernel) _ _) (not_library (q := "-l") t rfl apart_) run
    obtain ⟨z,c1,c2⟩ := cut (p := "-l") (h := small (by decide +kernel)) t rfl
    have old : core.str.Str.starts_with core.str.pattern.PatternStr a (toStr "-lazy" (small (by decide +kernel))) = ok false := by
      rw [CliText.starts]
      simp only [CliText.bytes,toStr_bytes,text_iff.mp t,ok.injEq]
      cases y : (bytes "-lazy").isPrefixOf (bytes ("-l" ++ x)) with
      | false => rfl
      | true =>
        have l : "-lazy" = String.ofList ['-','l','a','z','y'] := by decide +kernel
        rw [l] at y n2
        rw [String.toList_ofList,ascii_prefix lazy_ascii y] at n2
        cases n2
    have hidden : ¬ a = toStr "-load_hidden" (small (by decide +kernel)) := by
      rintro rfl
      exact n3 (t.eq (text_iff.mpr (toStr_bytes _ _)))
    unfold joined at e
    simp only [uncut t rfl (p := "-L") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),
      uncut t rfl (p := "-F") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),old,c1,bind_ok,bind_tc_ok,↓eq_bind,hidden,c2.owned] at e
    simp at e
    peel e with y ye
    unfold InputState.push at ye
    peel ye with x' xe
    peel ye with v ve
    obtain rfl := given ye
    rw [← given e]
    obtain ⟨x1,x2,x3,x4⟩ := input_ok s M xe
    exact .inl ⟨rfl,push_ok s M ve (.inr rfl) (by rw [x2]; rfl) x3 x4 fun _ _ _ b => ⟨x1,b⟩,c⟩
#print axioms library_word
#print axioms force_load
#print axioms named_word
end bald_args_macho_words
