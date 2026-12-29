import WasmLinkValidKept

/-! The functions that linkers write themselves are valid: traps, calls that pass their arguments on, `__wasm_call_ctors` and the
wrappers of exported commands. They consist of a few instructions that `ops?` reads. -/
namespace WasmLink.Meaning
open CoreLink

/-- The typing rules for the instructions of those functions. -/
inductive Simple (C : Context) : List Op → List Ty → List ValType → Prop
  | nil : allFit C s outs.reverse = true → Simple C [] s outs
  | call : n < 2^32 → C.funcType n = some t → allFit C taken t.params.reverse = true → Simple C code (stack t.results ++ below) outs →
      Simple C (.call n::code) (taken ++ below) outs
  | get : i < 2^32 → C.locals[i]? = some t → (∀ known, known = List.range C.locals.size → known.contains i = true) →
      Simple C code (.val t::s) outs → Simple C (.localGet i::code) s outs
  | drop : Simple C code s outs → Simple C (.drop::code) (t::s) outs
  | unreachable : Simple C code any outs → Simple C (.unreachable::code) s outs

theorem op_simple {b op rest} (h : op? b = some (op, rest)) :
    (∀ n, op = .call n → ∃ c, b = 0x10::c ∧ uleb 5 c = some (n, rest)) ∧ (∀ n, op = .localGet n → ∃ c, b = 0x20::c ∧ uleb 5 c = some (n, rest)) ∧
    (op = .drop → b = 0x1a::rest) ∧ (op = .unreachable → b = 0x00::rest) := by
  unfold op? at h
  split at h
  all_goals first
    | cases h; refine ⟨fun _ e => ?_, fun _ e => ?_, fun e => ?_, fun e => ?_⟩ <;> cases e <;> rfl
    | obtain ⟨⟨n, r⟩, k, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      refine ⟨fun _ e => ?_, fun _ e => ?_, fun e => ?_, fun e => ?_⟩ <;> cases e <;> exact ⟨_, rfl, k⟩
    | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := h
      refine ⟨fun _ e => ?_, fun _ e => ?_, fun e => ?_, fun e => ?_⟩ <;> cases e
    | obtain ⟨⟨n, r⟩, k, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h <;> cases h
      refine ⟨fun _ e => ?_, fun _ e => ?_, fun e => ?_, fun e => ?_⟩ <;> cases e
    | cases h

/-- One instruction without a body. -/
theorem read_op {B : ByteArray} {p : Nat} {s r : List UInt8} {x : Nat} {f : WasmLink.Op} {b0 : UInt8} (low : p ≤ B.size) (h : left B p = b0::(s++r))
    (hx : b0.toNat = x) (g : tokenAfter x = do return .op (← readOp x)) (k : Takes (readOp x) s f) :
    readToken B p = .ok (.op f, p+1+s.length) ∧ left B (p+1+s.length) = r ∧ p+1+s.length ≤ B.size := by
  have low1 := left_step (s := [b0]) low h
  have next := left_cons h
  refine ⟨token_get.mpr ⟨x, p+1, nat_get.mpr ⟨b0, by rw [next]; exact h, rfl, hx.symm⟩, ?_⟩, left_append next, left_step low1 next⟩
  rw [g]
  exact get_bind.mpr ⟨f, _, k B (p+1) r low1 next, rfl⟩

/-- The decoder reads what `ops?` reads, and finds it well typed. -/
theorem go_decodes : ∀ {n : Nat} {b : Bytes} {done code : List Op}, instructions?.go n b done = some code → ∃ ops, code = done.reverse++ops ∧
    ∀ {C : Context} {s outs}, Simple C ops s outs → ∀ (B : ByteArray) (p : Nat) (now : Decode.Pieces), p ≤ B.size → left B p = b →
      ∃ m c, Decode.code m now [] B p = .ok (now.foldl (fun r f => f r) c, B.size) ∧ Typed C (List.range C.locals.size) c s outs := by
  intro n
  induction n with
  | zero =>
    intro b done code h
    unfold instructions?.go at h
    split at h
    · cases h
      refine ⟨[], by simp, fun t B p now low e => ?_⟩
      cases t with | nil fit => exact ⟨1, .nil, read_nops (n := 0) low e, .nil fit⟩
    all_goals simp_all
  | succ n ih =>
    intro b done code h
    unfold instructions?.go at h
    split at h
    · cases h
      refine ⟨[], by simp, fun t B p now low e => ?_⟩
      cases t with | nil fit => exact ⟨1, .nil, read_nops (n := 0) low e, .nil fit⟩
    · rename_i rest _ e0
      cases e0
      obtain ⟨ops, e, k⟩ := ih h
      refine ⟨ops, e, fun {C s outs} t B p now low e => ?_⟩
      obtain ⟨tok, nx, low'⟩ := read_op (s := []) (x := 1) (b0 := 1) (f := .plain [] []) low e rfl rfl (.pure _)
      obtain ⟨m, c, hm, ty⟩ := k t B _ (.op (.plain [] [])::now) low' nx
      exact ⟨m+1, _, code_step (s := ⟨now, []⟩) |>.mpr ⟨_, _, tok, .inr ⟨_, rfl, hm⟩⟩,
        .op (ins := []) (below := s) (.fixed (outs := []) rfl rfl) ty⟩
    · rename_i rest _ e0
      cases e0
      obtain ⟨ops, e, k⟩ := ih h
      refine ⟨ops, e, fun {C s outs} t B p now low e => ?_⟩
      have number : Takes (getSigned 32) [0x80, 0x00] 0 := sleb_takes (bits := 32) (k := 5) (by decide) (by decide) (by decide)
      obtain ⟨tok, nx, low'⟩ := read_op (s := [0x80, 0x00]) (x := 0x41) (b0 := 0x41) (f := .const .i32) low e rfl rfl (number.bind_pure rfl)
      obtain ⟨tok2, nx, low'⟩ := read_op (s := []) (x := 0x1a) (b0 := 0x1a) (f := .drop) low' nx rfl rfl (.pure _)
      obtain ⟨m, c, hm, ty⟩ := k t B _ (.op .drop::.op (.const .i32)::now) low' nx
      exact ⟨m+1+1, _, code_step (s := ⟨now, []⟩) |>.mpr ⟨_, _, tok, .inr ⟨_, rfl,
        code_step (s := ⟨.op (.const .i32)::now, []⟩) |>.mpr ⟨_, _, tok2, .inr ⟨_, rfl, hm⟩⟩⟩⟩,
        .op (ins := []) (below := s) (.fixed (outs := [.i32]) rfl rfl) (.op (ins := [.val .i32]) (below := s) .drop ty)⟩
    · cases ‹n+1 = Nat.succ _›
      obtain ⟨⟨op, rest⟩, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ops, e, k⟩ := ih h
      refine ⟨op::ops, by simp [e], fun {C s outs} t B p now low e => ?_⟩
      obtain ⟨o1, o2, o3, o4⟩ := op_simple ho
      have index : ∀ {c n}, uleb 5 c = some (n, rest) → n < 2^32 → ∃ s, c = s++rest ∧ Takes Decode.u32 s n := by
        intro c n h small
        obtain ⟨s, e, h⟩ := uleb_split h
        exact ⟨s, e, uleb_takes (bits := 32) h small (by decide)⟩
      cases t with
      | call small ht fit t =>
        obtain ⟨c, rfl, hc⟩ := o1 _ rfl
        obtain ⟨z, rfl, tk⟩ := index hc small
        obtain ⟨tok, nx, low'⟩ := read_op (x := 0x10) (b0 := 0x10) low e rfl rfl (tk.bind_pure rfl)
        obtain ⟨m, c, hm, ty⟩ := k t B _ (.op _::now) low' nx
        refine ⟨m+1, _, code_step (s := ⟨now, []⟩) |>.mpr ⟨_, _, tok, .inr ⟨_, rfl, hm⟩⟩, .op (.fixed ?_ fit) ty⟩
        simp only [signature, ht]; rfl
      | get small hl hk t =>
        obtain ⟨c, rfl, hc⟩ := o2 _ rfl
        obtain ⟨z, rfl, tk⟩ := index hc small
        obtain ⟨tok, nx, low'⟩ := read_op (x := 0x20) (b0 := 0x20) low e rfl rfl (tk.bind_pure rfl)
        obtain ⟨m, c, hm, ty⟩ := k t B _ (.op _::now) low' nx
        refine ⟨m+1, _, code_step (s := ⟨now, []⟩) |>.mpr ⟨_, _, tok, .inr ⟨_, rfl, hm⟩⟩,
          .op (ins := []) (below := s) (.fixed (ins := []) (outs := [_]) ?_ rfl) ty⟩
        simp only [signature, hl, hk _ rfl, Bool.or_true]; rfl
      | drop t =>
        cases o3 rfl
        obtain ⟨tok, nx, low'⟩ := read_op (s := []) (x := 0x1a) (b0 := 0x1a) (f := .drop) low e rfl rfl (.pure _)
        obtain ⟨m, c, hm, ty⟩ := k t B _ (.op _::now) low' nx
        exact ⟨m+1, _, code_step (s := ⟨now, []⟩) |>.mpr ⟨_, _, tok, .inr ⟨_, rfl, hm⟩⟩, .op (ins := [_]) .drop ty⟩
      | unreachable t =>
        cases o4 rfl
        obtain ⟨tok, nx, low'⟩ := read_op (s := []) (x := 0) (b0 := 0) (f := .unreachable) low e rfl rfl (.pure _)
        obtain ⟨m, c, hm, ty⟩ := k t B _ (.op _::now) low' nx
        exact ⟨m+1, _, code_step (s := ⟨now, []⟩) |>.mpr ⟨_, _, tok, .inr ⟨_, rfl, hm⟩⟩, .final (ins := []) (below := s) (.fixed rfl rfl) ty⟩
    · cases h

/-- A function whose code `ops?` reads is valid if that code is well typed. -/
theorem simple_valid {out : Module} {k T body code c} {h : Function} (hh : defined? out isFunc out.functions k = some h)
    (at_ : functionAt out k = some (T, body)) (read : ops? body = some code)
    (typed : Simple (Context.enter {out.context c with locals := T.params.toArray, results := T.results} T.results) code [] T.results) :
    h.Valid (out.context c) := by
  obtain ⟨ty, _, h', hh', th, rfl⟩ := functionAt_type (c := c) at_
  cases hh.symm.trans hh'
  have tt := (Context.flatAt_some ((typeAt_flat (c := c)).symm.trans th)).1
  unfold ops? at read
  split at read
  · rename_i code' e
    obtain ⟨ops, rfl, k⟩ := go_decodes read
    rw [toList_data] at e
    have start : left h.body 0 = 0::code' := e
    have low1 := left_step (s := [0]) (Nat.zero_le _) start
    obtain ⟨m, c', hm, ty⟩ := k (by simpa using typed) h.body 1 [] low1 (left_cons start)
    refine ⟨T, #[], c', tt, ?_, by simp, ?_⟩
    · have zero : Decode.u32 h.body 0 = .ok (0, 1) :=
        uleb_takes (bits := 32) (k := 5) (s := [0]) (v := 0) (by decide) (by decide) (by decide) _ _ code' (Nat.zero_le _) start
      have full := code_fuel (s := ⟨[], []⟩) low1 hm (h.body.size+1-1) (by
        have : 1 ≤ h.body.size := low1
        change h.body.size-1 < h.body.size+1-1
        omega)
      simp only [decodeBody, bind_ok, Prod.exists]
      exact ⟨0, 1, zero, #[], 1, rfl, _, _, full, (), by simp [require], rfl⟩
    · simpa [Context.enter] using ty
  · cases read

/-! ## Which functions a linker writes -/

theorem fits_refl {C : Context} {t : ValType} : t.fits C t = true := by
  cases t <;> simp only [ValType.fits, beq_self_eq_true, Bool.and_eq_true]
  rename_i n h
  refine ⟨by cases n <;> rfl, ?_⟩
  unfold heapFits
  split
  · simp
  · generalize C.types.size = d
    cases d <;> simp [sameType]

theorem allFit_refl {C : Context} : ∀ {ts : List ValType}, allFit C (ts.map .val) ts = true
  | [] => rfl
  | t::ts => by simp only [List.map_cons, allFit, Ty.fits, fits_refl, allFit_refl, Bool.and_self]

theorem stack_fits {C : Context} {ts : List ValType} : allFit C (stack ts) ts.reverse = true := by
  rw [stack, ← List.map_reverse]
  exact allFit_refl

/-- Putting the parameters on the stack. -/
theorem Simple.arguments {C : Context} {code outs} : ∀ {post pre : List ValType} {below}, C.locals = (pre++post).toArray → (pre++post).length < 2^32 →
    Simple C code (stack (pre++post)++below) outs →
    Simple C ((List.range' pre.length post.length).map Op.localGet++code) (stack pre++below) outs
  | [], pre, below, _, _, h => by simpa using h
  | t::post, pre, below, hl, small, h => by
    have : List.range' pre.length (t::post).length = pre.length::List.range' (pre++[t]).length post.length := by
      simp [List.range'_succ]
    rw [this]
    refine .get (t := t) (by simp only [List.length_append, List.length_cons] at small; omega) (by simp [hl]) (fun known e => ?_) ?_
    · subst e; simp [hl]
    · have := Simple.arguments (post := post) (pre := pre++[t]) (below := below) (code := code) (outs := outs) (by simpa using hl)
        (by simpa using small) (by simpa using h)
      simpa [stack] using this

theorem Simple.drops {C : Context} {code outs s} (h : Simple C code s outs) : ∀ {ts : List Ty}, Simple C (ts.map (fun _ => Op.drop)++code) (ts++s) outs
  | [] => h
  | _::_ => .drop (drops h)

/-- A function of the module that the stages explain, so that nobody has to look at its type or code again. -/
inductive Explained (l : Link) (im : Image) (out : Module) (k : Nat) : Prop
  /-- It is a kept function of an input, and files agree on what it uses. -/
  | kept {f i o g fixups type body} : l.files[f]? = some o → defined? o.module isFunc o.module.functions i = some g →
      defined? o.module isFunc o.code i = some fixups → typeAt o.module g.type = some type → functionAt out k = some (type, body) →
      l.Contents out im true f 0 g.body.toList fixups.toList body → Agrees l im out f o g.body fixups.toList → Explained l im out k
  /-- It only traps. -/
  | traps {type} : Traps out k type → Explained l im out k
  /-- It passes its arguments on to a function of the same type. -/
  | forwards {type n body} : Forwards out type k n → functionAt out n = some (type, body) → n < 2^32 → type.params.length < 2^32 → Explained l im out k
  /-- It runs the constructors. -/
  | constructors : im.at (.made "__wasm_call_ctors") = some k →
      (∀ r ∈ l.running im.live im.has, (l.symbol? r).any (·.kind = .func) = true ∧ ∀ t n, l.callee r.1 r.2 = .ok (.thing t 0) → im.at t = some n → n < 2^32) →
      Explained l im out k
  /-- It wraps an exported command. -/
  | command {f i type} : im.at (.command (.func f i)) = some k → l.typeOf (.func f i) = some type → type.params.length < 2^32 →
      (∀ d, l.destructors = some d → l.typeOf d = some ⟨[], []⟩ ∧ ∀ name, d ≠ .made name) →
      (∀ t n, t = .func f i ∨ t = .made "__wasm_call_ctors" ∨ l.destructors = some t → im.at t = some n → n < 2^32) → Explained l im out k

/-- What the functions of the linker's own look like, from the stage `Starting`. -/
structure Stands.Whole (l : Link) (im : Image) (out : Module) : Prop extends Stands l im out where
  commands : ∀ t n, im.at (.command t) = some n → l.Placed out im n (.command t)

theorem Simple.construction {l : Link} {im : Image} {out : Module} {stub} {C : Context} {c} (st : Stands l im out) (same : C.funcType = (out.context c).funcType) :
    ∀ {rs : List Row} {codes : List (List Op)}, rs.mapM (l.construct im stub) = some codes →
      (∀ r ∈ rs, ∀ t n, l.callee r.1 r.2 = .ok (.trap t) → stub r = some n → n < 2^32 ∧ Traps out n t) →
      (∀ r ∈ rs, (l.symbol? r).any (·.kind = .func) = true ∧ ∀ t n, l.callee r.1 r.2 = .ok (.thing t 0) → im.at t = some n → n < 2^32) →
      Simple C codes.flatten [] []
  | [], codes, h, _, _ => by cases h; exact .nil rfl
  | r::rs, codes, h, stubs, ok => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨one, h1, codes, h2, rfl⟩ := h
    have rest := Simple.construction st same h2 (fun r m => stubs r (List.mem_cons_of_mem _ m)) fun r m => ok r (List.mem_cons_of_mem _ m)
    obtain ⟨kind, small⟩ := ok r List.mem_cons_self
    obtain ⟨s, hs, ks⟩ := (Option.any_eq_true _ _).mp kind
    simp only [decide_eq_true_eq] at ks
    unfold Link.construct at h1
    split at h1
    · rename_i t off callee
      obtain ⟨T, _, r'⟩ := callee_symbol callee
      rcases r' with ⟨t', off', ref, ty, e⟩ | e <;> cases e
      obtain ⟨u1, u2⟩ := used_type (f := r.1) (i := r.2) ty
      simp only [u1, Option.bind_eq_bind, Option.bind_some] at h1
      split at h1
      · rename_i none_
        obtain ⟨n, a, h1⟩ := Option.bind_eq_some_iff.mp h1
        cases h1
        have ft := (st.func (c := c) a u1 fun name e => Link.referent_made hs ks (u2 name e ▸ ref)).1
        simp only [List.flatten_cons, List.cons_append]
        refine .call (taken := []) (below := []) (small _ _ callee a) (by rw [same]; exact ft) (by rw [none_]; rfl) ?_
        have := rest.drops (ts := stack T.results)
        have len : (stack T.results).map (fun _ => Op.drop) = T.results.map fun _ => Op.drop := by
          rw [List.map_const', List.map_const']
          simp [stack]
        rwa [len] at this
      · cases h1
    · rename_i T callee
      split at h1
      · rename_i none_
        obtain ⟨n, a, h1⟩ := Option.bind_eq_some_iff.mp h1
        cases h1
        obtain ⟨few, _, target, _⟩ := stubs r List.mem_cons_self T n callee a
        simp only [List.flatten_cons, List.cons_append]
        refine .call (taken := []) (below := []) few (by rw [same]; exact (functionAt_type (c := c) target).1) (by rw [none_]; rfl) ?_
        have := rest.drops (ts := stack T.results)
        have len : (stack T.results).map (fun _ => Op.drop) = T.results.map fun _ => Op.drop := by
          rw [List.map_const', List.map_const']
          simp [stack]
        rwa [len] at this
      · cases h1
    · cases h1

/-- **What the stages explain is valid.** -/
theorem explained_valid {l : Link} {im : Image} {out : Module} {k : Nat} {h : Function} {c}
    (st : Stands.Whole l im out) (files : ∀ o ∈ l.files, (∃ c, Valid (linked o.module) c) ∧
      ∀ i g fixups, defined? o.module isFunc o.module.functions i = some g → defined? o.module isFunc o.code i = some fixups →
        related o g.body fixups.toList = true)
    (hh : defined? out isFunc out.functions k = some h) (e : Explained l im out k) : h.Valid (out.context c) := by
  cases e with
  | @kept f i o g fixups type body ho hg hf ht at_ contents agree =>
    obtain ⟨⟨c', v⟩, rel⟩ := files o (Array.mem_of_getElem? ho)
    have mem : g ∈ (linked o.module).functions.toList := by
      unfold defined? at hg
      dsimp only at hg
      split at hg
      · cases hg
      · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg)
    exact kept_valid st.toStands agree ho (v.functions g mem) (rel i g fixups hg hf) ht hh at_ contents
  | traps t =>
    obtain ⟨body, at_, read⟩ := t
    exact simple_valid hh at_ read (.unreachable (any := stack _) (.nil stack_fits))
  | @forwards type n body t target small few =>
    obtain ⟨_, at_, read⟩ := t
    refine simple_valid hh at_ read ?_
    have := Simple.arguments (C := Context.enter {out.context c with locals := type.params.toArray, results := type.results} type.results)
      (pre := []) (post := type.params) (below := []) (code := [.call n]) (outs := type.results) rfl (by simpa using few)
      (.call (below := []) small (functionAt_type (c := c) target).1 stack_fits (by simpa using .nil stack_fits))
    simpa [List.range_eq_range', stack] using this
  | constructors a small =>
    obtain ⟨body, code, stub, at_, read, stubs, made⟩ := st.placed _ _ a trivial
    refine simple_valid hh at_ read ?_
    simp only [Link.construction, Option.map_eq_some_iff] at made
    obtain ⟨codes, made, rfl⟩ := made
    exact Simple.construction (C := Context.enter {out.context c with locals := #[], results := []} []) (c := c) st.toStands rfl made stubs small
  | @command f i type a ty few dtors small =>
    obtain ⟨type', body, code, ty', at_, read, before, run, after, rfl, first, ⟨n, an, rfl⟩, last⟩ := st.commands _ _ a
    cases ty.symm.trans ty'
    refine simple_valid hh at_ read ?_
    have call : ∀ {t n T}, (t = .func f i ∨ t = .made "__wasm_call_ctors" ∨ l.destructors = some t) → im.at t = some n → l.typeOf t = some T →
        n < 2^32 ∧ (out.context c).funcType n = some T := by
      intro t n T w a ht
      refine ⟨small t n w a, (st.func (c := c) a ht ?_).1⟩
      rintro name rfl
      rcases w with w | w | w
      · cases w
      · cases w; exact .inl rfl
      · exact absurd rfl ((dtors _ w).2 name)
    obtain ⟨sn, tn⟩ := call (.inl rfl) an ty
    have tail : Simple (Context.enter {out.context c with locals := type.params.toArray, results := type.results} type.results) after
        (stack type.results++[]) type.results := by
      split at last
      · rename_i d hd
        obtain ⟨m, am, rfl⟩ := last
        obtain ⟨sm, tm⟩ := call (.inr (.inr hd)) am (dtors d hd).1
        exact .call (taken := []) sm tm rfl (by simpa [stack] using .nil stack_fits)
      · subst last; simpa using .nil stack_fits
    have args := Simple.arguments (C := Context.enter {out.context c with locals := type.params.toArray, results := type.results} type.results)
      (pre := []) (post := type.params) (below := []) (code := .call n::after) (outs := type.results) rfl (by simpa using few)
      (.call (below := []) sn tn stack_fits tail)
    have args : Simple (Context.enter {out.context c with locals := type.params.toArray, results := type.results} type.results)
        ((List.range type.params.length).map Op.localGet++.call n::after) [] type.results := by
      simpa [List.range_eq_range', stack] using args
    rcases first with ⟨_, rfl⟩ | ⟨m, am, rfl⟩
    · simpa using args
    · obtain ⟨sm, tm⟩ := call (.inr (.inl rfl)) am rfl
      simpa using Simple.call (C := Context.enter {out.context c with locals := type.params.toArray, results := type.results} type.results)
        (taken := []) (below := []) sm tm rfl (by simpa [stack] using args)

end WasmLink.Meaning
