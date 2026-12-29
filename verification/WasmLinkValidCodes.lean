import WasmLinkWritten
import WasmLinkValidMade

/-! The typing rules for the code that Bald writes itself, blocks included. `GoodCode` says that instructions are well typed. It is
proved one instruction at a time, from the last to the first, and `coded_valid` turns it into the validity of the function. -/
namespace WasmLink.Meaning
open CoreLink

/-- The type of a constant, a sum or a stored number. -/
def word (wide : Bool) : ValType := if wide then .i64 else .i32

/-- An instruction as the typing rules know it. The rest are the ends of blocks. -/
def Op.plain? : Op → Option WasmLink.Op
  | .call n => some (.call n)
  | .localGet n => some (.localGet n)
  | .localSet n => some (.localSet n)
  | .localTee n => some (.localTee n)
  | .globalGet n => some (.globalGet n)
  | .globalSet n => some (.globalSet n)
  | .drop => some .drop
  | .unreachable => some .unreachable
  | .br n => some (.br n)
  | .brTable depths last => some (.brTable depths last)
  | .const wide _ => some (.const (word wide))
  | .add wide => some (.arith (word wide))
  | .store wide n => some (.access [word wide] [] (if wide then 3 else 2) false ⟨2, n, 0⟩)
  | .copy n => some (.memoryInit n 0)
  | .dropData n => some (.dataDrop n)
  | .fill => some (.memoryFill 0)
  | .exchange => some (.access [.i32, .i32] [.i32] 2 true ⟨2, 0, 0⟩)
  | .mark => some (.access [.i32] [] 2 true ⟨2, 0, 0⟩)
  | .wait => some (.access [.i32, .i64] [.i32] 2 true ⟨2, 0, 0⟩)
  | .notify => some (.access [.i32] [.i32] 2 true ⟨2, 0, 0⟩)
  | .block | .«end» => none

/-- `Spells code os`: the instructions `os` make up the tree `code`. -/
inductive Spells : Code → List Op → Prop
  | nil : Spells .nil []
  | op : o.plain? = some x → Spells rest os → Spells (.op x rest) (o::os)
  | block : Spells body os → Spells rest ps → Spells (.block .empty body rest) (.block::(os++.«end»::ps))

theorem number_takes {n : Nat} (h : n < 2^32) : Takes Decode.u32 (numberBytes n) n :=
  uleb_takes (bits := 32) (k := 5) (by simpa using uleb_index (rest := []) h) h (by decide)

theorem numbers_take : ∀ {ns : List Nat} {done : Array Nat}, (∀ n ∈ ns, n < 2^32) →
    Takes (Decode.u32.many ns.length done) (ns.flatMap numberBytes) (done++ns.toArray)
  | [], done, _ => by simpa [Get.many] using Takes.pure done
  | n::ns, done, h => by
    have := (number_takes (h n List.mem_cons_self)).bind (f := fun v => Decode.u32.many ns.length (done.push v))
      (numbers_take (ns := ns) (done := done.push n) fun m k => h m (List.mem_cons_of_mem _ k))
    simpa [Get.many] using this

theorem signed_takes {wide : Bool} {n : Nat} (h : n < 2^(if wide then 64 else 32)) :
    Takes (getSigned (if wide then 64 else 32)) (signedBytes (signedOf wide n)) (signedOf wide n) := by
  cases wide <;> simp only [ite_true, Bool.false_eq_true, ite_false] at h ⊢
  · have low : -2^31 ≤ signedOf false n ∧ signedOf false n < 2^31 := by
      simp only [signedOf, Bool.false_eq_true, ite_false]; split <;> omega
    exact sleb_takes (k := 5) (by simpa using sleb_signed (k := 4) (rest := []) (n := signedOf false n) (by omega) (by omega)) low (by decide)
  · have low : -2^63 ≤ signedOf true n ∧ signedOf true n < 2^63 := by
      simp only [signedOf, ite_true]; split <;> omega
    exact sleb_takes (k := 10) (by simpa using sleb_signed (k := 9) (rest := []) (n := signedOf true n) (by omega) (by omega)) low (by decide)

theorem arg_takes {n : Nat} (h : n < 2^64) : Takes readMemArg (numberBytes 2++numberBytes n) ⟨2, n, 0⟩ := by
  have offset : Takes (getUnsigned 64) (numberBytes n) n :=
    uleb_takes (bits := 64) (k := 10) (by simpa using uleb_number (k := 9) (rest := []) (n := n) (by omega)) h (by decide)
  exact (number_takes (n := 2) (by decide)).bind (offset.bind_pure rfl)

theorem _root_.WasmLink.Takes.before {g : Get α} {f : α → Get β} {c t v w} (h : Takes g [c] v) (k : Takes (f v) t w) : Takes (g >>= f) (c::t) w := h.bind k

theorem byte_takes (c : UInt8) (h : c.toNat < 128) : Takes Decode.u32 [c] c.toNat :=
  uleb_takes (bits := 32) (k := 5) (by simp [uleb, h]) (by omega) (by decide)

/-- The decoder reads what Bald writes. -/
theorem plain_reads {o : Op} {x : WasmLink.Op} (e : o.plain? = some x) (fits : o.Fits) : Takes readToken o.code (.op x) := by
  have put : ∀ {b0 : UInt8} {s} {f : WasmLink.Op}, tokenAfter b0.toNat = (do return .op (← readOp b0.toNat)) → Takes (readOp b0.toNat) s f →
      Takes readToken (b0::s) (.op f) := by
    intro b0 s f g k
    refine (Takes.nat b0).bind ?_
    rw [g]
    exact k.bind_pure rfl
  have aligned : Takes readMemArg [2, 0] ⟨2, 0, 0⟩ := by
    have := arg_takes (n := 0) (by decide)
    simpa [numberBytes_eq] using this
  cases o <;> simp only [Op.plain?, Option.some.injEq, reduceCtorEq] at e <;> subst e
  case call | localGet | localSet | localTee | globalGet | globalSet | br => exact put rfl ((number_takes fits).bind_pure rfl)
  case drop | unreachable => exact put rfl (.pure _)
  case brTable depths last =>
    obtain ⟨few, small, le⟩ := fits
    refine put rfl ?_
    have := (number_takes few).bind (f := fun n => Decode.u32.many n #[]) (numbers_take (done := #[]) small)
    exact this.bind ((number_takes le).bind_pure (by simp))
  case const wide n =>
    cases wide
    · exact put rfl ((signed_takes (wide := false) fits).bind_pure rfl)
    · exact put rfl ((signed_takes (wide := true) fits).bind_pure rfl)
  case add wide => cases wide <;> exact put rfl (.pure _)
  case store wide n =>
    cases wide <;> exact put rfl ((arg_takes fits).bind_pure rfl)
  case copy n => exact put rfl ((byte_takes 8 (by decide)).before ((number_takes fits).bind ((byte_takes 0 (by decide)).bind_pure rfl)))
  case dropData n => exact put rfl ((byte_takes 9 (by decide)).before ((number_takes fits).bind_pure rfl))
  case fill => exact put rfl ((byte_takes 11 (by decide)).before ((byte_takes 0 (by decide)).bind_pure rfl))
  case notify => exact put rfl ((byte_takes 0 (by decide)).before (aligned.bind_pure rfl))
  case wait => exact put rfl ((byte_takes 1 (by decide)).before (aligned.bind_pure rfl))
  case mark => exact put rfl ((byte_takes 0x17 (by decide)).before ((Takes.pure ()).bind (aligned.bind_pure rfl)))
  case exchange => exact put rfl ((byte_takes 0x48 (by decide)).before ((Takes.pure ()).bind (aligned.bind_pure rfl)))

theorem then_nil : ∀ c : Code, c.then .nil = c
  | .nil => rfl
  | .op _ c | .block _ _ c | .loop _ _ c | .cond _ _ _ c | .tryTable _ _ _ c | .tryCatch _ _ _ c | .tryDelegate _ _ _ c => by
    simp only [Code.then, then_nil c]

/-- The decoder follows the instructions of a body, whatever is around it. -/
theorem Spells.follows {code : Code} {os : List Op} (h : Spells code os) (fits : ∀ o ∈ os, o.Fits) : ∀ {B : ByteArray} {p : Nat} {rest : Bytes}
    {now : Decode.Pieces} {outer}, p ≤ B.size → left B p = os.flatMap Op.code++rest →
    ∃ q pieces, q ≤ B.size ∧ left B q = rest ∧ (∀ c, pieces.foldl (fun r f => f r) c = code.then c) ∧
      ∀ {m r}, Decode.code m (pieces++now) outer B q = .ok r → ∃ m, Decode.code m now outer B p = .ok r := by
  induction h with
  | nil => intro B p rest now outer low e; exact ⟨p, [], low, e, fun _ => rfl, fun h => ⟨_, h⟩⟩
  | @op x code os o e _ ih =>
    intro B p rest now outer low start
    rw [List.flatMap_cons, List.append_assoc] at start
    have tok := plain_reads e (fits _ List.mem_cons_self) B p _ low start
    obtain ⟨q, pieces, low', next, same, k⟩ := ih (fun _ m => fits _ (List.mem_cons_of_mem _ m)) (now := .op x::now) (outer := outer)
      (left_step low start) (left_append start)
    refine ⟨q, pieces++[.op x], low', next, fun c => ?_, fun h => ?_⟩
    · simp [List.foldl_append, same, Code.then]
    · obtain ⟨m, h⟩ := k (by simpa using h)
      exact ⟨m+1, code_step (s := ⟨now, outer⟩) |>.mpr ⟨_, _, tok, .inr ⟨_, rfl, h⟩⟩⟩
  | @block body os code ps _ _ ih jh =>
    intro B p rest now outer low start
    have start : left B p = [0x02, 0x40]++(os.flatMap Op.code++([0x0b]++(ps.flatMap Op.code++rest))) := by
      simpa [List.flatMap_append, Op.code] using start
    have bare : Takes readBlockType [0x40] .empty := by
      intro b p r low h
      change (do let (x, q) ← Decode.byte b p; _) = _
      rw [Takes.nat 0x40 b p r low h]
      rfl
    have opens : Takes readToken [0x02, 0x40] (.block .empty) := (Takes.nat 0x02).before (bare.bind_pure rfl)
    have closes : Takes readToken [0x0b] .end := (Takes.nat 0x0b).before (.pure _)
    have inside : ∀ {o}, o ∈ os → o ∈ Op.block::(os++.«end»::ps) := fun m => List.mem_cons_of_mem _ (List.mem_append_left _ m)
    have behind : ∀ {o}, o ∈ ps → o ∈ Op.block::(os++.«end»::ps) := fun m =>
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
    have t1 := opens B p _ low start
    obtain ⟨q1, in_, low1, e1, same1, k1⟩ := ih (fun _ m => fits _ (inside m)) (now := []) (outer := (.block .empty, now)::outer)
      (left_step low start) (left_append start)
    have t2 := closes B q1 _ low1 e1
    obtain ⟨q2, pieces, low2, e2, same2, k2⟩ := jh (fun _ m => fits _ (behind m)) (now := .block .empty body::now) (outer := outer)
      (left_step low1 e1) (left_append e1)
    refine ⟨q2, pieces++[.block .empty body], low2, e2, fun c => ?_, fun h => ?_⟩
    · simp [List.foldl_append, same2, Code.then]
    · obtain ⟨m, h⟩ := k2 (by simpa using h)
      have closed : Decode.Pieces.close (in_++[]) = body := by
        have := same1 .nil
        rw [List.append_nil]
        exact this.trans (then_nil body)
      obtain ⟨m, h⟩ := k1 (code_step (s := ⟨in_++[], (.block .empty, now)::outer⟩) |>.mpr ⟨_, _, t2, .inr ⟨_, by rw [Place.step, closed], h⟩⟩)
      exact ⟨m+1, code_step (s := ⟨now, outer⟩) |>.mpr ⟨_, _, t1, .inr ⟨_, rfl, h⟩⟩⟩

/-- **Bald's own functions are valid if their code is well typed.** `head` declares the locals. -/
theorem coded_valid {out : Module} {k T c} {body head : Bytes} {locals : Array ValType} {os : List Op} {code : Code} {h : Function}
    (hh : defined? out isFunc out.functions k = some h) (at_ : functionAt out k = some (T, body)) (made : body = head++(os.flatMap Op.code++[0x0b]))
    (heads : Takes (do localsFrom (← Decode.u32) #[]) head locals) (flat : locals.all (·.within out.types.size) = true)
    (fits : ∀ o ∈ os, o.Fits) (spells : Spells code os)
    (typed : Typed (Context.enter {out.context c with locals := T.params.toArray++locals, results := T.results} T.results)
      (List.range T.params.length) code [] T.results) : h.Valid (out.context c) := by
  obtain ⟨ty, _, h', hh', th, rfl⟩ := functionAt_type (c := c) at_
  cases hh.symm.trans hh'
  have tt := (Context.flatAt_some ((typeAt_flat (c := c)).symm.trans th)).1
  have start : left h.body 0 = head++(os.flatMap Op.code++[0x0b]) := by
    rw [toList_data] at made
    exact made
  have low1 := left_step (Nat.zero_le _) start
  have next := left_append start
  obtain ⟨n, p, count, rest⟩ := get_bind.mp (heads h.body 0 _ (Nat.zero_le _) start)
  obtain ⟨q, pieces, low2, e2, same, k⟩ := spells.follows fits (now := []) (outer := []) low1 next
  have final := read_nops (n := 0) (now := pieces++[]) low2 e2
  have closed : (pieces++([] : Decode.Pieces)).foldl (fun rest f => f rest) (nops 0) = code := by
    rw [List.append_nil]
    exact (same .nil).trans (then_nil code)
  rw [closed] at final
  obtain ⟨m, hm⟩ := k final
  have full := code_fuel (s := ⟨[], []⟩) low1 hm (h.body.size+1-(0+head.length)) (by omega)
  refine ⟨T, locals, code, tt, ?_, flat, typed⟩
  simp only [decodeBody, bind_ok, Prod.exists]
  exact ⟨n, p, count, locals, _, rest, _, _, full, (), by simp [require], rfl⟩

/-! ## One instruction at a time -/

/-- Some instructions are well typed. They use only locals that have a value from the start. -/
def GoodCode (C : Context) (os : List Op) (s : List Ty) (outs : List ValType) : Prop :=
  ∃ code, Spells code os ∧ ∀ known, Typed C known code s outs

theorem GoodCode.nil {C : Context} {s outs} (h : allFit C s outs.reverse = true) : GoodCode C [] s outs := ⟨_, .nil, fun _ => .nil h⟩

theorem GoodCode.fixed {C : Context} {o x os ins outs below res} (e : Op.plain? o = some x) (known : ∀ known, signature C known x = some (ins, outs))
    (k : GoodCode C os (stack outs++below) res) : GoodCode C (o::os) (stack ins++below) res := by
  obtain ⟨code, sp, ty⟩ := k
  exact ⟨_, .op e sp, fun now => .op (.fixed (known now) stack_fits) (ty _)⟩

theorem GoodCode.block {C : Context} {body os s res} (h : GoodCode (C.enter []) body [] []) (k : GoodCode C os s res) :
    GoodCode C (.block::(body++.«end»::os)) s res := by
  obtain ⟨c, sp, ty⟩ := h
  obtain ⟨d, sq, uy⟩ := k
  exact ⟨_, .block sp sq, fun now => .block (ins := []) (below := s) (ps := []) (rs := []) rfl rfl (ty now) (uy now)⟩

/-- Nothing after a branch runs, so that any stack will do. -/
theorem GoodCode.br {C : Context} {n os s any res} (h : (C.labels[n]?.map (·.types)) = some []) (k : GoodCode C os any res) :
    GoodCode C (.br n::os) s res := by
  obtain ⟨c, sp, ty⟩ := k
  obtain ⟨goal, hg, e⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, .op rfl sp, fun now => .final (ins := []) (below := s) (.fixed (ins := []) (by simp [finalSignature, hg, e]) rfl) (ty _)⟩

theorem GoodCode.brTable {C : Context} {ns n os s any res} (h : ∀ i ∈ n::ns, (C.labels[i]?.map (·.types)) = some []) (k : GoodCode C os any res) :
    GoodCode C (.brTable ns n::os) (.val .i32::s) res := by
  obtain ⟨c, sp, ty⟩ := k
  refine ⟨_, .op rfl sp, fun now => .final (ins := [.val .i32]) (below := s) (.brTable rfl fun i m => ?_) (ty _)⟩
  obtain ⟨goal, hg, e⟩ := Option.map_eq_some_iff.mp (h i m)
  exact ⟨goal, hg, by rw [e]; rfl⟩

variable {C : Context} {os : List Op} {s : List Ty} {res : List ValType} {wide : Bool} {n i g : Nat} {t : ValType}

theorem GoodCode.drop {t : Ty} (k : GoodCode C os s res) : GoodCode C (.drop::os) (t::s) res := by
  obtain ⟨c, sp, ty⟩ := k
  exact ⟨_, .op rfl sp, fun now => .op (ins := [t]) (below := s) .drop (ty _)⟩

theorem GoodCode.const (k : GoodCode C os (.val (word wide)::s) res) : GoodCode C (.const wide n::os) s res :=
  .fixed (ins := []) (outs := [_]) rfl (fun _ => rfl) k

theorem GoodCode.add (k : GoodCode C os (.val (word wide)::s) res) :
    GoodCode C (.add wide::os) (.val (word wide)::.val (word wide)::s) res :=
  .fixed (ins := [_, _]) (outs := [_]) rfl (fun _ => rfl) k

theorem GoodCode.globalGet {gt : GlobalType} (h : C.globals[g]? = some gt) (k : GoodCode C os (.val gt.type::s) res) : GoodCode C (.globalGet g::os) s res :=
  .fixed (ins := []) (outs := [_]) rfl (fun _ => by simp only [signature, h]; rfl) k

theorem GoodCode.globalSet {gt : GlobalType} (h : C.globals[g]? = some gt) (free : gt.mutable = true) (k : GoodCode C os s res) :
    GoodCode C (.globalSet g::os) (.val gt.type::s) res :=
  .fixed (ins := [_]) (outs := []) rfl (fun _ => by simp only [signature, h, Option.bind_eq_bind, Option.bind_some, free]; rfl) k

theorem GoodCode.localGet (h : C.locals[i]? = some t) (d : t.hasDefault = true) (k : GoodCode C os (.val t::s) res) : GoodCode C (.localGet i::os) s res :=
  .fixed (ins := []) (outs := [_]) rfl (fun _ => by simp only [signature, h, Option.bind_eq_bind, Option.bind_some, d, Bool.true_or]; rfl) k

theorem GoodCode.localSet (h : C.locals[i]? = some t) (k : GoodCode C os s res) : GoodCode C (.localSet i::os) (.val t::s) res :=
  .fixed (ins := [_]) (outs := []) rfl (fun _ => by simp only [signature, h]; rfl) k

theorem GoodCode.localTee (h : C.locals[i]? = some t) (k : GoodCode C os (.val t::s) res) : GoodCode C (.localTee i::os) (.val t::s) res :=
  .fixed (ins := [_]) (outs := [_]) rfl (fun _ => by simp only [signature, h]; rfl) k

theorem GoodCode.dropData (h : n < C.data) (k : GoodCode C os s res) : GoodCode C (.dropData n::os) s res :=
  .fixed (ins := []) (outs := []) rfl (fun _ => by simp only [signature, h, decide_true]; rfl) k

/-- Whether the addresses of memory 0 have 64 bits. -/
def Context.Memory (C : Context) (wide : Bool) : Prop := (C.memories[0]?).map (·.wide) = some wide

theorem Context.Memory.at (h : Context.Memory C wide) : ∃ m, C.memories[0]? = some m ∧ m.wide = wide ∧ m.address = word wide := by
  obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.mp h
  exact ⟨m, hm, e, by simp [Limits.address, word, e]⟩

theorem GoodCode.copy (m : Context.Memory C wide) (h : n < C.data) (k : GoodCode C os s res) :
    GoodCode C (.copy n::os) (.val .i32::.val .i32::.val (word wide)::s) res := by
  obtain ⟨l, hl, _, a⟩ := m.at
  exact .fixed (ins := [word wide, .i32, .i32]) (outs := []) rfl (fun _ => by simp only [signature, hl, Option.bind_eq_bind, Option.bind_some, h, decide_true, a]; rfl) k

theorem GoodCode.fill (m : Context.Memory C wide) (k : GoodCode C os s res) :
    GoodCode C (.fill::os) (.val (word wide)::.val .i32::.val (word wide)::s) res := by
  obtain ⟨l, hl, _, a⟩ := m.at
  exact .fixed (ins := [word wide, .i32, word wide]) (outs := []) rfl (fun _ => by simp only [signature, hl, Option.bind_eq_bind, Option.bind_some, a]; rfl) k

theorem access {ins outs natural atomic n known} (m : Context.Memory C wide) (h : n < 2^(if wide then 64 else 32))
    (a : (if atomic then (2 : Nat) == natural else decide (2 ≤ natural)) = true) :
    signature C known (.access ins outs natural atomic ⟨2, n, 0⟩) = some (word wide::ins, outs) := by
  obtain ⟨l, hl, w, e⟩ := m.at
  have room : (l.wide || decide (n < 2^32)) = true := by
    subst w
    cases hw : l.wide
    · simpa [hw] using h
    · rfl
  simp only [signature, hl, e, Option.bind_eq_bind, Option.bind_some, a, room]
  rfl

theorem GoodCode.store (m : Context.Memory C wide) (h : n < 2^(if wide then 64 else 32)) (k : GoodCode C os s res) :
    GoodCode C (.store wide n::os) (.val (word wide)::.val (word wide)::s) res :=
  .fixed (ins := [_, _]) (outs := []) rfl (fun _ => access m h (by cases wide <;> rfl)) k

theorem zero_small : 0 < 2^(if wide then 64 else 32) := by cases wide <;> decide

theorem GoodCode.exchange (m : Context.Memory C wide) (k : GoodCode C os (.val .i32::s) res) :
    GoodCode C (.exchange::os) (.val .i32::.val .i32::.val (word wide)::s) res :=
  .fixed (ins := [_, _, _]) (outs := [_]) rfl (fun _ => access m zero_small rfl) k

theorem GoodCode.mark (m : Context.Memory C wide) (k : GoodCode C os s res) : GoodCode C (.mark::os) (.val .i32::.val (word wide)::s) res :=
  .fixed (ins := [_, _]) (outs := []) rfl (fun _ => access m zero_small rfl) k

theorem GoodCode.wait (m : Context.Memory C wide) (k : GoodCode C os (.val .i32::s) res) :
    GoodCode C (.wait::os) (.val .i64::.val .i32::.val (word wide)::s) res :=
  .fixed (ins := [_, _, _]) (outs := [_]) rfl (fun _ => access m zero_small rfl) k

theorem GoodCode.notify (m : Context.Memory C wide) (k : GoodCode C os (.val .i32::s) res) :
    GoodCode C (.notify::os) (.val .i32::.val (word wide)::s) res :=
  .fixed (ins := [_, _]) (outs := [_]) rfl (fun _ => access m zero_small rfl) k

theorem GoodCode.calls : ∀ {ns : List Nat}, (∀ n ∈ ns, C.funcType n = some ⟨[], []⟩) → allFit C s res.reverse = true → GoodCode C (ns.map .call) s res
  | [], _, h => .nil h
  | n::ns, ok, h => .fixed (ins := []) (outs := []) rfl (fun _ => by simp only [signature, ok n List.mem_cons_self]; rfl)
      (GoodCode.calls (fun m k => ok m (List.mem_cons_of_mem _ k)) h)

end WasmLink.Meaning
