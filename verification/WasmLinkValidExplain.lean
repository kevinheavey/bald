import WasmLinkStages

/-! Decide which functions of a finished module the stages explain (`Explained`), so that tests can show that this covers what linkers
write. `explain_sound` proves that the answer is right. -/
namespace WasmLink.Meaning
open CoreLink

/-! Whether files agree on what the field `fx` of a body refers to. The fields of `Agrees` say the same. -/

def Link.smallUse (l : Link) (im : Image) (f : Nat) (fx : Fixup) : Bool :=
  match l.claim im f none fx with
  | .ok (.thing t 0) => !([0, 7, 20, 10].contains fx.kind) || (im.at t).all (· < 2^32)
  | _ => true

def Link.globalUse (l : Link) (im : Image) (out : Module) (f : Nat) (o : ObjectFile) (fx : Fixup) : Bool :=
  match fx.target with
  | .symbol i => match o.symbols[i]?, l.claim im f none fx with
    | some s, .ok (.thing t 0) => fx.kind != 7 || (l.globalAt im out t).any fun h =>
      if s.kind = .global then (indexOf o.module s).all fun n => ((globalsOf o.module)[n]?).all fun g =>
        g.type.flat && h.type == g.type
      else h.type == pointerType out
    | _, _ => true
  | _ => true

def Link.pointerUse (out : Module) (o : ObjectFile) (fx : Fixup) : Bool :=
  match fx.target with
  | .symbol i => fx.kind != 7 || (o.symbols[i]?).all fun s => s.kind == .global || pointerType o.module == pointerType out
  | _ => true

def Link.assignedUse (l : Link) (im : Image) (out : Module) (f : Nat) (body : ByteArray) (fx : Fixup) : Bool :=
  !(0 < fx.offset && byteOf body (fx.offset-1) == some 0x24) || match l.claim im f none fx with
    | .ok (.thing t 0) => (l.globalAt im out t).all (·.mutable)
    | _ => true

def alike (s t : TableType) : Bool := s.element.flat && t.element == s.element && t.limits.wide == s.limits.wide

theorem alike_iff {s t} : alike s t = true ↔ s.Alike t := by simp [alike, TableType.Alike, and_assoc]

def Link.tableUse (l : Link) (im : Image) (out : Module) (f : Nat) (o : ObjectFile) (fx : Fixup) : Bool :=
  match fx.target with
  | .symbol i => match o.symbols[i]?, l.claim im f none fx with
    | some s, .ok (.thing t 0) => fx.kind != 20 || (indexOf o.module s).all fun n => ((tablesOf o.module)[n]?).all fun T =>
        (l.tableAt im out t).any (alike T)
    | _, _ => true
  | _ => true

def Link.referenceUse (l : Link) (im : Image) (out : Module) (f : Nat) (body : ByteArray) (fx : Fixup) : Bool :=
  match fx.target with
  | .symbol i => !(0 < fx.offset && byteOf body (fx.offset-1) == some 0xd2) || match l.callee f i with
    | .ok (.thing t 0) => (im.at t).any fun n => out.declares.contains n
    | _ => false
  | _ => true

def Link.agrees (l : Link) (im : Image) (out : Module) (f : Nat) (o : ObjectFile) (body : ByteArray) (fixups : List Fixup) : Bool :=
  ((memory? o.module).map (·.wide) = some l.options.wide || (spaceOf o.module memoryOf o.module.memories).isEmpty) &&
  fixups.all (pointerUse out o) && fixups.all (l.smallUse im f) && fixups.all (l.globalUse im out f o) &&
  fixups.all (l.assignedUse im out f body) && fixups.all (l.tableUse im out f o) && fixups.all (l.referenceUse im out f body) &&
  (related o body fixups false || ((tablesOf o.module)[0]?).all fun T => ((spaceOf out tableOf out.tables)[0]?).any (alike T))

theorem Link.agrees_sound {l : Link} {im out f o body fixups} (h : l.agrees im out f o body fixups = true) : Agrees l im out f o body fixups := by
  simp only [agrees, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h8⟩, h2⟩, h3⟩, h7⟩, h4⟩, h5⟩, h6⟩ := h
  constructor
  · simpa [Array.isEmpty_iff] using h1
  · intro fx mem t hc kind n a
    have := h2 fx mem
    simp only [smallUse, hc] at this
    simp [a] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    omega
  · intro fx mem kind i s t ht hs hc
    have := h3 fx mem
    simp only [globalUse, ht, hs, hc, kind, bne_self_eq_false, Bool.false_or, Option.any_eq_true] at this
    obtain ⟨x, hx, this⟩ := this
    refine ⟨x, hx, ?_⟩
    split at this <;> rename_i k
    · rw [ite_eq_left k]
      intro n g hn hg
      simpa only [hn, hg, Option.all_some, Bool.and_eq_true, beq_iff_eq] using this
    · rw [ite_eq_right k]
      exact beq_iff_eq.mp this
  · intro fx mem kind i s ht hs ks
    have := h8 fx mem
    simpa [pointerUse, ht, kind, hs, ks] using this
  · intro fx mem pos op t h hc hh
    have := h7 fx mem
    simpa [assignedUse, pos, op, hc, hh] using this
  · intro fx mem kind i s t n T ht hs hc hn hT
    have := h4 fx mem
    simp only [tableUse, ht, hs, hc, kind, bne_self_eq_false, Bool.false_or, hn, hT, Option.all_some, Option.any_eq_true, alike_iff] at this
    exact this
  · refine ((Bool.or_eq_true _ _).mp h6).imp id fun h T hT => ?_
    simp only [hT, Option.all_some, Option.any_eq_true, alike_iff] at h
    exact h
  · intro fx mem pos op i ht
    have := h5 fx mem
    simp only [referenceUse, ht, pos, op, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
    split at this
    · rename_i t hc
      simp only [Option.any_eq_true, List.contains_iff_mem] at this
      obtain ⟨n, a, m⟩ := this
      exact ⟨t, n, hc, a, m⟩
    · cases this

/-- Check that function `k` has the body of function `i` of file `f`. -/
def Link.checkKept (l : Link) (im : Image) (out : Module) (s : Preparation) (f i k : Nat) : Result Unit := do
  let o ← must l.files[f]? "no such file"
  let g ← must (defined? o.module isFunc o.module.functions i) "not defined"
  let fixups ← must (defined? o.module isFunc o.code i) "no fixups"
  let type ← must (typeAt o.module g.type) "unsupported type"
  let (found, body) ← must (functionAt out k) "missing"
  require (found = type) "wrong type"
  l.checkContents out s im true f 0 g.body.toList fixups.toList body
  require (l.agrees im out f o g.body fixups.toList) "files disagree on a type"

theorem Link.checkKept_sound {l : Link} {im out f i k} (h : l.checkKept im out (preparation out im) f i k = .ok ()) : Explained l im out k := by
  obtain ⟨o, ho, h⟩ := bind_ok.mp h
  obtain ⟨g, hg, h⟩ := bind_ok.mp h
  obtain ⟨fixups, hx, h⟩ := bind_ok.mp h
  obtain ⟨type, ht, h⟩ := bind_ok.mp h
  obtain ⟨⟨found, body⟩, hb, h⟩ := bind_ok.mp h
  obtain ⟨_, hf, h⟩ := bind_ok.mp h
  obtain ⟨_, hc, h⟩ := bind_ok.mp h
  have hf : found = type := require_iff hf
  exact .kept (must_ok ho) (must_ok hg) (must_ok hx) (must_ok ht) (hf ▸ must_ok hb) (checkContents_sound hc) (agrees_sound (require_ok.mp h))

/-- Check that `k`, the number of `t`, is explained by what `t` is. -/
def Link.checkOwn (l : Link) (im : Image) (out : Module) (s : Preparation) (k : Nat) : Thing → Result Unit
  | .func f i => l.checkKept im out s f i k
  | .made "__wasm_call_ctors" => checkAll (fun r => do
      require ((l.symbol? r).any (·.kind = .func)) "a constructor is not a function"
      match l.callee r.1 r.2 with
      | .ok (.thing t 0) => require ((im.at t).all (· < 2^32)) "a number is too large"
      | _ => .ok ()) (l.running im.live im.has)
  | .command (.func f i) => do
    let type ← must (l.typeOf (.func f i)) "no type"
    require (type.params.length < 2^32) "too many parameters"
    let small (t : Thing) : Result Unit := require ((im.at t).all (· < 2^32)) "a number is too large"
    small (.func f i)
    small (.made "__wasm_call_ctors")
    match l.destructors with
    | none => .ok ()
    | some d => do
      small d
      require (l.typeOf d = some ⟨[], []⟩ ∧ (match d with | .made _ => false | _ => true) = true) "destructors of the wrong type"
  | _ => .error "not a function"

theorem Link.checkOwn_sound {l : Link} {im out k t} (a : im.at t = some k) (h : l.checkOwn im out (preparation out im) k t = .ok ()) :
    Explained l im out k := by
  unfold checkOwn at h
  split at h
  · exact checkKept_sound h
  · refine .constructors a fun r m => ?_
    obtain ⟨_, kind, h⟩ := bind_ok.mp (checkAll_sound h r m)
    refine ⟨require_ok.mp kind, fun t n hc b => ?_⟩
    rw [hc] at h
    have := require_ok.mp h
    simpa [b] using this
  · obtain ⟨type, ht, h⟩ := bind_ok.mp h
    obtain ⟨_, few, h⟩ := bind_ok.mp h
    obtain ⟨_, s1, h⟩ := bind_ok.mp h
    obtain ⟨_, s2, h⟩ := bind_ok.mp h
    have small : ∀ {t n}, require ((im.at t).all (· < 2^32)) "a number is too large" = .ok () → im.at t = some n → n < 2^32 := by
      intro t n h b
      have := require_ok.mp h
      simpa [b] using this
    refine .command a (must_ok ht) (require_iff few) (fun d hd => ?_) (fun t n w b => ?_)
    · rw [hd] at h
      obtain ⟨_, _, h⟩ := bind_ok.mp h
      obtain ⟨h1, h2⟩ := require_iff h
      exact ⟨h1, by rintro name rfl; cases h2⟩
    · rcases w with rfl | rfl | w
      · exact small s1 b
      · exact small s2 b
      · rw [w] at h
        obtain ⟨_, s3, _⟩ := bind_ok.mp h
        exact small s3 b
  · cases h

/-- Whether the stages explain function `k`, given the things that may be there. -/
def Link.explains (l : Link) (im : Image) (out : Module) (s : Preparation) (k : Nat) (things : List Thing) : Bool :=
  let passes := (functionAt out k).bind fun (type, _) => (forwarded? out k).bind fun n => (functionAt out n).map fun (other, _) => (type, n, other)
  (functionAt out k).any (fun (type, _) => (checkTrap out k type).toBool) ||
  passes.any (fun (type, n, other) => other = type && decide (n < 2^32) && decide (type.params.length < 2^32)) ||
  things.any fun t => im.at t = some k && (l.checkOwn im out s k t).toBool || match t with
    | .func f i => (l.checkKept im out s f i k).toBool
    | _ => false

theorem toBool_ok {r : Result Unit} (h : r.toBool = true) : r = .ok () := by
  cases r <;> first | rfl | cases h

theorem Link.explains_sound {l : Link} {im out k things} (h : l.explains im out (preparation out im) k things = true) : Explained l im out k := by
  unfold explains at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨⟨type, body⟩, _, h⟩ := (Option.any_eq_true _ _).mp h
    exact .traps (checkTrap_sound (toBool_ok h))
  · obtain ⟨⟨type, n, other⟩, e, h⟩ := (Option.any_eq_true _ _).mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, small⟩, few⟩ := h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, at_, _, hn, _, body, at', rfl, rfl, rfl⟩ := e
    exact .forwards (forwarded?_sound hn at_) at' small few
  · obtain ⟨t, _, h⟩ := List.any_eq_true.mp h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨a, h⟩ | h
    · exact checkOwn_sound a (toBool_ok h)
    · split at h
      · exact checkKept_sound (toBool_ok h)
      · cases h

/-- The functions of a module that the inputs or the linker's usual code account for, but that the stages do not explain. That should be none. A search
that starts at the exports finds what is where, so this says nothing of functions that nothing leads to. -/
def Link.unexplained (l : Link) (im : Image) (out : Module) : List Nat :=
  let s := preparation out im
  let things := im.place.toList.foldl (init := (Std.HashMap.emptyWithCapacity : Std.HashMap Nat (List Thing))) fun found (t, n) =>
    match t with
    | .func f i =>
      let there := (l.checkKept im out s f i n).toBool
      -- A call that passes its arguments on can be all that is left at a function's number.
      (n::if there then [] else (forwarded? out n).toList).foldl (fun found k => found.insert k (t::found.getD k [])) found
    | .made "__wasm_call_ctors" | .command _ => found.insert n (t::found.getD n [])
    | _ => found
  let first := (importsOf out isFunc).size
  (List.range' first out.functions.size).filter fun k => !(things.getD k []).isEmpty && !l.explains im out s k (things.getD k [])

end WasmLink.Meaning
