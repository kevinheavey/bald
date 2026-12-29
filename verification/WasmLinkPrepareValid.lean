import WasmLinkPrepare
import WasmLinkValidCodes

/-! The code that prepares memory and globals (`Block.threadOps`, `Block.startOps`) is well typed if its numbers name what they should. -/
namespace WasmLink.Meaning
open CoreLink

/-- Global `g` holds an address, and code may set it if `free`. -/
def Context.Holds (C : Context) (wide free : Bool) (g : Nat) : Prop :=
  ∃ gt, C.globals[g]? = some gt ∧ gt.type = word wide ∧ (free = true → gt.mutable = true)

/-- The globals that a computed address counts from. -/
def Computed.Named (C : Context) (wide : Bool) : Computed → Prop
  | .absolute _ => True
  | .plus g _ | .given g _ => Context.Holds C wide false g

/-- The numbers in the code name memory, globals and segments of the right types. -/
structure Block.Named (C : Context) (wide : Bool) (b : Block) (pieces : List Chunk) : Prop where
  memory : Context.Memory C wide
  own : (b.size ≠ 0 ∨ b.stores ≠ [] ∨ pieces.any (·.local_) = true) → Context.Holds C wide true b.global
  pointers : ∀ p ∈ b.pointers, Context.Holds C wide true p.1
  segments : ∀ p ∈ pieces, ∀ s, p.segment = some s → s < C.data
  stores : ∀ s ∈ b.stores, s.2.Named C wide

variable {C : Context} {os : List Op} {s : List Ty} {res : List ValType} {wide : Bool} {g : Nat} {b : Block} {pieces : List Chunk} {h : Home}

theorem Context.Holds.get {free} (w : Context.Holds C wide free g) (k : GoodCode C os (.val (word wide)::s) res) : GoodCode C (.globalGet g::os) s res := by
  obtain ⟨gt, hg, e, _⟩ := w
  exact .globalGet hg (by rwa [e])

theorem Context.Holds.set (w : Context.Holds C wide true g) (k : GoodCode C os s res) : GoodCode C (.globalSet g::os) (.val (word wide)::s) res := by
  obtain ⟨gt, hg, e, free⟩ := w
  rw [← e]
  exact .globalSet hg (free rfl) k

theorem word_default : (word wide).hasDefault = true := by cases wide <;> rfl

theorem Computed.good {c : Computed} (n : c.Named C wide) (k : GoodCode C os (.val (word wide)::s) res) : GoodCode C (c.ops wide++os) s res := by
  cases c with
  | absolute => exact .const k
  | plus => exact n.get (.const (.add k))
  | given g n' =>
    simp only [Computed.ops]
    split
    · exact n.get k
    · exact n.get (.const (.add k))

theorem Block.pointers_good (own : b.pointers ≠ [] → Context.Holds C wide true b.global) (each : ∀ p ∈ b.pointers, Context.Holds C wide true p.1)
    (k : GoodCode C os s res) : GoodCode C (b.pointerOps wide++os) s res := by
  unfold Block.pointerOps
  suffices ∀ ps, (ps ≠ [] → Context.Holds C wide true b.global) → (∀ p ∈ ps, Context.Holds C wide true p.1) → GoodCode C
      (ps.flatMap (fun (g, offset) => [.globalGet b.global, .const wide offset, .add wide, .globalSet g])++os) s res from this _ own each
  intro ps
  induction ps with
  | nil => exact fun _ _ => k
  | cons p ps ih =>
    intro own each
    exact (own (by simp)).get (.const (.add ((each p List.mem_cons_self).set
      (ih (fun _ => own (by simp)) fun q m => each q (List.mem_cons_of_mem _ m)))))

theorem stores_good {base : Option Nat} {free} (m : Context.Memory C wide) : ∀ {stores : List (Nat × Computed)},
    (stores ≠ [] → ∀ g, base = some g → Context.Holds C wide free g) → (∀ s ∈ stores, s.2.Named C wide) →
    GoodCode C os s res → GoodCode C (storeOps wide base stores++os) s res
  | [], _, _, k => k
  | (offset, value)::stores, own, each, k => by
    have rest := stores_good m (stores := stores) (base := base) (fun _ => own (by simp)) (fun q m => each q (List.mem_cons_of_mem _ m)) k
    have value_ := Computed.good (s := .val (word wide)::s) (each _ List.mem_cons_self) (.store (n := 0) m zero_small rest)
    simp only [storeOps, List.flatMap_cons, List.cons_append, List.append_assoc]
    refine .const ?_
    cases base with
    | none => exact value_
    | some g => exact (own (by simp) g rfl).get (.add value_)

/-- **What `__wasm_init_tls` does is well typed.** Its argument is an address. -/
theorem Block.threadOps_good (n : b.Named C wide pieces) (arg : C.locals[0]? = some (word wide)) : GoodCode C (b.threadOps wide pieces) [] [] := by
  have stores := stores_good (os := []) (s := []) (res := []) (base := some b.global) (stores := b.stores) n.memory
    (fun h g e => by cases e; exact n.own (.inr (.inl h))) n.stores (.nil rfl)
  rw [List.append_nil] at stores
  unfold Block.threadOps
  split
  · exact stores
  · rename_i some_
    have own := n.own (.inl some_)
    have templates : ∀ ps : List Chunk, (∀ p ∈ ps, p ∈ pieces) →
        GoodCode C (ps.flatMap (b.templateOps wide)++storeOps wide (some b.global) b.stores) [] [] := by
      intro ps
      induction ps with
      | nil => exact fun _ => stores
      | cons p ps ih =>
        intro sub
        have rest := ih fun q m => sub q (List.mem_cons_of_mem _ m)
        rw [List.flatMap_cons, List.append_assoc]
        unfold Block.templateOps
        split
        · rename_i i _ e
          have copy := GoodCode.const (n := 0) (wide := false) (GoodCode.const (n := p.size) (wide := false)
            (.copy (s := []) n.memory (n.segments p (sub p List.mem_cons_self) i e) rest))
          refine .localGet arg word_default ?_
          split
          · exact copy
          · exact .const (.add copy)
        · exact rest
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine .localGet arg word_default (own.set (b.pointers_good (fun _ => own) n.pointers ?_))
    split
    · exact templates _ fun _ m => m
    · exact .localGet arg word_default (.const (wide := false) (.const (.fill n.memory (templates _ fun _ m => m))))

/-! ## Shared memory -/

/-- The locals that hold addresses, and the global of the loader's. -/
structure Home.Named (C : Context) (h : Home) (threads : Bool) : Prop where
  base : ∀ g, h.base = some g → Context.Holds C h.wide false g
  first : h.base.isSome = true → C.locals[0]? = some (word h.wide)
  second : h.base.isSome = true → threads = true → C.locals[1]? = some (word h.wide)

theorem Home.address_good {a} (base : ∀ g, h.base = some g → Context.Holds C h.wide false g) (k : GoodCode C os (.val (word h.wide)::s) res) : GoodCode C (h.addressOps a++os) s res := by
  unfold Home.addressOps
  cases e : h.base with
  | none => exact .const k
  | some g => exact .const ((base g e).get (.add k))

theorem Home.flag_good {t flag} (n : h.Named C t) (k : GoodCode C os (.val (word h.wide)::s) res) : GoodCode C (h.flagOp flag::os) s res := by
  unfold Home.flagOp
  split
  · rename_i e; exact .localGet (n.first e) word_default k
  · exact .const k

theorem Block.keep_good (n : h.Named C true) (own : Context.Holds C h.wide true b.global)
    (k : GoodCode C os (.val (word h.wide)::s) res) : GoodCode C (b.keepOps h++os) (.val (word h.wide)::s) res := by
  unfold Block.keepOps
  split
  · rename_i e
    have second := n.second e rfl
    exact .localTee second (own.set (.localGet second word_default k))
  · exact .const (own.set k)

theorem Block.fill_good {t} (n : h.Named C t) (bn : b.Named C h.wide pieces) (threads : pieces.any (·.local_) = t) :
    ∀ {ps : List Chunk} {set}, (∀ p ∈ ps, p ∈ pieces) → GoodCode C os s res → GoodCode C (b.fillAll h set ps++os) s res
  | [], _, _, k => k
  | p::ps, set, sub, k => by
    have rest := Block.fill_good n bn threads (ps := ps) (set := set || b.starts p) (fun q m => sub q (List.mem_cons_of_mem _ m)) k
    unfold Block.fillAll Block.fillOps
    simp only [List.append_assoc]
    refine h.address_good n.base ?_
    have body : GoodCode C ((match p.segment with
        | some s => [.const false 0, .const false p.size, .copy s]
        | none => [.const false 0, .const h.wide p.size, .fill])++(b.fillAll h (set || b.starts p) ps++os)) (.val (word h.wide)::s) res := by
      split
      · rename_i i e
        exact .const (wide := false) (.const (wide := false) (.copy bn.memory (bn.segments p (sub p List.mem_cons_self) i e) rest))
      · exact .const (wide := false) (.const (.fill bn.memory rest))
    split
    · rename_i starts
      have any : pieces.any (·.local_) = true := List.any_eq_true.mpr ⟨p, sub p List.mem_cons_self, by
        simp only [Block.starts, Bool.and_eq_true] at starts
        exact starts.1.1⟩
      exact b.keep_good (threads.symm.trans any ▸ n) (bn.own (.inr (.inr any))) body
    · exact body

theorem Block.finish_good {t set} (n : h.Named C t) (bn : b.Named C h.wide pieces) (any : pieces.any (·.local_) = true)
    (k : GoodCode C os s res) : GoodCode C (b.finishOps h set++os) s res := by
  have own := bn.own (.inr (.inr any))
  unfold Block.finishOps
  simp only [List.append_assoc]
  have rest : GoodCode C (b.pointerOps h.wide++((if h.base.isSome then [] else
      storeOps h.wide none (b.stores.map fun (offset, value) => (b.base+offset, value)))++os)) s res := by
    refine b.pointers_good (fun _ => own) bn.pointers ?_
    split
    · exact k
    · refine stores_good (free := false) bn.memory (fun _ _ e => by cases e) (fun s m => ?_) k
      obtain ⟨q, m', rfl⟩ := List.mem_map.mp m
      exact bn.stores q m'
  split
  · exact rest
  · rw [List.append_assoc]
    exact h.address_good n.base (own.set rest)

theorem drops_good (each : ∀ p ∈ pieces, ∀ s, p.segment = some s → s < C.data) (k : GoodCode C [] s res) : GoodCode C (dropOps pieces) s res := by
  unfold dropOps
  induction pieces with
  | nil => exact k
  | cons p ps ih =>
    have rest := ih fun q m => each q (List.mem_cons_of_mem _ m)
    cases hl : p.local_
    · cases hs : p.segment with
      | none => simpa [hl, hs] using rest
      | some i =>
        simp only [List.filterMap_cons, hl, hs, Option.map_some, Bool.false_eq_true, ite_false]
        exact .dropData (each p List.mem_cons_self i hs) rest
    · simpa [hl] using rest

/-- What a block refers to is the same as outside it. -/
theorem Block.Named.enter {rs} (n : b.Named C wide pieces) : b.Named (C.enter rs) wide pieces := ⟨n.memory, n.own, n.pointers, n.segments, n.stores⟩

theorem Home.Named.enter {t rs} (n : h.Named C t) : h.Named (C.enter rs) t := ⟨n.base, n.first, n.second⟩

/-- **What `__wasm_init_memory` does is well typed.** -/
theorem Block.startOps_good {flag} (n : h.Named C (pieces.any (·.local_))) (bn : b.Named C h.wide pieces) :
    GoodCode C (b.startOps h flag pieces) [] [] := by
  have always : GoodCode C (dropOps pieces) [] [] := drops_good bn.segments (.nil rfl)
  -- The threads that find the work done or under way.
  have n1 := n.enter (rs := [])
  have m1 := (bn.enter (rs := [])).memory
  have others : GoodCode (C.enter []) [h.flagOp flag, .const false 1, .const true (2^64-1), .wait, .drop] [] [] :=
    h.flag_good n1 (.const (wide := false) (.const (wide := true) (.wait m1 (.drop (.nil rfl)))))
  -- The first thread.
  have n2 := n1.enter (rs := [])
  have b2 := (bn.enter (rs := [])).enter (rs := [])
  have publish : GoodCode ((C.enter []).enter [])
      [h.flagOp flag, .const false 2, .mark, h.flagOp flag, .const false (2^32-1), .notify, .drop, .br 1] [] [] :=
    h.flag_good n2 (.const (wide := false) (.mark b2.memory (h.flag_good n2 (.const (wide := false) (.notify b2.memory
      (.drop (.br (any := []) rfl (.nil rfl))))))))
  have first : GoodCode ((C.enter []).enter []) (b.firstOps h pieces++[h.flagOp flag, .const false 2, .mark, h.flagOp flag, .const false (2^32-1),
      .notify, .drop, .br 1]) [] [] := by
    unfold Block.firstOps
    rw [List.append_assoc]
    refine Block.fill_good n2 b2 rfl (fun _ m => m) ?_
    split
    · rename_i any
      exact Block.finish_good n2 b2 any publish
    · exact publish
  have n3 := n2.enter (rs := [])
  have m3 := (b2.enter (rs := [])).memory
  have claim : GoodCode (((C.enter []).enter []).enter []) [h.flagOp flag, .const false 0, .const false 1, .exchange, .brTable [0, 1] 2] [] [] :=
    h.flag_good n3 (.const (wide := false) (.const (wide := false) (.exchange m3 (.brTable (any := []) (by
      intro i m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> rfl) (.nil rfl)))))
  have all : GoodCode C (once (h.flagOp flag) (b.firstOps h pieces) (dropOps pieces)) [] [] := by
    have := GoodCode.block (GoodCode.block (GoodCode.block claim first) others) always
    simpa only [once, List.append_assoc, List.cons_append, List.nil_append] using this
  unfold Block.startOps Home.before
  cases e : h.base with
  | none => exact all
  | some g =>
    have some_ : h.base.isSome = true := by simp [e]
    exact (n.base g e).get (.const (.add (.localSet (n.first some_) all)))

/-! ## Whole functions -/

theorem no_locals : Takes (do localsFrom (← Decode.u32) #[]) [0] #[] := (byte_takes 0 (by decide)).before (.pure _)

/-- One group of locals, all of them addresses. -/
theorem some_locals (wide : Bool) (n : UInt8) (small : n.toNat < 128) :
    Takes (do localsFrom (← Decode.u32) #[]) [1, n, if wide then 0x7e else 0x7f] (Array.replicate n.toNat (word wide)) := by
  have type : Takes Tables.valType.get [if wide then 0x7e else 0x7f] (word wide) := by cases wide <;> exact (Takes.byte _).before (.pure _)
  refine (byte_takes 1 (by decide)).before ((byte_takes n small).before (type.bind_pure ?_))
  have room : (0+n.toNat ≤ maxLocals) = True := eq_true (by unfold maxLocals; omega)
  simp only [localsFrom, List.size_toArray, List.length_nil, Get.check, room, decide_true, ite_true, Array.empty_append]
  rfl

/-- **A function with the code of `Block.threadOps` is valid.** -/
theorem Block.thread_valid {out : Module} {k c body} {f : Function} (hh : defined? out isFunc out.functions k = some f)
    (at_ : functionAt out k = some (⟨[word wide], []⟩, body)) (made : body = 0::((b.threadOps wide pieces).flatMap Op.code++[0x0b]))
    (fits : ∀ o ∈ b.threadOps wide pieces, o.Fits) (n : b.Named (out.context c) wide pieces) : f.Valid (out.context c) := by
  obtain ⟨code, sp, ty⟩ := b.threadOps_good (C := Context.enter {out.context c with locals := #[word wide], results := []} [])
    ⟨n.memory, n.own, n.pointers, n.segments, n.stores⟩ rfl
  exact coded_valid (head := [0]) (locals := #[]) hh at_ made no_locals (by simp) fits sp (ty _)

/-- What declares the locals of `Block.startOps`. -/
def Home.head (h : Home) (threads : Bool) : Bytes :=
  if h.base.isSome then [1, if threads then 2 else 1, if h.wide then 0x7e else 0x7f] else [0]

/-- **A function with the code of `Block.startOps` is valid.** -/
theorem Block.start_valid {out : Module} {k c body flag} {f : Function} (hh : defined? out isFunc out.functions k = some f)
    (at_ : functionAt out k = some (⟨[], []⟩, body))
    (made : body = h.head (pieces.any (·.local_))++((b.startOps h flag pieces).flatMap Op.code++[0x0b]))
    (fits : ∀ o ∈ b.startOps h flag pieces, o.Fits) (n : b.Named (out.context c) h.wide pieces)
    (loader : ∀ g, h.base = some g → Context.Holds (out.context c) h.wide false g) : f.Valid (out.context c) := by
  have named : ∀ locals, b.Named (Context.enter {out.context c with locals, results := []} []) h.wide pieces :=
    fun _ => ⟨n.memory, n.own, n.pointers, n.segments, n.stores⟩
  cases e : h.base.isSome with
  | false =>
    obtain ⟨code, sp, ty⟩ := b.startOps_good (flag := flag) (h := h) (C := Context.enter {out.context c with locals := #[], results := []} [])
      ⟨loader, by simp [e], by simp [e]⟩ (named #[])
    exact coded_valid (head := [0]) (locals := #[]) hh at_ (by simpa [Home.head, e] using made) no_locals (by simp) fits sp (ty _)
  | true =>
    let count : UInt8 := if pieces.any (·.local_) then 2 else 1
    obtain ⟨code, sp, ty⟩ := b.startOps_good (flag := flag) (h := h) (C := Context.enter {out.context c with
      locals := Array.replicate count.toNat (word h.wide), results := []} []) ⟨loader, fun _ => by simp only [Context.enter, count]; split <;> rfl,
      fun _ t => by simp only [Context.enter, count, t]; rfl⟩ (named _)
    refine coded_valid (head := [1, count, if h.wide then 0x7e else 0x7f]) (locals := Array.replicate count.toNat (word h.wide)) hh at_
      (by rw [made, Home.head, e]; rfl) (some_locals h.wide count (by simp only [count]; split <;> decide)) ?_ fits sp ?_
    · simp only [Array.all_replicate]
      cases h.wide <;> simp [word, ValType.within]
    · simpa using ty []

/-- **A function that only calls others is valid**, if they take and give nothing. -/
theorem calls_valid {out : Module} {k c body} {ns : List Nat} {f : Function} (hh : defined? out isFunc out.functions k = some f)
    (at_ : functionAt out k = some (⟨[], []⟩, body)) (made : body = 0::((ns.map Op.call).flatMap Op.code++[0x0b])) (fits : ∀ n ∈ ns, n < 2^32)
    (each : ∀ n ∈ ns, (out.context c).funcType n = some ⟨[], []⟩) : f.Valid (out.context c) := by
  obtain ⟨code, sp, ty⟩ := GoodCode.calls (C := Context.enter {out.context c with locals := #[], results := []} []) (s := []) (res := [])
    (ns := ns) each rfl
  refine coded_valid (head := [0]) (locals := #[]) hh at_ made no_locals (by simp) (fun o m => ?_) sp (ty _)
  obtain ⟨n, m', rfl⟩ := List.mem_map.mp m
  exact fits n m'

end WasmLink.Meaning
