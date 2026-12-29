import WasmLinkPrepare
import WasmLinkMeaning

/-! What the code that prepares memory does: `Work`, in which the claim describes start-up
code, from the numbers in `Block` and `Chunk`. -/
namespace WasmLink.Meaning
open CoreLink

/-- Following some code from one state leads to another. -/
def Traces (m : Module) (frame : Frame) (code : List Op) (e e' : Work) : Prop :=
  code.foldlM (fun e op => Work.step m frame e op) e = some e'

theorem Traces.nil {m frame e} : Traces m frame [] e e := rfl

theorem Traces.append {m frame a b e e' e''} (h : Traces m frame a e e') (k : Traces m frame b e' e'') : Traces m frame (a++b) e e'' := by
  unfold Traces at *
  rw [List.foldlM_append, h]
  exact k

theorem Traces.cons {m frame o os e e' e''} (h : Work.step m frame e o = some e') (k : Traces m frame os e' e'') : Traces m frame (o::os) e e'' := by
  unfold Traces at *
  rw [List.foldlM_cons, h]
  exact k

theorem Traces.run {m frame code e e'} (h : Traces m frame code e e') (empty : e'.stack = []) : Work.run m frame code e = some e' := by
  unfold Traces at h
  simp [Work.run, h, empty]

section
variable {m : Module} {frame : Frame}

theorem step_const {e : Work} {wide n} (width : wide = true → wideMemory m = true) (small : n < 2^(if wide then 64 else 32)) :
    Work.step m frame e (.const wide n) = some {e with stack := ⟨.fixed, n⟩ :: e.stack} := by
  cases wide with
  | false => simp only [Work.step]; rw [Nat.mod_eq_of_lt (by simpa using small)]
  | true => simp only [Work.step, width rfl, ite_true]; rw [Nat.mod_eq_of_lt (by simpa using small)]

/-- Numbers as wide as an address. -/
theorem bits_eq {wide} (w : wide = wideMemory m) : addressBits m = if wide then 64 else 32 := by rw [w]; rfl

/-- Add an offset to an address, in either order. -/
theorem step_add {e : Work} {wide} (w : wide = wideMemory m) {a : Address} {n : Nat} {stack} (small : a.offset+n < 2^(if wide then 64 else 32)) :
    Work.step m frame {e with stack := ⟨.fixed, n⟩ :: a :: stack} (.add wide) = some {e with stack := ⟨a.base, a.offset+n⟩ :: stack} := by
  simp only [Work.step, w, ne_eq, not_true_eq_false, ite_false, ite_true, bits_eq rfl]
  rw [Nat.mod_eq_of_lt (w ▸ small)]

theorem step_add' {e : Work} {wide} (w : wide = wideMemory m) {a : Address} {n : Nat} {stack} (base : a.base ≠ .fixed) (small : n+a.offset < 2^(if wide then 64 else 32)) :
    Work.step m frame {e with stack := a :: ⟨.fixed, n⟩ :: stack} (.add wide) = some {e with stack := ⟨a.base, n+a.offset⟩ :: stack} := by
  simp only [Work.step, w, ne_eq, not_true_eq_false, ite_false, base, ite_true, bits_eq rfl]
  rw [Nat.mod_eq_of_lt (w ▸ small)]

/-- The value of a global while start-up code runs. -/
def Work.global? (e : Work) (m : Module) (frame : Frame) (g : Nat) : Option Address :=
  match e.sets.lookup g with
  | some v => some v
  | none => (frame.look g).map fun v => ⟨v.base, v.offset%2^addressBits m⟩

theorem step_global {e : Work} {g v} (h : e.global? m frame g = some v) :
    Work.step m frame e (.globalGet g) = some {e with stack := v :: e.stack} := by
  unfold Work.global? at h
  simp only [Work.step]
  split at h
  · rename_i found; rw [found]; cases h; rfl
  · rename_i found
    rw [found]
    simp only
    cases k : frame.look g with
    | none => simp [k] at h
    | some u => simp only [k, Option.map_some, Option.some.injEq] at h; rw [← h]; rfl

/-! ## Globals -/

/-- Setting the globals that hold addresses in the block, which begins at `a`. -/
theorem runs_pointers {wide} (w : wide = wideMemory m) (b : Block) (a : Address) : ∀ {e : Work}, e.global? m frame b.global = some a →
    (∀ p ∈ b.pointers, p.1 ≠ b.global ∧ a.offset+p.2 < 2^(if wide then 64 else 32)) →
    Traces m frame (b.pointerOps wide) e {e with sets := (b.pointers.map fun p => (p.1, ⟨a.base, a.offset+p.2⟩)).reverse ++ e.sets} := by
  unfold Block.pointerOps
  induction b.pointers with
  | nil => intro e _ _; exact .nil
  | cons p ps ih =>
    intro e known ok
    obtain ⟨other, small⟩ := ok p List.mem_cons_self
    rw [List.flatMap_cons]
    refine Traces.append (e' := {e with sets := (p.1, ⟨a.base, a.offset+p.2⟩) :: e.sets}) ?_ ?_
    · exact .cons (step_global known) (.cons (step_const (fun h => w ▸ h) (by omega))
        (.cons (e' := {e with stack := ⟨a.base, a.offset+p.2⟩ :: e.stack}) (step_add w small) (.cons rfl .nil)))
    · have := ih (e := {e with sets := (p.1, ⟨a.base, a.offset+p.2⟩) :: e.sets}) (by
        unfold Work.global? at known ⊢
        rw [List.lookup_cons, show (b.global == p.1) = false by simpa using fun h => other h.symm]
        exact known) fun q m => ok q (List.mem_cons_of_mem _ m)
      simpa using this

/-! ## The contents of the block -/

/-- A segment that still has its bytes. -/
def Segment? (m : Module) (drops : List Nat) (s size : Nat) (bytes : ByteArray) : Prop :=
  m.data[s]? = some ⟨.passive, bytes⟩ ∧ size ≤ bytes.size ∧ drops.contains s = false

/-- What copying the segments of the block stores, first to last. -/
def Block.copies (m : Module) (b : Block) (pieces : List Chunk) : List Store :=
  pieces.filterMap fun p => match p.local_, p.segment with
    | true, some s => m.data[s]?.map fun d => ⟨⟨.argument, p.address-b.base⟩, p.size, d.bytes⟩
    | _, _ => none

/-- What copying a segment into the block needs. -/
def Block.Copied (m : Module) (wide : Bool) (b : Block) (room : Nat) (drops : List Nat) (p : Chunk) : Prop :=
  p.local_ = true → ∀ s, p.segment = some s → (∃ bytes, Segment? m drops s p.size bytes) ∧
    b.base ≤ p.address ∧ p.address-b.base+p.size ≤ room ∧ p.address < 2^(if wide then 64 else 32) ∧ p.size < 2^32

theorem runs_template {wide} (w : wide = wideMemory m) (b : Block) {room} (space : frame.room .argument = some room) {p : Chunk} {e : Work}
    (here : e.locals.lookup 0 = some ⟨.argument, 0⟩) (none_ : e.fields = []) (ok : b.Copied m wide room e.drops p) :
    Traces m frame (b.templateOps wide p) e {e with stores := (b.copies m [p]).reverse ++ e.stores} := by
  unfold Block.templateOps Block.copies
  obtain ⟨segment, address, size, local_⟩ := p
  cases local_ with
  | false => exact .nil
  | true =>
    cases segment with
    | none => exact .nil
    | some s =>
      obtain ⟨⟨bytes, found, large, kept⟩, low, inside, small, few⟩ := ok rfl s rfl
      simp only at low inside small few large
      simp only [List.filterMap_cons, List.filterMap_nil, found, Option.map_some, List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append]
      have copied : Traces m frame [.const false 0, .const false size, .copy s] {e with stack := ⟨.argument, address-b.base⟩ :: e.stack}
          {e with stores := ⟨⟨.argument, address-b.base⟩, size, bytes⟩ :: e.stores} := by
        refine .cons (step_const (by simp) (by simp)) (.cons (step_const (by simp) (by simpa using few)) (.cons ?_ .nil))
        have fits : frame.fits ⟨.argument, address-b.base⟩ size = true := by simp [Frame.fits, space, inside]
        simp only [Work.step, found, none_, large, fits, kept, Bool.not_false, and_self, ite_true]
      refine .cons (e' := {e with stack := ⟨.argument, 0⟩ :: e.stack}) (by simp [Work.step, here]) ?_
      split
      · rename_i same
        have zero : address-b.base = 0 := by omega
        rw [zero] at copied ⊢
        exact copied
      · refine .cons (step_const (fun h => w ▸ h) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)) (.cons ?_ copied)
        have := step_add (m := m) (frame := frame) (e := e) w (a := ⟨.argument, 0⟩) (n := address-b.base) (stack := e.stack)
          (by simpa using Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)
        simpa using this

theorem runs_templates {wide} (w : wide = wideMemory m) (b : Block) {room} (space : frame.room .argument = some room) :
    ∀ {pieces : List Chunk} {e : Work}, e.locals.lookup 0 = some ⟨.argument, 0⟩ → e.fields = [] →
    (∀ p ∈ pieces, b.Copied m wide room e.drops p) →
    Traces m frame (pieces.flatMap (b.templateOps wide)) e {e with stores := (b.copies m pieces).reverse ++ e.stores}
  | [], e, _, _, _ => .nil
  | p::ps, e, here, none_, ok => by
    rw [List.flatMap_cons]
    have one := runs_template w b space here none_ (ok p List.mem_cons_self)
    have more := runs_templates w b space (pieces := ps) (e := {e with stores := (b.copies m [p]).reverse ++ e.stores}) here none_
      fun q m => ok q (List.mem_cons_of_mem _ m)
    have same : b.copies m (p::ps) = b.copies m [p]++b.copies m ps := by
      rw [← List.singleton_append]; exact List.filterMap_append ..
    rw [same, List.reverse_append, List.append_assoc]
    exact one.append more

/-- Setting the whole block to zero. -/
theorem runs_clear {wide} (w : wide = wideMemory m) {size room} (space : frame.room .argument = some room) (inside : size ≤ room)
    (small : size < 2^(if wide then 64 else 32)) {e : Work} (here : e.locals.lookup 0 = some ⟨.argument, 0⟩) (none_ : e.fields = []) :
    Traces m frame [.localGet 0, .const false 0, .const wide size, .fill] e {e with stores := ⟨⟨.argument, 0⟩, size, .empty⟩ :: e.stores} := by
  refine .cons (e' := {e with stack := ⟨.argument, 0⟩ :: e.stack}) (by simp [Work.step, here]) ?_
  refine .cons (step_const (by simp) (by simp)) (.cons (step_const (fun h => w ▸ h) small) (.cons ?_ .nil))
  have fits : frame.fits ⟨.argument, 0⟩ size = true := by simp [Frame.fits, space, inside]
  simp only [Work.step, none_, fits, and_self, ite_true]

/-! ## Stored addresses -/

/-- What a computed address is, from the values of globals. -/
def Computed.value (look : Nat → Option Address) : Computed → Option Address
  | .absolute n => some ⟨.fixed, n⟩
  | .plus g n | .given g n => (look g).map fun a => ⟨a.base, a.offset+n⟩

/-- Its numbers fit in an address, and so does the sum. -/
def Computed.Fits (wide : Bool) (look : Nat → Option Address) (c : Computed) (v : Address) : Prop :=
  c.value look = some v ∧ v.offset < 2^(if wide then 64 else 32)

theorem runs_computed {wide} (w : wide = wideMemory m) {c : Computed} {v} {e : Work} (fits : c.Fits wide (e.global? m frame) v) :
    Traces m frame (c.ops wide) e {e with stack := v :: e.stack} := by
  obtain ⟨is, small⟩ := fits
  have sum : ∀ {g n}, (e.global? m frame g).map (fun a : Address => ⟨a.base, a.offset+n⟩) = some v →
      Traces m frame [.globalGet g, .const wide n, .add wide] e {e with stack := v :: e.stack} := by
    intro g n is
    cases known : e.global? m frame g with
    | none => simp [known] at is
    | some a =>
      simp only [known, Option.map_some, Option.some.injEq] at is
      subst is
      simp only at small
      exact .cons (step_global known) (.cons (step_const (fun h => w ▸ h) (by omega)) (.cons (step_add w small) .nil))
  cases c with
  | absolute n =>
    simp only [Computed.value, Option.some.injEq] at is
    subst is
    exact .cons (step_const (fun h => w ▸ h) small) .nil
  | plus g n => exact sum is
  | given g n =>
    simp only [Computed.ops]
    split
    · rename_i zero
      subst zero
      cases known : e.global? m frame g with
      | none => simp [Computed.value, known] at is
      | some a =>
        simp only [Computed.value, known, Option.map_some, Option.some.injEq, Nat.add_zero] at is
        subst is
        exact .cons (step_global known) .nil
    · exact sum is

/-- Where a stored address goes, and what it is. -/
def fieldsOf (look : Nat → Option Address) (stores : List (Nat × Computed)) : List (Address × Address) :=
  stores.filterMap fun (offset, c) => (c.value look).map fun v => (⟨.argument, offset⟩, v)

/-- Storing addresses in the block, each apart from the others. -/
theorem runs_stores {wide} (w : wide = wideMemory m) {g room} (space : frame.room .argument = some room) :
    ∀ {stores : List (Nat × Computed)} {e : Work}, e.global? m frame g = some ⟨.argument, 0⟩ →
    (∀ s ∈ stores, s.1+addressSize m ≤ room ∧ s.1 < 2^(if wide then 64 else 32) ∧ ∃ v, s.2.Fits wide (e.global? m frame) v) →
    (∀ s ∈ stores, ∀ f ∈ e.fields, f.1.base = .argument ∧ (f.1.offset+addressSize m ≤ s.1 ∨ s.1+addressSize m ≤ f.1.offset)) →
    stores.Pairwise (fun s t => s.1+addressSize m ≤ t.1 ∨ t.1+addressSize m ≤ s.1) →
    Traces m frame (storeOps wide (some g) stores) e {e with fields := (fieldsOf (e.global? m frame) stores).reverse ++ e.fields}
  | [], e, _, _, _, _ => .nil
  | s::rest, e, base, ok, apart, pairs => by
    obtain ⟨offset, c⟩ := s
    obtain ⟨inside, small, v, fits⟩ := ok _ List.mem_cons_self
    have away := apart _ List.mem_cons_self
    obtain ⟨first, pairs⟩ := List.pairwise_cons.mp pairs
    simp only at inside small away first
    have stored : Traces m frame (storeOps wide (some g) [(offset, c)]) e {e with fields := (⟨.argument, offset⟩, v) :: e.fields} := by
      simp only [storeOps, List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.map_some, Option.getD_some, List.cons_append, List.nil_append]
      refine .cons (step_const (fun h => w ▸ h) small) (.cons (step_global (e := {e with stack := ⟨.fixed, offset⟩ :: e.stack}) base) (.cons
        (step_add' (e := e) w (a := ⟨.argument, 0⟩) (stack := e.stack) (by simp) (by simpa using small)) ?_))
      refine (runs_computed w (e := {e with stack := ⟨.argument, offset+0⟩ :: e.stack}) fits).append (.cons ?_ .nil)
      have room_ : frame.fits ⟨.argument, offset⟩ (addressSize m) = true := by simp [Frame.fits, space, inside]
      have all : e.fields.all (fun f => decide (f.1.base = .argument ∧
          (f.1.offset+addressSize m ≤ offset ∨ offset+addressSize m ≤ f.1.offset))) = true := by simpa using away
      simp only [Work.step, Nat.add_zero, w, room_, all, and_self, ite_true]
    have same : fieldsOf (e.global? m frame) ((offset, c)::rest) = (⟨.argument, offset⟩, v) :: fieldsOf (e.global? m frame) rest := by
      simp [fieldsOf, fits.1]
    have split : storeOps wide (some g) ((offset, c)::rest) = storeOps wide (some g) [(offset, c)]++storeOps wide (some g) rest := by
      simp [storeOps]
    rw [split, same, List.reverse_cons, List.append_assoc]
    refine stored.append (runs_stores w space (stores := rest) (e := {e with fields := (⟨.argument, offset⟩, v) :: e.fields}) base
      (fun s m => ok s (List.mem_cons_of_mem _ m)) ?_ pairs)
    intro s m f mf
    rcases List.mem_cons.mp mf with rfl | mf
    · exact ⟨rfl, first s m⟩
    · exact apart s (List.mem_cons_of_mem _ m) f mf

/-! ## The whole function -/

/-- The globals that the function sets, last first. -/
def Block.sets (b : Block) : List (Nat × Address) :=
  if b.size = 0 then [] else (b.pointers.map fun p => (p.1, ⟨.argument, p.2⟩)).reverse ++ [(b.global, ⟨.argument, 0⟩)]

/-- What it stores before any address, last first. -/
def Block.contents (m : Module) (b : Block) (pieces : List Chunk) : List Store :=
  if b.size = 0 then [] else (b.copies m pieces).reverse ++ if b.covered pieces then [] else [⟨⟨.argument, 0⟩, b.size, .empty⟩]

/-- The numbers of a block are good for a module. -/
structure Block.Good (m : Module) (frame : Frame) (wide : Bool) (drops : List Nat) (b : Block) (pieces : List Chunk) : Prop where
  width : wide = wideMemory m
  room : frame.room .argument = some b.size
  small : b.size < 2^(if wide then 64 else 32)
  pointers : ∀ p ∈ b.pointers, p.1 ≠ b.global ∧ p.2 < 2^(if wide then 64 else 32)
  copied : ∀ p ∈ pieces, b.Copied m wide b.size drops p
  stores : ∀ s ∈ b.stores, s.1+addressSize m ≤ b.size ∧ s.1 < 2^(if wide then 64 else 32) ∧
    ∃ v, s.2.Fits wide (Work.global? {sets := b.sets} m frame) v
  apart : b.stores.Pairwise (fun s t => s.1+addressSize m ≤ t.1 ∨ t.1+addressSize m ≤ s.1)

theorem Block.base_set {b : Block} {wide : Bool} (some_ : b.size ≠ 0) (other : ∀ p ∈ b.pointers, p.1 ≠ b.global ∧ p.2 < 2^(if wide then 64 else 32)) :
    b.sets.lookup b.global = some ⟨.argument, 0⟩ := by
  have : ∀ (l : List (Nat × Address)), (∀ p ∈ l, p.1 ≠ b.global) → (l++[(b.global, (⟨.argument, 0⟩ : Address))]).lookup b.global = some ⟨.argument, 0⟩ := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro h
      rw [List.cons_append, List.lookup_cons, show (b.global == p.1) = false by simpa using fun k => h p List.mem_cons_self k.symm]
      exact ih fun q m => h q (List.mem_cons_of_mem _ m)
  unfold Block.sets
  rw [ite_eq_right some_]
  refine this _ fun p m => ?_
  obtain ⟨q, mq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
  exact (other q mq).1

/-- What the function does with the address of a new block. -/
theorem Block.Good.runs {wide drops} {b : Block} {pieces : List Chunk} (good : b.Good m frame wide drops pieces) :
    Work.run m frame (b.threadOps wide pieces) {locals := [(0, ⟨.argument, 0⟩)], drops := drops} =
      some ⟨[], [(0, ⟨.argument, 0⟩)], b.contents m pieces, (fieldsOf (Work.global? {sets := b.sets} m frame) b.stores).reverse, b.sets, drops⟩ := by
  refine Traces.run (Traces.append (e' := {locals := [(0, ⟨.argument, 0⟩)], drops := drops, sets := b.sets, stores := b.contents m pieces}) ?_ ?_) rfl
  · unfold Block.sets Block.contents
    split
    · exact .nil
    · let first : Work := {locals := [(0, ⟨.argument, 0⟩)], drops := drops}
      let based : Work := {first with sets := [(b.global, ⟨.argument, 0⟩)]}
      let named : Work := {first with sets := (b.pointers.map fun p => (p.1, ⟨.argument, p.2⟩)).reverse ++ [(b.global, ⟨.argument, 0⟩)]}
      let cleared : Work := {named with stores := if b.covered pieces then [] else [⟨⟨.argument, 0⟩, b.size, .empty⟩]}
      have h1 : Traces m frame [.localGet 0, .globalSet b.global] first based :=
        .cons (e' := {first with stack := [⟨.argument, 0⟩]}) rfl (.cons rfl .nil)
      have h2 : Traces m frame (b.pointerOps wide) based named := by
        have := runs_pointers (m := m) (frame := frame) good.width b ⟨.argument, 0⟩ (e := based) (by simp [Work.global?, based])
          fun p m => ⟨(good.pointers p m).1, by simpa using (good.pointers p m).2⟩
        simpa using this
      have h3 : Traces m frame (if b.covered pieces then [] else [.localGet 0, .const false 0, .const wide b.size, .fill]) named cleared := by
        simp only [cleared]
        split
        · exact .nil
        · exact runs_clear good.width good.room (Nat.le_refl _) good.small rfl rfl
      exact ((h1.append h2).append h3).append (runs_templates good.width b good.room (e := cleared) rfl rfl good.copied)
  · by_cases none_ : b.stores = []
    · rw [none_]; exact .nil
    · obtain ⟨s, rest, e⟩ := List.exists_cons_of_ne_nil none_
      have some_ : b.size ≠ 0 := by
        have := (good.stores s (by rw [e]; exact List.mem_cons_self)).1
        have : 0 < addressSize m := by unfold addressSize; split <;> decide
        omega
      have := runs_stores (m := m) (frame := frame) (g := b.global) good.width good.room (stores := b.stores)
        (e := {locals := [(0, ⟨.argument, 0⟩)], drops := drops, sets := b.sets, stores := b.contents m pieces})
        (by simp only [Work.global?, Block.base_set some_ good.pointers]) good.stores (by simp) good.apart
      rw [List.append_nil] at this
      exact this

end

theorem code_of_ops {body : Bytes} {code : List Op} (read : ops? body = some code) : code? body = some code := by
  unfold code?
  split
  · simp [ops?] at read
  · exact read

/-- Code without calls stands for itself. -/
theorem inlined_plain {m : Module} {body : Bytes} {code : List Op} (whole : code? body = some code) (plain : ∀ op ∈ code, ∀ n, op ≠ .call n) :
    inlined? m body = some code := by
  have none_ : ∀ {f : Op → Option Nat}, (∀ op, (∀ n, op ≠ .call n) → f op = none) → code.filterMap f = [] := fun h =>
    List.filterMap_eq_nil_iff.mpr fun op m => h op (plain op m)
  have same : ∀ {f : Op → List Op}, (∀ op, (∀ n, op ≠ .call n) → f op = [op]) → code.flatMap f = code := by
    intro f h
    clear whole none_
    induction code with
    | nil => rfl
    | cons op code ih =>
      rw [List.flatMap_cons, ih fun o m => plain o (List.mem_cons_of_mem _ m), h op (plain op List.mem_cons_self)]
      rfl
  unfold inlined?
  simp only [whole, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [none_ (by intro op h; cases op <;> first | rfl | exact absurd rfl (h _))]
  simp only [List.mapM_nil, Option.pure_def, Option.bind_some, List.map_nil]
  rw [ite_eq_left (Nat.le_trans (List.length_filter_le _ _) (by simp)), same (by intro op h; cases op <;> first | rfl | exact absurd rfl (h _))]

theorem Block.threadOps_plain {wide} {b : Block} {pieces : List Chunk} : ∀ op ∈ b.threadOps wide pieces, ∀ n, op ≠ .call n := by
  have none_ : (b.threadOps wide pieces).all (fun op => !(op matches .call _)) = true := by
    have value : ∀ c : Computed, (c.ops wide).all (fun op => !(op matches .call _)) = true := by
      intro c
      cases c <;> simp only [Computed.ops] <;> (try split) <;> rfl
    have piece : ∀ p, (b.templateOps wide p).all (fun op => !(op matches .call _)) = true := by
      intro p
      unfold Block.templateOps
      split
      · split <;> rfl
      · rfl
    unfold Block.threadOps
    rw [List.all_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · split
      · rfl
      · simp only [List.all_append, Bool.and_eq_true]
        refine ⟨⟨⟨rfl, ?_⟩, ?_⟩, ?_⟩
        · simp [Block.pointerOps, List.all_flatMap]
        · split <;> rfl
        · rw [List.all_flatMap]
          exact List.all_eq_true.mpr fun p _ => piece p
    · unfold storeOps
      rw [List.all_flatMap]
      refine List.all_eq_true.mpr fun s _ => ?_
      simp [List.all_append, value s.2]
  intro op m n e
  subst e
  simpa using List.all_eq_true.mp none_ _ m

/-- Which contents the block gets, compared with the first thread's. -/
def Block.Same (out : Module) (b : Block) (pieces : List Chunk) : Prop :=
  ∀ i < b.size, byteAt out (b.base+i) = (((b.copies out pieces).reverse.map Store.write).findSome? (·.byte? i)).getD 0

/-- If one segment is the whole block, it has every byte. -/
theorem Block.covered_all {m : Module} {frame : Frame} {wide drops} {b : Block} {pieces : List Chunk} (good : b.Good m frame wide drops pieces)
    (c : b.covered pieces = true) : ∃ bytes, b.copies m pieces = [⟨⟨.argument, 0⟩, b.size, bytes⟩] := by
  unfold Block.covered at c
  split at c
  · rename_i p only
    have mine : p ∈ pieces ∧ p.local_ = true := List.mem_filter.mp (by rw [only]; exact List.mem_cons_self)
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨⟨some_, start⟩, size⟩ := c
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨⟨bytes, found, -⟩, -⟩ := good.copied p mine.1 mine.2 s hs
    refine ⟨bytes, ?_⟩
    have : ∀ l : List Chunk, b.copies m l = b.copies m (l.filter (·.local_)) := by
      intro l
      induction l with
      | nil => rfl
      | cons q l ih =>
        unfold Block.copies at ih ⊢
        cases h : q.local_ <;> simp [h, List.filterMap_cons, ih]
    rw [this, only]
    simp [Block.copies, mine.2, hs, found, start, size]
  · cases c

/-- What a new thread's set-up can rely on. -/
def threadFrame (out : Module) (im : Image) : Frame :=
  ⟨(startup out).global? out, fun base => if base = .argument then some im.threadSize else none⟩

/-- What `setup?` finds in the code of `Block.threadOps`. -/
theorem Block.setup_reads {out : Module} {im : Image} {n : Nat} {wide : Bool} {b : Block} {pieces : List Chunk} {boot : Boot} {body}
    (known : boot? out = some boot) (there : functionAt out n = some (⟨[pointerType out], []⟩, body))
    (read : ops? body = some (b.threadOps wide pieces)) (good : b.Good out (threadFrame out im) wide boot.first.drops pieces) :
    setup? out im n = some ⟨[], [(0, ⟨.argument, 0⟩)], b.contents out pieces,
      (fieldsOf (Work.global? {sets := b.sets} out (threadFrame out im)) b.stores).reverse, b.sets, boot.first.drops⟩ := by
  unfold setup?
  simp only [known, there, inlined_plain (code_of_ops read) Block.threadOps_plain, Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ite_false]
  exact good.runs

/-- **A new thread gets its thread-locals.** `threadOps` is right for `__wasm_init_tls` if its numbers are those of the link. -/
theorem Block.setsUp {l : Link} {out : Module} {im : Image} {n : Nat} {wide : Bool} {b : Block} {pieces : List Chunk} {boot : Boot} {body}
    (known : boot? out = some boot) (there : functionAt out n = some (⟨[pointerType out], []⟩, body))
    (read : ops? body = some (b.threadOps wide pieces))
    (good : b.Good out (threadFrame out im) wide boot.first.drops pieces)
    (named : 0 < b.size → im.at (.made "__tls_base") = some b.global) (base : im.threadBase = b.base)
    (stored : ∀ s ∈ b.stores, l.StoredIn im (b.base+s.1)) (same : b.Same out pieces) : l.SetsUp out im n := by
  have size : im.threadSize = b.size := by simpa [threadFrame] using good.room
  refine ⟨_, Block.setup_reads known there read good, ?_, ?_, ?_⟩
  · intro some_
    rw [size] at some_
    exact ⟨_, named some_, Block.base_set (by omega) good.pointers⟩
  · intro f m
    obtain ⟨s, ms, h⟩ := List.mem_filterMap.mp (List.mem_reverse.mp m)
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [base]
    exact stored s ms
  · intro i inside
    rw [size] at inside
    rw [base, same i inside]
    have some_ : ¬ b.size = 0 := by omega
    simp only [Work.byte?, Block.contents, some_, ite_false, List.findSome?_append]
    have each : (b.copies out pieces).reverse.findSome? (fun s => if s.start.base = .argument then s.write.byte? i else none) =
        ((b.copies out pieces).reverse.map Store.write).findSome? (·.byte? i) := by
      have here : ∀ s ∈ (b.copies out pieces).reverse, s.start.base = .argument := by
        intro s m
        obtain ⟨p, -, h⟩ := List.mem_filterMap.mp (List.mem_reverse.mp m)
        split at h
        · obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
          rfl
        · cases h
      generalize (b.copies out pieces).reverse = stores at here
      induction stores with
      | nil => rfl
      | cons s l ih =>
        rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, ite_eq_left (here s List.mem_cons_self),
          ih fun t m => here t (List.mem_cons_of_mem _ m)]
    rw [each]
    cases found : ((b.copies out pieces).reverse.map Store.write).findSome? (·.byte? i) with
    | some x => rfl
    | none =>
      split
      · rename_i c
        obtain ⟨bytes, only⟩ := Block.covered_all good c
        simp [only, Store.write, Write.byte?, inside] at found
      · simp [Store.write, Write.byte?, inside]

end WasmLink.Meaning
