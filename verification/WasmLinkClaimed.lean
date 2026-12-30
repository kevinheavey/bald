import WasmLinkRecordsProofs

/-! When a field has a claim (`Link.claim`). `Code` and `Data` owe one for each field of what stays. Here are the conditions, one for each
way in which a field can have none. In Bald, different steps refuse links that don't meet them. See clanker-docs/wasm-link-claim.md. -/
namespace WasmLink.Meaning
open CoreLink

/-- The kinds of symbol that a field can name. -/
def Role.takes : Role → SymbolKind → Bool
  | .func, .func | .table, .table | .tag, .tag | .slot, .func | .slotFromBase, .func => true
  | .global, .global | .global, .func | .global, .data => true
  | .address, .data | .fromBase, .data | .fromThread, .data | .fromHere, .data => true
  | _, _ => false

/-- The field holds an offset, from a base or from its own place. -/
def Role.near : Role → Bool
  | .fromBase | .fromThread | .fromHere | .slotFromBase => true
  | _ => false

/-- The field holds a whole address or table entry. -/
def Role.far : Role → Bool
  | .slot | .address => true
  | _ => false

/-- **What a reference in role `role` to symbol `s` needs.** The field is in data if there is `here`. -/
structure Link.Allows (l : Link) (f i : Nat) (role : Role) (here : Option Nat) (s : Symbol) : Prop where
  /-- The file has this symbol, of a kind that fits the relocation's type. That is for the reader. -/
  symbol : l.symbol? (f, i) = some s
  takes : role.takes s.kind = true
  typed : s.kind = .func → (l.declared f i).isSome = true
  /-- The name means something, or is weak. That is what is said of undefined symbols. -/
  means : ∃ x, l.referent f i = .ok x
  /-- A table or a global that code uses is there. -/
  there : s.kind = .global ∨ s.kind = .table → l.referent f i ≠ .ok .null
  /-- A tag has the type that the file expects. -/
  tagged : s.kind = .tag → ∃ t, l.tag f i = .ok t
  /-- A movable module, or an address from a loader, needs a field in data. "Recompile with -fPIC." -/
  stored : role.far = true → here = none → l.options.movable = false ∧
    ∀ t offset, l.address f i false = .ok (.thing t offset) → t.isLoaderAddress = false
  /-- An offset is to something of this module that stays where it is. -/
  reaches : role.near = true → ∀ t offset, l.address f i true = .ok (.thing t offset) → t.isLoaderAddress = false ∧
    (role = .fromHere → l.yields s = false) ∧
    (l.options.shared = true → (role = .fromThread → l.threadLocal t = true) ∧ (role = .fromHere → l.threadLocal t = false))
  /-- In a movable module, no offset is to a fixed address or to null. -/
  fixed : role.near = true → l.options.movable = true → ∀ x, l.address f i true = .ok x → ∃ t offset, x = .thing t offset
  /-- No offset from the base of thread-locals is null. -/
  thread : role = .fromThread → l.address f i true ≠ .ok .null
  place : role = .fromHere → here.isSome = true
  /-- A function whose address is taken has the type that the file expects. A missing weak one may lack it. -/
  untrapped : role.far = true ∨ role.near = true → l.options.movable = true → ∀ near type, l.address f i near ≠ .ok (.trap type)
  global : role = .global → ∀ type, l.address f i false = .ok (.trap type) → Symbol.weak s = true

variable {l : Link} {im : Image} {f i : Nat} {role : Role} {here : Option Nat} {s : Symbol} {fx : Fixup}

private theorem req {b : Bool} {m : String} (h : b = true) : (require b m : Result Unit) = .ok () := by simp [require, h]

private theorem the {α : Type} {o : Option α} {m : String} {a : α} (h : o = some a) : must o m = .ok a := by rw [h]; rfl

private theorem bind_ok_left {α β : Type} (a : α) (g : α → Result β) : (Except.ok a >>= g) = g a := rfl

/-- A call goes to something if its symbol has a type. -/
theorem Link.callee_exists (h : l.Allows f i role here s) (kind : s.kind = .func) :
    ∃ x, l.callee f i = .ok x ∧ ((∃ t offset, x = .thing t offset) ∨ ∃ type, x = .trap type) := by
  obtain ⟨type, ht⟩ := Option.isSome_iff_exists.mp (h.typed kind)
  obtain ⟨x, hx⟩ := h.means
  unfold Link.callee
  simp only [ht, hx, must, bind, Except.bind]
  cases x with
  | thing t offset =>
    dsimp only
    split
    · exact ⟨_, rfl, .inl ⟨_, _, rfl⟩⟩
    · exact ⟨_, rfl, .inr ⟨_, rfl⟩⟩
  | _ => exact ⟨_, rfl, .inr ⟨_, rfl⟩⟩

/-- Functions and data have an address, if only null. -/
theorem Link.address_exists (h : l.Allows f i role here s) (kind : s.kind = .func ∨ s.kind = .data) (near : Bool) : ∃ x, l.address f i near = .ok x := by
  obtain ⟨x, hx⟩ := h.means
  unfold Link.address
  simp only [h.symbol, must, bind, Except.bind]
  split
  · exact ⟨_, rfl⟩
  rcases kind with kind | kind
  · obtain ⟨y, hy, _⟩ := Link.callee_exists h kind
    simp only [kind, ite_true, hx, hy]
    cases x with
    | thing t offset =>
      cases t <;> (try cases y) <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  · have : s.kind ≠ .func := by rw [kind]; decide
    simp only [kind, hx, require]
    exact ⟨_, rfl⟩

/-- A reference to a table or global by its number. -/
theorem Link.named_exists (h : l.Allows f i role here s) (kind : s.kind = .global ∨ s.kind = .table) :
    ∃ c, Link.claim.named l f i s.kind = .ok c := by
  obtain ⟨x, hx⟩ := h.means
  have usual := referent_usual h.symbol hx
  have there := h.there kind
  unfold Link.claim.named
  rw [the h.symbol, bind_ok_left, req (by simp), bind_ok_left, hx, bind_ok_left]
  cases x with
  | thing t offset => exact ⟨_, rfl⟩
  | number a => have := usual.1 a rfl; rcases kind with k | k <;> rw [k] at this <;> cases this
  | trap type => exact absurd rfl (usual.2 type)
  | null => exact absurd hx there

/-- An address, or an offset to one. -/
theorem Link.pointer_exists (h : l.Allows f i role here s) (kind : s.kind = .func ∨ s.kind = .data) (base : Nat)
    (near : Bool) (which : if near then role.near = true else role.far = true)
    (zero : near = true → s.kind = .data → l.address f i true = .ok .null → role = .fromHere ∨ base = 0) :
    ∃ c, Link.claim.pointer l im f here fx role i s.kind base near = .ok c := by
  obtain ⟨x, hx⟩ := Link.address_exists h kind near
  unfold Link.claim.pointer
  rw [the h.symbol, bind_ok_left, req (by simp), bind_ok_left, hx, bind_ok_left]
  cases near with
  | false =>
    have far : role.far = true := which
    have notNear : role ≠ .fromThread ∧ role ≠ .fromHere := by constructor <;> (rintro rfl; cases far)
    cases x with
    | thing t offset =>
      simp only [Bool.false_eq_true, ite_false]
      split
      · next stored =>
        cases there : here with
        | none =>
          obtain ⟨m, no⟩ := h.stored far there
          rw [m, no t offset hx] at stored
          cases stored
        | some a => exact ⟨_, rfl⟩
      split
      · exact ⟨_, rfl⟩
      rw [req (by simp [notNear.1]), bind_ok_left, req (by simp [notNear.2]), bind_ok_left]
      exact ⟨_, rfl⟩
    | number a => exact ⟨_, rfl⟩
    | trap type =>
      have : l.options.movable = false := by
        cases m : l.options.movable with
        | false => rfl
        | true => exact absurd hx (h.untrapped (.inl far) m false type)
      dsimp only
      rw [req (by simp [this]), bind_ok_left]; exact ⟨_, rfl⟩
    | null => exact ⟨_, rfl⟩
  | true =>
    have close : role.near = true := which
    have still : (∀ t offset, x ≠ .thing t offset) → l.options.movable = false := by
      intro no
      cases m : l.options.movable with
      | false => rfl
      | true => obtain ⟨t, offset, e⟩ := h.fixed close m x hx; exact absurd e (no t offset)
    cases x with
    | thing t offset =>
      obtain ⟨no, stays, own⟩ := h.reaches close t offset hx
      simp only [ite_true]
      rw [req (by
        by_cases r : role = .fromHere
        · simp [no, stays r]
        · simp [no, r]), bind_ok_left]
      split
      · exact ⟨_, rfl⟩
      next threads =>
      obtain ⟨a, b⟩ := own (by simpa using threads)
      rw [req (by
        by_cases r : role = .fromThread
        · simp [a r]
        · simp [r]), bind_ok_left, req (by
        by_cases r : role = .fromHere
        · simp [b r]
        · simp [r]), bind_ok_left]
      exact ⟨_, rfl⟩
    | number a =>
      have m := still nofun
      dsimp only
      rw [req (by simp [m]), bind_ok_left]; exact ⟨_, rfl⟩
    | trap type =>
      have m := still nofun
      dsimp only
      rw [req (by simp [m]), bind_ok_left]; exact ⟨_, rfl⟩
    | null =>
      have m := still nofun
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [req (by simp [m]), bind_ok_left]
      split
      · exact ⟨_, rfl⟩
      next other =>
      have thread : role ≠ .fromThread := fun r => h.thread r hx
      rw [req (by
        rcases kind with k | k
        · simp [k]
        · simp [(zero rfl k hx).resolve_left other, thread]), bind_ok_left]
      exact ⟨_, rfl⟩

/-- **The claim of a field that names a symbol exists** if the reference is one that a link allows. -/
theorem Link.claim_exists {format : Format} (known : field? fx.kind = some (format, role)) (target : fx.target = .symbol i)
    (h : l.Allows f i role here s) : ∃ c, l.claim im f here fx = .ok c := by
  have takes := h.takes
  unfold Link.claim
  rw [the known, bind_ok_left]
  simp only [target]
  have data : ∀ base, role.near = true → s.kind = .data → (role = .fromHere ∨ role = .fromThread ∨ base = 0) →
      ∃ c, Link.claim.pointer l im f here fx role i .data base true = .ok c := by
    intro base near k b
    have := Link.pointer_exists (im := im) (fx := fx) h (.inr k) base true near fun _ _ null => by
      rcases b with b | b | b
      · exact .inl b
      · exact absurd null (h.thread b)
      · exact .inr b
    rwa [k] at this
  cases role with
  | type => cases k : s.kind <;> rw [k] at takes <;> cases takes
  | func =>
    have k : s.kind = .func := by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes
    obtain ⟨x, hx, thing | trap⟩ := Link.callee_exists h k
    · obtain ⟨t, offset, rfl⟩ := thing
      simp only [hx]; exact ⟨_, rfl⟩
    · obtain ⟨type, rfl⟩ := trap
      simp only [hx]; exact ⟨_, rfl⟩
  | global =>
    simp only [the h.symbol, bind_ok_left]
    split
    · next k => exact k ▸ Link.named_exists h (.inl k)
    next k =>
    have kind : s.kind = .func ∨ s.kind = .data := by
      cases e : s.kind <;> rw [e] at takes k <;> first | exact .inl rfl | exact .inr rfl | exact absurd rfl k | cases takes
    obtain ⟨x, hx⟩ := Link.address_exists h kind false
    rw [hx, bind_ok_left]
    cases x with
    | trap type => dsimp only; rw [req (h.global rfl type hx), bind_ok_left]; exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  | table =>
    have k : s.kind = .table := by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes
    exact k ▸ Link.named_exists h (.inr k)
  | tag =>
    have k : s.kind = .tag := by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes
    obtain ⟨t, ht⟩ := h.tagged k
    simp only [ht]; exact ⟨_, rfl⟩
  | slot =>
    have k : s.kind = .func := by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes
    exact k ▸ Link.pointer_exists h (.inl k) 0 false rfl nofun
  | slotFromBase =>
    have k : s.kind = .func := by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes
    exact k ▸ Link.pointer_exists h (.inl k) im.tableBase true rfl fun _ d => by rw [k] at d; cases d
  | address =>
    have k : s.kind = .data := by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes
    exact k ▸ Link.pointer_exists h (.inr k) 0 false rfl nofun
  | fromBase =>
    have k : s.kind = .data := by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes
    exact data 0 rfl k (.inr (.inr rfl))
  | fromThread =>
    have k : s.kind = .data := by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes
    exact data im.threadBase rfl k (.inr (.inl rfl))
  | fromHere =>
    have k : s.kind = .data := by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes
    obtain ⟨a, there⟩ := Option.isSome_iff_exists.mp (h.place rfl)
    simp only [the there, bind_ok_left]
    exact data (a+fx.offset) rfl k (.inl rfl)

#print axioms Link.claim_exists

end WasmLink.Meaning
