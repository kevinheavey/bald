import WasmLinkRecordsProofs
import WasmLinkPut
import WasmLinkWritten
import WasmLinkCustoms

/-! What Bald fills into the fields of custom sections, in plain terms. See clanker-docs/wasm-link-claim.md.

A custom section can mention functions and data that are not in the module. `Mentions` has the tables that only such sections need, besides
`Records`. `Records.mention` is the number that `Patcher::mention` makes of them; verification/aeneas/WasmPatchMention.lean proves that it
does. `Records.Tells` says what each table has to mean for a `Link` and its numbers, and `mention_right` that the field then
holds what the claim asks for (`Joined`). -/
namespace WasmLink.Meaning
open CoreLink

/-- What the patcher looks up for custom sections. Rows are as in `Records`. -/
structure Mentions where
  /-- Where a function's body is in the code section, plus an addend. -/
  body : Row → Int → Option Nat
  /-- Where another custom section of a file is, by a field for the symbol of the section, plus its addend. -/
  part : Nat → Fixup → Option Nat
  /-- The number of a definition that is in the module though no code or data uses it. -/
  emitted : Row → Option Nat
  /-- The number of a global of the linker's own. -/
  named : Row → Option Nat
  /-- A thread-local variable that a file defines. -/
  threadLocal : Row → Bool
  /-- Whether mentions of these count from the start of their block. -/
  block : Bool

/-- The types of fields that a compiler can put in a custom section outside of debug information: plain numbers. -/
def mentionKinds : List Nat := [2, 5, 8, 9, 13, 16, 19, 22, 26]

namespace Records

def seen (r : Records) (m : Mentions) (t : Row) : Option Nat := (r.value t).or (m.emitted t)

/-- What a field gets for a symbol with number `n`. -/
def mentioned (r : Records) (m : Mentions) (t : Row) (kind n : Nat) (addend : Int) : Int :=
  if kind ∈ [2, 19] then if r.stub n then 0 else ((r.slot t n).getD 0 : Nat)
  else if kind ∈ [5, 16] then
    (if (r.symbol t).missing then (n : Int) else n+addend)-(if m.block && m.threadLocal t then r.tlsBase else 0 : Nat)
  else if kind = 13 then ((r.got t).getD n : Nat)
  else n

/-- The number that a field of file `o` gets. It is `gone` for what is not in the module. -/
def mention (r : Records) (m : Mentions) (o : Nat) (fx : Fixup) (gone : Int) : Option Int :=
  match fx.target with
  | .type n => (r.type o n).map Int.ofNat
  | .symbol i =>
    let t := r.resolve (o, i)
    if fx.kind ∈ [8, 22] then some (((m.body t fx.addend).map Int.ofNat).getD gone)
    else if fx.kind = 9 then some (((m.part o fx).map Int.ofNat).getD gone)
    else match r.seen m t with
      | none => some (((m.named t).map Int.ofNat).getD gone)
      | some n => some (r.mentioned m t fx.kind n fx.addend)

/-- Where the body of a function starts that symbol `i` of file `f` means, if the module has it. -/
def bodyAt (p : Positions) (l : Link) (im : Image) (f i : Nat) : Option Nat :=
  match l.referent f i with
  | .ok (.thing t _) => (im.at t).bind fun n => if n < p.imported then none else p.bodies[n-p.imported]?
  | _ => none

/-- Sums in the tables are those of 64 bits. -/
def Sum (v : Option Nat) (start : Option Nat) (addend : Int) : Prop :=
  v.map (fun v : Nat => (v : Int) % 2^64) = start.map fun a : Nat => ((a : Int)+addend) % 2^64

/-- **What the tables have to mean** for the custom sections of a link. `fields` has the fields of the sections that stay, by file. -/
structure Tells (r : Records) (m : Mentions) (p : Positions) (l : Link) (out : Module) (im : Image) (fields : Nat → Fixup → Prop) : Prop where
  tlsBase : r.tlsBase = im.threadBase
  kinds : ∀ f fx, fields f fx → fx.kind ∈ mentionKinds
  /-- A field for a global names one, and not a function or a variable whose address a global holds. -/
  globals : ∀ f fx i s, fields f fx → fx.kind = 13 → fx.target = .symbol i → l.symbol? (f, i) = some s → s.kind = .global
  parts : ∀ f fx i s c, fields f fx → fx.target = .symbol i → l.symbol? (f, i) = some s → s.kind = .section_ → s.definition = .custom c →
    Sum (m.part (r.object f) fx) p.parts[(f, c)]? fx.addend
  bodies : ∀ f fx i s, fields f fx → fx.target = .symbol i → l.symbol? (f, i) = some s → s.kind = .func →
    Sum (m.body (r.at_ f i) fx.addend) (bodyAt p l im f i) fx.addend
  /-- A function or global of the module has its number, and a function its entry in the table if it has one. -/
  numbers : ∀ f fx i s t offset n, fields f fx → fx.target = .symbol i → l.symbol? (f, i) = some s → s.kind ≠ .section_ → s.kind ≠ .data →
    l.referent f i = .ok (.thing t offset) → im.at t = some n →
    n < 2^32 ∧ (r.seen m (r.at_ f i) = some n ∨ r.seen m (r.at_ f i) = none ∧ s.kind = .global ∧ m.named (r.at_ f i) = some n) ∧
      (s.kind = .global → r.got (r.at_ f i) = none) ∧
      (s.kind = .func → r.stub n = false ∧ (r.slot (r.at_ f i) n).getD 0 = (im.at (.slot t)).getD 0)
  data : ∀ f fx i s t offset n, fields f fx → fx.target = .symbol i → l.symbol? (f, i) = some s → s.kind = .data →
    l.referent f i = .ok (.thing t offset) → im.at t = some n →
    if t.isLoaderAddress then r.seen m (r.at_ f i) = some 0 ∧ (r.symbol (r.at_ f i)).missing = true ∧ m.threadLocal (r.at_ f i) = false
    else r.seen m (r.at_ f i) = some (n+offset) ∧ (r.symbol (r.at_ f i)).missing = false ∧
      m.threadLocal (r.at_ f i) = t.isThreadLocal s ∧
      (m.threadLocal (r.at_ f i) = true → m.block = (l.options.shared || !l.options.movable))
  absolute : ∀ f fx i s a, fields f fx → fx.target = .symbol i → l.symbol? (f, i) = some s → l.referent f i = .ok (.number a) →
    r.seen m (r.at_ f i) = some a ∧ (r.symbol (r.at_ f i)).missing = false ∧ m.threadLocal (r.at_ f i) = false
  /-- What the module does not have has no number, unless it has a function that traps in its place. -/
  gone : ∀ f fx i s, fields f fx → fx.target = .symbol i → l.symbol? (f, i) = some s → s.kind ≠ .section_ →
    (∀ a, l.referent f i ≠ .ok (.number a)) → (∀ t offset, l.referent f i = .ok (.thing t offset) → im.at t = none) →
    r.seen m (r.at_ f i) = none ∧ m.named (r.at_ f i) = none ∨
      s.kind = .func ∧ ∃ type n, l.callee f i = .ok (.trap type) ∧ r.seen m (r.at_ f i) = some n ∧ r.stub n = true ∧ n < 2^32 ∧ Traps out n type

/-- Equal numbers for the field give equal bytes. -/
theorem _root_.WasmLink.Request.check_of {q : Request} {rl : Rule} {v n : Int} (settled : q.settle = .ok (rl, v))
    (same : n % (2^rl.field.bits : Nat) = v % (2^rl.field.bits : Nat)) : q.check (rl.field.encode n) = true := by
  have number : rl.field.number n = rl.field.number v := by
    unfold Field.number wrap
    rw [same]
  unfold Request.check
  rw [settled]
  simp only [read_encode, number, decide_true]

private theorem reduce {b : Nat} {x y : Int} (small : b = 32 ∨ b = 64) (h : x % 2^64 = y % 2^64) : x % (2^b : Nat) = y % (2^b : Nat) := by
  rcases small with rfl | rfl <;> omega

private theorem bits_or (f : Field) : f.bits = 32 ∨ f.bits = 64 := by
  unfold Field.bits
  split <;> simp

/-- The number of a dropped thing. -/
private theorem gone_number {q : Request} {rl v name} (settled : q.settle = .ok (rl, v)) (found : q.found = .dropped) (custom : q.custom = some name) :
    v = tombstone name q.addend := by
  obtain ⟨_, _, h, _⟩ := settle_sound settled
  unfold Request.number at h
  rw [found, custom] at h
  exact (Option.some.inj h).symm

private theorem defined_number {q : Request} {rl v} (settled : q.settle = .ok (rl, v)) (found : q.found = .defined) :
    rule q.kind = some rl ∧ rl.accepts q.target = true ∧ v = (q.value rl).compute q.meaning q.addend ∧ (rl.adds = false → q.addend = 0) := by
  obtain ⟨a, b, h, _⟩ := settle_sound settled
  unfold Request.number at h
  rw [found] at h
  refine ⟨a, b, (Option.some.inj h).symm, fun none_ => ?_⟩
  unfold Request.settle at settled
  rw [a] at settled
  obtain ⟨_, _, settled⟩ := bind_ok.mp settled
  obtain ⟨_, adds, _⟩ := bind_ok.mp settled
  rw [none_] at adds
  simpa using require_ok.mp adds

/-- What each type of field can name. -/
private theorem names {k : Nat} {rl : Rule} {kind : SymbolKind} (mem : k ∈ mentionKinds) (known : rule k = some rl) (accepts : rl.accepts (some kind) = true) :
    (kind = .section_ → k = 9) ∧ (k = 9 → kind = .section_) ∧ (k ∈ [2, 8, 19, 22, 26] → kind = .func) ∧ (k ∈ [5, 16] → kind = .data) := by
  simp only [mentionKinds, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases known <;> cases kind <;> revert accepts <;> decide

private theorem request_kind {p : Positions} {l im f name fx q} (h : Positions.request p l im f name fx = .ok q) : q.kind = fx.kind := by
  unfold Positions.request at h
  split at h
  case h_2 => cases h
  obtain ⟨s, _, h⟩ := bind_ok.mp h
  dsimp only at h
  repeat' split at h
  all_goals cases h <;> rfl

/-- Another request for the same symbol, for a thing that the module has. -/
private theorem settle_of {q q' : Request} {rl v v'} (settled : q.settle = .ok (rl, v)) (kind : q'.kind = q.kind) (target : q'.target = q.target)
    (addend : q'.addend = q.addend) (found : q'.found = .defined) (plain : rl.value ≠ .threadOffset)
    (number : (q'.value rl).compute q'.meaning q'.addend = v') (fits : q'.fits rl v' = true) : q'.settle = .ok (rl, v') := by
  unfold Request.settle at settled ⊢
  rw [kind, target, addend]
  obtain ⟨known, accepts, _⟩ := settle_sound (q := q) (by unfold Request.settle; exact settled)
  rw [known] at settled ⊢
  obtain ⟨_, one, settled⟩ := bind_ok.mp settled
  obtain ⟨_, two, settled⟩ := bind_ok.mp settled
  dsimp only
  rw [one, two]
  have three : (rl.value != .threadOffset || q'.found != .defined || q'.threadLocal) = true := by simp [plain]
  have four : q'.number rl = some v' := by
    unfold Request.number
    rw [found, ← number]
  simp only [three, four, fits, bind, Except.bind, require, ite_true]
  rfl

private theorem sum_none {v : Option Nat} {addend : Int} (h : Sum v none addend) : v = none := by
  cases v with
  | none => rfl
  | some => cases h

private theorem sum_some {v : Option Nat} {a : Nat} {addend : Int} (h : Sum v (some a) addend) :
    ∃ w, v = some w ∧ (w : Int) % 2^64 = ((a : Int)+addend) % 2^64 := by
  cases v with
  | none => cases h
  | some w => exact ⟨w, rfl, Option.some.inj h⟩

private theorem only_data {k : Nat} (mem : k ∈ mentionKinds) (k9 : k ≠ 9) (func : k ∉ [2, 8, 19, 22, 26]) (global : k ≠ 13) : k ∈ [5, 16] := by
  simp only [mentionKinds, List.mem_cons, List.not_mem_nil, or_false] at *
  omega

private theorem data_run {r : Records} {m : Mentions} {t : Row} {k : Nat} (sort : k ∈ [5, 16]) {b s g : Option Int} {n : Nat} {A : Int}
    (seen : r.seen m t = some n) (present : (r.symbol t).missing = false) :
    (if k ∈ [8, 22] then b else if k = 9 then s else match r.seen m t with
      | none => g
      | some n => some (r.mentioned m t k n A)) = some (n+A-(if m.block && m.threadLocal t then r.tlsBase else 0 : Nat)) := by
  have : k ∉ [8, 22] ∧ k ≠ 9 ∧ k ∉ [2, 19] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    omega
  rw [ite_eq_right this.1, ite_eq_right this.2.1, seen]
  simp only [mentioned, ite_eq_right this.2.2, ite_eq_left sort, present, Bool.false_eq_true, ite_false]

/-- **A mention holds what the claim asks for,** if the number that the claim asks for fits its field. -/
theorem Tells.right {r : Records} {m : Mentions} {p : Positions} {l : Link} {out : Module} {im : Image} {fields} (tells : r.Tells m p l out im fields)
    {f : Nat} {name : String} {fx : Fixup} (field : fields f fx) {q : Request} (request : p.request l im f name fx = .ok q) {rl : Rule} {v : Int}
    (settled : q.settle = .ok (rl, v)) {n : Int} (run : r.mention m (r.object f) fx (tombstone name fx.addend) = some n) :
    q.check (rl.field.encode n) = true ∨ l.StandsIn out f fx q (rl.field.encode n) := by
  have kinds := tells.kinds f fx field
  unfold Positions.request at request
  split at request
  case h_2 => cases request
  rename_i i target
  obtain ⟨s, hs, request⟩ := bind_ok.mp request
  have sym := must_ok hs
  dsimp only at request
  unfold mention at run
  rw [target] at run
  dsimp only at run
  have near : r.resolve (r.object f, i) = r.at_ f i := rfl
  rw [near] at run
  -- A dropped thing leaves the same number behind in both.
  have dropped : ∀ {q : Request}, q.settle = .ok (rl, v) → q.found = .dropped → q.custom = some name → q.addend = fx.addend →
      n = tombstone name fx.addend → q.check (rl.field.encode n) = true := by
    intro q settled a b c e
    refine Request.check_of settled ?_
    rw [gone_number settled a b, c, e]
  split at request
  case isTrue sec =>
    split at request
    case h_2 => cases request
    rename_i c def_
    have k9 : fx.kind = 9 := by
      have : rule fx.kind = some rl ∧ rl.accepts (some s.kind) = true := by
        cases h : p.parts[(f, c)]? <;> rw [h] at request <;> cases request
        all_goals
          obtain ⟨a, b, _⟩ := settle_sound settled
          exact ⟨a, b⟩
      exact (names kinds this.1 this.2).1 sec
    rw [ite_eq_right (by rw [k9]; decide), ite_eq_left k9] at run
    have part := tells.parts f fx i s c field target sym sec def_
    cases h : p.parts[(f, c)]? with
    | none =>
      rw [h] at request part
      cases request
      rw [sum_none part] at run
      exact .inl (dropped settled rfl rfl rfl (Option.some.inj run).symm)
    | some start =>
      rw [h] at request part
      cases request
      obtain ⟨w, hw, sum⟩ := sum_some part
      rw [hw] at run
      cases run
      obtain ⟨known, _, hv, _⟩ := defined_number settled rfl
      dsimp only at known
      rw [k9] at known
      cases known
      refine .inl (Request.check_of settled (reduce (.inl rfl) ?_))
      rw [hv]
      exact sum
  case isFalse sec =>
  -- All that follows is about functions, variables and globals.
  have parts : rule fx.kind = some rl ∧ rl.accepts (some s.kind) = true → fx.kind ≠ 9 ∧
      (fx.kind ∈ [2, 8, 19, 22, 26] → s.kind = .func) ∧ (fx.kind ∈ [5, 16] → s.kind = .data) := by
    intro ⟨a, b⟩
    have := names kinds a b
    exact ⟨fun e => sec (this.2.1 e), this.2.2⟩
  -- What is not in the module.
  have missing : q.settle = .ok (rl, v) → q.kind = fx.kind → q.target = some s.kind → q.found = .dropped → q.custom = some name → q.addend = fx.addend →
      (∀ a, l.referent f i ≠ .ok (.number a)) → (∀ t offset, l.referent f i = .ok (.thing t offset) → im.at t = none) →
      q.check (rl.field.encode n) = true ∨ l.StandsIn out f fx q (rl.field.encode n) := by
    intro settled qk qt qf qc qa no nothing
    obtain ⟨known, accepts, _⟩ := settle_sound settled
    rw [qk] at known
    rw [qt] at accepts
    obtain ⟨k9, funcs, datas⟩ := parts ⟨known, accepts⟩
    by_cases k : fx.kind ∈ [8, 22]
    · rw [ite_eq_left k] at run
      have body := tells.bodies f fx i s field target sym (funcs (by simp at k ⊢; omega))
      have : bodyAt p l im f i = none := by
        unfold bodyAt
        split
        · rename_i t o h; rw [nothing t o h]; rfl
        · rfl
      rw [this] at body
      rw [sum_none body] at run
      exact .inl (dropped settled qf qc qa (Option.some.inj run).symm)
    · rw [ite_eq_right k, ite_eq_right k9] at run
      rcases tells.gone f fx i s field target sym sec no nothing with ⟨a, b⟩ | ⟨func, type, w, callee, a, stub, small, traps⟩
      · rw [a] at run
        dsimp only at run
        rw [b] at run
        exact .inl (dropped settled qf qc qa (Option.some.inj run).symm)
      · rw [a] at run
        dsimp only at run
        cases run
        have sort : fx.kind ∈ [2, 19] ∨ fx.kind = 26 := by
          have nd : fx.kind ∉ [5, 16] := fun x => by have := datas x; rw [func] at this; cases this
          have ng : fx.kind ≠ 13 := fun x => by have := tells.globals f fx i s field x target sym; rw [func] at this; cases this
          simp only [mentionKinds, List.mem_cons, List.not_mem_nil, or_false] at kinds k nd ⊢
          omega
        refine .inr ⟨i, type, w, target, callee, ?_, ?_⟩
        · rw [known]
          rcases sort with sort | sort
          · left
            simp only [List.mem_cons, List.not_mem_nil, or_false] at sort
            rcases sort with e | e <;> rw [e] at known <;> cases known <;> rfl
          · right
            rw [sort] at known
            cases known
            exact ⟨rfl, traps⟩
        · refine Request.check_of (v := r.mentioned m (r.at_ f i) fx.kind w fx.addend) ?_ rfl
          rcases sort with sort | sort
          · have zero : r.mentioned m (r.at_ f i) fx.kind w fx.addend = 0 := by simp [mentioned, sort, stub]
            rw [zero]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at sort
            rcases sort with e | e <;> rw [e] at known <;> cases known <;>
              exact settle_of settled rfl rfl rfl rfl (by decide) rfl (by simp [Request.fits, Rule.fits, u32, u64])
          · have same : r.mentioned m (r.at_ f i) fx.kind w fx.addend = w := by simp [mentioned, sort]
            rw [same]
            rw [sort] at known
            cases known
            refine settle_of settled rfl rfl rfl rfl (by decide) rfl ?_
            simp only [Request.fits, Rule.fits, Field.number, wrap, u32, Field.bits]
            simp
            omega
  split at request
  · rename_i a ref
    have data : s.kind = .data := (referent_usual sym ref).1 a rfl
    cases request
    obtain ⟨known, accepts, hv, _⟩ := defined_number settled rfl
    obtain ⟨k9, funcs, _⟩ := parts ⟨known, accepts⟩
    have sort : fx.kind ∈ [5, 16] := only_data kinds k9 (fun x => by have := funcs x; rw [data] at this; cases this)
      (fun x => by have := tells.globals f fx i s field x target sym; rw [data] at this; cases this)
    obtain ⟨seen, present, local_⟩ := tells.absolute f fx i s a field target sym ref
    rw [data_run sort seen present] at run
    cases run
    rw [local_]
    refine .inl (Request.check_of settled ?_)
    rw [hv]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at sort
    rcases sort with e | e <;> rw [e] at known <;> cases known <;> simp [Request.value, Value.compute]
  · rename_i t offset ref
    split at request
    · rename_i none_
      cases request
      exact missing settled rfl rfl rfl rfl rfl (fun a e => by rw [ref] at e; cases e)
        (fun t' o e => by rw [ref] at e; cases e; exact none_)
    rename_i w placed
    split at request
    · rename_i data
      have about := tells.data f fx i s t offset w field target sym data ref placed
      have sort : rule fx.kind = some rl → rl.accepts (some s.kind) = true → fx.kind ∈ [5, 16] := fun known accepts => by
        obtain ⟨k9, funcs, _⟩ := parts ⟨known, accepts⟩
        exact only_data kinds k9 (fun x => by have := funcs x; rw [data] at this; cases this)
          (fun x => by have := tells.globals f fx i s field x target sym; rw [data] at this; cases this)
      split at request
      · rename_i loader
        rw [ite_eq_left loader] at about
        obtain ⟨seen, absent, local_⟩ := about
        cases request
        obtain ⟨known, accepts, hv, _⟩ := defined_number settled rfl
        have sort := sort known accepts
        have ne : fx.kind ∉ [8, 22] ∧ fx.kind ≠ 9 ∧ fx.kind ∉ [2, 19] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at sort ⊢
          omega
        rw [ite_eq_right ne.1, ite_eq_right ne.2.1, seen] at run
        simp only [mentioned, ite_eq_right ne.2.2, ite_eq_left sort, absent, local_, Bool.and_false] at run
        cases run
        refine .inl (Request.check_of settled ?_)
        rw [hv]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at sort
        rcases sort with e | e <;> rw [e] at known <;> cases known <;> simp [Request.value, Value.compute]
      · rename_i loader
        rw [ite_eq_right loader] at about
        obtain ⟨seen, present, local_, block⟩ := about
        cases request
        obtain ⟨known, accepts, hv, _⟩ := defined_number settled rfl
        have sort := sort known accepts
        rw [data_run sort seen present] at run
        cases run
        refine .inl (Request.check_of settled ?_)
        rw [hv]
        rw [local_] at block ⊢
        generalize t.isThreadLocal s = own at block ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at sort
        cases own with
        | false => rcases sort with e | e <;> rw [e] at known <;> cases known <;> simp [Request.value, Value.compute]
        | true =>
          rw [block rfl, tells.tlsBase]
          cases l.options.shared <;> cases l.options.movable <;>
            rcases sort with e | e <;> rw [e] at known <;> cases known <;> simp [Request.value, Value.compute]
    rename_i nd
    obtain ⟨small, seen, got, slot⟩ := tells.numbers f fx i s t offset w field target sym sec nd ref placed
    split at request
    · rename_i position
      have known : rule fx.kind = some rl ∧ rl.accepts (some s.kind) = true := by
        split at request <;> cases request
        all_goals
          obtain ⟨a, b, _⟩ := settle_sound settled
          exact ⟨a, b⟩
      obtain ⟨k9, funcs, _⟩ := parts known
      have k : fx.kind ∈ [8, 22] := by
        simp only [mentionKinds, List.mem_cons, List.not_mem_nil, or_false] at kinds
        rcases kinds with e | e | e | e | e | e | e | e | e <;> rw [e] at position k9 ⊢ <;> revert position k9 <;> decide
      rw [ite_eq_left k] at run
      have body := tells.bodies f fx i s field target sym (funcs (by simp only [List.mem_cons, List.not_mem_nil, or_false] at k ⊢; omega))
      have here : bodyAt p l im f i = if w < p.imported then none else p.bodies[w-p.imported]? := by
        unfold bodyAt
        rw [ref]
        dsimp only
        rw [placed]
        rfl
      rw [here] at body
      split at request
      · rename_i start at_
        cases request
        rw [at_] at body
        obtain ⟨z, hz, sum⟩ := sum_some body
        rw [hz] at run
        cases run
        obtain ⟨_, _, hv, _⟩ := defined_number settled rfl
        refine .inl (Request.check_of settled (reduce (bits_or _) ?_))
        rw [hv]
        have known := known.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at k
        rcases k with e | e <;> rw [e] at known <;> cases known <;> exact sum
      · rename_i none_
        cases request
        rw [none_] at body
        rw [sum_none body] at run
        exact .inl (dropped settled rfl rfl rfl (Option.some.inj run).symm)
    · rename_i position
      cases request
      obtain ⟨known, accepts, hv, _⟩ := defined_number settled rfl
      obtain ⟨k9, funcs, datas⟩ := parts ⟨known, accepts⟩
      have k8 : fx.kind ∉ [8, 22] := by
        intro x
        simp only [List.mem_cons, List.not_mem_nil, or_false] at x
        apply position
        rcases x with e | e <;> rw [e] <;> rfl
      rw [ite_eq_right k8, ite_eq_right k9] at run
      have n5 : fx.kind ∉ [5, 16] := fun x => nd (datas x)
      refine .inl (Request.check_of settled ?_)
      rw [hv]
      by_cases k2 : fx.kind ∈ [2, 19]
      · have func := funcs (by simp only [List.mem_cons, List.not_mem_nil, or_false] at k2 ⊢; omega)
        rcases seen with seen | ⟨_, glob, _⟩
        · rw [seen] at run
          cases run
          simp only [mentioned, ite_eq_left k2, (slot func).1, (slot func).2, Bool.false_eq_true, ite_false]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at k2
          rcases k2 with e | e <;> rw [e] at known <;> cases known <;> rfl
        · rw [func] at glob; cases glob
      · have same : n = w := by
          rcases seen with seen | ⟨seen, _, named⟩
          · rw [seen] at run
            cases run
            simp only [mentioned, ite_eq_right k2, ite_eq_right n5]
            split
            · rename_i k13
              rw [got (tells.globals f fx i s field k13 target sym)]
              rfl
            · rfl
          · rw [seen] at run
            dsimp only at run
            rw [named] at run
            cases run
            rfl
        rw [same]
        have : fx.kind = 13 ∨ fx.kind = 26 := by
          simp only [mentionKinds, List.mem_cons, List.not_mem_nil, or_false] at kinds k2 k8 n5
          omega
        rcases this with e | e <;> rw [e] at known <;> cases known <;> rfl
  · rename_i no nothing
    cases request
    refine missing settled rfl rfl rfl rfl rfl (fun a e => no a e) (fun t o e => (nothing t o e).elim)

end Records

/-! ## Whole parts -/

/-- Fields from position `p` on, in order, apart and within `size` bytes. -/
def InOrder (size : Nat) : Nat → List Fixup → Prop
  | _, [] => True
  | p, fx :: rest => ∃ rl, rule fx.kind = some rl ∧ p ≤ fx.offset ∧ fx.offset+rl.field.width ≤ size ∧
      InOrder size (fx.offset+rl.field.width) rest

private theorem put_get (b new : Bytes) {q : Nat} (fits : q+new.length ≤ b.length) (j : Nat) :
    (put b q new)[j]? = if j < q ∨ q+new.length ≤ j then b[j]? else new[j-q]? := by
  unfold put
  rw [List.append_assoc]
  by_cases h : j < q
  · rw [ite_eq_left (.inl h), List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_take, Nat.min_eq_left (show q ≤ b.length by omega)]
    by_cases k : j < q+new.length
    · rw [ite_eq_right (by omega), List.getElem?_append_left (by omega)]
    · rw [ite_eq_left (by omega), List.getElem?_append_right (by omega), List.getElem?_drop]
      congr 1
      omega

/-- What filling in the fields leaves, at each position. -/
theorem putAll_exact {b : Bytes} {p : Nat} {filled : List (Fixup × Int)} (order : InOrder b.length p (filled.map (·.1))) :
    (putAll b filled).length = b.length ∧
      (∀ x ∈ filled, ∃ rl, rule x.1.kind = some rl ∧ p ≤ x.1.offset ∧ x.1.offset+rl.field.width ≤ b.length ∧
        ∀ j < rl.field.width, (putAll b filled)[x.1.offset+j]? = (rl.field.encode x.2)[j]?) ∧
      ∀ j, (∀ x ∈ filled, ∀ rl, rule x.1.kind = some rl → j < x.1.offset ∨ x.1.offset+rl.field.width ≤ j) → (putAll b filled)[j]? = b[j]? := by
  induction filled generalizing b p with
  | nil => exact ⟨rfl, nofun, fun _ _ => rfl⟩
  | cons x rest ih =>
    obtain ⟨fx, v⟩ := x
    obtain ⟨rl, known, le, room, more⟩ := order
    dsimp only at known le room more
    have wide := encode_length rl.field v
    have fits : fx.offset+(rl.field.encode v).length ≤ b.length := by omega
    have run : putAll b ((fx, v) :: rest) = putAll (put b fx.offset (rl.field.encode v)) rest := by simp [putAll, known]
    have len := put_length b (rl.field.encode v) fits
    have get := put_get b (rl.field.encode v) fits
    rw [wide] at get
    obtain ⟨len', fields, others⟩ := ih (b := put b fx.offset (rl.field.encode v)) (by rw [len]; exact more)
    rw [run]
    refine ⟨len'.trans len, fun y hy => ?_, fun j out => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · refine ⟨rl, known, le, room, fun j hj => ?_⟩
        rw [others _ fun z hz rl' known' => ?_, get, ite_eq_right (by dsimp only; omega)]
        · congr 1
          dsimp only
          omega
        · obtain ⟨rl'', known'', after, _⟩ := fields z hz
          left
          dsimp only
          omega
      · obtain ⟨rl', known', after, inside, bytes⟩ := fields y hy
        exact ⟨rl', known', by omega, by omega, bytes⟩
    · rw [others j fun z hz => out z (List.mem_cons_of_mem _ hz), get, ite_eq_left (out _ List.mem_cons_self rl known)]

private theorem get_set (d : ByteArray) (i j : Nat) : (d.set! i 0).data[j]? = if i = j ∧ j < d.size then some 0 else d.data[j]? := by
  change (d.data.set! i 0)[j]? = _
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases k : i < d.data.size
    · rw [ite_eq_left rfl, ite_eq_left k, ite_eq_left ⟨rfl, k⟩]
    · rw [ite_eq_left rfl, ite_eq_right k, ite_eq_right (fun x => k x.2), Array.getElem?_eq_none (by omega)]
  · rw [ite_eq_right h, ite_eq_right (fun x => h x.1)]

/-- Clearing gives equal bytes from equal bytes, and zeros where it clears. -/
private theorem clear_same (is : List Nat) (p j : Nat) {a b : ByteArray} (size : a.size = b.size)
    (same : (∀ i ∈ is, p+i ≠ j) → a.data[j]? = b.data[j]?) :
    (is.foldl (fun d i => d.set! (p+i) 0) a).data[j]? = (is.foldl (fun d i => d.set! (p+i) 0) b).data[j]? := by
  have sets : ∀ (d : ByteArray) i, (d.set! i 0).size = d.size := fun d i => by
    change (d.data.set! i 0).size = d.data.size
    simp
  induction is generalizing a b with
  | nil => exact same nofun
  | cons i is ih =>
    simp only [List.foldl_cons]
    refine ih (by rw [sets, sets, size]) fun out => ?_
    rw [get_set, get_set, size]
    split
    · rfl
    · rename_i h
      by_cases e : p+i = j
      · have : ¬j < b.size := fun x => h ⟨e, x⟩
        rw [Array.getElem?_eq_none (by show a.size ≤ j; omega), Array.getElem?_eq_none (by show b.size ≤ j; omega)]
      · exact same (by simpa using ⟨e, out⟩)

private theorem wipe_same {spans : List (Nat × Nat)} {a b : ByteArray} (size : a.size = b.size)
    (same : ∀ j, (∀ s ∈ spans, j < s.1 ∨ s.1+s.2 ≤ j) → a.data[j]? = b.data[j]?) : Patch.wipe a spans = Patch.wipe b spans := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro j
  have := same j
  clear same
  unfold Patch.wipe
  induction spans generalizing a b with
  | nil => exact this nofun
  | cons s rest ih =>
    simp only [List.foldl_cons]
    have sizes : ∀ (is : List Nat) (d : ByteArray), (is.foldl (fun d i => d.set! (s.1+i) 0) d).size = d.size := by
      intro is
      induction is with
      | nil => intro d; rfl
      | cons i is ih =>
        intro d
        rw [List.foldl_cons, ih]
        change (d.data.set! _ 0).size = d.data.size
        simp
    refine ih (by rw [sizes, sizes, size]) fun out => clear_same _ _ _ size fun off => this ?_
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · by_cases h : j < t.1 ∨ t.1+t.2 ≤ j
      · exact h
      · exact absurd (by omega) (off (j-t.1) (List.mem_range.mpr (by omega)))
    · exact out t ht

/-- **A part of a custom section is right** if its bytes are those of the input with the numbers of `Records.mention` in its fields. -/
theorem Records.Tells.joined {r : Records} {m : Mentions} {p : Positions} {l : Link} {out : Module} {im : Image} {fields} (tells : r.Tells m p l out im fields)
    {name : String} {x : Part} {data : ByteArray} {c fixups} (at_ : l.custom? x.file x.custom = some (c, fixups)) (named : c.name = name)
    (order : InOrder c.data.size 0 fixups) (mine : ∀ fx ∈ fixups, fields x.file fx)
    (fits : ∀ fx ∈ fixups, ∃ q s, p.request l im x.file name fx = .ok q ∧ q.settle = .ok s)
    {filled : List (Fixup × Int)} (all : filled.map (·.1) = fixups)
    (values : ∀ y ∈ filled, r.mention m (r.object x.file) y.1 (tombstone name y.1.addend) = some y.2)
    (bytes : (data.extract x.start (x.start+c.data.size)).data.toList = putAll c.data.data.toList filled) : Joined p l im out name data x := by
  subst all
  obtain ⟨len, each, others⟩ := putAll_exact (b := c.data.data.toList) (p := 0) (by simpa using order)
  refine ⟨c, _, at_, named, ?_⟩
  dsimp only
  generalize data.extract x.start (x.start+c.data.size) = here at bytes ⊢
  have size : here.size = c.data.size := by
    have := congrArg List.length bytes
    rw [len] at this
    simpa using this
  have get : ∀ j, here.data[j]? = (putAll c.data.data.toList filled)[j]? := fun j => by rw [← bytes, Array.getElem?_toList]
  refine ⟨size, wipe_same size fun j outside => ?_, fun fx mem => ?_⟩
  · rw [get, others j fun y hy rl known => ?_, Array.getElem?_toList]
    have := outside (y.1.offset, rl.field.width) (List.mem_map.mpr ⟨y.1, List.mem_map_of_mem hy, by rw [known]; rfl⟩)
    exact this
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    obtain ⟨q, ⟨rl, v⟩, request, settled⟩ := fits _ mem
    refine ⟨q, request, _, List.mem_map.mpr ⟨y.1, mem, rfl⟩, ?_⟩
    obtain ⟨rl', known, _, inside, field⟩ := each y hy
    have same : rl' = rl := by
      have := (settle_sound settled).1
      rw [request_kind request, known] at this
      exact Option.some.inj this
    subst same
    rw [known]
    have : (here.extract y.1.offset (y.1.offset+rl'.field.width)).toList = rl'.field.encode y.2 := by
      rw [toList_data]
      apply List.ext_getElem?
      intro j
      rw [Array.getElem?_toList, ByteArray.data_extract, Array.getElem?_extract]
      have length : c.data.data.toList.length = here.data.size := by rw [Array.length_toList]; exact size.symm
      split
      · rename_i h
        rw [get, field j (by omega)]
      · rename_i h
        rw [List.getElem?_eq_none (by rw [encode_length]; omega)]
    dsimp only [Option.map_some, Option.getD_some]
    rw [this]
    exact tells.right (mine _ mem) request settled (values y hy)

#print axioms Records.Tells.joined

end WasmLink.Meaning
