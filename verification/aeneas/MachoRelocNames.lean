import MachoRelocWords

/-! What it means that Bald's lookups give what the reference's `Context` says,
and that Bald leaves a section as the reference does. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open MachoLink.Reloc (Context Site Resolved Home Reach Rule Form Aim Output)
namespace MachoRelocNames
open MachoRelocBytes

/-- Addresses, which are far below the end of the address space. -/
def Low (u : Std.U64) : Prop := u.val < 2 ^ 62

variable {N E : Type} (find : Names N E) (names : N)

/-- Bald's address of a symbol. An absolute one has a value in two's complement. -/
def At (home : Home) : Prop :=
  match home with
  | .image a => ∃ u, find.address names = ok (.Ok u) ∧ (u.val : Int) = a ∧ Low u
  | .constant v => ∃ u, find.address names = ok (.Ok u) ∧ (UScalar.bv u).toInt = v
  | .outside => ∃ e, find.address names = ok (.Err e)

/-- Bald's answers about symbol `i`, which the reference knows as `r`, as far as
a reference of kind `reach` with this addend asks for them. -/
structure Symbol (c : Context) (i : Nat) (r : Resolved) (reach : Reach) (addend : Int) : Prop where
  known : c.symbol i = some r
  plain : find.section names = ok none
  imported : find.imported names = ok (decide (r.home = .outside))
  address : At find names r.home
  /-- Only a symbol of this image has strings after it. -/
  apart : ∀ a : Std.I64, a ≠ 0#i64 → ∃ o, find.apart names a = ok o ∧ (∀ u ∈ o, Low u) ∧
    o.map (fun u => (u.val : Int)) = match r.home with | .image _ => c.apart i a.val | _ => none
  start : c.apart i 0 = none
  /-- Bald refuses any other reference to a thread-local variable beforehand. -/
  ordinary : reach ≠ .thread → r.descriptor = false
  stub : reach = .call → find.selector_stub names = ok none ∧
    if r.home = .outside then ∃ u, find.import_stub names = ok u ∧ r.stub = some (u.val : Int) ∧ Low u
    else ∃ o, find.weak_stub names = ok o ∧ r.stub = o.map (fun u => (u.val : Int)) ∧ ∀ u ∈ o, Low u
  slot : reach = .slot →
    if r.home = .outside then ∃ u, find.import_slot names = ok u ∧ r.slot = some (u.val : Int) ∧ Low u
    else ∃ o, find.slot names = ok o ∧ r.slot = o.map (fun u => (u.val : Int)) ∧ ∀ u ∈ o, Low u
  thread : reach = .thread → (∃ o, find.thread_slot names = ok o ∧ r.thread = o.map (fun u => (u.val : Int)) ∧ ∀ u ∈ o, Low u) ∧
    (∃ x, find.thread_local names = ok x ∧ (x = .Ok () ↔ r.descriptor = true ∧ r.home ≠ .outside)) ∧
    (r.thread.isSome → r.descriptor = true ∨ r.home = .outside)
  /-- Bald makes a slot for every symbol that needs one, and an instruction
  that can do without has no addend. -/
  relaxed : (reach = .slot ∧ r.slot = none ∨ reach = .thread ∧ r.thread = none ∧ r.descriptor = true) →
    r.home ≠ .outside → (∃ a, r.home = .image a) ∧ r.coalesced = false ∧ addend = 0

/-- Bald's answers about section `i`, which starts at `base` in the object file. -/
structure Section (c : Context) (i : Nat) (base : Std.U64) : Prop where
  named : find.section names = ok (some base)
  low : Low base
  imported : find.imported names = ok false
  weak_stub : find.weak_stub names = ok none
  selector_stub : find.selector_stub names = ok none
  apart : ∀ a, find.apart names a = ok none
  /-- It moved as a whole, or as far as Bald lets a relocation point into it. -/
  place : (∃ u, find.address names = ok (.Ok u) ∧ Low u ∧ ∀ x : Std.I128, ∃ y, find.reachable names x = ok y ∧
      match c.inside i x.val with
      | some b => y = .Ok () ∧ b = u.val + (x.val - base.val)
      | none => ∃ e, y = .Err e) ∨
    ((∃ e, find.address names = ok (.Err e)) ∧ ∀ x, c.inside i x = none)

/-- An address, or a constant that a signed number of 64 bits holds. -/
def Near (a : MachoLink.Reloc.Aim) : Prop :=
  match a with
  | .address t _ => 0 ≤ t ∧ t < 2 ^ 63
  | .constant v => -2 ^ 63 ≤ v ∧ v < 2 ^ 63
  | .bound .. => True

/-- What the reference stores, one patch after the other. -/
def stores (b : ByteArray) (ps : List MachoLink.Reloc.Patch) : CoreLink.Result ByteArray :=
  ps.foldlM (fun b p => CoreLink.Patch.put b p.offset (CoreLink.putFixed p.width p.value)) b

theorem stores_one (b : ByteArray) (at_ width value : Nat) :
    stores b [⟨at_,width,value⟩] = CoreLink.Patch.put b at_ (CoreLink.putFixed width value) := by
  simp [stores]

/-- Bald does what the reference says. For a pointer that dyld fills in, the
field holds its address, unless dyld looks the address up. -/
def Does (before after : Slice Std.U8) (r : core.result.Result Unit (Failure E)) (x : CoreLink.Result Output) : Prop :=
  match x with
  | .ok (.store ps) => r = .Ok () ∧ stores (bytes before.val) ps = .ok (bytes after.val)
  | .ok (.pointer p) => r = .Ok () ∧ ∃ v, Stored before after p.offset 8 v ∧
      ∀ a, p.to = .here a → v = (BitVec.ofInt 64 a).toNat
  | .error _ => ∃ e, r = .Err e

/-- A relocation as the reference has it. -/
def fixup (f : Fixup) (pcrel : Bool) (target : MachoLink.Target) : MachoLink.Fixup :=
  ⟨f.at.val,⟨f.kind.val,f.width.val,pcrel,none⟩,target,f.addend.val⟩

/-- The reference's `apply` for a linker that may send a call through a thunk:
`via` gives the thunk, or the address itself. -/
def applyVia (via : Int → Int) (c : Context) (s : Site) (f : MachoLink.Fixup) (data : ByteArray) : CoreLink.Result Output := do
  CoreLink.require (MachoLink.Reloc.legal c.arch f) s!"malformed relocation of type {f.kind.code}"
  let stored ← CoreLink.field data f.offset f.kind.width
  let (r,a) ← MachoLink.Reloc.aim c s f stored
  CoreLink.require (r.form.width == f.kind.width) "relocation has the wrong width"
  MachoLink.Reloc.emit c s f data stored r.form (match r.reach, a with
    | .call, .address t direct => .address (via t) direct
    | _, a => a)

/-- Without thunks this is the reference itself. -/
theorem applyVia_id (c : Context) (s : Site) (f : MachoLink.Fixup) (data : ByteArray) :
    applyVia id c s f data = MachoLink.Reloc.apply c s f data := by
  unfold applyVia MachoLink.Reloc.apply
  congr 1; funext _; congr 1; funext _; congr 1; funext ⟨r,a⟩
  have same : (match r.reach, a with
    | .call, .address t direct => Aim.address (id t) direct
    | _, a => a) = a := by split <;> rfl
  dsimp only
  rw [same]

theorem wrapped (x : Std.U64) (a : Std.I64) :
    ((Std.U64.wrapping_add_signed x a).val : Int) = ((x.val : Int) + a.val) % 2 ^ 64 := by
  have size : ((UScalar.size .U64 : Nat) : Int) = 2 ^ 64 := by simp [UScalar.size_def]
  have e := UScalar.wrapping_add_signed_val_eq x a
  rw [size] at e
  exact (congrArg Nat.cast e).trans (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)))

theorem small64 (u : Std.U64) : (u.val : Int) < 2 ^ 64 := by
  have : u.bv.toNat < 2 ^ 64 := u.bv.isLt
  change (u.bv.toNat : Int) < _; omega

/-- A constant is its bits read with a sign. -/
theorem constant_bits (u : Std.U64) (v a : Int) (h : (u.bv : BitVec 64).toInt = v) : (v + a) % 2 ^ 64 = ((u.val : Int) + a) % 2 ^ 64 := by
  have := small64 u
  change ((u.bv : BitVec 64).toNat : Int) < _ at this
  change _ = (((u.bv : BitVec 64).toNat : Int) + a) % 2 ^ 64
  rw [BitVec.toInt_eq_toNat_cond] at h
  split_ifs at h <;> omega

theorem once {α : Type} {m : Result α} {a b : α} (x : m = ok a) (y : m = ok b) : a = b := by
  rw [x] at y; simpa using y

variable {find names}

/-- The address `addend` past a symbol, modulo 2^64. -/
theorem offset_is {c : Context} {i : Nat} {d : Resolved} {reach : Reach} {addend : Int} (sym : Symbol find names c i d reach addend)
    (ordinary : d.descriptor = false) {u : Std.U64} (run : find.address names = ok (.Ok u)) (a : Std.I64) :
    ∃ t v, c.place (.symbol i) a.val = .ok t ∧ offset find u a names = ok v ∧ (v.val : Int) = t % 2 ^ 64 := by
  have at_ := sym.address
  have zero : (0#i64 : Std.I64).val = 0 := rfl
  cases home : d.home with
  | outside =>
    rw [home] at at_
    obtain ⟨e,run'⟩ := at_
    cases once run run'
  | constant v =>
    rw [home] at at_
    obtain ⟨u',run',is⟩ := at_
    cases once run run'
    have placed : c.place (.symbol i) a.val = .ok (v + a.val) := by
      simp only [Context.place,sym.known,ordinary,home]; rfl
    by_cases h : a = 0#i64
    · subst h
      refine ⟨_,u,placed,by simp only [offset,ite_true],?_⟩
      rw [constant_bits u v _ is,zero,Int.add_zero,Int.emod_eq_of_lt (by omega) (small64 u)]
    · obtain ⟨o,found,_,is'⟩ := sym.apart a h
      rw [home] at is'
      have : o = none := by simpa using is'
      subst this
      exact ⟨_,_,placed,by simp only [offset,h,ite_false,found,bind_ok]; rfl,by rw [wrapped,constant_bits u v _ is]⟩
  | image x =>
    rw [home] at at_
    obtain ⟨u',run',is,_⟩ := at_
    cases once run run'
    have placed : c.place (.symbol i) a.val = .ok (c.offset i x a.val) := by
      simp only [Context.place,sym.known,ordinary,home]; rfl
    by_cases h : a = 0#i64
    · subst h
      refine ⟨_,u,placed,by simp only [offset,ite_true],?_⟩
      rw [Context.offset,zero,sym.start,← is]
      exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (small64 u)).symm
    · obtain ⟨o,found,_,is'⟩ := sym.apart a h
      rw [home] at is'
      replace is' : o.map (fun u => (u.val : Int)) = c.apart i a.val := is'
      cases o with
      | none =>
        refine ⟨_,_,placed,by simp only [offset,h,ite_false,found,bind_ok]; rfl,?_⟩
        rw [Context.offset,← is',wrapped,is]; rfl
      | some t =>
        refine ⟨_,_,placed,by simp only [offset,h,ite_false,found,bind_ok]; rfl,?_⟩
        rw [Context.offset,← is']
        exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (small64 t)).symm

#print axioms applyVia_id

end MachoRelocNames
