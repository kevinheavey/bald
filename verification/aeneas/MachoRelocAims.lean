import MachoLinkReloc

/-! The reference's `aim` for each way to refer to a symbol, without its
other cases. -/
open MachoLink MachoLink.Reloc
namespace MachoRelocAims

variable {c : Context} {s : Site} {f : MachoLink.Fixup} {i : Nat} {d : Resolved} {r : Rule} {stored : Nat}

/-- What the field and the ADDEND add up to. -/
def total (c : Context) (f : MachoLink.Fixup) (r : Rule) (stored : Nat) : Int :=
  implicit c.arch f.kind.code r.form stored + f.addend

theorem called (table : rule c.arch f.kind = some r) (single : f.kind.minus = none) (names : f.target = .symbol i)
    (known : c.symbol i = some d) (ordinary : d.descriptor = false) (reach : r.reach = .call) :
    aim c s f stored = if d.stub.isSome ∧ total c f r stored = 0 then .ok (r,.address (d.stub.getD 0) false)
      else c.place (.symbol i) (total c f r stored) >>= fun t => .ok (r,.address t false) := by
  unfold aim
  simp only [table,single,names,known,ordinary,reach,total]
  cases st : d.stub with
  | none => cases c.place (.symbol i) (implicit c.arch f.kind.code r.form stored + f.addend) <;> rfl
  | some a =>
    by_cases h : implicit c.arch f.kind.code r.form stored + f.addend = 0
    · simp only [h,ite_true,and_self,Option.isSome_some,Option.getD_some]; rfl
    · simp only [h,ite_false,and_false]
      cases c.place (.symbol i) (implicit c.arch f.kind.code r.form stored + f.addend) <;> rfl

theorem slotted (table : rule c.arch f.kind = some r) (single : f.kind.minus = none) (names : f.target = .symbol i)
    (known : c.symbol i = some d) (ordinary : d.descriptor = false) (reach : r.reach = .slot) :
    aim c s f stored = (cell d d.slot r.load (total c f r stored) >>= fun a => .ok (r,a)) := by
  unfold aim
  simp only [table,single,names,known,ordinary,reach,total]
  cases cell d d.slot r.load (implicit c.arch f.kind.code r.form stored + f.addend) <;> rfl

theorem threaded (table : rule c.arch f.kind = some r) (single : f.kind.minus = none) (names : f.target = .symbol i)
    (known : c.symbol i = some d) (reach : r.reach = .thread) :
    if d.descriptor = true ∨ d.home = .outside then
      aim c s f stored = (cell d d.thread r.load (total c f r stored) >>= fun a => .ok (r,a))
    else ∃ e, aim c s f stored = .error e := by
  unfold aim
  simp only [table,single,names,known,reach,total]
  by_cases h : d.descriptor = true ∨ d.home = .outside
  · have : (d.descriptor == (Reach.thread == Reach.thread) || d.home == .outside) = true := by simpa using h
    rw [ite_eq_left h,this]
    cases cell d d.thread r.load (implicit c.arch f.kind.code r.form stored + f.addend) <;> rfl
  · have : (d.descriptor == (Reach.thread == Reach.thread) || d.home == .outside) = false := by simpa using h
    rw [ite_eq_right h,this]
    exact ⟨_,rfl⟩

theorem placed (table : rule c.arch f.kind = some r) (single : f.kind.minus = none) (names : f.target = .symbol i)
    (known : c.symbol i = some d) (ordinary : d.descriptor = false) (reach : r.reach = .address)
    (instruction : ∀ w, r.form ≠ .number w) :
    aim c s f stored = (c.place (.symbol i) (total c f r stored) >>= fun t => .ok (r,.address t false)) := by
  unfold aim
  simp only [table,single,names,known,ordinary,reach,total]
  cases form : r.form with
  | number w => exact absurd form (instruction w)
  | _ => cases c.place (.symbol i) _ <;> rfl

/-- A number that holds the address itself. -/
theorem pointed {w : Nat} (table : rule c.arch f.kind = some r) (single : f.kind.minus = none) (names : f.target = .symbol i)
    (known : c.symbol i = some d) (ordinary : d.descriptor = false) (reach : r.reach = .address) (form : r.form = .number w) :
    aim c s f stored = .ok (r,match d.home with
      | .outside => .bound i (total c f r stored)
      | .constant v => .constant (v + total c f r stored)
      | .image a => if d.coalesced then .bound i (total c f r stored) else .address (c.offset i a (total c f r stored)) false) := by
  unfold aim
  simp only [table,single,names,known,ordinary,reach,total,form]
  cases d.home with
  | image a => cases d.coalesced <;> rfl
  | _ => rfl

/-- A section, which the field names by an address in the object file. -/
theorem sectioned (table : rule c.arch f.kind = some r) (single : f.kind.minus = none) (names : f.target = .section_ i)
    (reach : r.reach = .address ∨ r.reach = .call) :
    aim c s f stored = match r.form with
      | .number _ => c.place (.section_ i) (total c f r stored) >>= fun t => .ok (r,.address t false)
      | .relative _ => c.place (.section_ i) (total c f r stored + s.source + 4) >>= fun t => .ok (r,.address t false)
      | _ => .error "an instruction's relocation must name a symbol" := by
  have test : (r.reach == .address || r.reach == .call) = true := by simpa using reach
  unfold aim
  simp only [table,single,names,test,total]
  cases r.form <;> rfl

end MachoRelocAims
