import LinkReferenceDynamicAgreement

/-! A direct field checked in the relocated caller retains its
PC-relative meaning after any sequence of dynamic bindings. -/
namespace LinkReference.Dynamic.Compare.Local
open Relr.Elf Relr.Dynamic

variable {j : Job} {b : ByteArray} {g : Group j b} {base : Nat}

/-- A pointer used to locate a private contribution still names it
after startup. The source symbol can move independently of the target. -/
theorem pointer {p : LocalPointer} {x : Export} (ok : via j g.main p x = some base) :
    ∃ src site, j.pieces.find? (·.label == p.source) = some src ∧
      x.sect = src.sec.index ∧ x.value ≤ p.offset ∧ p.offset+8 ≤ x.value+x.size ∧
      address g.main x = .ok site ∧ ∀ calls,
      peek 8 (g.after g.main calls).mem (site+p.offset) =
        (g.main.src.bias+base+p.addend) % 2^64 := by
  unfold via at ok
  obtain ⟨src,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,inside,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨site,addr,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,hr,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,kind,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,ge,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [guard] at inside ge
  have loc := List.find?_some hr
  simp only [beq_iff_eq] at loc
  refine ⟨src,site,found,inside.1,inside.2.1,inside.2.2,?_,?_⟩
  · cases h : address g.main x <;> simp [h,Except.toOption] at addr
    exact congrArg Except.ok addr
  intro calls
  have valid := (((Lazy.group_sound g).2.2 g.main (rootInScope g)).2.2.2.2 calls).1
  have ready := valid.rows r (List.mem_of_find?_eq_some hr)
  rw [← loc,show g.main.src.bias+(v-p.addend)+p.addend = g.main.src.bias+v by omega]
  unfold relative at kind
  split at kind <;> try contradiction
  all_goals cases kind; simpa [Lazy.startup,Value,‹r.expr = _›] using ready

/-- A PC32 or locally bound PLT32 instruction in the same caller as
dynamic operands keeps its signed displacement at arbitrary bias. -/
theorem displacement {dynamic : List Nat} {r : Direct}
    (ok : callerAt j g.main (fetch g.main g.main.mem) dynamic = .ok base)
    (mem : r ∈ fields j) :
    ∃ p, target j g.main base r.label = some p ∧ ∀ calls (bias : Nat),
      let raw := peek 4 (g.after g.main calls).mem (base+r.offset)
      LinkLayout.Form.signed.extend raw + (bias : Int) + ↑(base+r.offset) =
        (bias : Int) + ↑(p+r.value) + r.addend := by
  unfold callerAt at ok
  split at ok
  · obtain ⟨here,_,ok⟩ := Dir.bound ok
    obtain ⟨xs,_,ok⟩ := Dir.bound ok
    obtain ⟨_,all,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    cases ok
    simp [Relr.Elf.need] at all
    have yes := all r mem
    unfold checked at yes
    split at yes
    · rename_i p bytes anchor raw
      have exactField := of_decide_eq_true yes
      refine ⟨p,anchor,?_⟩
      intro calls bias
      rw [← fetchAfter g calls] at raw
      unfold fetch at raw
      dsimp only at raw
      obtain ⟨_,_,raw⟩ := Dir.bound raw
      split at raw
      · cases raw
        dsimp only [peek]
        omega
      · cases raw
    · contradiction
  · cases ok

end LinkReference.Dynamic.Compare.Local
