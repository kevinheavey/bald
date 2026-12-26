import SystemLinkMeaning

/-! The missing-name test used by ClashesFor.missing and the actual
target check of the reference scan, for a live direct use. -/
namespace DriverWeakUse
open SystemLink SystemLink.Meaning

/-- Evidence at the global row reached by the relocation. -/
def Bound (l : Linkage) (k : Key) : Prop :=
  ∃ g, l.source.globals[k]? = some g ∧ g.owner = .undefined ∧ g.strong = false

theorem Bound.target {l : Linkage} {k : Key} (h : Bound l k) :
    l.isGlobal k = true ∧ l.place k = .missing ∧ l.source.globals[k]!.strong = false := by
  obtain ⟨g,row,owner,weak⟩ := h
  have global_ : l.isGlobal k = true := decide_eq_true (Array.getElem?_eq_some_iff.mp row).1
  have at_ : l.source.globals[k]! = g := by simp [getElem!_def,row]
  exact ⟨global_,by simp [Linkage.place,Linkage.definition,global_,at_,owner],by rw [at_,weak]⟩

theorem Bound.checked {p : Plan} {k : Key} (h : Bound p.link k)
    (exec : p.options.kind = .exec) (file : ObjectFile) (what : Unit → String) :
    p.lacks k = false ∧ p.checkTarget file what k = .ok () := by
  obtain ⟨global_,missing,weak⟩ := h.target
  simp [Plan.lacks,Plan.checkTarget,Plan.shared,Plan.place,global_,missing,weak,exec,require]
  <;> rfl

theorem Bound.localValue {p : Plan} {k : Key} (h : Bound p.link k)
    (exec : p.options.kind = .exec) (static : p.options.interp = none) :
    p.dynamic k = false := by
  simp [Plan.dynamic,Plan.place,h.target.2.1,Options.alone,exec,static]

theorem Bound.zero {x : Image} {k : Key} (h : Bound x.plan.link k)
    (exec : x.plan.options.kind = .exec) (static : x.plan.options.interp = none)
    (ordinary : x.resolverAt[k]? = none) : x.symbol k = 0 := by
  simp [Image.symbol,ordinary,h.localValue exec static,Image.defined,Plan.place,h.target.2.1]

set_option maxHeartbeats 800000 in
/-- The real R_X86_64_64 path, including bounds, type and target checks.
The resolver request is the ordinary scan result even for data. -/
theorem Bound.scans {p : Plan} {a : Atom} {r : Reloc} (i : Nat)
    (h : Bound p.link (p.link.key a.file r.symbol))
    (exec : p.options.kind = .exec) (static : p.options.interp = none)
    (cpu : p.options.machine = .x86) (code : r.code = 1)
    (room : r.offset + 8 ≤ a.data.size) :
    p.lacks (p.link.key a.file r.symbol) = false ∧
    p.relocation i a r = .ok [.resolver (p.link.key a.file r.symbol)] := by
  have checked := fun f w => (h.checked exec f w).2
  refine ⟨(h.checked exec default (fun _ => "")).1,?_⟩
  have rule : Machine.x86.rule 1 = some (.whole .address 8 .wrap) := rfl
  have marker : Machine.x86.marker 1 = false := rfl
  have missing : p.place (p.link.key a.file r.symbol) = .missing := h.target.2.1
  have far : p.behind p.link.source.files[a.file]! a r (.whole .address 8 .wrap)
      (p.link.key a.file r.symbol) = none := by
    unfold Plan.behind
    simp [missing]
    <;> split <;> rfl
  simp only [Rule.whole] at far
  simp only [Plan.relocation,Plan.machine,cpu,code,marker,rule,Bool.false_eq_true,ite_false,
    checked,far,missing,h.localValue exec static,Plan.direct,Plan.moves,exec,Rule.whole,
    require,decide_eq_true room]
  <;> rfl

end DriverWeakUse
