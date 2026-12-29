import PeLinkFill

/-! What Bald stores in a relocated field is what the claim asks for, if it computes the field for the right thing. See
clanker-docs/pe-link-claim.md.

`Computed` is what is to show of the Rust for one relocation, in the words of `PeLinkBald`. `section_copied` makes the contents of a section
from it. -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr

/-- Whether a field depends on the output section of what its symbol stands for. Only debug information and thread-local variables use these. -/
def sectional (r : Reloc.Rule) : Bool :=
  match r.formula with
  | .sectionOffset | .sectionLow | .sectionHigh | .sectionNumber => true
  | _ => false

/-- No other field does. -/
theorem apply_same {r : Reloc.Rule} {p : Reloc.Place} {t u : Reloc.Target} {e : Int} {w : Nat} (rva : t.rva = u.rva) (fixed : t.absolute = u.absolute)
    (home : sectional r = true → t.origin = u.origin ∧ t.number = u.number) : r.apply p t e w = r.apply p u e w := by
  obtain ⟨f,d⟩ := r
  have compute : ∀ a, f.compute p t a = f.compute p u a := by
    intro a
    cases f with
    | sectionOffset | sectionLow | sectionHigh | sectionNumber =>
      obtain ⟨o,n⟩ := home rfl
      simp only [Reloc.Formula.compute,rva,o,n]
    | _ => simp only [Reloc.Formula.compute,rva,fixed]
  simp only [Reloc.Rule.apply,Reloc.Rule.value,Reloc.Rule.constant,compute,rva,fixed]

private theorem reach_at {l : Link} {im : Image} (fresh : im.routes = {}) (f k : Nat) (t : Thing) (offset : Nat) :
    l.reach im f k t offset = (im.at t).map (·+offset) := by
  unfold Link.reach
  split
  · rfl
  · unfold Image.reach
    cases t <;> simp [fresh]

/-- What a symbol stands for has an address if it stays. -/
theorem target_there {l : Link} {x : Output} {im : Image} (fresh : im.routes = {}) {f : Nat} {q : Fixup} {to : Link.Referent}
    (is : l.referent f q.target = .ok to) (kept : to.Kept fun t => (im.at t).isSome) : ∃ t, l.target x im f q = .ok t := by
  unfold Link.target
  rw [is]
  cases to with
  | number => exact ⟨_,rfl⟩
  | place t offset =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp kept
    simp only [bind,Except.bind,reach_at fresh,ha,Option.map_some,must,Option.elim]
    exact ⟨_,rfl⟩
  | imported t =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp kept
    simp only [bind,Except.bind,reach_at fresh,ha,Option.map_some,must,Option.elim]
    exact ⟨_,rfl⟩

/-- The target that Bald gives to the rule for `m`: an address, or a number less the image base. -/
structure Meant.Is (base : Nat) (m : Meant) (t : Reloc.Target) : Prop where
  rva : t.rva = match m with | .address v | .corrected v => (v : Int) | .number n => (n : Int)-base
  fixed : t.absolute = (m matches .number _)

/-- The number that a field gets for `m`. `home` says that the output section is right, where it counts. -/
structure Computed (l : Link) (out : Output) (im : Image) (f at_ : Nat) (q : Fixup) (m : Meant) (old v : Nat) : Prop where
  is : ∃ rule t, l.rule? q = .ok (some rule) ∧ m.Is out.view.base t ∧
    (sectional rule = true → ∀ u c, l.target out im f q = .ok (u,c) → t.origin = u.origin ∧ t.number = u.number) ∧
    (rule.apply ⟨out.view.base,at_+q.offset⟩ t q.addend old = .ok v ∨
      -- A branch of ARM64 that is too far goes to a jump that leads there.
      (rule = ⟨.relative 0,.branch26⟩ ∧ rule.field.rest v = rule.field.rest old ∧ 0 ≤ ((at_+q.offset : Nat) : Int)+rule.field.read v ∧
        (out.hop (((at_+q.offset : Nat) : Int)+rule.field.read v).toNat).map Int.ofNat = some (t.rva+(rule.field.read old+q.addend))) ∨
      -- A direct call to a weak name that nothing defines never runs.
      (l.absent f q.target = true ∧ m = .number 0 ∧ Field.calls? out at_ ⟨q.offset,rule,t,q.addend,old,none,true⟩ = some 4 ∧
        (⟨.relative 4,.bytes 4 .wrap⟩ : Reloc.Rule).apply ⟨out.view.base,at_+q.offset⟩ t q.addend old = .ok v))

/-- What the relocation `q` of file `f` leads to in Bald: by the symbol of an object, or by the name that a pointer of the linker is for. -/
def Selected.Leads (x : Selected) (a : Assigned) (l : Link) (f : Nat) (q : Fixup) (m : Meant) : Prop :=
  (∃ o, x.object f = some o ∧ (x.to o q.target).bind (a.meant x) = some m) ∨
    ∃ name, l.object? f = some (localImport l.options.machine name) ∧ q.target = 1 ∧ (x.names name).bind (a.meant x) = some m

/-- **A field that holds the number for what Bald takes it to lead to is right.** -/
theorem computed_gives {l : Link} {x : Selected} {a : Assigned} {out : Output} {im : Image} (hx : x.Fits l) (ha : a.Fits x l im) {f at_ : Nat}
    {q : Fixup} {m : Meant} {old v : Nat} (from_ : x.Leads a l f q m) (there : ((l.object? f).bind (·.symbols[q.target]?)).isSome = true)
    (kept : ∃ to, l.referent f q.target = .ok to ∧ to.Kept fun t => (im.at t).isSome) (h : Computed l out im f at_ q m old v) :
    l.Gives out im f at_ q old v := by
  obtain ⟨rule,t,hr,is,home,right⟩ := h
  obtain ⟨to,ht,kept⟩ := kept
  obtain ⟨⟨u,c⟩,hu⟩ := target_there (x := out) ha.fresh ht kept
  have for_ : m.For out.view.base (u,c) := by
    rcases from_ with ⟨o,ho,hm⟩ | ⟨name,hf,one,hm⟩
    · obtain ⟨m',hm',for_⟩ := target_meant hx ha ho there hu
      cases hm.symm.trans hm'
      exact for_
    · obtain ⟨held,hn,sense⟩ := (hx.cells f name hf).2 to (one ▸ ht)
      obtain ⟨m',hm',for_⟩ := target_sense hx ha ht sense hu
      rw [hn,Option.bind_some] at hm
      cases hm.symm.trans hm'
      exact for_
  have same : t.rva = u.rva ∧ t.absolute = u.absolute := by
    rw [is.rva,is.fixed]
    cases m with
    | address | corrected => exact ⟨for_.1.symm,for_.2.1.symm⟩
    | number => have h : u = _ := for_.1; rw [h]; exact ⟨rfl,rfl⟩
  refine .inr ⟨rule,u,c,hr,hu,?_⟩
  rcases right with h | ⟨branch,rest,pos,hop⟩ | ⟨absent,rfl,call,h⟩
  · exact .inl (by rw [← apply_same same.1 same.2 fun s => home s u c hu]; simp [h,Except.toOption])
  · exact .inr (.inl ⟨branch,rest,pos,by rw [← same.1]; exact hop⟩)
  · refine .inr (.inr (.inr ⟨absent,by rw [← same.2]; exact is.fixed,by rw [← same.1]; simpa using is.rva,call,?_⟩))
    rw [← apply_same same.1 same.2 (by simp [sectional])]; simp [h,Except.toOption]

end PeLink.Meaning
