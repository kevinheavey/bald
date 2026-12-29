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

/-- **What to show of the Rust for one relocation** `q` of an object: the number that it stores is that of the rule, for what the relocation leads to.
`home` says that the output section is right, where it counts. -/
structure Computed (l : Link) (x : Selected) (a : Assigned) (out : Output) (im : Image) (f o at_ : Nat) (q : Fixup) (old v : Nat) : Prop where
  is : ∃ rule m t, l.rule? q = .ok (some rule) ∧ (x.to o q.target).bind (a.meant x) = some m ∧ m.Is out.view.base t ∧
    (sectional rule = true → ∀ u c, l.target out im f q = .ok (u,c) → t.origin = u.origin ∧ t.number = u.number) ∧
    (rule.apply ⟨out.view.base,at_+q.offset⟩ t q.addend old = .ok v ∨
      -- A branch of ARM64 that is too far goes to a jump that leads there.
      (rule = ⟨.relative 0,.branch26⟩ ∧ rule.field.rest v = rule.field.rest old ∧ 0 ≤ ((at_+q.offset : Nat) : Int)+rule.field.read v ∧
        (out.hop (((at_+q.offset : Nat) : Int)+rule.field.read v).toNat).map Int.ofNat = some (t.rva+(rule.field.read old+q.addend))))

/-- Then the claim accepts the number. -/
theorem computed_gives {l : Link} {x : Selected} {a : Assigned} {out : Output} {im : Image} (hx : x.Fits l) (ha : a.Fits x l im) {f o at_ : Nat}
    {q : Fixup} {old v : Nat} (hf : x.object f = some o) (there : ((l.object? f).bind (·.symbols[q.target]?)).isSome = true)
    (leads : ∃ to, l.referent f q.target = .ok to ∧ to.Kept fun t => (im.at t).isSome) (h : Computed l x a out im f o at_ q old v) :
    l.Gives out im f at_ q old v := by
  obtain ⟨rule,m,t,hr,hm,is,home,right⟩ := h
  obtain ⟨to,ht,kept⟩ := leads
  obtain ⟨⟨u,c⟩,hu⟩ := target_there (x := out) ha.fresh ht kept
  obtain ⟨m',hm',for_⟩ := target_meant hx ha hf there hu
  cases hm.symm.trans hm'
  have same : t.rva = u.rva ∧ t.absolute = u.absolute := by
    rw [is.rva,is.fixed]
    cases m with
    | address | corrected => exact ⟨for_.1.symm,for_.2.1.symm⟩
    | number => have h : u = _ := for_.1; rw [h]; exact ⟨rfl,rfl⟩
  refine .inr ⟨rule,u,c,hr,hu,?_⟩
  rcases right with h | ⟨branch,rest,pos,hop⟩
  · exact .inl (by rw [← apply_same same.1 same.2 fun s => home s u c hu]; simp [h,Except.toOption])
  · exact .inr (.inl ⟨branch,rest,pos,by rw [← same.1]; exact hop⟩)

/-- **The contents of a section of an object.** Its fixups were filled in one after another with what Bald computes, and afterwards
nothing but the alignment of thread-local storage changed. -/
theorem section_copied {l : Link} {x : Selected} {a : Assigned} {out : Output} {im : Image} (hx : x.Fits l) (ha : a.Fits x l im) {f n o at_ : Nat}
    {s : Section} {d' d : ByteArray} (hf : x.object f = some o) (tidy : l.Tidy f n s)
    (symbols : ∀ q ∈ s.fixups.toList, ((l.object? f).bind (·.symbols[q.target]?)).isSome = true)
    (leads : ∀ q ∈ s.fixups.toList, ∀ rule, l.rule? q = .ok (some rule) → l.lists f q = false →
      ∃ to, l.referent f q.target = .ok to ∧ to.Kept fun t => (im.at t).isSome)
    (filled : Filled l.width (fun q old v => l.lists f q = true ∨ Computed l x a out im f o at_ q old v) s.fixups.toList s.data d')
    (size : d.size = d'.size) (later : ∀ j, (∀ t ∈ l.finishing f n, j < t.1 ∨ t.1+t.2 ≤ j) → d.data[j]? = d'.data[j]?) :
    Copied l out im f n s at_ d := by
  refine copied tidy (filled.weaken fun q mem old v h => ?_) size later
  cases own : l.lists f q with
  | true => exact .inl own
  | false =>
    rcases h with h | h
    · rw [own] at h; cases h
    obtain ⟨rule,_,_,hr,_⟩ := h.is
    exact computed_gives hx ha hf (symbols q mem) (leads q mem rule hr own) h

end PeLink.Meaning
