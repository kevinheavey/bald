import PeLinkBald

/-! What the stage of base relocations owes, in terms of the list that Bald collects while it writes the file. See
clanker-docs/pe-link-claim.md.

The writer of `.reloc` is proved: a loader finds exactly the places in the list. So `Rebased` holds if the list has the places of the fields whose
value moves with the image, and otherwise only places where no input has a field. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr

/-- The base relocation that a field needs for what Bald computes it for: IMAGE_REL_BASED_*. -/
def Meant.rebase (rule : Reloc.Rule) (m : Meant) : Result (Option Nat) := rule.rebase { rva := 0, absolute := m matches .number _ }

theorem Meant.For.rebase {base : Nat} {m : Meant} {t : Reloc.Target × Option Nat} (h : m.For base t) (rule : Reloc.Rule) :
    rule.rebase t.1 = m.rebase rule := by
  obtain ⟨t,c⟩ := t
  cases m with
  | address | corrected => have h := h.2.1; simp only [Meant.rebase,Reloc.Rule.rebase]; simp [h]
  | number => have h := h.1; subst h; simp [Meant.rebase,Reloc.Rule.rebase]

/-- At `p` is a field of a section of an object, computed for `m`. The section is at `a`. -/
structure Site (l : Link) (x : Selected) (a : Assigned) (im : Image) (f n at_ p : Nat) (q : Fixup) (rule : Reloc.Rule) (m : Meant) : Prop where
  placed : im.at (.part f n) = some at_
  own : ((l.pointer? f n).any fun slot => im.at slot == some at_) = false
  mem : ∃ s, l.section? f n = some s ∧ s.size ≠ 0 ∧ q ∈ s.fixups.toList
  rule_ : l.rule? q = .ok (some rule)
  lists : l.lists f q = false
  /-- In an object, or the only field of a pointer that the linker makes. -/
  meant : (∃ o, x.object f = some o ∧ (x.to o q.target).bind (a.meant x) = some m) ∨
    ∃ name, l.object? f = some (localImport l.options.machine name) ∧ q.target = 1 ∧ (x.names name).bind (a.meant x) = some m
  at_ : p = at_+q.offset

/-- **The list that Bald collects,** of an address and a type each. -/
structure Collected (l : Link) (x : Selected) (a : Assigned) (im : Image) (moves : List (Nat × Nat)) : Prop where
  /-- Each field whose value moves is in it. -/
  listed : ∀ f n at_ p q rule m, Site l x a im f n at_ p q rule m → ∃ r, m.rebase rule = .ok r ∧ ∀ k, r = some k → (p,k) ∈ moves
  /-- Where an input has a field that doesn't move, the list has nothing. The slots, jumps and tables of the linker are elsewhere. -/
  only : ∀ f n at_ p q rule m k, Site l x a im f n at_ p q rule m → (p,k) ∈ moves → ∃ j, m.rebase rule = .ok (some j)

/-- Every file with fields is one of Bald's objects or stands for a pointer that the linker makes, and fields are for symbols of their file. -/
structure Covered (l : Link) (x : Selected) (im : Image) : Prop where
  object : ∀ f n s, (im.at (.part f n)).isSome = true → l.section? f n = some s → s.fixups.toList ≠ [] → (x.object f).isSome = true ∨
    ∃ name, l.object? f = some (localImport l.options.machine name) ∧ ∀ q ∈ s.fixups.toList, q.target = 1
  symbols : ∀ f n s, l.section? f n = some s → ∀ q ∈ s.fixups.toList, ((l.object? f).bind (·.symbols[q.target]?)).isSome = true

private theorem label_ok {reason : String} {r : Result α} {x : α} (h : label reason r = .ok x) : r = .ok x := by
  cases r with
  | error => cases h
  | ok => cases h; rfl

private theorem fields_from {l : Link} {out : Output} {im : Image} {f : Nat} {s : Section} : ∀ {qs : List Fixup} {fs : List Field},
    (qs.filterMapM (m := Except String) (α := Fixup) (β := Field) fun q => do
      match ← l.rule? q with
      | none => return none
      | some rule =>
        if l.lists f q then return none
        let (target,correction) ← label s!"field at {q.offset}" (l.target out im f q)
        return some ⟨q.offset,rule,target,q.addend,← CoreLink.field s.data q.offset rule.field.width,correction⟩) = .ok fs →
    ∀ g ∈ fs, ∃ q ∈ qs, l.rule? q = .ok (some g.rule) ∧ l.lists f q = false ∧ g.offset = q.offset ∧
      l.target out im f q = .ok (g.target,g.correction)
  | [], fs, h => by cases h; simp
  | q :: qs, fs, h => by
    rw [List.filterMapM_cons] at h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    intro g mem
    cases y with
    | none =>
      obtain ⟨q',hq,rest⟩ := fields_from h g mem
      exact ⟨q',.tail _ hq,rest⟩
    | some y =>
      obtain ⟨gs,hg,h⟩ := bind_ok.mp h
      cases h
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨q,.head _,?_⟩
        obtain ⟨rule,hr,hy⟩ := bind_ok.mp hy
        cases rule with
        | none => cases hy
        | some rule =>
          dsimp only at hy
          split at hy
          · cases hy
          rename_i no
          obtain ⟨⟨t,c⟩,ht,hy⟩ := bind_ok.mp hy
          obtain ⟨_,_,hy⟩ := bind_ok.mp hy
          cases hy
          refine ⟨hr,by simpa using no,rfl,label_ok ht⟩
      · obtain ⟨q',hq,rest⟩ := fields_from hg g mem
        exact ⟨q',.tail _ hq,rest⟩

/-- **Base relocations are right if the list is,** and the loader finds what is in the list. -/
theorem rebased {l : Link} {x : Selected} {a : Assigned} {im : Image} {out : Output} {r : Runtime} {b : ByteArray} {moves : List (Nat × Nat)}
    (hx : x.Fits l) (ha : a.Fits x l im) (covered : Covered l x im) (formed : Formed out r b) (collected : Collected l x a im moves)
    (loads : out.view.fixed = false → ∀ s, s ∈ out.view.relocations.toList ↔ s ∈ moves) : Rebased l out im := by
  intro f n at_ s fs placed own hs size hf g mem
  obtain ⟨q,hq,rule_,lists,offset,target⟩ := fields_from (out := out) hf g mem
  have ⟨m,meant,is⟩ : ∃ m, ((∃ o, x.object f = some o ∧ (x.to o q.target).bind (a.meant x) = some m) ∨
      ∃ name, l.object? f = some (localImport l.options.machine name) ∧ q.target = 1 ∧ (x.names name).bind (a.meant x) = some m) ∧
      m.For out.view.base (g.target,g.correction) := by
    rcases covered.object f n s (by simp [placed]) hs (List.ne_nil_of_mem hq) with h | ⟨name,h,one⟩
    · obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨m,meant,is⟩ := target_meant hx ha ho (covered.symbols f n s hs q hq) target
      exact ⟨m,.inl ⟨o,ho,meant⟩,is⟩
    · obtain ⟨r,hr,_⟩ := bind_ok.mp target
      obtain ⟨held,hn,sense⟩ := hx.cells f name r h (one q hq ▸ hr)
      obtain ⟨m,meant,is⟩ := target_sense hx ha hr sense target
      exact ⟨m,.inr ⟨name,h,one q hq,by simp [hn,meant]⟩,is⟩
  have site : Site l x a im f n at_ (at_+q.offset) q g.rule m := ⟨placed,own,⟨s,hs,size,hq⟩,rule_,lists,meant,rfl⟩
  unfold Field.Moves
  cases fixed : out.view.fixed with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    have loads := loads fixed
    have contains : ∀ p, out.relocations.contains p = true ↔ ∃ k, (p,k) ∈ moves := by
      intro p
      have : out.relocations = .ofList (out.view.relocations.toList.map (·.1)) := by
        have h := formed.read
        unfold output at h
        split at h <;> obtain ⟨_,_,h⟩ := bind_ok.mp h <;> simp only [pure,Except.pure,Except.ok.injEq] at h <;> rw [← h]
      rw [this]
      simp [← loads]
    obtain ⟨w,hw,listed⟩ := collected.listed _ _ _ _ _ _ _ site
    rw [is.rebase,hw,offset]
    cases w with
    | none =>
      refine Bool.eq_false_iff.mpr fun h => ?_
      obtain ⟨k,h⟩ := (contains _).mp h
      obtain ⟨j,h⟩ := collected.only _ _ _ _ _ _ _ _ site h
      rw [hw] at h
      cases h
    | some k =>
      have h := listed k rfl
      exact ⟨(formed.sound.relocations.pointers _ ((loads _).mpr h)).1,(contains _).mpr ⟨k,h⟩⟩

end PeLink.Meaning
