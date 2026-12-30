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
        return some ⟨q.offset,rule,target,q.addend,← CoreLink.field s.data q.offset rule.field.width,correction,l.absent f q.target⟩) = .ok fs →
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

/-- Every field of the claim is one that Bald computes, for the same. -/
theorem field_site {l : Link} {x : Selected} {a : Assigned} {im : Image} {out : Output} (hx : x.Fits l) (ha : a.Fits x l im) (covered : Covered l x im)
    {f n at_ : Nat} {s : Section} {fs : List Field} (placed : im.at (.part f n) = some at_)
    (own : ((l.pointer? f n).any fun slot => im.at slot == some at_) = false) (hs : l.section? f n = some s) (size : s.size ≠ 0)
    (hf : l.fields out im f s = .ok fs) {g : Field} (mem : g ∈ fs) :
    ∃ q m, Site l x a im f n at_ (at_+q.offset) q g.rule m ∧ g.offset = q.offset ∧ m.For out.view.base (g.target,g.correction) := by
  obtain ⟨q,hq,rule_,lists,offset,target⟩ := fields_from (out := out) hf g mem
  have ⟨m,meant,is⟩ : ∃ m, ((∃ o, x.object f = some o ∧ (x.to o q.target).bind (a.meant x) = some m) ∨
      ∃ name, l.object? f = some (localImport l.options.machine name) ∧ q.target = 1 ∧ (x.names name).bind (a.meant x) = some m) ∧
      m.For out.view.base (g.target,g.correction) := by
    rcases covered.object f n s (by simp [placed]) hs (List.ne_nil_of_mem hq) with h | ⟨name,h,one⟩
    · obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨m,meant,is⟩ := target_meant hx ha ho (covered.symbols f n s hs q hq) target
      exact ⟨m,.inl ⟨o,ho,meant⟩,is⟩
    · obtain ⟨r,hr,_⟩ := bind_ok.mp target
      obtain ⟨held,hn,sense⟩ := (hx.cells f name h).2 r (one q hq ▸ hr)
      obtain ⟨m,meant,is⟩ := target_sense hx ha hr sense target
      exact ⟨m,.inr ⟨name,h,one q hq,by simp [hn,meant]⟩,is⟩
  exact ⟨q,m,⟨placed,own,⟨s,hs,size,hq⟩,rule_,lists,meant,rfl⟩,offset,is⟩

/-- **Base relocations are right if the list is,** and the loader finds what is in the list. -/
theorem rebased {l : Link} {x : Selected} {a : Assigned} {im : Image} {out : Output} {r : Runtime} {b : ByteArray} {moves : List (Nat × Nat)}
    (hx : x.Fits l) (ha : a.Fits x l im) (covered : Covered l x im) (formed : Formed out r b) (collected : Collected l x a im moves)
    (loads : out.view.fixed = false → ∀ s, s ∈ out.view.relocations.toList ↔ s ∈ moves) : Rebased l out im := by
  intro f n at_ s fs placed own hs size hf g mem
  obtain ⟨q,m,site,offset,is⟩ := field_site hx ha covered placed own hs size hf mem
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

/-! ## The list, section by section -/

/-- What two fields at one address need is the same. The first three conditions are about the inputs: a field starts inside its section, and
no other has the same offset. The last is about copies of read-only contents that the linker folded into one. -/
structure Lone (l : Link) (x : Selected) (a : Assigned) (im : Image) : Prop where
  inside : ∀ f n s, l.section? f n = some s → ∀ q ∈ s.fixups.toList, q.offset < s.size
  single : ∀ f n s, l.section? f n = some s → ∀ q ∈ s.fixups.toList, ∀ r ∈ s.fixups.toList,
    l.rule? q ≠ .ok none → l.rule? r ≠ .ok none → q.offset = r.offset → q = r
  folded : ∀ f n at_ p q rule m f' n' at_' q' rule' m', l.options.folds = true → (f,n) ≠ (f',n') → Site l x a im f n at_ p q rule m →
    Site l x a im f' n' at_' p q' rule' m' → m.rebase rule = m'.rebase rule'

/-- The memory of a section with fields that is not just a pointer. -/
private theorem Site.span {l : Link} {x : Selected} {a : Assigned} {im : Image} {f n at_ p : Nat} {q : Fixup} {rule : Reloc.Rule} {m : Meant}
    (h : Site l x a im f n at_ p q rule m) {s : Section} (hs : l.section? f n = some s) : ∃ use, l.span? im (.part f n,at_) = some ⟨at_,s.size,use⟩ ∧
      (use ≠ .alone → use = .shared ∧ l.options.folds = true) := by
  obtain ⟨t,ht,size,_⟩ := h.mem
  cases hs.symm.trans ht
  unfold Link.span?
  simp only [h.own,Bool.false_eq_true,ite_false,hs,Option.bind_some,size]
  refine ⟨_,rfl,fun h => ?_⟩
  split at h
  · exact absurd rfl h
  · rename_i no
    rw [ite_eq_right no]
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true',Bool.not_eq_false] at no
    exact ⟨rfl,by simpa using no.2⟩

private theorem either {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → ∀ {x y}, x ∈ l → y ∈ l → x ≠ y → R x y ∨ R y x
  | [], _, _, _, h, _, _ => by cases h
  | z :: l, h, x, y, hx, hy, ne => by
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | inx <;> rcases List.mem_cons.mp hy with rfl | iny
    · exact absurd rfl ne
    · exact .inl (first _ iny)
    · exact .inr (first _ inx)
    · exact either rest inx iny ne

private theorem pair_apart {im : Image} {g : Thing × Nat → Option Span} {t u : Thing} {b c : Nat} {v w : Span}
    (apart : (im.place.toList.filterMap g).Pairwise Compatible) (ht : im.at t = some b) (hu : im.at u = some c) (ne : t ≠ u)
    (hv : g (t,b) = some v) (hw : g (u,c) = some w) : Compatible v w := by
  have mt : (t,b) ∈ im.place.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ht
  have mu : (u,c) ∈ im.place.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hu
  rcases either (List.pairwise_filterMap.mp apart) mt mu (by simp [ne]) with h | h
  · exact h _ hv _ hw
  · rcases h _ hw _ hv with h | h | ⟨h,k⟩
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨h.symm,h ▸ k⟩)

/-- Two fields at one address agree on whether the loader has to correct it. -/
theorem sites_agree {l : Link} {x : Selected} {a : Assigned} {im : Image} {kept : Thing → Bool} (hx : x.Fits l) (places : Places l kept im) (lone : Lone l x a im)
    {f n at_ p : Nat} {q : Fixup} {rule : Reloc.Rule} {m : Meant} {f' n' at_' : Nat} {q' : Fixup} {rule' : Reloc.Rule} {m' : Meant}
    (one : Site l x a im f n at_ p q rule m) (two : Site l x a im f' n' at_' p q' rule' m') : m.rebase rule = m'.rebase rule' := by
  by_cases same : (f,n) = (f',n')
  · cases same
    cases Option.some.inj (one.placed.symm.trans two.placed)
    obtain ⟨s,hs,_,mem⟩ := one.mem
    obtain ⟨t,ht,_,mem'⟩ := two.mem
    cases hs.symm.trans ht
    have := one.at_.symm.trans two.at_
    cases lone.single f n s hs q mem q' mem' (by simp [one.rule_]) (by simp [two.rule_]) (by omega)
    cases Option.some.inj (Except.ok.inj (one.rule_.symm.trans two.rule_))
    have : m = m' := by
      rcases one.meant with ⟨o,ho,h⟩ | ⟨name,ho,_,h⟩ <;> rcases two.meant with ⟨o',ho',h'⟩ | ⟨name',ho',_,h'⟩
      · cases ho.symm.trans ho'
        exact Option.some.inj (h.symm.trans h')
      · rw [(hx.cells _ _ ho').1] at ho; cases ho
      · rw [(hx.cells _ _ ho).1] at ho'; cases ho'
      · have : name = name' := by
          have := congrArg (fun o : ObjectFile => (o.symbols[1]?).map (·.name)) (Option.some.inj (ho.symm.trans ho'))
          simpa [localImport] using this
        subst this
        exact Option.some.inj (h.symm.trans h')
    rw [this]
  · obtain ⟨s,hs,_,mem⟩ := one.mem
    obtain ⟨s',hs',_,mem'⟩ := two.mem
    obtain ⟨u,hu,shared⟩ := one.span hs
    obtain ⟨u',hu',_⟩ := two.span hs'
    have ne : (Thing.part f n) ≠ .part f' n' := by intro h; cases h; exact same rfl
    have := lone.inside f n s hs q mem
    have := lone.inside f' n' s' hs' q' mem'
    have := one.at_
    have := two.at_
    rcases pair_apart (List.pairwise_append.mp places.apart).1 one.placed two.placed ne hu hu' with h | h | ⟨_,h⟩
    · dsimp only at h; omega
    · dsimp only at h; omega
    · exact lone.folded _ _ _ _ _ _ _ _ _ _ _ _ _ (shared h).2 same one two

/-- **So it is enough that the list has what the fields need, and that the rest is elsewhere:** the slots, jumps and tables of the linker. -/
theorem collected {l : Link} {x : Selected} {a : Assigned} {im : Image} {kept : Thing → Bool} {moves others : List (Nat × Nat)} (hx : x.Fits l) (places : Places l kept im)
    (lone : Lone l x a im) (fits : ∀ f n at_ p q rule m, Site l x a im f n at_ p q rule m → ∃ r, m.rebase rule = .ok r)
    (list : ∀ p k, (p,k) ∈ moves ↔ (∃ f n at_ q rule m, Site l x a im f n at_ p q rule m ∧ m.rebase rule = .ok (some k)) ∨ (p,k) ∈ others)
    (elsewhere : ∀ f n at_ p q rule m k, Site l x a im f n at_ p q rule m → (p,k) ∉ others) : Collected l x a im moves where
  listed f n at_ p q rule m site := by
    obtain ⟨r,hr⟩ := fits _ _ _ _ _ _ _ site
    exact ⟨r,hr,fun k is => (list p k).mpr (.inl ⟨f,n,at_,q,rule,m,site,is ▸ hr⟩)⟩
  only f n at_ p q rule m k site mem := by
    rcases (list p k).mp mem with ⟨_,_,_,_,_,_,other,h⟩ | h
    · exact ⟨k,(sites_agree hx places lone site other).trans h⟩
    · exact absurd h (elsewhere _ _ _ _ _ _ _ _ site)

/-- What one relocated field adds to the list. `FieldSection` proves that Bald adds this for each relocation of a section. -/
def Link.adds (l : Link) (at_ : Nat) (q : Fixup) (m : Meant) : List (Nat × Nat) :=
  match l.rule? q with
  | .ok (some own) => match m.rebase own with | .ok (some k) => [(at_+q.offset,k)] | _ => []
  | _ => []

/-- A field with a rule that is not for the list of exception handlers, in one of these sections (file, number and address). -/
def Link.Swept (l : Link) (parts : List (Nat × Nat × Nat)) (f n at_ p : Nat) (q : Fixup) : Prop :=
  (f,n,at_) ∈ parts ∧ (∃ s, l.section? f n = some s ∧ q ∈ s.fixups.toList) ∧ (∃ rule, l.rule? q = .ok (some rule)) ∧ l.lists f q = false ∧ p = at_+q.offset

/-- **The sections that Bald goes through** when it writes the file, and what it computes their fields for. -/
structure Sweeps (l : Link) (x : Selected) (a : Assigned) (im : Image) (parts : List (Nat × Nat × Nat)) (mean : Nat → Nat → Fixup → Meant) : Prop where
  /-- What Bald computes for a field says the same about the list as the claim, wherever the image has a field of an input. Bald also writes sections that have no
  address in the image: exception rows, and what nothing needs in a link that keeps it. Their fields are elsewhere, or a folded copy shares them. -/
  agree : ∀ f n at_ p q rule, l.Swept parts f n at_ p q → l.rule? q = .ok (some rule) → ∀ f' n' at_' q' rule' m, Site l x a im f' n' at_' p q' rule' m →
    (mean f n q).rebase rule = m.rebase rule'
  /-- No field is left out. Of sections that are folded into one, Bald writes one copy. -/
  every : ∀ f n at_ p q rule m, Site l x a im f n at_ p q rule m → ∃ f' n' at_' q', l.Swept parts f' n' at_' p q'
  /-- A field for the list of exception handlers is not at the place of another. -/
  handlers : ∀ f n at_ p q rule m, Site l x a im f n at_ p q rule m → ∀ f' n' at_' s q', (f',n',at_') ∈ parts → l.section? f' n' = some s →
    q' ∈ s.fixups.toList → l.lists f' q' = true → at_'+q'.offset ≠ p

/-- **For a section with an address in the image** it is enough that Bald computes its fields for what their symbols stand for. The others must be elsewhere. -/
theorem swept_agree {l : Link} {x : Selected} {a : Assigned} {im : Image} {kept : Thing → Bool} {parts : List (Nat × Nat × Nat)} {mean : Nat → Nat → Fixup → Meant}
    (hx : x.Fits l) (places : Places l kept im) (lone : Lone l x a im) (sites : ∀ f n at_ p q rule, l.Swept parts f n at_ p q → l.rule? q = .ok (some rule) →
      Site l x a im f n at_ p q rule (mean f n q) ∨ ∀ f' n' at_' q' rule' m, ¬ Site l x a im f' n' at_' p q' rule' m)
    {f n at_ p : Nat} {q : Fixup} {rule : Reloc.Rule} (swept : l.Swept parts f n at_ p q) (own : l.rule? q = .ok (some rule)) {f' n' at_' : Nat} {q' : Fixup}
    {rule' : Reloc.Rule} {m : Meant} (site : Site l x a im f' n' at_' p q' rule' m) : (mean f n q).rebase rule = m.rebase rule' := by
  rcases sites _ _ _ _ _ _ swept own with h | h
  · exact sites_agree hx places lone h site
  · exact absurd site (h _ _ _ _ _ _)

/-- **The list is right if Bald goes through all sections,** each adds what its fields need, and the rest of the list is elsewhere. -/
theorem swept_collected {l : Link} {x : Selected} {a : Assigned} {im : Image} {parts : List (Nat × Nat × Nat)}
    {mean : Nat → Nat → Fixup → Meant} {moves others : List (Nat × Nat)}
    (sweeps : Sweeps l x a im parts mean) (fits : ∀ f n at_ p q rule m, Site l x a im f n at_ p q rule m → ∃ r, m.rebase rule = .ok r)
    (list : ∀ e, e ∈ moves ↔ (∃ part ∈ parts, ∃ s, l.section? part.1 part.2.1 = some s ∧ ∃ q ∈ s.fixups.toList, e ∈ l.adds part.2.2 q (mean part.1 part.2.1 q)) ∨
      e ∈ others)
    (elsewhere : ∀ f n at_ p q rule m k, Site l x a im f n at_ p q rule m → (p,k) ∉ others) : Collected l x a im moves where
  listed f n at_ p q rule m site := by
    obtain ⟨r,hr⟩ := fits _ _ _ _ _ _ _ site
    refine ⟨r,hr,fun k is => (list (p,k)).mpr (.inl ?_)⟩
    subst is
    obtain ⟨f',n',at_',q',swept⟩ := sweeps.every _ _ _ _ _ _ _ site
    obtain ⟨mem,⟨s,hs,hq⟩,⟨rule',hr'⟩,_,at_eq⟩ := id swept
    have same := (sweeps.agree _ _ _ _ _ _ swept hr' _ _ _ _ _ _ site).trans hr
    exact ⟨_,mem,s,hs,q',hq,by simp [Link.adds,hr',same,at_eq]⟩
  only f n at_ p q rule m k site mem := by
    rcases (list (p,k)).mp mem with ⟨⟨f',n',at_'⟩,part,s,hs,q',hq,added⟩ | h
    · unfold Link.adds at added
      split at added
      · rename_i rule' hr'
        split at added
        · rename_i j hj
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp added)
          cases listed : l.lists f' q' with
          | true => exact absurd rfl (sweeps.handlers _ _ _ _ _ _ _ site _ _ _ _ _ part hs hq listed)
          | false =>
            exact ⟨k,(sweeps.agree f' n' at_' _ q' rule' ⟨part,⟨s,hs,hq⟩,⟨_,hr'⟩,listed,rfl⟩ hr' _ _ _ _ _ _ site).symm.trans hj⟩
        · cases added
      · cases added
    · exact absurd h (elsewhere _ _ _ _ _ _ _ _ site)

/-- **A pointer that the linker makes** needs its own address in the list if it holds an address in the image, and nothing otherwise.
`LocalPointers` proves that Bald's writer adds this. -/
theorem cell_adds {l : Link} {s : Section} {name : String} (hs : (localImport l.options.machine name).sections[0]? = some s) {at_ : Nat} {q : Fixup}
    (hq : q ∈ s.fixups.toList) (m : Meant) : l.adds at_ q m = match m with
      | .number _ => []
      | _ => [(at_,if l.options.machine = .i386 then 3 else 10)] := by
  cases Option.some.inj ((show (localImport l.options.machine name).sections[0]? = some _ from rfl).symm.trans hs)
  obtain rfl := List.mem_singleton.mp hq
  unfold Link.adds Link.rule?
  cases l.options.machine <;> cases m <;> rfl

/-- What the linker writes for itself lies in these places (start and size): jumps, slots and tables. No section of an input does. -/
def Link.Aside (l : Link) (im : Image) (areas : List (Nat × Nat)) : Prop :=
  ∀ f n at_ s, im.at (.part f n) = some at_ → ((l.pointer? f n).any fun slot => im.at slot == some at_) = false → l.section? f n = some s → s.size ≠ 0 →
    ∀ a ∈ areas, at_+s.size ≤ a.1 ∨ a.1+a.2 ≤ at_

/-- **So its base relocations are at no field of an input.** -/
theorem aside_elsewhere {l : Link} {x : Selected} {a : Assigned} {im : Image} {areas : List (Nat × Nat)} {others : List (Nat × Nat)} (lone : Lone l x a im)
    (aside : l.Aside im areas) (inside : ∀ e ∈ others, ∃ r ∈ areas, r.1 ≤ e.1 ∧ e.1 < r.1+r.2) :
    ∀ f n at_ p q rule m k, Site l x a im f n at_ p q rule m → (p,k) ∉ others := by
  intro f n at_ p q rule m k site mem
  obtain ⟨s,hs,size,hq⟩ := site.mem
  obtain ⟨r,area,low,high⟩ := inside _ mem
  have := site.at_
  have := lone.inside f n s hs q hq
  rcases aside f n at_ s site.placed site.own hs size r area with h | h <;> dsimp only at low high <;> omega

/-! ## Corrections -/

/-- **What the list for MinGW's startup code owes.** The addresses of the layout have it (`Assigned.corrections`). -/
structure Corrects (l : Link) (x : Selected) (a : Assigned) (im : Image) (out : Output) : Prop where
  /-- Each use of a DLL's data that its file does not know to be such is in it, with its slot and width. -/
  listed : ∀ f n at_ p q rule slot, Site l x a im f n at_ p q rule (.corrected slot) → (slot,p,8*rule.field.width) ∈ a.corrections
  /-- The names for its start and end lead to it in the file. -/
  made : ∀ name at_, a.made name = some at_ → l.Made out im name at_
  found : a.corrections ≠ [] → (a.made (l.options.machine.decorate listStart)).isSome = true
  /-- No field is corrected twice. -/
  once : (a.corrections.map fun c => (c.2.1,c.2.2/8)).Pairwise Apart

/-- **Corrections are right if that list is.** -/
theorem corrected {l : Link} {x : Selected} {a : Assigned} {im : Image} {out : Output} (hx : x.Fits l) (ha : a.Fits x l im) (covered : Covered l x im)
    (corrects : Corrects l x a im out) : Corrected l out im where
  listed f n at_ s fs placed own hs size hf g mem := by
    obtain ⟨q,m,site,offset,is⟩ := field_site hx ha covered placed own hs size hf mem
    cases m with
    | address | number => have h := is; simp only [Meant.For] at h; simp [h]
    | corrected slot =>
      have h := is.2.2
      rw [h,ha.corrections,offset]
      simpa using corrects.listed _ _ _ _ _ _ _ site
  made name at_ h := corrects.made name at_ (ha.made name ▸ h)
  found h := by rw [ha.made]; exact corrects.found (ha.corrections ▸ h)
  once := ha.corrections ▸ corrects.once

/-- MinGW's startup code finds the rows that the linker wrote. The first one is the version of the format, and `CorrectionRows` proves that
Bald's writer leaves these words. -/
theorem corrections_read {out : Output} {start : Nat} {rows : List (Nat × Nat × Nat)}
    (here : ∀ (i : Nat) (r : Nat × Nat × Nat), ((0,0,1) :: rows)[i]? = some r → out.number? (start+12*i) 4 = some r.1 ∧
      out.number? (start+12*i+4) 4 = some r.2.1 ∧ out.number? (start+12*i+8) 4 = some r.2.2) :
    out.corrections start (start+12*(rows.length+1)) = some rows := by
  obtain ⟨a,b,c⟩ := here 0 _ rfl
  simp only [Nat.mul_zero,Nat.add_zero] at a b c
  have each : ∀ i ∈ List.range rows.length, (do
      let p := start+12*(i+1)
      return (← out.number? p 4,← out.number? (p+4) 4,← out.number? (p+8) 4) : Option (Nat × Nat × Nat)) = rows[i]? := by
    intro i mem
    have lt := List.mem_range.mp mem
    obtain ⟨a,b,c⟩ := here (i+1) rows[i] (by simp [lt])
    simp [a,b,c,lt]
  unfold Output.corrections
  rw [ite_eq_right (by omega),ite_eq_right (by simp [a,b,c]; omega),show (start+12*(rows.length+1)-start)/12-1 = rows.length by omega]
  have all : ∀ (f : Nat → Option (Nat × Nat × Nat)) (n : Nat), n ≤ rows.length → (∀ i ∈ List.range n, f i = rows[i]?) →
      (List.range n).mapM f = some (rows.take n) := by
    intro f n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro le eq
      rw [List.range_succ,List.mapM_append,ih (by omega) fun i h => eq i (by simp at h ⊢; omega)]
      have last := eq n (by simp)
      rw [List.getElem?_eq_getElem (by omega)] at last
      rw [List.take_add_one,List.getElem?_eq_getElem (show n < rows.length by omega)]
      simp only [List.mapM_cons,List.mapM_nil,last]
      rfl
  simpa using all _ rows.length (Nat.le_refl _) each

end PeLink.Meaning
