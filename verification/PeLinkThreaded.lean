import PeLinkTabled

/-! Thread-local data are in the template, from the order of their sections and the two ends that `_tls_used` names. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

private theorem follows_after {l : Link} {x : Output} {space : Bool} : ∀ {rest : List (Member × Nat)} {a : Nat}, (∀ q ∈ rest, 0 < l.align q.1.section_) →
    l.Follows x space a rest → ∀ q ∈ rest, a ≤ q.2
  | (m,b) :: rest, a, pos, h, q, mem => by
    have le : a ≤ b := by
      rcases h.1 with h | h
      · rw [h]
        have pos : 0 < l.align m.section_ := pos (m,b) List.mem_cons_self
        have := Nat.div_add_mod (a+l.align m.section_-1) (l.align m.section_)
        have := Nat.mod_lt (a+l.align m.section_-1) pos
        rw [up,Nat.mul_comm]
        omega
      · exact h.2.1
    rcases List.mem_cons.mp mem with rfl | mem
    · exact le
    · have := follows_after (fun q hq => pos q (List.mem_cons_of_mem _ hq)) h.2 q mem
      omega

/-- In a table, what comes first is at the lower address. -/
theorem Link.Listed.rises {l : Link} {x : Output} {im : Image} {name : String} {ms : List Member} {places : List (Member × Nat)} (pos : ∀ m ∈ ms, 0 < l.align m.section_)
    (h : l.Listed x im name ms places) : places.Pairwise fun p q => p.2+p.1.section_.size ≤ q.2 := by
  have pos : ∀ q ∈ places, 0 < l.align q.1.section_ := fun q hq => pos _ (h.known q hq).1
  have go : ∀ {rest : List (Member × Nat)} {a : Nat}, (∀ q ∈ rest, 0 < l.align q.1.section_) → l.Follows x (l.spaced name) a rest → rest.Pairwise fun p q => p.2+p.1.section_.size ≤ q.2 := by
    intro rest
    induction rest with
    | nil => exact fun _ _ => .nil
    | cons p rest ih =>
      intro a pos h
      have pos := fun q hq => pos q (List.mem_cons_of_mem p hq)
      exact .cons (follows_after pos h.2) (ih pos h.2)
  have := h.follows
  cases places with
  | nil => exact .nil
  | cons p rest =>
    have pos := fun q hq => pos q (List.mem_cons_of_mem p hq)
    exact .cons (follows_after pos this) (go pos this)

private theorem pair {α : Type} {R : α → α → Prop} {xs : List α} (h : xs.Pairwise R) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) : x = y ∨ R x y ∨ R y x := by
  induction h with
  | nil => cases hx
  | cons all _ ih =>
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact .inl (ex.trans ey.symm)
    · exact .inr (.inl (ex ▸ all _ hy'))
    · exact .inr (.inr (ey ▸ all _ hx'))
    · exact ih hx' hy'

/-- What `Link.leads` found. -/
structure Lead (l : Link) (f : Nat) (s : Section) (at_ : Nat) (c : Nat × Nat × Nat) (q : Fixup) (r : Reloc.Rule) (o : Nat) (t : Section) : Prop where
  field : q ∈ s.fixups.toList
  offset : q.offset = at_
  does : l.rule? q = .ok (some r)
  address : r.formula = .address
  to : l.referent f q.target = .ok (.place (.part c.1 c.2.1) o)
  section_ : l.section? c.1 c.2.1 = some t
  value : (c.2.2 : Int) = o+q.addend+r.field.read (Relr.Elf.number s.data at_ l.options.machine.width)
  inside : c.2.2 ≤ t.size

theorem leads_is {l : Link} {f : Nat} {s : Section} {at_ : Nat} {c : Nat × Nat × Nat} (h : l.leads f s at_ = some c) : ∃ q rule o t, Lead l f s at_ c q rule o t := by
  unfold Link.leads at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨q,hq,h⟩ := h
  split at h
  · rename_i rule hr
    split at h
    · rename_i g m o ht
      obtain ⟨t,hs,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i ok
        cases h
        obtain ⟨formula,_,pos,le⟩ := ok
        have found := List.find?_some hq
        exact ⟨q,rule,o,t,List.mem_of_find?_eq_some hq,by simpa using found,hr,formula,ht,hs,Int.toNat_of_nonneg pos,by simp only; omega⟩
      · cases h
    · cases h
  · cases h

theorem template_is {l : Link} {a b : Nat × Nat × Nat} (h : l.template = some (a,b)) :
    ∃ f n offset s, l.named l.threads = .ok (.place (.part f n) offset) ∧ l.section? f n = some s ∧ l.leads f s offset = some a ∧
      l.leads f s (offset+l.options.machine.width) = some b := by
  unfold Link.template at h
  split at h
  · rename_i f n offset named
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨s,hs,a',ha,b',hb,h⟩ := h
    cases h
    exact ⟨f,n,offset,s,named,hs,ha,hb⟩
  · cases h

/-- Which of the inputs' sections `c` is. -/
def Member.Is (m : Member) (c : Nat × Nat × Nat) : Prop := m.file = c.1 ∧ m.number = c.2.1

/-- **What the directory owes.** The two ends are where the inputs say, and the alignment is enough. -/
structure Templated (l : Link) (x : Output) (im : Image) (ms : List Member) (a b : Nat × Nat × Nat) (t : Tls) : Prop where
  tls : x.view.tls = some t
  start : ∃ s ∈ ms, s.Is a ∧ ∃ c, im.at (.part a.1 a.2.1) = some c ∧ t.start = c+a.2.2
  stop : ∃ e ∈ ms, e.Is b ∧ ∃ c, im.at (.part b.1 b.2.1) = some c ∧ t.stop = c+b.2.2
  aligned : ∀ m ∈ ms, (im.at (.part m.file m.number)).isSome = true → l.align m.section_ ≤ t.align

/-- **Thread-local data are in the template**, unless the inputs put them outside. -/
theorem threaded {l : Link} {x : Output} {im : Image} {ms : List Member} {places : List (Member × Nat)} {a b : Nat × Nat × Nat} {t : Tls}
    (own : ∀ m ∈ ms, l.section? m.file m.number = some m.section_) (pos : ∀ m ∈ ms, 0 < l.align m.section_) (listed : l.Listed x im ".tls" ms places) (machine : x.view.machine = l.options.machine)
    (ends : l.template = some (a,b)) (h : Templated l x im ms a b t) : ∀ p ∈ im.places ms, l.within ms p.1 = true → l.Threaded x p := by
  intro p mem within
  obtain ⟨m,hm,is⟩ := List.mem_filterMap.mp mem
  obtain ⟨at_,hat,rfl⟩ := Option.map_eq_some_iff.mp is
  -- Each member of the table is among the places, with its own section.
  have find : ∀ m ∈ ms, ∀ v, im.at (.part m.file m.number) = some v → ∃ q ∈ places, q.1 ∈ ms ∧ q.1.file = m.file ∧ q.1.number = m.number ∧ q.1.section_ = m.section_ ∧ q.2 = v := by
    intro m hm v hv
    obtain ⟨q,hq,f,n,e⟩ := listed.all m hm
    have mine := (listed.known q hq).1
    refine ⟨q,hq,mine,f,n,?_,Option.some.inj (e.symm.trans hv)⟩
    have := own _ mine
    rw [f,n,own m hm] at this
    exact (Option.some.inj this).symm
  obtain ⟨s,hs,⟨sf,sn⟩,c,hc,start⟩ := h.start
  obtain ⟨e,he,⟨ef,en⟩,d,hd,stop⟩ := h.stop
  obtain ⟨p,hp,_,pf,pn,ps,pv⟩ := find m hm at_ hat
  obtain ⟨u,hu,_,uf,un,us,uv⟩ := find s hs c (by rw [sf,sn]; exact hc)
  obtain ⟨v,hv,_,vf,vn,vs,vv⟩ := find e he d (by rw [ef,en]; exact hd)
  have ordered := List.pairwise_map.mp listed.ordered
  have both := ordered.and (listed.rises pos)
  unfold Link.within at within
  rw [ends] at within
  simp only [Option.all_some,Bool.and_eq_true] at within
  have before_same : ∀ {p q p' q' : Member}, p.file = p'.file → p.number = p'.number → p.section_ = p'.section_ → q.file = q'.file → q.number = q'.number → q.section_ = q'.section_ →
      l.before ".tls" p q = l.before ".tls" p' q' := by
    intro p q p' q' a b c d e f
    obtain ⟨_,_,_,_⟩ := p
    obtain ⟨_,_,_,_⟩ := q
    obtain ⟨_,_,_,_⟩ := p'
    obtain ⟨_,_,_,_⟩ := q'
    dsimp only at a b c d e f
    subst a b c d e f
    rfl
  have low : t.start ≤ at_ := by
    rw [start]
    by_cases same : m.file = a.1 ∧ m.number = a.2.1
    · have zero := within.1
      rw [ite_eq_left (by simp [same])] at zero
      rw [same.1,same.2,hc] at hat
      cases hat
      simp at zero; omega
    · have not_ := within.1
      rw [ite_eq_right (by simpa using same)] at not_
      rcases pair both hp hu with e | ⟨b1,_⟩ | ⟨_,r⟩
      · exact absurd ⟨by rw [← pf,e,uf,sf],by rw [← pn,e,un,sn]⟩ same
      · rw [before_same pf pn ps uf un us] at b1
        simp only [Bool.not_eq_true',List.any_eq_false] at not_
        exact absurd (by simp [sf,sn,b1]) (not_ s hs)
      · rw [uv,pv,us] at r
        obtain ⟨_,_,_,_,_,_,lead,_⟩ := template_is ends
        obtain ⟨_,_,_,z,lead⟩ := leads_is lead
        have inside := lead.inside
        have same := lead.section_
        rw [← sf,← sn,own s hs] at same
        cases same
        omega
  have high : at_+m.section_.size ≤ t.stop+l.options.machine.width := by
    rw [stop]
    by_cases same : m.file = b.1 ∧ m.number = b.2.1
    · have fits := within.2
      rw [ite_eq_left (by simp [same])] at fits
      rw [same.1,same.2,hd] at hat
      cases hat
      simp at fits; omega
    · have not_ := within.2
      rw [ite_eq_right (by simpa using same)] at not_
      rcases pair both hp hv with e | ⟨_,r⟩ | ⟨b1,_⟩
      · exact absurd ⟨by rw [← pf,e,vf,ef],by rw [← pn,e,vn,en]⟩ same
      · rw [pv,vv,ps] at r; omega
      · rw [before_same vf vn vs pf pn ps] at b1
        simp only [Bool.not_eq_true',List.any_eq_false] at not_
        exact absurd (by simp [ef,en,b1]) (not_ e he)
  unfold Link.Threaded
  simp only [h.tls,Option.any_some,decide_eq_true_eq,machine]
  exact ⟨low,by omega,.inl (h.aligned m hm (by rw [hat]; rfl))⟩

end PeLink.Meaning
