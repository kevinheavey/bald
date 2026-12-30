import PeLinkTabled
import PeLinkMembers
import PeLinkFields
import PeLinkStored

/-! Thread-local data are in the template, from the order of their sections and the two ends that `_tls_used` names. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr
open Std (HashMap)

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

private theorem among {l : Link} {ms : List Member} (own : ∀ m ∈ ms, l.section? m.file m.number = some m.section_) {p : Member} (h : p.Among ms) :
    l.section? p.file p.number = some p.section_ := by
  obtain ⟨m,hm,a,b,c⟩ := h
  rw [← a,← b,← c]; exact own m hm

/-- In a table of one kind, what comes first is at the lower address. -/
theorem Link.Listed.rises {l : Link} {x : Output} {im : Image} {name : String} {ms : List Member} {places : List (Member × Nat)} (own : ∀ m ∈ ms, l.section? m.file m.number = some m.section_)
    (pos : ∀ f n s, l.section? f n = some s → 0 < l.align s) (one : ∀ s, l.kind name s = 0) (h : l.Listed x im name ms places) : places.Pairwise fun p q => p.2+p.1.section_.size ≤ q.2 := by
  have pos : ∀ q ∈ places, 0 < l.align q.1.section_ := fun q hq => pos _ _ _ (among own (h.known q hq).1)
  have go : ∀ {rest : List (Member × Nat)} {a : Nat}, (∀ q ∈ rest, 0 < l.align q.1.section_) → l.Follows x (l.spaced name) a rest → rest.Pairwise fun p q => p.2+p.1.section_.size ≤ q.2 := by
    intro rest
    induction rest with
    | nil => exact fun _ _ => .nil
    | cons p rest ih =>
      intro a pos h
      have pos := fun q hq => pos q (List.mem_cons_of_mem p hq)
      exact .cons (follows_after pos h.2) (ih pos h.2)
  have := h.follows 0
  rw [List.filter_eq_self.mpr fun p _ => by simp [one]] at this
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
  whole : ∃ fit, r.field = .bytes l.options.machine.width fit
  to : l.referent f q.target = .ok (.place (.part c.1 c.2.1) o)
  section_ : l.section? c.1 c.2.1 = some t
  plain : l.threadLocal c.1 c.2.1 t = true
  called : (t.name == ".tls" || t.name.startsWith ".tls$") = true
  value : (c.2.2 : Int) = o+q.addend+r.field.read (Elf.number s.data at_ l.options.machine.width)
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
      simp only [Option.ite_none_right_eq_some,Option.some.injEq] at h
      obtain ⟨⟨called,formula,bytes,width,plain,pos,le⟩,rfl⟩ := h
      have whole : ∃ fit, rule.field = .bytes l.options.machine.width fit := by
        cases e : rule.field <;> rw [e] at bytes width <;> simp at bytes
        exact ⟨_,by rw [← width]; rfl⟩
      have found := List.find?_some hq
      exact ⟨q,rule,o,t,List.mem_of_find?_eq_some hq,by simpa using found,hr,formula,whole,ht,hs,plain,called,Int.toNat_of_nonneg pos,by simp only; omega⟩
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
    (own : ∀ m ∈ ms, l.section? m.file m.number = some m.section_) (pos : ∀ f n s, l.section? f n = some s → 0 < l.align s) (listed : l.Listed x im ".tls" ms places) (machine : x.view.machine = l.options.machine)
    (ends : l.template = some (a,b)) (h : Templated l x im ms a b t) : ∀ p ∈ im.places ms, l.within ms p.1 = true → l.Threaded x p := by
  intro p mem within
  obtain ⟨m,hm,is⟩ := List.mem_filterMap.mp mem
  obtain ⟨at_,hat,rfl⟩ := Option.map_eq_some_iff.mp is
  -- Each member of the table is among the places, with its own section.
  have find : ∀ m ∈ ms, ∀ v, im.at (.part m.file m.number) = some v → ∃ q ∈ places, q.1.file = m.file ∧ q.1.number = m.number ∧ q.1.section_ = m.section_ ∧ q.2 = v := by
    intro m hm v hv
    obtain ⟨q,hq,f,n,e⟩ := listed.all m hm
    have this := among own (listed.known q hq).1
    refine ⟨q,hq,f,n,?_,Option.some.inj (e.symm.trans hv)⟩
    rw [f,n,own m hm] at this
    exact (Option.some.inj this).symm
  obtain ⟨s,hs,⟨sf,sn⟩,c,hc,start⟩ := h.start
  obtain ⟨e,he,⟨ef,en⟩,d,hd,stop⟩ := h.stop
  obtain ⟨p,hp,pf,pn,ps,pv⟩ := find m hm at_ hat
  obtain ⟨u,hu,uf,un,us,uv⟩ := find s hs c (by rw [sf,sn]; exact hc)
  obtain ⟨v,hv,vf,vn,vs,vv⟩ := find e he d (by rw [ef,en]; exact hd)
  have one : ∀ s, l.kind ".tls" s = 0 := fun s => by unfold Link.kind; simp
  have ordered := List.pairwise_map.mp listed.ordered
  have both := (ordered.imp fun h => h ((one _).trans (one _).symm)).and (listed.rises own pos one)
  unfold Link.within at within
  rw [ends] at within
  simp only [Bool.and_eq_true] at within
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

/-! ## What the fields of the directory hold -/

theorem filterMapM_mem {f : α → Result (Option β)} : ∀ {xs : List α} {ys : List β}, xs.filterMapM f = .ok ys →
    ∀ x ∈ xs, ∃ o, f x = .ok o ∧ ∀ y, o = some y → y ∈ ys
  | [], _, _ => by simp
  | x :: xs, ys, h => by
    rw [List.filterMapM_cons] at h
    obtain ⟨o,ho,h⟩ := bind_ok.mp h
    cases o with
    | none =>
      intro z mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨none,ho,by simp⟩
      · exact filterMapM_mem h z mem
    | some y =>
      obtain ⟨zs,hz,h⟩ := bind_ok.mp h
      cases h
      intro z mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨some y,ho,by simp⟩
      · obtain ⟨o,hz',all⟩ := filterMapM_mem hz z mem
        exact ⟨o,hz',fun y e => List.mem_cons_of_mem _ (all y e)⟩

/-- An address that a field asks for, if it is in the image. -/
theorem holds_address {x : Output} {a w base : Nat} {F : Field} {fit : Reloc.Fit} {n : Nat} (rule : F.rule.formula = .address) (field : F.rule.field = .bytes n fit)
    (h : F.Holds x a w) (value : (x.view.base : Int)+F.target.rva+(F.rule.field.read F.old+F.addend) = base) (low : base < 2^(8*n)) : w = base := by
  have calls : F.calls? x a = none := by
    unfold Field.calls?
    have r0 : F.rule ≠ ⟨.relative 0,.branch26⟩ := fun e => by rw [e] at rule; cases rule
    have r1 : ∀ d, F.rule ≠ ⟨.relative 4,d⟩ := fun d e => by rw [e] at rule; cases rule
    rw [ite_eq_right r0,ite_eq_right (fun ⟨h,_⟩ => h.elim (r1 _) (r1 _))]
  rcases h with h | ⟨h,_⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,h,_⟩ | ⟨_,_,_,h,_⟩
  · unfold Reloc.Rule.apply Reloc.Rule.value at h
    rw [rule] at h
    simp only [Reloc.Formula.compute,bind,Except.bind] at h
    rw [field] at h value
    simp only [Reloc.Field.write,bind,Except.bind,value] at h
    split at h
    · rename_i out e
      split at e
      · cases e
      · cases e
        cases h
        unfold Reloc.low
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast low)]
        rfl
    · unfold Reloc.Rule.constant at h
      rw [field] at h
      simp [Except.toOption] at h
  · rw [h] at rule; cases rule
  · rw [calls] at h; cases h
  · rw [calls] at h; cases h
  · rw [h] at rule; cases rule

/-- A number of the contents of a part, as the loader reads it. -/
theorem shown_number {b : ByteArray} {x : Output} (sound : Sound b x.view) (bytes : x.bytes = b) {a size p n : Nat} {d : ByteArray} {r : Region} (h : x.Shows a size d r)
    (pos : 0 < n) (inside : p+n ≤ d.size) : (x.view.memory b).number (a+p) n = .ok (Elf.number d p n) := by
  have found := h.region
  have mem : r ∈ x.view.regions.toList := List.mem_of_find?_eq_some found
  have around := List.find?_some found
  simp only [decide_eq_true_eq] at around
  have fits := h.fits
  have stored := h.stored.resolve_left (by omega)
  rw [stored_number sound mem pos (by omega) (by omega)]
  congr 1
  have same := h.same
  rw [bytes] at same
  unfold Elf.number
  congr 1
  unfold Store.read
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  -- The bytes of the part are the ones that the file has there.
  have cut : ∀ (n at_ : Nat) (d' : ByteArray), d' = b.extract at_ (at_+n) → d'.size = n → ∀ j, j < n → Elf.bytes b (at_+j) = Elf.bytes d' j := by
    rintro n at_ _ rfl len j lt
    have big : at_+j < b.size := by rw [ByteArray.size_extract] at len; omega
    unfold Elf.bytes
    rw [dite_eq_left big,dite_eq_left (by omega)]
    exact congrArg UInt8.toNat (ByteArray.getElem_extract (by omega)).symm
  rw [show r.offset+(a+p-r.address)+i = r.offset+(a-r.address)+(p+i) by omega]
  exact cut _ _ d same rfl (p+i) (by omega)

/-- The address that a pointer of the inputs asks for is what the loader reads there. -/
theorem lead_word {l : Link} {x : Output} {im : Image} {b : ByteArray} {f n a at_ v : Nat} {s t : Section} {c : Nat × Nat × Nat} {q : Fixup} {rule : Reloc.Rule} {o : Nat}
    (sound : Sound b x.view) (bytes : x.bytes = b) (fresh : im.routes = {}) (contents : Contents l x im) (hs : l.section? f n = some s) (ha : im.at (.part f n) = some a)
    (part : ((l.pointer? f n).any fun slot => im.at slot == some a) = false) (lead : Lead l f s at_ c q rule o t)
    (hv : im.at (.part c.1 c.2.1) = some v) (low : x.view.base+(v+c.2.2) < 2^(8*l.options.machine.width)) :
    (x.view.memory b).number (a+at_) l.options.machine.width = .ok (x.view.base+(v+c.2.2)) := by
  have wide : 0 < l.options.machine.width := by unfold Machine.width; split <;> decide
  obtain ⟨s',hs',full,empty⟩ := (contents f n a ha).resolve_left (by rw [part]; simp)
  cases hs.symm.trans hs'
  by_cases zero : s.size = 0
  · have := empty zero
    have field := lead.field
    rw [Array.eq_empty_of_size_eq_zero this] at field
    cases field
  obtain ⟨r,d,shows,_,copied⟩ := full zero
  obtain ⟨fs,hfs,_,_,holds⟩ := copied.fields
  obtain ⟨F,hF,here⟩ := filterMapM_mem hfs q lead.field
  have own : l.lists f q = false := by
    unfold Link.lists
    rw [lead.to]; simp
  obtain ⟨T,target,rva⟩ : ∃ T, l.target x im f q = .ok (T,none) ∧ T.rva = ((v+o : Nat) : Int) := by
    unfold Link.target
    rw [lead.to]
    simp only [bind,Except.bind,reach_at fresh,hv,Option.map_some,must,Option.elim]
    exact ⟨_,rfl,rfl⟩
  simp only [lead.does,bind,Except.bind,own,Bool.false_eq_true,ite_false,target,label,Except.mapError] at hF
  cases old : CoreLink.field s.data q.offset rule.field.width with
  | error => rw [old] at hF; cases hF
  | ok w =>
    rw [old] at hF
    simp only [pure,Except.pure,Except.ok.injEq] at hF
    have mem := here _ hF.symm
    obtain ⟨inside,held⟩ := holds _ mem
    obtain ⟨fit,whole⟩ := lead.whole
    have width : rule.field.width = l.options.machine.width := by rw [whole]; rfl
    have word : w = Elf.number s.data at_ l.options.machine.width := by
      unfold CoreLink.field at old
      split at old
      · cases old; rw [lead.offset,width]
      · cases old
    dsimp only at inside held
    rw [width] at inside held
    rw [← lead.offset,shown_number sound bytes shows wide inside]
    refine congrArg Except.ok (holds_address (base := x.view.base+(v+c.2.2)) lead.address whole held ?_ low)
    dsimp only
    have := lead.value
    rw [word,rva]
    push_cast
    omega

/-! ## The template -/

/-- **The directory for thread-local storage** says what the inputs ask for. `enough` is about the alignment that the linker writes there. `ends_in` is about the
inputs: the two sections that `_tls_used` names are ordinary ones, which the linker keeps. -/
theorem templated {l : Link} {x : Output} {im : Image} {b : ByteArray} {r : Runtime} {c d : Nat × Nat × Nat} (formed : Formed x r b) (bytes : x.bytes = b) (fresh : im.routes = {})
    (machine : x.view.machine = l.options.machine) (contents : Contents l x im) (directed : l.Directed x im 9 l.threads) (ends : l.template = some (c,d))
    (positive : ∀ f n v, im.at (.part f n) = some v → 0 < v)
    (room : ∀ f n s v, l.section? f n = some s → im.at (.part f n) = some v → x.view.base+(v+s.size) < 2^(8*l.options.machine.width))
    (ends_in : ∀ e, e = c ∨ e = d → (im.at (.part e.1 e.2.1)).isSome = true ∧ ∃ m ∈ (l.tables im).getD ".tls" [], m.Is e)
    (enough : ∀ t, x.view.tls = some t → ∀ m ∈ (l.tables im).getD ".tls" [], (im.at (.part m.file m.number)).isSome = true → l.align m.section_ ≤ t.align) :
    ∃ t, Templated l x im ((l.tables im).getD ".tls" []) c d t := by
  obtain ⟨f,n,offset,s,named,hs,lc,ld⟩ := template_is ends
  obtain ⟨q,rule,o,u,leadc⟩ := leads_is lc
  obtain ⟨q',rule',o',u',leadd⟩ := leads_is ld
  obtain ⟨hc,mc⟩ := ends_in c (.inl rfl)
  obtain ⟨hd,md⟩ := ends_in d (.inr rfl)
  obtain ⟨vc,hvc⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨vd,hvd⟩ := Option.isSome_iff_exists.mp hd
  -- The directory is at the address of `_tls_used`.
  unfold Link.Directed at directed
  rw [named] at directed
  have at_ : ∃ a, im.at (.part f n) = some a ∧ (x.view.directory 9).1 = a+offset := by
    unfold Image.reach at directed
    simp only [fresh] at directed
    cases ha : im.at (.part f n) with
    | none => simp [ha] at directed
    | some a => simp [ha] at directed; exact ⟨a,rfl,directed.symm⟩
  obtain ⟨a,ha,dir⟩ := at_
  have pos := positive f n a ha
  have part : ((l.pointer? f n).any fun slot => im.at slot == some a) = false := by
    -- Such a section has one field, and this one has two.
    have : l.pointer? f n = none := by
      have wide : 0 < l.options.machine.width := by unfold Machine.width; split <;> decide
      cases h : l.pointer? f n with
      | none => rfl
      | some =>
        unfold Link.pointer? at h
        rw [hs] at h
        simp only [Option.bind_eq_bind,Option.bind_some] at h
        split at h
        · rename_i only
          have one := leadc.field
          have two := leadd.field
          rw [only,List.mem_singleton] at one two
          have := leadc.offset
          have := leadd.offset
          rw [two,← one] at this
          omega
        · cases h
    rw [this]; rfl
  have roomc := room _ _ _ _ leadc.section_ hvc
  have roomd := room _ _ _ _ leadd.section_ hvd
  have wc := lead_word formed.sound bytes fresh contents hs ha part leadc hvc (by have := leadc.inside; omega)
  have wd := lead_word formed.sound bytes fresh contents hs ha part leadd hvd (by have := leadd.inside; omega)
  have direct : ∃ size, (x.view.memory b).directory 9 = some (a+offset,size) := by
    unfold View.directory at dir
    show ∃ size, (do let d ← x.view.directories[9]?; if d.1 = 0 then none else some d) = some (a+offset,size)
    rw [Array.getD_eq_getD_getElem?] at dir
    cases hd : x.view.directories[9]? with
    | none => rw [hd] at dir; simp at dir; omega
    | some d =>
      rw [hd] at dir
      simp only [Option.getD_some] at dir
      refine ⟨d.2,?_⟩
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [ite_eq_right (by omega),← dir]
  obtain ⟨size,direct⟩ := direct
  obtain ⟨t,tls,facts⟩ := formed.runtime.tls _ _ direct
  have tls : x.view.tls = some t := formed.tls.trans tls
  have width : (x.view.memory b).width = l.options.machine.width := by
    rw [← machine]
    show (if x.view.machine = .i386 then 4 else 8) = _
    cases x.view.machine <;> rfl
  have word : ∀ {p v : Nat} {o : Option Nat}, (x.view.memory b).number p l.options.machine.width = .ok (x.view.base+v) → 0 < v → (x.view.memory b).pointer p = .ok o → o = some v := by
    intro p v o hn pos h
    unfold Memory.pointer at h
    rw [width] at h
    obtain ⟨w,hw,h⟩ := bind_ok.mp h
    rw [hn] at hw
    cases hw
    rw [ite_eq_right (by omega)] at h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h
    show some (x.view.base+v-x.view.base) = _
    congr 1; omega
  have read := facts.read
  unfold Memory.tlsAt at read
  obtain ⟨start,h1,read⟩ := bind_ok.mp read
  obtain ⟨stop,h2,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨index,_,read⟩ := bind_ok.mp read
  cases index with
  | none => cases read
  | some index =>
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  have e1 := word wc (by have := positive _ _ _ hvc; omega) h1
  rw [width,Nat.add_assoc] at h2
  have e2 := word wd (by have := positive _ _ _ hvd; omega) h2
  subst e1 e2
  obtain ⟨m,hm,ism⟩ := mc
  obtain ⟨m',hm',ism'⟩ := md
  refine ⟨t,tls,⟨m,hm,ism,vc,hvc,?_⟩,⟨m',hm',ism',vd,hvd,?_⟩,enough t tls⟩
  · cases read; rfl
  · cases read; rfl

/-- What the linker keeps of the thread-local sections is in the table. -/
private theorem plain_member {l : Link} {kept : Thing → Bool} {f n : Nat} {s : Section} (hs : l.section? f n = some s) (plain : l.threadLocal f n s = true)
    (there : kept (.part f n) = true) : ∃ m ∈ (l.tablesOf kept).getD ".tls" [], m.file = f ∧ m.number = n := by
  unfold Link.section? at hs
  obtain ⟨o,ho,hs⟩ := Option.bind_eq_some_iff.mp hs
  unfold Link.threadLocal at plain
  rw [ho] at plain
  simp only [Option.any_some,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at plain
  obtain ⟨⟨⟨name,table⟩,usual⟩,won⟩ := plain
  have : ∃ m, l.member? kept f o n = some (".tls",m) := by
    unfold Link.member?
    rw [hs]
    simp only [Option.bind_eq_bind,Option.bind_some,usual,table,won,there,Bool.not_true,Bool.or_false,Bool.false_eq_true,ite_false,Bool.and_false,name]
    exact ⟨_,rfl⟩
  obtain ⟨m,h⟩ := this
  obtain ⟨a,b,_⟩ := member_is h
  exact ⟨m,(tables_mem l kept ".tls" m).mpr ⟨f,o,n,ho,h⟩,a,b⟩

/-- **Thread-local data are in the template** of a linker that keeps what its parts need, puts the parts in order and fills in their fields. `regular` says that the
claim is about the link, and `enough` is about the alignment that the linker writes into the directory. -/
theorem threaded_stage {l : Link} {x : Output} {im : Image} {b : ByteArray} {r : Runtime} {kept : Thing → Bool} (formed : Formed x r b) (bytes : x.bytes = b)
    (fresh : im.routes = {}) (machine : x.view.machine = l.options.machine) (keeps : Keeps l kept) (places : Places l kept im) (contents : Contents l x im)
    (directed : l.Directed x im 9 l.threads) (regular : l.untemplated = false)
    (tables : ∀ t ∈ (l.tables im).toList, (∃ m ∈ t.2, (im.at (.part m.file m.number)).isSome = true) → ∃ places, l.Listed x im t.1 t.2 places)
    (aligned : ∀ f n s, l.section? f n = some s → 0 < l.align s) (positive : ∀ f n v, im.at (.part f n) = some v → 0 < v)
    (room : ∀ f n s v, l.section? f n = some s → im.at (.part f n) = some v → x.view.base+(v+s.size) < 2^(8*l.options.machine.width))
    (enough : ∀ t, x.view.tls = some t → ∀ m ∈ (l.tables im).getD ".tls" [], (im.at (.part m.file m.number)).isSome = true → l.align m.section_ ≤ t.align) :
    l.threadless = false → ∀ p ∈ im.places ((l.tables im).getD ".tls" []), l.within ((l.tables im).getD ".tls" []) p.1 = true → l.Threaded x p := by
  intro has p mem within
  have own : ∀ m ∈ (l.tables im).getD ".tls" [], l.section? m.file m.number = some m.section_ := fun _ => table_section
  cases ends : l.template with
  | none =>
    -- Then the inputs have no such data.
    obtain ⟨m,hm,is⟩ := List.mem_filterMap.mp mem
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp is
    obtain ⟨f,o,n,ho,h⟩ := (tables_mem l _ ".tls" m).mp hm
    obtain ⟨_,_,hs,name,table,usual,won⟩ := member_is h
    unfold Link.within at within
    rw [ends] at within
    unfold Link.untemplated at regular
    rw [has,ends] at regular
    simp only [Bool.not_false,Option.isNone_none,Bool.true_and,List.any_eq_false,List.mem_range] at regular
    have lf : f < l.resolved.files.size := by
      unfold Link.object? at ho
      split at ho
      · rename_i e; exact (Array.getElem?_eq_some_iff.mp e).1
      · cases ho
    have := regular f lf
    rw [ho] at this
    simp only [Option.any_some,Bool.not_eq_true,List.any_eq_false,List.mem_range] at this
    have := this n (Array.getElem?_eq_some_iff.mp hs).1
    rw [hs] at this
    refine absurd ?_ (Bool.not_eq_true _ ▸ this : ¬ _ = true)
    simp only [Option.any_some,Link.threadLocal,ho,← name,table,usual,won,beq_self_eq_true,Bool.not_false,Bool.and_true,Bool.true_and]
    exact within
  | some cd =>
    obtain ⟨c,d⟩ := cd
    obtain ⟨m,hm,is⟩ := List.mem_filterMap.mp mem
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp is
    obtain ⟨f,n,offset,s,named,hs,lc,ld⟩ := template_is ends
    have dir : kept (.part f n) = true := keeps.directories _ (by unfold Link.directories; exact List.mem_cons_self) _ _ named
    have there : ∀ {at_ e}, l.leads f s at_ = some e → (im.at (.part e.1 e.2.1)).isSome = true ∧ ∃ m ∈ (l.tables im).getD ".tls" [], m.Is e := by
      intro at_ e lead
      obtain ⟨q,rule,o,t,lead⟩ := leads_is lead
      obtain ⟨rule',hr,to⟩ := keeps.fields f n s dir hs q lead.field
      cases lead.does.symm.trans hr
      have own : l.lists f q = false := by unfold Link.lists; rw [lead.to]; simp
      obtain ⟨to,ht,kept'⟩ := to rfl own
      cases lead.to.symm.trans ht
      have here : (im.at (.part e.1 e.2.1)).isSome = true := by rw [places.all]; exact kept'
      exact ⟨here,plain_member lead.section_ lead.plain here⟩
    obtain ⟨t,h⟩ := templated formed bytes fresh machine contents directed ends positive room
      (fun e he => he.elim (fun he => he ▸ there lc) fun he => he ▸ there ld) enough
    have table : (".tls",(l.tables im).getD ".tls" []) ∈ (l.tables im).toList := by
      rw [HashMap.mem_toList_iff_getElem?_eq_some]
      rw [HashMap.getD_eq_getD_getElem?] at hm ⊢
      cases e : (l.tables im)[".tls"]? with
      | none => rw [e] at hm; cases hm
      | some ms => rfl
    obtain ⟨ps,listed⟩ := tables _ table ⟨m,hm,by rw [hv]; rfl⟩
    exact threaded own aligned listed machine ends h _ mem within

#print axioms threaded_stage

end PeLink.Meaning
