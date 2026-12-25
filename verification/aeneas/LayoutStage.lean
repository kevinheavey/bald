import LoadStage

/-! Stage 85 numbers the output sections. `LoadStage` speaks of them in their order in the file, so this file turns its result
into the fields of `Addressed` that concern sections and segments. -/
open Aeneas Aeneas.Std Result
namespace LayoutStage
open LoadStage

/-- The section has a place in the image. `.tbss` has none of its own. -/
def Takes (o : Out.Section) : Prop := o.flags.val.testBit 1 ∧ ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8)

/-- The layout of the numbered sections. -/
structure Numbered (outs outs' : Slice Step.Section) (order : Slice LoadBody.Id) (ss ss' : List Step.Section) : Prop where
  before : LoadBody.Ordered outs order ss
  after : LoadBody.Ordered outs' order ss'
  others : LoadBody.Others order outs outs'
  /-- The order leaves out only sections without memory. -/
  whole : ∀ (k : Nat) s, outs.val[k]? = some s → s.flags.val.testBit 1 → k ∈ order.val.map LoadBody.number

variable {outs outs' : Slice Step.Section} {order : Slice LoadBody.Id} {ss ss' : List Step.Section}

theorem position {outs : Slice Step.Section} {ss : List Step.Section} (o : LoadBody.Ordered outs order ss) {k : Nat}
    (mem : k ∈ order.val.map LoadBody.number) : ∃ i : Nat, (order.val.map LoadBody.number)[i]? = some k ∧ ss[i]? = outs.val[k]? := by
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨i,at_,?_⟩
  obtain ⟨id,there,rfl⟩ : ∃ id, order.val[i]? = some id ∧ LoadBody.number id = k := by simpa using at_
  have e := congrArg (·[i]?) o.row
  simp only [List.getElem?_map,there,Option.map_some] at e
  cases h : ss[i]? with
  | none => rw [h] at e; cases e
  | some x => rw [h] at e; exact (Option.some.inj e).symm

theorem Numbered.at (n : Numbered outs outs' order ss ss') {k : Nat} (mem : k ∈ order.val.map LoadBody.number) :
    ∃ i : Nat, (order.val.map LoadBody.number)[i]? = some k ∧ ss[i]? = outs.val[k]? ∧ ss'[i]? = outs'.val[k]? := by
  obtain ⟨i,a,b⟩ := position n.before mem
  obtain ⟨j,c,d⟩ := position n.after mem
  obtain rfl : i = j := by
    obtain ⟨x,p⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨y,q⟩ := List.getElem?_eq_some_iff.mp c
    exact (List.Nodup.getElem_inj_iff n.before.once).mp (p.trans q.symm)
  exact ⟨i,a,b,d⟩

variable {a : BaldStage.Addresses} {start : Nat}

/-- Each LOAD has pages of its own, and its part of the file is there. -/
structure Alone (a : BaldStage.Addresses) : Prop where
  pages : a.loads.Pairwise fun h k => Relr.Dynamic.Place.Mir.up (h.segment.vaddr + h.segment.memsz) a.page ≤ k.segment.vaddr
  extent : ∀ h ∈ a.loads, h.segment.filesz ≠ 0 → h.segment.offset + h.segment.filesz ≤ a.finish
  /-- The headers are in a LOAD. -/
  front : a.segments ≠ [] → ∃ g ∈ a.segments, g.offset.val = 0 ∧ a.headers ≤ g.filesz.val
  /-- `.tbss` is aligned too. -/
  level : ∀ o ∈ a.outputs, o.flags.val.testBit 1 → o.flags.val.testBit 10 ∧ o.sh_type.val = 8 → o.addr.val % max 1 o.align.val = 0
  /-- Its alignment covers its sections. Only the LOAD of the headers can start at a base that allows less. -/
  wide : ∀ o ∈ a.outputs, Lives o → ∃ g ∈ a.segments, BaldStage.Carries o (a.program g) ∧ Relr.Dynamic.Place.valid o.align.val ∧
    (o.align.val ≤ g.align.val ∨ g.offset.val = 0 ∧ g.vaddr.val ≠ 0)

/-- RELRO starts at `start`, which has this place in the file. The start lies in a LOAD, and nothing that is
loaded before it shares its page. -/
def Fence (a : BaldStage.Addresses) (start offset : Nat) : Prop :=
  (∀ o ∈ a.outputs, Lives o → o.addr.val < start → o.addr.val + o.size.val ≤ start / a.page * a.page) ∧
  (∃ h ∈ a.loads, h.segment.vaddr ≤ start ∧ start < h.segment.vaddr + h.segment.memsz) ∧
  ∀ h ∈ a.loads, h.segment.vaddr ≤ start → start < h.segment.vaddr + h.segment.filesz →
    offset + h.segment.vaddr = h.segment.offset + start

/-- What is loaded lies between `low` and `top`. `.tbss`, which has no memory of its own, can go further by `over`. -/
structure Held (low top over : Nat) (a : BaldStage.Addresses) : Prop where
  loads : ∀ h ∈ a.loads, low ≤ h.segment.vaddr ∧ h.segment.vaddr + h.segment.memsz ≤ top
  sections : ∀ o ∈ a.outputs, Takes o → low ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ top
  threads : ∀ o ∈ a.outputs, o.flags.val.testBit 1 → low ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ top + over

/-- What stage 85 says about the output sections and the segments that load them. -/
structure Sited (before : List Out.Section) (a : BaldStage.Addresses) : Prop where
  same : a.outputs.length = before.length ∧ ∀ (k : Nat) o o', before[k]? = some o → a.outputs[k]? = some o' →
    o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ max 1 o.align.val ∣ max 1 o'.align.val
  aligned : ∀ o ∈ a.outputs, Takes o → o.addr.val % max 1 o.align.val = 0 ∧ o.addr.val + o.size.val < 2^47
  carried : ∀ o ∈ a.outputs, Takes o → 0 < o.size.val → ∃ h ∈ a.loads, BaldStage.Carries o h
  apart : ∀ (i j : Nat) o o', i ≠ j → a.outputs[i]? = some o → a.outputs[j]? = some o' → Takes o → Takes o' →
    o.addr.val + o.size.val ≤ o'.addr.val ∨ o'.addr.val + o'.size.val ≤ o.addr.val
  files : ∀ k i, BaldStage.Zone a k i → a.headers ≤ i ∧ i < a.finish ∧ ∀ n, n ≠ k → ¬BaldStage.Zone a n i
  segments : ∀ h ∈ a.loads, BaldStage.Sound h
  order : a.loads.Pairwise LinkReference.NextLoad

/-- The same for the sections as they were before they were put in order. -/
theorem Sited.earlier {first before : List Out.Section} {a : BaldStage.Addresses} (S : Sited before a) (len : before.length = first.length)
    (each : ∀ (k : Nat) o o', first[k]? = some o → before[k]? = some o' →
      o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o'.size = o.size ∧ max 1 o.align.val ∣ max 1 o'.align.val) : Sited first a where
  same := ⟨S.same.1.trans len,fun k o o' f f' => by
    obtain ⟨m,g⟩ : ∃ m, before[k]? = some m := ⟨_,List.getElem?_eq_getElem (by rw [len]; exact (List.getElem?_eq_some_iff.mp f).1)⟩
    obtain ⟨a,b,c,d⟩ := each k o m f g
    obtain ⟨a',b',c',d'⟩ := S.same.2 k m o' g f'
    exact ⟨a'.trans a,b'.trans b,c ▸ c',Nat.dvd_trans d d'⟩⟩
  aligned := S.aligned
  carried := S.carried
  apart := S.apart
  files := S.files
  segments := S.segments
  order := S.order

theorem sited (n : Numbered outs outs' order ss ss') (L : Laid (ss.map staged) (ss'.map staged) a start)
    (is : a.outputs = outs'.val.map staged) (heads : a.headers ≤ start) : Sited (outs.val.map staged) a := by
  have kept (k : Nat) (o o' : Step.Section) (f : outs.val[k]? = some o) (f' : outs'.val[k]? = some o') :
      o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ max 1 o.align.val ∣ max 1 o'.align.val := by
    by_cases mem : k ∈ order.val.map LoadBody.number
    · obtain ⟨i,-,p,q⟩ := n.at mem
      obtain ⟨a,b,c,d⟩ := L.same.2 i (staged o) (staged o') (by simp [p,f]) (by simp [q,f'])
      exact ⟨a,b,c,by rw [show o'.align = o.align from d]⟩
    · have := (n.others.2 k mem).symm.trans f'
      obtain rfl := Option.some.inj (f.symm.trans this)
      exact ⟨rfl,rfl,Nat.le_refl _,Nat.dvd_refl _⟩
  -- A section with memory has a place in the order.
  have find {k : Nat} {o : Out.Section} (f : a.outputs[k]? = some o) (l : o.flags.val.testBit 1) :
      ∃ i : Nat, (order.val.map LoadBody.number)[i]? = some k ∧ (ss'.map staged)[i]? = some o := by
    rw [is] at f
    obtain ⟨t,g,rfl⟩ : ∃ t, outs'.val[k]? = some t ∧ staged t = o := by simpa using f
    obtain ⟨s,g₀⟩ : ∃ s, outs.val[k]? = some s :=
      ⟨_,List.getElem?_eq_getElem (by rw [← n.others.1]; exact (List.getElem?_eq_some_iff.mp g).1)⟩
    obtain ⟨i,p,-,q⟩ := n.at (n.whole k s g₀ (by rw [← (kept k s t g₀ g).1]; exact l))
    exact ⟨i,p,by simp [q,g]⟩
  have pairs {R : Out.Section → Out.Section → Prop} (all_ : (ss'.map staged).Pairwise R) {i j : Nat} {o o' : Out.Section} (ne : i ≠ j)
      (f : a.outputs[i]? = some o) (f' : a.outputs[j]? = some o') (l : o.flags.val.testBit 1) (l' : o'.flags.val.testBit 1) :
      R o o' ∨ R o' o := by
    obtain ⟨p,pi,po⟩ := find f l
    obtain ⟨q,qi,qo⟩ := find f' l'
    obtain ⟨x,rfl⟩ := List.getElem?_eq_some_iff.mp po
    obtain ⟨y,rfl⟩ := List.getElem?_eq_some_iff.mp qo
    rcases Nat.lt_trichotomy p q with u|rfl|u
    · exact .inl (List.pairwise_iff_getElem.mp all_ p q x y u)
    · exact absurd (Option.some.inj (pi.symm.trans qi)) ne
    · exact .inr (List.pairwise_iff_getElem.mp all_ q p y x u)
  have among {o : Out.Section} (mem : o ∈ a.outputs) (l : o.flags.val.testBit 1) : o ∈ ss'.map staged := by
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨i,-,g⟩ := find f l
    exact List.mem_of_getElem? g
  have bit {x : Nat} (h : x &&& 2 ≠ 0) : x.testBit 1 := by
    have e := Nat.and_two_pow x 1
    cases b : x.testBit 1
    · rw [b] at e; exact absurd e h
    · rfl
  refine ⟨⟨by simp [is,n.others.1],fun k o o' f f' => ?_⟩,fun o mem t => L.aligned o (among mem t.1) t.1 t.2,
    fun o mem t live => L.carried o (among mem t.1) t.1 t.2 live,fun i j o o' ne f f' t t' => ?_,?_,L.sound,L.order⟩
  · rw [is] at f'
    obtain ⟨s,g,rfl⟩ : ∃ s, outs.val[k]? = some s ∧ staged s = o := by simpa using f
    obtain ⟨s',g',rfl⟩ : ∃ s, outs'.val[k]? = some s ∧ staged s = o' := by simpa using f'
    exact kept k s s' g g'
  · rcases pairs L.apart ne f f' t.1 t'.1 with h|h
    · exact .inl (h t'.1 t.2 t'.2)
    · exact .inr (h t.1 t'.2 t.2)
  · rintro k i ⟨o,f,bits,l,lo,hi⟩
    have l := bit l
    have at_ := L.files o (among (List.mem_of_getElem? f) l) l bits (by omega)
    refine ⟨by omega,by omega,?_⟩
    rintro m ne ⟨o',f',bits',l',lo',hi'⟩
    have l' := bit l'
    rcases pairs L.separate ne f' f l' l with h|h
    · have := h l bits' bits; omega
    · have := h l' bits bits'; omega

#print axioms sited

/-- The same sections, but one without memory can have another offset in the file. -/
def Refiled (l l' : List Out.Section) : Prop :=
  l'.length = l.length ∧ ∀ (k : Nat) o o', l[k]? = some o → l'[k]? = some o' → o' = { o with offset := o'.offset } ∧ (Lives o → o' = o)

theorem Refiled.back {l l' : List Out.Section} (r : Refiled l l') {k : Nat} {o' : Out.Section} (f : l'[k]? = some o') :
    ∃ o, l[k]? = some o ∧ o' = { o with offset := o'.offset } ∧ (Lives o' → o' = o) := by
  obtain ⟨o,g⟩ : ∃ o, l[k]? = some o := ⟨_,List.getElem?_eq_getElem (by rw [← r.1]; exact (List.getElem?_eq_some_iff.mp f).1)⟩
  obtain ⟨e,h⟩ := r.2 k o o' g f
  exact ⟨o,g,e,fun l => h (by rw [e] at l; exact l)⟩

/-- `Sited` does not depend on the offsets of sections without memory. -/
theorem refiled {before : List Out.Section} {l : List Out.Section} (S : Sited before { a with outputs := l }) (r : Refiled l a.outputs) :
    Sited before a := by
  have bit {x : Nat} (h : x &&& 2 ≠ 0) : x.testBit 1 := by
    have e := Nat.and_two_pow x 1
    cases b : x.testBit 1
    · rw [b] at e; exact absurd e h
    · rfl
  have old {o : Out.Section} (mem : o ∈ a.outputs) : ∃ x ∈ l, o = { x with offset := o.offset } ∧ (Lives o → o = x) := by
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨x,g,e,h⟩ := r.back f
    exact ⟨x,List.mem_of_getElem? g,e,h⟩
  have zone {k i : Nat} (z : BaldStage.Zone a k i) : BaldStage.Zone { a with outputs := l } k i := by
    obtain ⟨o,f,bits,m,lo,hi⟩ := z
    obtain ⟨x,g,-,h⟩ := r.back f
    obtain rfl := h ⟨bit m,fun t => bits t.2,by omega⟩
    exact ⟨o,g,bits,m,lo,hi⟩
  refine ⟨⟨r.1.trans S.same.1,fun k o o' f f' => ?_⟩,fun o mem t => ?_,fun o mem t live => ?_,fun i j o o' ne f f' t t' => ?_,
    fun k i z => ?_,S.segments,S.order⟩
  · obtain ⟨x,g,e,-⟩ := r.back f'
    rw [e]; exact S.same.2 k o x f g
  · obtain ⟨x,m,e,-⟩ := old mem
    rw [e] at t ⊢; exact S.aligned x m t
  · obtain ⟨x,m,-,h⟩ := old mem
    obtain rfl := h ⟨t.1,t.2,live⟩
    exact S.carried o m t live
  · obtain ⟨x,g,e,-⟩ := r.back f
    obtain ⟨y,g',e',-⟩ := r.back f'
    rw [e] at t ⊢; rw [e'] at t' ⊢
    exact S.apart i j x y ne g g' t t'
  · obtain ⟨lo,hi,one⟩ := S.files k i (zone z)
    exact ⟨lo,hi,fun n ne z' => one n ne (zone z')⟩

#print axioms refiled

/-- The field `framed`: `.eh_frame` and `.eh_frame_hdr` are read-only data with bytes in the file. -/
theorem framed {before : List Out.Section} (S : Sited before a) {s : BaldStage.Sections} {p : bald_output_apply_types.bald_layout_placement.Segment}
    {i j : Nat} {o e : Out.Section} (ne : i ≠ j) (frames : s.frames = [i,j]) (at_ : a.outputs[i]? = some o) (at' : a.outputs[j]? = some e)
    (kinds : ∀ q ∈ [o,e], q.sh_type.val ≠ 8 ∧ q.flags.val.testBit 1 ∧ BaldStage.access q.flags.val = 4 ∧ 0 < q.size.val)
    (header : p.vaddr = e.addr ∧ p.offset = e.offset ∧ p.filesz = e.size ∧ p.memsz = e.size) : BaldStage.Framed s a p o e := by
  have takes {q : Out.Section} (mem : q ∈ [o,e]) : Takes q := ⟨(kinds q mem).2.1,fun t => (kinds q mem).1 t.2⟩
  have there {q : Out.Section} (mem : q ∈ [o,e]) : q ∈ a.outputs := by
    rcases List.mem_cons.mp mem with rfl|mem
    · exact List.mem_of_getElem? at_
    · obtain rfl := List.mem_singleton.mp mem
      exact List.mem_of_getElem? at'
  refine ⟨⟨i,j,frames,at_,at'⟩,fun q mem => ⟨(kinds q mem).1,(kinds q mem).2.2.1,S.carried q (there mem) (takes mem) (kinds q mem).2.2.2⟩,header,?_⟩
  exact S.apart i j o e ne at_ at' (takes (by simp)) (takes (by simp))

#print axioms framed

end LayoutStage
