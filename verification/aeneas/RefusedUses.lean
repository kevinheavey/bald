import LiveJoin

/-! If the reference misses the definition of a name, a relocation that Bald keeps uses a symbol without a definition. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf Relr.Elf.Objects
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- The global has no definition in an object and none from the command. -/
def Undefined (g : bald_resolve_types.Global (σ := σ)) : Prop :=
  match g.def with
  | .WeakUndef | .DeferredUndef | .Dynamic .. | .DiscardedCommon _ => True
  | _ => False

/-- A relocation of a loaded section that Bald keeps uses a symbol for which nothing in the program stands. -/
structure Unmet (d : Demand) (raw : List ByteArray) (us : List (Parsed σ)) (m : Match) (b : Binding σ) (live : Nat → Nat → Bool) (i : Input) : Prop where
  intro : ∃ (file sym : Nat) (old : ByteArray) (f : FileInfo) (s q : Objects.Section) (t : Objects.Symbol),
    Holds raw file old f ∧ s ∈ f.sections.toList ∧ s.flags &&& 2 ≠ 0 ∧ live file s.index = true ∧
    q ∈ f.sections.toList ∧ q.relocations = true ∧ q.info = s.index ∧ sym ∈ Edited.symbolsOf old q ∧ sym ≠ 0 ∧
    SameUse d raw m file sym t ∧
    t.binding ≠ 0 ∧ oracle i (key t.name) = none ∧ (∃ g, b.of us file sym = some g ∧ Undefined g) ∧
    -- An object needs the name, or has a strong definition of it in a section that was dropped.
    (weakOnly i (key t.name) = false ∨ ∃ o ∈ select i, ∃ d ∈ o.defs, d.key = key t.name ∧ d.weak = false)

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt : LinkOptions}
  {i : Input} {ps : List Part}

/-- **What the reference misses, a relocation in Bald's program uses.** `spelt` is part of
`Interned`, and `own` says that the reference has a definition of each name that Bald defines itself (`Targets.commanded`). -/
theorem Linking.unmet (h : Linking x d raw us m b opt i ps) {live : Nat → Nat → Bool} (lives : Live d us opt m live i ps) 
    (spelt : ∀ file sym s g, SameUse d raw m file sym s → s.binding ≠ 0 → b.of us file sym = some g →
      ∃ x, bald_resolve_types.Global.impl.name g = .ok x ∧ x.val.map (·.val) = s.name)
    (own : ∀ n, b.Own n → (oracle i (key n)).isSome) (missing : Broken.Missing d.request.gc opt i ps) : Unmet d raw us m b live i := by
  obtain ⟨start,k,p,a,win,owned,here,code,site,use,-,none_,public_,needed⟩ := missing
  obtain ⟨ms,xs,members,made⟩ := h.decoded.read
  obtain ⟨mem,chosen⟩ : p ∈ ps ∧ belongs (Broken.rooted d.request.gc opt i ps start) p.block = true := List.mem_filter.mp (List.mem_filter.mp here).1
  have none_ : oracle i k = none := by simpa [winners,lookup_oracle] using none_
  obtain ⟨n,real,at_⟩ := h.source members made mem chosen (.inl ⟨a,site,by rw [use]; simp⟩)
  obtain ⟨idx,old,new,f,g,u,s,t,there,seat⟩ := h.seat members made mem real at_
  obtain ⟨pos,row,some_,sym,at₁,is⟩ := (seat.from_.sites a site).2 k use
  have few := (Array.getElem?_eq_some_iff.mp at₁).choose
  obtain ⟨q,mq,rel,info,num,mn,left,few',eq⟩ := seat.copy.used seat.old seat.kept seat.from_.here seat.from_.lasting seat.from_.loaded seat.place row some_ few
  rw [eq] at at₁ is
  have inside : n.1 < m.slots.length := (List.getElem?_eq_some_iff.mp seat.copy.slot).choose
  have kept := lives.kept start win owned p here code n.1 n.2 inside at_
  have keep : Edited.keeps old new f g s t = true := by
    obtain ⟨t₂,at₂,_,keep⟩ := seat.copy.moved.kept s seat.old seat.kept
    obtain rfl : t = t₂ := by
      have := (numbered seat.copy.read seat.from_.here).2.1
      rw [seat.place,at₂] at this
      exact (Option.some.inj this).symm
    exact keep
  unfold Edited.keeps at keep
  simp only [Bool.and_eq_true,beq_iff_eq] at keep
  have used : SameUse d raw m n.1 num sym := ⟨_,old,new,f,g,idx,⟨ms,members,rfl⟩,seat.copy.holds.1,seat.copy.slot,there,seat.copy.holds.2,seat.copy.read,few',at₁⟩
  refine ⟨n.1,num,old,f,s,q,sym,seat.copy.holds,seat.old,by rw [← keep.1.1.1.2]; exact seat.from_.loaded,by rw [seat.index]; exact kept,mq,rel,info,mn,left,used,?_⟩
  have loc : sym.binding ≠ 0 := fun loc => by
    rw [loc] at is
    rw [is] at public_
    exact absurd (public_.symm.trans (local_key ..)) (by decide)
  rw [ite_eq_right loc] at is
  subst is
  have object : p.block.object ∈ select i := by
    have c := chosen
    simp only [belongs,decide_eq_true_eq] at c
    exact c.1
  refine ⟨loc,none_,?_,needed.imp_right fun ⟨d,mem,same⟩ => ⟨_,object,d,mem,same⟩⟩
  obtain ⟨g',found,same⟩ := h.bound.names n.1 num sym used loc
  refine ⟨g',found,?_⟩
  rcases same with same | ⟨t,some_,_⟩
  · unfold Undefined
    cases def_ : g'.def with
    | «Section» => rw [def_] at same; obtain ⟨_,some_,_⟩ := same; rw [none_] at some_; cases some_
    | Common => rw [def_] at same; obtain ⟨_,some_,_⟩ := same; rw [none_] at some_; cases some_
    | Absolute => rw [def_] at same; obtain ⟨_,some_,_⟩ := same; rw [none_] at some_; cases some_
    | LinkerDefined =>
      obtain ⟨y,called,letters⟩ := spelt n.1 num sym g' used loc found
      have mem_ : g' ∈ b.globals := by
        unfold Binding.of at found
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
        obtain ⟨_,_,found⟩ := found
        split at found
        · cases found
        obtain ⟨_,_,_,_,found⟩ := by simpa only [Option.bind_eq_some_iff] using found
        exact List.mem_of_getElem? found
      have := own sym.name ⟨g',mem_,def_,y,called,letters.symm⟩
      rw [none_] at this; cases this
    | WeakUndef | DeferredUndef | Dynamic | DiscardedCommon => trivial
  · rw [none_] at some_; cases some_

/-- **`ScanClaim.refuses`, if Bald refuses a link with such a relocation** (`reports`). The other hypotheses are what stages 81 and 90 say about links without `--wrap`. -/
theorem refuses_of {s : Stages σ}
    (reports : ∀ files args d xs raw m p i, Understood s files args d xs raw m p → Unmet d raw p.files m p.binding p.live i → s.link files args = none)
    (unwrapped : ∀ files args d xs raw m p, Understood s files args d xs raw m p → p.settings.finish.wrap.isEmpty = true)
    (spelt : ∀ files args d xs raw m p, Understood s files args d xs raw m p → ∀ file sym s g, SameUse d raw m file sym s → s.binding ≠ 0 →
      p.binding.of p.files file sym = some g → ∃ x, bald_resolve_types.Global.impl.name g = .ok x ∧ x.val.map (·.val) = s.name)
    (own : ∀ files args d xs raw m p, Understood s files args d xs raw m p → ∀ opt i ps, Supplied d p.binding.Own opt → Decoded d opt i ps →
      ∀ n, p.binding.Own n → (oracle i (key n)).isSome) :
    ∀ files args d xs raw m p, Understood s files args d xs raw m p → (s.link files args).isSome →
      ∀ opt i ps, Supplied d p.binding.Own opt → Decoded d opt i ps → ¬Broken.Missing d.request.gc opt i ps := by
  intro files args d xs raw m p u linked opt i ps supplied decoded missing
  have both := u.bound opt i ps (.supplied supplied) decoded
  have h : Linking p.settings d raw p.files m p.binding opt i ps := ⟨both.1,u.read,unwrapped _ _ _ _ _ _ _ u,decoded,both.2⟩
  have := reports _ _ _ _ _ _ _ i u (h.unmet (u.live opt i ps (.supplied supplied) decoded) (spelt _ _ _ _ _ _ _ u) (own _ _ _ _ _ _ _ u opt i ps supplied decoded) missing)
  rw [this] at linked; cases linked

#print axioms Linking.unmet
#print axioms refuses_of
end BaldStage
