import LinkPicAgreement

/-! Absolute input pointers, including interior pointers with signed
addends. Trace each ordinary R_X86_64_64 field through the two loops
which construct the manifest for both the linker and the PIE audit. -/
namespace LinkReference.Pic
open LinkLayout LinkPlan LinkObjects Relr.Elf

private theorem collected {α : Type} {xs : List α} {init final : Manifest}
    {f : α → Manifest → ResultOf (ForInStep Manifest)} (added : α → Relr.Mixed.Field → Prop)
    (ok : forIn xs init f = .ok final)
    (step : ∀ a ∈ xs, ∀ acc result, f a acc = .ok result →
      ∃ next, result = .yield next ∧ acc ⊆ next ∧ ∀ w, added a w → w ∈ next) :
    init ⊆ final ∧ ∀ a ∈ xs, ∀ w, added a w → w ∈ final := by
  induction xs generalizing init with
  | nil =>
    simp [List.forIn_nil,pure,Except.pure] at ok
    subst final
    exact ⟨List.Subset.refl _,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨res,head,tail⟩ := bind_read ok
    obtain ⟨mid,rfl,sub,extra⟩ := step x (by simp) _ _ head
    obtain ⟨more,rest⟩ := ih tail fun y m => step y (List.mem_cons_of_mem _ m)
    refine ⟨sub.trans more,?_⟩
    intro a m w add
    rcases List.mem_cons.mp m with rfl | later
    · exact more (extra w add)
    · exact rest _ later _ add

variable {j : Job} {l : Layout} {pack : Bool} {p : Part} {a : Site} {ds fs : Manifest}

def dataWord (j : Job) (l : Layout) (pack : Bool) (a : Site) :=
  wordSpec pack (moving j a.key) (place l (LinkResolve.lookup j.source.input) a)

theorem body_member (read : bodyWords j l pack = .ok ds) (live : p ∈ j.parts)
    (site : a ∈ p.block.sites) (ordinary : p.got.lookup a.offset = none) (wide : a.kind = .abs64) :
    dataWord j l pack a ∈ ds := by
  let inserted := fun (q : Part) (s : Site) (w : Relr.Mixed.Field) =>
    q.got.lookup s.offset = none ∧ s.kind = .abs64 ∧ w = dataWord j l pack s
  obtain ⟨out,ok,last⟩ := bind_read read
  simp only [pure,Except.pure,Except.ok.injEq] at last
  subst out
  refine (collected (fun q w => ∃ s ∈ q.block.sites, inserted q s w) ok ?_).2 p live _
    ⟨a,site,ordinary,wide,rfl⟩
  intro q _ before result more
  obtain ⟨after,inner,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq] at last
  subst result
  suffices before ⊆ after ∧ ∀ s ∈ q.block.sites, ∀ w, inserted q s w → w ∈ after by
    exact ⟨after,rfl,this.1,by rintro w ⟨s,m,h⟩; exact this.2 s m w h⟩
  refine collected (inserted q) inner ?_
  intro s _ acc result h
  cases key : q.got.lookup s.offset with
  | some code =>
    simp only [key] at h
    obtain ⟨_,_,last⟩ := bind_read h
    simp only [pure,Except.pure,Except.ok.injEq] at last
    exact ⟨acc,last.symm,List.Subset.refl _,by rintro w ⟨empty,_⟩; rw [key] at empty; contradiction⟩
  | none =>
    cases k : s.kind <;> simp only [key,k] at h
    all_goals
      try
        obtain ⟨_,_,h⟩ := bind_read h
      simp only [pure,Except.pure,Except.ok.injEq] at h
      subst result
      refine ⟨_,rfl,?_,?_⟩ <;> simp [inserted,k,dataWord]

/-- The accepted call to an absent function names link-time address zero,
whether or not the image moves. -/
theorem absent_value {code : Option Nat} (absent : absentCall j a code) :
    symbolValue j l a.key = 0 := by
  simp only [absentCall,Bool.and_eq_true,Option.isNone_iff_eq_none] at absent
  simp [symbolValue,absent.1.2]

def DataLoaded (j : Job) (l : Layout) (b : ByteArray) (e : Parsed)
    (bias : Nat) (ops : List Relr.Mixed.Action) :=
  ∀ p ∈ j.parts, ∀ a ∈ p.block.sites, p.got.lookup a.offset = none → a.kind = .abs64 →
    LoadedPointer b e bias ops ((atId l a.owner).address + a.offset)
      (Form.wide.bits ((symbolValue j l a.key : Int) + a.addend)) (moving j a.key)

theorem loaded_data (read : bodyWords j l pack = .ok ds) (covered : ds ⊆ fs)
    {b : ByteArray} {e : Parsed} {bias : Nat} {ops : List Relr.Mixed.Action}
    (exactLoad : Relr.Mixed.Exact 8 bias (field b e) fs ops) : DataLoaded j l b e bias ops := by
  intro q live s site ordinary wide
  have h := exactLoad.1 _ (covered (body_member read live site ordinary wide))
  cases rel : moving j s.key <;>
    simp only [LoadedPointer,dataWord,wordSpec,rel,place,wide,Field.expression,Field.base,
      targetFor,Kind.isSize,symbolValue,Int.sub_zero,Bool.not_false,Bool.not_true,ite_true,
      Bool.false_eq_true,ite_false,Relr.Mixed.intended,Relr.History.modulus] at h ⊢
  · exact h
  · split at h <;> exact h

/-- Every live input data pointer contains the winner plus its *own*
signed addend, with a bias exactly when the winner moves. This also
covers fixed expressions such as a missing weak reference plus 8. -/
theorem link_data {opts : Options} {r : Request} {b : ByteArray} (pie : opts.pie)
    (ok : link opts r = .ok b) :
    ∃ j l e, input r = .ok j ∧ Relr.Elf.parse b = .ok e ∧
      ∀ bias ops, ops.Perm e.ops → DataLoaded j l b e bias ops := by
  obtain ⟨x,ready,_⟩ := bind_read ok
  obtain ⟨j,relax,inputs,_,made⟩ := prepared_pie ready pie
  simp only [produce,pie,ite_true] at made
  obtain ⟨⟨plan,fs⟩,placed,same⟩ := bind_read made
  simp only [pure,Except.pure,Except.ok.injEq] at same
  subst x
  obtain ⟨l,_,spec⟩ := pie_fields placed
  obtain ⟨_,e,parsed,exactLoad⟩ := link_loaded ready ok
  obtain ⟨ds,read,last⟩ := bind_read spec
  simp only [pure,Except.pure,Except.ok.injEq] at last
  subst fs
  refine ⟨j,l,e,inputs,parsed,?_⟩
  intro bias ops perm
  apply loaded_data read _ (exactLoad bias ops perm)
  intro w m
  rw [List.mem_mergeSort]
  exact List.mem_append_left _ m

theorem Audit.pie_data {b : ByteArray} {x : Audit.Placement} {relax stripped : Bool}
    (ok : Audit.pie j b relax pack stripped = .ok x) {e : Parsed} (parsed : Relr.Elf.parse b = .ok e)
    (bias : Nat) (ops : List Relr.Mixed.Action) (order : ops.Perm e.ops) :
    DataLoaded j x.layout b e bias ops := by
  obtain ⟨_,fs,observed,spec,same,exactLoad⟩ := Audit.pie_loaded ok
  have eq := Except.ok.inj (same.symm.trans parsed)
  subst observed
  obtain ⟨ds,read,last⟩ := bind_read spec
  simp only [pure,Except.pure,Except.ok.injEq] at last
  subst fs
  apply loaded_data read _ (exactLoad bias ops order)
  intro w m
  rw [List.mem_mergeSort]
  exact List.mem_append_left _ m

private theorem observed_data {k : Key} {b : ByteArray} {e : Parsed} {addend : Int}
    {bias addr : Nat} {ops : List Relr.Mixed.Action}
    (h : LoadedPointer b e bias ops addr
      (Form.wide.bits ((symbolValue j l k : Int) + addend)) (moving j k)) :
    observedOffset j l k b e bias ops addr =
      (((k.bind (LinkResolve.lookup j.source.input)).map (·.value)).getD 0 + addend) % modulus := by
  obtain ⟨_,_,same⟩ := h
  unfold observedOffset
  dsimp only
  rw [same]
  cases move : moving j k <;> cases winner : k.bind (LinkResolve.lookup j.source.input) <;>
    simp [symbolValue,winner,target,modulus,Form.bits,Form.width] <;> omega

/-- A file with an implicit relocation and one with an explicit
relocation can denote the same interior pointer. Observe the symbol
offset plus the addend after removing each file's own bases. -/
theorem data_agrees {r : Request} {opts : Options} {b other : ByteArray}
    {x : Audit.Placement} {relax stripped : Bool}
    (kind : opts.pie) (made : link opts r = .ok b) (source : input r = .ok j)
    (audited : Audit.pie j other relax pack stripped = .ok x) :
    ∃ l e g, Relr.Elf.parse b = .ok e ∧ Relr.Elf.parse other = .ok g ∧
      ∀ q ∈ j.parts, ∀ s ∈ q.block.sites, q.got.lookup s.offset = none → s.kind = .abs64 →
      ∀ a c (left right : List Relr.Mixed.Action), left.Perm e.ops → right.Perm g.ops →
        let here := (atId l s.owner).address + s.offset
        let there := (atId x.layout s.owner).address + s.offset
        Relr.Mixed.visits left here = Relr.Mixed.visits right there ∧
        observedOffset j l s.key b e a left here =
          observedOffset j x.layout s.key other g c right there := by
  obtain ⟨job,l,e,sel,parsed,loaded⟩ := link_data kind made
  have eq := Except.ok.inj (sel.symm.trans source)
  subst job
  obtain ⟨_,_,g,_,read,_⟩ := Audit.pie_loaded audited
  refine ⟨l,e,g,parsed,read,?_⟩
  intro q live s site ordinary wide a c left right hl hr
  have first := loaded a left hl q live s site ordinary wide
  have second := Audit.pie_data audited read c right hr q live s site ordinary wide
  exact ⟨first.2.1.trans second.2.1.symm,(observed_data first).trans (observed_data second).symm⟩

end LinkReference.Pic
