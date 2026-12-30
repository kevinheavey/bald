import ImageStageEdges

/-! The condition `protection` of the claim (`Case.guarded`) follows from the layout, for every kind of x86-64 output: the loader makes the data read-only that only changes before the program
starts, and what the program or the loader writes later stays writable. `Shielded` lists what other stages have to supply. -/
namespace SystemLink.Stages
open SystemLink.Meaning LinkReference Relr Std

variable {c : Case} {kept : Section → Bool} {x : LayoutInput} {l : LayoutResult} {more : List (Nat × Nat)}

/-- These bytes are in one of the linker's tables, behind the words at its start that belong to the loader. -/
def Inside (x : LayoutInput) (l : LayoutResult) (t : Table) (a n : Nat) : Prop := n ≠ 0 ∧ ∃ y ∈ x.extras.zip l.seats, y.1.table = t ∧
  ∃ p, l.image.places[y.2.1]? = some p ∧ p.addr+y.2.2+t.head x.setting ≤ a ∧ a+n ≤ p.addr+y.2.2+y.1.size

/-- What other stages know about data that changes. -/
structure Shielded (c : Case) (x : LayoutInput) (l : LayoutResult) : Prop where
  /-- 128: the layout and the file get the same options. -/
  relro : x.setting.relro = c.options.relro
  now : x.setting.now = c.view.eager
  /-- The Lean linker refuses `-z rodynamic`. -/
  still : x.setting.still = false
  /-- 124 writes the dynamic section, which is never empty. -/
  full : ∀ e ∈ x.extras, e.table = .dynamic → e.size ≠ 0
  /-- 126: the words that the loader fills are those of the two tables. -/
  calls : ∀ e ∈ c.view.entries, c.view.machine.request e.code = some .jump → Inside x l .callWords e.site 8
  words : ∀ e ∈ c.view.entries, c.view.machine.request e.code = some .slot → Inside x l .words e.site 8
  /-- 123: a copied variable has room of its own, and is constant only if the library says so. -/
  copies : ∀ e ∈ c.view.entries, c.view.machine.request e.code = some .copy → Inside x l .copy e.site (c.view.written c.bytes e) ∨
    ((c.view.symbol c.bytes e.row).any fun y => c.link.source.libraries.any fun l =>
      l.symbols.any fun t => t.defined && letters t.name == y.name && l.readonly.any fun (p,q) => p ≤ t.value && t.value < q) = true

/-- The room of a table has the kind that the table asks for. -/
theorem Laid.inside (h : Laid c kept x l more) {t : Table} {a n : Nat} (is : Inside x l t a n) :
    ∃ r p, (r,p) ∈ l.image.solid l.rooms ∧ r.change = t.change x.setting ∧ p.addr+r.head ≤ a ∧ a+n ≤ p.addr+p.size := by
  obtain ⟨some_,⟨e,k,off⟩,mem,rfl,p,hp,lo,hi⟩ := is
  dsimp only at hp lo hi
  have seated := List.all_eq_true.mp (h.rooms ("slots and tables",LayoutRooms.seated x.setting l.rooms (x.extras.zip l.seats))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) _ mem
  obtain ⟨r,hr,fits⟩ := of_any seated
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at fits
  obtain ⟨q,hq,inall,-,size⟩ := h.kept_rooms hr
  rw [hq] at hp
  cases hp
  have kinds := fits.1.2.resolve_left (by omega)
  have le := fits.1.1.2
  refine ⟨r,p,mem_solid inall (by omega) (by simp [kinds.1.1.1.2]),kinds.1.2.symm,?_,by omega⟩
  rcases kinds.2 with z|z
  · omega
  · have := z.1; have := z.2; omega

theorem sealed_same (shown : Shown c x.setting l.image) : c.sealed = l.image.sealed := by
  unfold Case.sealed LayoutImage.sealed
  rw [shown.segments,List.find?_map,Option.map_map]
  rfl

/-- What only changes before the program starts is read-only later. -/
theorem Laid.closed (h : Laid c kept x l more) (shown : Shown c x.setting l.image) (relro : x.setting.relro = true) {r : LayoutRoom} {p : Place}
    (mem : (r,p) ∈ l.image.solid l.rooms) (early : r.change = .early) {a n : Nat} (lo : p.addr ≤ a) (hi : a+n ≤ p.addr+p.size) :
    (c.sealed.any fun (s,t) => decide (s ≤ a) && decide (a+n ≤ t)) = true := by
  have good := (LayoutImage.Good.part h.image).2.2.2.2.2.2.2.2.2.2.1
  unfold LayoutImage.protected_ at good
  simp only [relro,Bool.not_true,Bool.false_eq_true,ite_false] at good
  have := List.all_eq_true.mp good _ mem
  simp only [early] at this
  rw [sealed_same shown]
  obtain ⟨⟨s,t⟩,is,ok⟩ := of_any this
  rw [is,Option.any_some]
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  omega

/-- What changes later stays writable. -/
theorem Laid.opened (h : Laid c kept x l more) (shown : Shown c x.setting l.image) (relro : x.setting.relro = true) {r : LayoutRoom} {p : Place}
    (mem : (r,p) ∈ l.image.solid l.rooms) (always : r.change = .always) {a n : Nat} (some_ : n ≠ 0) (lo : p.addr+r.head ≤ a) (hi : a+n ≤ p.addr+p.size) :
    (c.sealed.all fun (s,t) => decide (t ≤ s) || decide (a+n ≤ s) || decide (t ≤ a)) = true := by
  have good := (LayoutImage.Good.part h.image).2.2.2.2.2.2.2.2.2.2.1
  unfold LayoutImage.protected_ at good
  simp only [relro,Bool.not_true,Bool.false_eq_true,ite_false] at good
  have := List.all_eq_true.mp good _ mem
  simp only [always,Bool.or_eq_true,decide_eq_true_eq] at this
  have := this.resolve_left (by omega)
  rw [sealed_same shown]
  cases is : l.image.sealed with
  | none => rfl
  | some st =>
    rw [is,Option.all_some] at this
    rw [Option.all_some]
    simp only [Bool.or_eq_true,decide_eq_true_eq] at this ⊢
    omega

/-- PT_DYNAMIC leads to the room of the dynamic section, which only the loader changes. -/
theorem Laid.dynamic (h : Laid c kept x l more) (shown : Shown c x.setting l.image) (still : x.setting.still = false)
    (full : ∀ e ∈ x.extras, e.table = .dynamic → e.size ≠ 0) {t : Mapping.Segment} (mem : t ∈ c.view.segments) (kind : t.kind = 2) :
    ∃ r p, (r,p) ∈ l.image.solid l.rooms ∧ r.change = .early ∧ t.vaddr = p.addr ∧ t.memsz = p.size := by
  rw [shown.segments] at mem
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mem
  have special := (LayoutImage.Good.part h.image).2.2.2.2.2.2.2.2.2.1
  unfold LayoutImage.special at special
  have row := List.all_eq_true.mp special 2 (by simp [LayoutImage.leading])
  have here : u ∈ l.image.headers.filter (·.1.kind == 2) := List.mem_filter.mpr ⟨mu,by simp [kind]⟩
  generalize l.image.headers.filter (·.1.kind == 2) = hs at row here
  generalize seats : ((l.lead x).filter (·.1 == 2)).filterMap (fun (_,k) => l.image.places[k]?) = ps at row
  split at row
  · cases here
  · next s f g p =>
    obtain rfl := List.mem_singleton.mp here
    simp only [Bool.and_eq_true,beq_iff_eq] at row
    have mine : p ∈ ((l.lead x).filter (·.1 == 2)).filterMap fun (_,k) => l.image.places[k]? := by rw [seats]; exact List.mem_singleton.mpr rfl
    obtain ⟨⟨n,k⟩,mk,hp⟩ := List.mem_filterMap.mp mine
    obtain ⟨mk,two⟩ := List.mem_filter.mp mk
    unfold LayoutResult.lead at mk
    obtain ⟨⟨e,k',off⟩,me,is⟩ := List.mem_filterMap.mp mk
    obtain ⟨m,head,e'⟩ := Option.map_eq_some_iff.mp is
    cases e'
    obtain rfl := beq_iff_eq.mp two
    have table : e.table = .dynamic := by
      cases t : e.table <;> simp [t,Table.header] at head ⊢
    have size := full e (List.of_mem_zip me).1 table
    have seated := List.all_eq_true.mp (h.rooms ("slots and tables",LayoutRooms.seated x.setting l.rooms (x.extras.zip l.seats))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) _ me
    obtain ⟨r,hr,fits⟩ := of_any seated
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at fits
    obtain ⟨q,hq,inall,-,le⟩ := h.kept_rooms hr
    dsimp only at hp
    rw [hq] at hp
    cases hp
    have kinds := fits.1.2.resolve_left size
    have := fits.1.1.2
    exact ⟨r,p,mem_solid inall (by omega) (by simp [kinds.1.1.1.2]),by rw [← kinds.1.2,table]; simp [Table.change,still],row.1.1.1.1,row.1.1.2⟩
  · cases row

/-- The claim and the layout agree on which data the program only writes before it starts. -/
theorem settled_change {d : Contribution} {p : LayoutPart} (names : p.name = d.name) (thread : p.thread = d.tls) (writes : p.writes = true) :
    LayoutRooms.change p = if Case.settled d then .early else .always := by
  unfold LayoutRooms.change Case.settled Case.arrays
  rw [names,thread]
  simp only [writes,Bool.not_true,Bool.false_eq_true,ite_false,List.any_cons,List.any_nil,List.contains_cons,List.contains_nil,Bool.or_false]
  have a : ("." ++ "preinit_array" : String) = ".preinit_array" := by decide
  have b : ("." ++ "init_array" : String) = ".init_array" := by decide
  have e : ("." ++ "fini_array" : String) = ".fini_array" := by decide
  rw [a,b,e]
  simp only [Bool.or_assoc]

/-- **The loader protects what it should, and nothing else.** -/
theorem protection (h : Laid c kept x l more) (shown : Shown c x.setting l.image) (s : Shielded c x l) : c.guarded = true := by
  have good := (LayoutImage.Good.part h.image).2.2.2.2.2.2.2.2.2.2.1
  unfold Case.guarded
  cases relro : c.options.relro with
  | false =>
    unfold LayoutImage.protected_ at good
    simp only [s.relro,relro,Bool.not_false,ite_true] at good
    simpa only [Bool.not_false,ite_true,sealed_same shown] using good
  | true =>
    have on := s.relro.trans relro
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [List.all_eq_true]
      rintro ⟨i,b⟩ mem
      dsimp only
      by_cases z : (c.data i).size = 0
      · simp [z]
      by_cases one : Case.whole (c.data i) = true
      case neg => simp [one]
      by_cases w : (c.data i).writes = true
      case neg => simp [w]
      by_cases g : ((c.data i).zero && (c.data i).tls) = true
      · simp [g]
      obtain ⟨y,-,r,p,-,part,-,mp,full,lo,hi,-,zero,thread,head,change⟩ := h.room mem z one
      have mine := settled_change (d := c.data i) (p := y.2.toLayoutPart) (by rw [data_source]; exact congrArg LayoutPart.name part)
        (by rw [data_source]; exact congrArg LayoutPart.thread part) (by rw [data_source] at w; exact (congrArg LayoutPart.writes part).trans w)
      have there := mem_solid mp full (by
        rw [thread] at g
        cases hz : r.zero with
        | false => rfl
        | true => rw [zero hz] at g; simpa using g)
      simp only [Bool.or_eq_true]
      refine .inr ?_
      have change := (change w).1.trans mine
      cases st : Case.settled (c.data i) with
      | true =>
        simp only [st,ite_true] at change ⊢
        rw [h.closed shown on there change lo hi,Bool.or_true]
      | false =>
        simp only [st,Bool.false_eq_true,ite_false] at change ⊢
        exact h.opened shown on there change z (by rw [head]; exact lo) hi
    · refine Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr ?_))
      intro t mt
      by_cases kind : t.kind = 2
      case neg => simp [kind]
      obtain ⟨r,p,mem,change,at_,size⟩ := h.dynamic shown s.still s.full mt kind
      rw [h.closed shown on mem change (a := t.vaddr) (n := t.memsz) (by omega) (by omega)]
      simp
    · rw [List.all_eq_true]
      intro e me
      split
      · next is =>
        obtain ⟨r,p,mem,change,lo,hi⟩ := h.inside (s.calls e me is)
        have : Table.change x.setting .callWords = if c.view.eager then .early else .always := by simp [Table.change,s.now]
        rw [this] at change
        cases now : c.view.eager with
        | true =>
          simp only [now,ite_true] at change ⊢
          rw [h.closed shown on mem change (by omega) hi,Bool.or_true]
        | false =>
          simp only [now,Bool.false_eq_true,ite_false] at change ⊢
          exact h.opened shown on mem change (by decide) lo hi
      · next is =>
        obtain ⟨r,p,mem,change,lo,hi⟩ := h.inside (s.words e me is)
        rw [h.closed shown on mem change (by omega) hi,Bool.or_true]
      · next is =>
        rcases s.copies e me is with own|own
        · obtain ⟨r,p,mem,change,lo,hi⟩ := h.inside own
          rw [h.opened shown on mem change own.1 lo hi,Bool.true_or]
        · exact Bool.or_eq_true_iff.mpr (.inr own)
      · rfl

#print axioms protection
end SystemLink.Stages
