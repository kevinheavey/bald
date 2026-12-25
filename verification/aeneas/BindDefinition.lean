import BindVisits
import BaldStageNames
import LinkReferenceSteady

/-! From the choice of a shard to `SameDefinition`, the form in which stage 81 has to deliver it. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open bald_resolve_types (Global Definition)
open LinkObjects (key decodeWith external ReadMode LinkOptions)
open Relr.Elf.Objects (FileInfo)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_output_apply_types.Foreign τ]

/-- The definition of a global in the types of the other stages. The walk over the objects makes no others. -/
def shown : Definition → bald_output_apply_types.bald_resolve_types.Definition
  | .Section s => .Section ⟨s.file,s.sym⟩
  | .Common size align => .Common size align
  | _ => .WeakUndef

/-- The objects of a link, in the words of the stages: `us` as Bald parsed them, and `m` with the numbers of the reference. -/
structure Together (inputs : Inputs (σ := σ)) (on : Contents) (us : List (BaldStage.Parsed τ)) (m : BaldStage.Match) (held : List ByteArray)
    (lost : List Nat) (infos after : Nat → FileInfo) : Prop where
  length : m.slots.length = inputs.files.val.length
  few : inputs.files.val.length ≤ 2^32
  once : (m.slots ++ m.note.toList).Nodup
  note : ∀ n k, m.note = some n → reads held k lost n = []
  file : ∀ (a : Nat) n v, m.slots[a]? = some n → inputs.files.val[a]? = some v → ∃ u old new,
    us[a]? = some u ∧ held[n]? = some new ∧ Relr.Elf.Objects.readInfoAs 8 1 new = .ok (after a) ∧ (infos a).symbols.size ≤ 2^32 ∧
    OneObject v u old new (infos a) (after a) (m.place a) (m.symbol a) n lost (maskOf inputs a) (on.leaves a)

variable {inputs : Inputs (σ := σ)} {on : Contents} {us : List (BaldStage.Parsed τ)} {m : BaldStage.Match} {held : List ByteArray}
  {lost_ : List Nat} {infos after : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat}

theorem Together.files (h : Together inputs on us m held lost_ infos after) : Files τ inputs on held lost_ m.slots m.note infos after m.symbol := by
  refine ⟨h.length,h.few,h.once,h.note,fun a n v slot file => ?_⟩
  obtain ⟨u,old,new,_,rest⟩ := h.file a n v slot file
  exact ⟨u,old,new,m.place a,rest⟩

/-- A symbol that Bald binds a name to, in both linkers. -/
private theorem section_ (h : Together inputs on us m held lost_ infos after) (occurs : Occurs inputs on infos route sh)
    {p : Place} (here : p ∈ places on inputs.files.val.length) {o : Visit σ}
    (mem : o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (plain : o.sym.st_shndx.val ≠ 0xfff2) :
    ∃ u x v k, us[(show Std.U32 from o.source.file).val]? = some u ∧ u.file.symbols.val[(show Std.U32 from o.source.sym).val]? = some x ∧
      v.val = (show Std.U32 from o.source.sym).val ∧ u.file.sym_shndx v = .ok k ∧ (rowOf m.slots after m.symbol o).value = x.st_value.val ∧
      (rowOf m.slots after m.symbol o).sectionId = m.section (show Std.U32 from o.source.file).val (BaldStage.index x k.val) ∧
      (rowOf m.slots after m.symbol o).size = x.st_size.val := by
  rw [by_file] at mem
  obtain ⟨a,inside,mem⟩ := List.mem_flatMap.mp mem
  have lt := List.mem_range.mp inside
  have file : inputs.files.val[a]? = some inputs.files.val[a] := List.getElem?_eq_getElem lt
  have slot : m.slots[a]? = some (m.slots[a]'(h.length.symm ▸ lt)) := List.getElem?_eq_getElem _
  obtain ⟨u,old,new,held_,_,_,small,one⟩ := h.file a _ _ slot file
  rw [occurs.visits here file] at mem
  obtain ⟨⟨i,s⟩,m_,rfl⟩ := List.mem_map.mp mem
  have ha : a < 2^32 := lt_of_lt_of_le lt h.few
  have hi := called_small small m_
  have rows := fun i s m__ => rowOf_look (after := after) (symbols := m.symbol) (v := inputs.files.val[a]) (mask := maskOf inputs a) (leaves := on.leaves a)
    ha (called_small (k := key (spelling infos on p)) (s := s) (i := i) small m__) slot
  obtain ⟨_,size,value,_⟩ := one.fields (a := a) rows m_
  have at_ : (infos a).symbols[i]? = some s := by
    have := (List.mem_filter.mp m_).1
    rwa [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at this
  have own : s.binding ≠ 0 := by have := (List.mem_filter.mp m_).2; simp only [Bool.and_eq_true,bne_iff_ne] at this; exact this.1
  obtain ⟨x,there,same_⟩ := reading one.reads one.carried at_
  have seen : (look inputs.files.val[a] (maskOf inputs a) (on.leaves a) a i).sym = x := by simp [look,there]
  dsimp only at plain size value rows ⊢
  rw [seen] at plain size value
  have ea : (BitVec.ofNat 32 a).toNat = a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]
  have ei : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  obtain ⟨n,k,num,ran,sect⟩ := same_.sect
  have normal : BaldStage.index (sym x) k.val = s.sect := by
    rcases placed one.carried there same_ with ⟨wide,k',_,e⟩ | ⟨_,_,_,e | ⟨_,e⟩⟩ | ⟨low,e⟩
    · rw [sect]; have : k'.val < 2^32 := by scalar_tac
      split
      · rename_i l; unfold LinkIndex.inputLargeCommon at l; omega
      · rfl
    · rw [sect]; have := x.st_shndx.hBounds
      split
      · rename_i l
        obtain ⟨_,_,no,_⟩ | ⟨low,_⟩ := (placed one.carried there same_).resolve_left (by rintro ⟨w,_⟩; omega)
        · unfold LinkIndex.inputLargeCommon at l; omega
        · omega
      · rfl
    · exact absurd e plain
    · rw [sect]
      split
      · rename_i l; unfold LinkIndex.inputLargeCommon at l; omega
      · rfl
  refine ⟨u,sym x,n,k,?_,?_,?_,ran,value,?_,size⟩
  · change us[(BitVec.ofNat 32 a).toNat]? = _; rw [ea]; exact held_
  · change u.file.symbols.val[(BitVec.ofNat 32 i).toNat]? = _
    rw [ei,one.carried.symbols,List.getElem?_map,there]; rfl
  · change n.val = (BitVec.ofNat 32 i).toNat; rw [ei]; exact num
  · rw [rows i s m_,normal]
    change (renewed (after a) (m.symbol a) i).sect + LinkIndex.stride * _ = m.section (BitVec.ofNat 32 a).toNat s.sect
    rw [ea,((one.renews at_).2.2.2.2 own).1,BaldStage.Match.section,List.getD_eq_getElem?_getD,slot]; rfl

/-- The same if the winner stays. -/
private theorem Together.definition_same (h : Together inputs on us m held lost_ infos after) (occurs : Occurs inputs on infos route sh)
    {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {xs} {more : List Nat}
    (decoded : decodeWith reg arc opt mode = .ok (i,ps,xs)) {p : Place} (here : p ∈ places on inputs.files.val.length)
    {g : Global (σ := σ)} {c : Choice} (holds : Holds g c)
    (agree : Agree (rowOf m.slots after m.symbol) (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (rest i more)
      (key (spelling infos on p)) c (LinkPlan.oracle i (key (spelling infos on p))))
    (shared : ∀ d ∈ LinkResolve.unmasked i, d.common.isSome = true → (!more.contains d.sectionId) = true)
    (pends : (LinkReference.Selector.summary (rest i more) (key (spelling infos on p))).pending →
      (LinkReference.Selector.summary (LinkResolve.unmasked i) (key (spelling infos on p))).pending) :
    BaldStage.SameDefinition us m i ps (spelling infos on p) (shown g.def) := by
  have def_ := holds.1
  have placed_ {o : Visit σ} (mem : o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (plain : o.sym.st_shndx.val ≠ 0xfff2)
      (win : some (rowOf m.slots after m.symbol o) = LinkPlan.oracle i (key (spelling infos on p))) :
      BaldStage.SameDefinition us m i ps (spelling infos on p) (.Section ⟨o.source.file,o.source.sym⟩) := by
    obtain ⟨u,x,v,k,hu,hx,hv,hk,value,sect,size⟩ := section_ h occurs here mem plain
    exact ⟨_,win.symm,u,x,v,k,hu,hx,hv,hk,value,.inl ⟨sect,size⟩⟩
  generalize win : LinkPlan.oracle i (key (spelling infos on p)) = w at agree
  cases agree with
  | none => rw [def_]; intro t some_; rw [win] at some_; cases some_
  | weak mem kind =>
    rw [def_]
    simp only [Visit.weak,Bool.and_eq_true,bne_iff_ne] at kind
    exact placed_ mem kind.1.2 win.symm
  | strong mem kind =>
    rw [def_]
    simp only [Visit.strong,Bool.and_eq_true,bne_iff_ne] at kind
    exact placed_ mem kind.1.2 win.symm
  | common open_ size align =>
    rw [def_]
    obtain ⟨sizes,aligns⟩ := LinkResolve.Visit.summary_kept shared (key (spelling infos on p))
    change (LinkReference.Selector.summary (rest i more) _).size = _ at sizes
    change (LinkReference.Selector.summary (rest i more) _).alignment = _ at aligns
    rw [sizes] at size
    rw [aligns] at align
    obtain ⟨c,live,name_⟩ := LinkReference.Selector.allocation.mp (pends open_)
    obtain ⟨made,align_⟩ := LinkReference.Selector.storage live
    rw [name_] at made align_
    have part := LinkReference.Targets.common_parts decoded c live
    have size_ : c.size = (LinkReference.Selector.summary (LinkResolve.unmasked i) (key (spelling infos on p))).size := congrArg LinkResolve.Defn.size made
    refine ⟨_,win,rfl,rfl,rfl,_,part,?_,size_.trans size,rfl,?_⟩
    · change c.defn.sectionId = _
      rw [made]; rfl
    · change max 1 c.alignment = _
      rw [align_,align]

/-- What Bald leaves out besides the sections that lost to other groups: exactly those that the program cannot contain. They hold no
tentative definition. -/
structure Leaves (i : LinkResolve.Input) (ps : List LinkObjects.Part) (more : List Nat) : Prop where
  shared : ∀ d ∈ LinkResolve.unmasked i, d.common.isSome = true → more.contains d.sectionId = false
  exact_ : ∀ d ∈ LinkResolve.unmasked i, more.contains d.sectionId = true ↔ BaldStage.Unplaced i ps d

/-- Bald can leave out nothing else if the program can contain every definition. -/
theorem Leaves.nothing {i : LinkResolve.Input} {ps : List LinkObjects.Part} (all : ∀ d ∈ LinkResolve.unmasked i, ¬BaldStage.Unplaced i ps d) : Leaves i ps [] :=
  ⟨by simp,fun d m => by simp [all d m]⟩

/-- If nothing is left for a name, the program cannot contain the reference's winner either. -/
theorem Leaves.missing {i : LinkResolve.Input} {ps : List LinkObjects.Part} {more : List Nat} (left : Leaves i ps more) {k : Nat}
    (none_ : LinkResolve.Visit.winnerOf (rest i more) k = none) {t} (win : LinkPlan.oracle i k = some t) : BaldStage.Unplaced i ps t := by
  rcases LinkResolve.Visit.winner_kept (p := fun d => !more.contains d.sectionId) (fun d m c => by rw [left.shared d m c]; rfl) k with ⟨stays,_⟩ | ⟨x,win',mx,_,gone⟩
  · have := stays.symm.trans none_
    rw [← LinkResolve.Visit.oracle_of,win] at this; cases this
  · obtain rfl := Option.some.inj ((show LinkPlan.oracle i k = some x from win').symm.trans win)
    exact (left.exact_ _ mx).mp (by simpa using gone)

/-- If nothing is left for a name, the program can contain no definition of it. -/
theorem Leaves.vacant {i : LinkResolve.Input} {ps : List LinkObjects.Part} {more : List Nat} (left : Leaves i ps more) {n : List Nat}
    (none_ : LinkResolve.Visit.winnerOf (rest i more) (key n) = none) : LinkReference.Steady.Vacant i ps n := by
  intro o mo _ e me same
  by_cases lost : e.sectionId ∈ LinkResolve.discarded i
  · exact .inl (.group lost)
  have here : e ∈ LinkResolve.unmasked i := by
    unfold LinkResolve.unmasked
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨o,mo,me⟩,by simpa using lost⟩
  cases out : more.contains e.sectionId with
  | true => exact (left.exact_ e here).mp out
  | false => exact absurd same (LinkResolve.Visit.winner_none none_ (List.mem_filter.mpr ⟨here,by rw [out]; rfl⟩))

/-- If the reference has no definition of a name, neither do the rest. -/
theorem Leaves.unnamed {i : LinkResolve.Input} {ps : List LinkObjects.Part} {more : List Nat} (left : Leaves i ps more) {k : Nat}
    (none_ : LinkPlan.oracle i k = none) : LinkResolve.Visit.winnerOf (rest i more) k = none := by
  rcases LinkResolve.Visit.winner_kept (p := fun d => !more.contains d.sectionId) (fun d m c => by rw [left.shared d m c]; rfl) k with ⟨stays,_⟩ | ⟨x,win',_⟩
  · exact stays.trans none_
  · cases none_.symm.trans win'

/-- The reference has every definition of a name that Bald counts. -/
theorem Together.has (h : Together inputs on us m held lost_ infos after) (occurs : Occurs inputs on infos route sh)
    {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {xs} {more : List Nat}
    (static : LinkReference.Targets.Static mode) (decoded : decodeWith reg arc opt mode = .ok (i,ps,xs)) (files : held = reg ++ arc)
    (dropped : lost_ = LinkResolve.discarded i ++ more)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔ n ∈ m.slots ∨ m.note = some n)
    {p : Place} (here : p ∈ places on inputs.files.val.length) (named : external (key (spelling infos on p)) = true) {o : Visit σ}
    (mem : o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (live : o.live = true) :
    rowOf m.slots after m.symbol o ∈ rest i more ∧ (rowOf m.slots after m.symbol o).key = key (spelling infos on p) := by
  subst files dropped
  exact (h.files.objects occurs here).name.has static decoded named selected mem live

/-- The definition that a shard gives to a name is the one of the reference, as stage 81 has to state it. If the program cannot
contain that one, Bald takes one of the rest. -/
theorem Together.definition (h : Together inputs on us m held lost_ infos after) (occurs : Occurs inputs on infos route sh)
    {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {xs} {more : List Nat}
    (decoded : decodeWith reg arc opt mode = .ok (i,ps,xs)) {p : Place} (here : p ∈ places on inputs.files.val.length)
    {g : Global (σ := σ)} {c : Choice} (holds : Holds g c)
    (agree : Agree (rowOf m.slots after m.symbol) (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (rest i more)
      (key (spelling infos on p)) c (LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p))))
    (left : Leaves i ps more) (has : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.live = true →
      rowOf m.slots after m.symbol o ∈ rest i more ∧ (rowOf m.slots after m.symbol o).key = key (spelling infos on p)) :
    BaldStage.SameDefinition us m i ps (spelling infos on p) (shown g.def) ∨ BaldStage.Passes us m i ps (spelling infos on p) (shown g.def) := by
  have shared : ∀ d ∈ LinkResolve.unmasked i, d.common.isSome = true → (!more.contains d.sectionId) = true := fun d m c => by
    rw [left.shared d m c]; rfl
  rcases LinkResolve.Visit.winner_kept shared (key (spelling infos on p)) with ⟨stays,pends⟩ | ⟨t,win,mt,_,gone⟩
  · refine .inl ?_
    change LinkResolve.Visit.winnerOf (rest i more) _ = LinkPlan.oracle i _ at stays
    rw [stays] at agree
    exact Together.definition_same h occurs decoded here holds agree shared pends
  · refine .inr ⟨t,win,(left.exact_ t mt).mp (by simpa using gone),fun s shows => ?_⟩
    have def_ := holds.1
    rw [def_] at shows
    have placed_ {o : Visit σ} {w} (is : c.def' = .Section o.source) (win' : LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p)) = some w)
        (same : w = rowOf m.slots after m.symbol o) (mem : o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (live : o.live = true)
        (plain : o.sym.st_shndx.val ≠ 0xfff2) : ∃ e, BaldStage.Remains i ps (spelling infos on p) e ∧ BaldStage.StandsFor us m s e ∧
          ∀ e', BaldStage.Remains i ps (spelling infos on p) e' → e'.weak = false → e.weak = false := by
      subst same
      obtain ⟨mine,named⟩ := has o mem live
      obtain ⟨u,x,v,k,hu,hx,hv,hk,value,sect,size⟩ := section_ h occurs here mem plain
      have source {d : LinkResolve.Defn} (md : d ∈ LinkResolve.unmasked i) : ∃ o ∈ LinkResolve.select i, d ∈ o.defs :=
        List.mem_flatMap.mp (List.mem_filter.mp md).1
      obtain ⟨inside,kept⟩ := List.mem_filter.mp mine
      rw [is] at shows
      cases shows
      refine ⟨_,⟨source inside,named,fun lost => ?_⟩,⟨u,x,v,k,hu,hx,hv,hk,value,.inl ⟨sect,size⟩⟩,?_⟩
      · rw [(left.exact_ _ inside).mpr lost] at kept; cases kept
      · rintro e' ⟨⟨o',mo',me'⟩,key',real⟩ strong_
        have held : e' ∈ LinkResolve.unmasked i := List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨o',mo',me'⟩,by
          simp only [Bool.not_eq_true']
          by_contra lost
          exact real (.inl (.group (by simpa using lost)))⟩
        have : e' ∈ rest i more := List.mem_filter.mpr ⟨held,by
          cases c : more.contains e'.sectionId with
          | false => rfl
          | true => exact absurd ((left.exact_ _ held).mp c) real⟩
        exact LinkResolve.Visit.winner_strong this key' strong_ win'
    generalize win' : LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p)) = w at agree
    cases agree with
    | none => cases shows
    | common => cases shows
    | weak mem kind =>
      simp only [Visit.weak,Bool.and_eq_true,bne_iff_ne] at kind
      exact placed_ rfl win' rfl mem kind.1.1 kind.1.2
    | strong mem kind =>
      simp only [Visit.strong,Bool.and_eq_true,bne_iff_ne] at kind
      exact placed_ rfl win' rfl mem kind.1.1 kind.1.2

#print axioms Together.definition
end bald_resolve_walk
