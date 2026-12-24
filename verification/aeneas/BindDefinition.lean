import BindVisits
import BaldStageNames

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

/-- The definition that a shard gives to a name is the one of the reference, as stage 81 has to state it. -/
theorem Together.definition (h : Together inputs on us m held lost_ infos after) (occurs : Occurs inputs on infos route sh)
    {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {xs}
    (decoded : decodeWith reg arc opt mode = .ok (i,ps,xs)) {p : Place} (here : p ∈ places on inputs.files.val.length)
    {g : Global (σ := σ)} {c : Choice} (holds : Holds g c)
    (agree : Agree (rowOf m.slots after m.symbol) (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (LinkResolve.unmasked i)
      (key (spelling infos on p)) c (LinkPlan.oracle i (key (spelling infos on p)))) :
    BaldStage.SameDefinition us m i ps (spelling infos on p) (shown g.def) := by
  have def_ := holds.2.1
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
    obtain ⟨c,live,name_⟩ := LinkReference.Selector.allocation.mp open_
    obtain ⟨made,align_⟩ := LinkReference.Selector.storage live
    rw [name_] at made align_
    have part := LinkReference.Targets.common_parts decoded c live
    have size_ : c.size = (LinkReference.Selector.summary (LinkResolve.unmasked i) (key (spelling infos on p))).size := congrArg LinkResolve.Defn.size made
    refine ⟨_,win,rfl,rfl,rfl,_,part,?_,size_.trans size,rfl,?_⟩
    · change c.defn.sectionId = _
      rw [made]; rfl
    · change max 1 c.alignment = _
      rw [align_,align]

#print axioms Together.definition
end bald_resolve_walk
