import GcStage
import GroupRing
import OwnedSections

/-! Stage 82: the rings of the groups and the edges to sections with SHF_LINK_ORDER are what `Graphed` and `Waits` ask for. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
open bald_gc_closure (GcGraphView)
open GraphEdges GcExpand GroupRingProofs OwnedSections
variable {τ : Type} [bald_gc_closure.Foreign τ]

/-- What the parsed file says about groups and about sections that describe others. -/
structure Listed (obj : GcFile τ) (old : ByteArray) (f : FileInfo) : Prop where
  headers : List.Forall₂ (fun h s => h.sh_flags.val = s.flags ∧ h.sh_link.val = s.link) obj.sections.val f.sections.toList
  groups : obj.comdat_groups.val.map (fun g => g.members.val.map (fun m => (show Aeneas.Std.U32 from m).val)) =
    (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)).map (groupMembers old)
  /-- It is not for 32-bit ARM. -/
  machine : obj.e_machine.val ≠ 40
  ordered : ∀ i, (∃ n ∈ obj.link_order_sections.val, n.val = i) ↔ ∃ s, f.sections[i]? = some s ∧ s.flags &&& 0x80 ≠ 0
  asks : obj.may_have_link_order = true ↔ obj.link_order_sections.val ≠ []
  /-- Bald refuses another number. -/
  links : ∀ s ∈ f.sections.toList, s.flags &&& 0x80 ≠ 0 → s.link < f.sections.size
  few : obj.link_order_sections.val.length < 2^32

/-- What the reference checks for a file that takes part. -/
structure Tidy (old : ByteArray) (f : FileInfo) : Prop where
  single : singleGroups old f = true
  inside : ∀ t ∈ f.sections.toList, t.kind = 17 → ∀ x ∈ groupMembers old t, x < f.sections.size

variable {graph : GcGraphView} {obj : GcFile τ} {old : ByteArray} {f : FileInfo}

private theorem member_of (l : Listed obj old f) {t : Objects.Section} (mt : t ∈ f.sections.toList) (kind : t.kind = 17) {x : Nat}
    (mx : x ∈ groupMembers old t) : ∃ g ∈ obj.comdat_groups.val, g.members.val.map (fun m => (show Aeneas.Std.U32 from m).val) = groupMembers old t := by
  have big : 4 ≤ t.size := by
    unfold groupMembers at mx
    simp only [List.mem_map,List.mem_range] at mx
    omega
  have : groupMembers old t ∈ (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)).map (groupMembers old) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨mt,by simp [kind,big]⟩)
  rw [← l.groups] at this
  exact List.mem_map.mp this

private theorem group_of (l : Listed obj old f) {g} (mg : g ∈ obj.comdat_groups.val) : ∃ t ∈ f.sections.toList, t.kind = 17 ∧
    g.members.val.map (fun m => (show Aeneas.Std.U32 from m).val) = groupMembers old t := by
  have := List.mem_map_of_mem (f := fun g : bald_gc_closure.bald_input_types.ComdatGroup => g.members.val.map (fun m => (show Aeneas.Std.U32 from m).val)) mg
  rw [l.groups] at this
  obtain ⟨t,mt,eq⟩ := List.mem_map.mp this
  obtain ⟨mt,kind⟩ := List.mem_filter.mp mt
  simp only [Bool.and_eq_true,beq_iff_eq] at kind
  exact ⟨t,mt,kind.1,eq.symm⟩

/-- The table of rings of a tidy file. -/
theorem Listed.ring (l : Listed obj old f) (tidy : Tidy old f) : ∃ ring, bald_gc_closure.bald_gc_state.group_ring obj = .ok ring ∧
    Rings (obj.comdat_groups.val.map (·.members.val)) (Aeneas.Std.alloc.vec.Vec.val ring) := by
  refine ring_exact obj ?_ ?_
  · have flat := (distinctIn_sound tidy.single).1
    have sub : ((f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)).map (groupMembers old)).flatten.Nodup := by
      refine List.Nodup.sublist ?_ flat
      rw [List.flatMap_def]
      refine List.Sublist.flatten (List.Sublist.map _ (List.monotone_filter_right _ fun s h => ?_))
      exact (Bool.and_eq_true _ _ ▸ h).1
    rw [← l.groups] at sub
    refine List.Nodup.of_map (fun m => (show Aeneas.Std.U32 from m).val) ?_
    rwa [List.map_flatten,List.map_map]
  · intro g mg m mm
    obtain ⟨t,mt,kind,eq⟩ := group_of l mg
    have := tidy.inside t mt kind m.val (by rw [← eq]; exact List.mem_map.mpr ⟨m,mm,rfl⟩)
    rw [l.headers.length_eq]
    simpa using this

/-- The graph has the ring of each file. -/
def Ringed (τ : Type) [bald_gc_closure.Foreign τ] (raw : List ByteArray) (graph : GcGraphView) : Prop :=
  ∀ file : GcFileId, ∀ ring, graph.rings.val[file.val]? = some ring → ∃ old f, Holds raw file.val old f ∧
    ∃ obj : GcFile τ, Listed obj old f ∧ Tidy old f ∧ bald_gc_closure.bald_gc_state.group_ring obj = .ok ring

variable {raw : List ByteArray}

private theorem fields (h : Ringed τ raw graph) {file : GcFileId} {ring} (at_ : graph.rings.val[file.val]? = some ring) :
    ∃ old f, Holds raw file.val old f ∧ ∃ obj : GcFile τ, Listed obj old f ∧ Tidy old f ∧
      Rings (obj.comdat_groups.val.map (·.members.val)) (Aeneas.Std.alloc.vec.Vec.val ring) := by
  obtain ⟨old,f,holds,obj,l,tidy,ran⟩ := h file ring at_
  obtain ⟨ring',ran',rings⟩ := l.ring tidy
  obtain rfl : ring = ring' := by simpa using ran.symm.trans ran'
  exact ⟨old,f,holds,obj,l,tidy,rings⟩

/-- `Graphed.sibling`: a ring stays inside a group. -/
theorem Ringed.sibling (h : Ringed τ raw graph) {s t : GcSection} (next : GcExpand.sibling graph s = some t) : ∃ old f g, Holds raw s.file.val old f ∧
    g ∈ f.sections.toList ∧ g.kind = 17 ∧ s.section.val ∈ groupMembers old g ∧ t.section.val ∈ groupMembers old g ∧ t.file = s.file := by
  unfold GcExpand.sibling at next
  obtain ⟨n,at_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨ring,here,at_⟩ := Option.bind_eq_some_iff.mp at_
  split at next
  · cases next
  rename_i some_
  obtain rfl := Option.some.inj next
  obtain ⟨old,f,holds,obj,l,_,rings⟩ := fields h here
  by_cases mem : ∃ g ∈ obj.comdat_groups.val.map (·.members.val), ∃ m ∈ g, m.val = s.section.val
  · obtain ⟨_,mg,m,mm,is⟩ := mem
    obtain ⟨g,mg',rfl⟩ := List.mem_map.mp mg
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mm
    have linked := rings.linked _ mg i hi
    rw [is] at linked
    obtain rfl := Option.some.inj (linked.symm.trans at_)
    obtain ⟨t,mt,kind,eq⟩ := group_of l mg'
    exact ⟨old,f,t,holds,mt,kind,by rw [← eq,← is]; exact List.mem_map.mpr ⟨_,mm,rfl⟩,
      by rw [← eq]; exact List.mem_map.mpr ⟨_,List.getElem_mem _,rfl⟩,rfl⟩
  · exact absurd (rings.alone s.section.val n (fun g mg m mm is => mem ⟨g,mg,m,mm,is⟩) at_) some_

/-- `Graphed.rings`: a ring visits its whole group. -/
theorem Ringed.rings (h : Ringed τ raw graph) (count : graph.rings.val.length = raw.length) (few : raw.length < 2^32) {file : Nat} {t : Objects.Section}
    (holds : Holds raw file old f) (mt : t ∈ f.sections.toList) (kind : t.kind = 17) {x y : Nat} (mx : x ∈ groupMembers old t)
    (my : y ∈ groupMembers old t) :
    Relation.ReflTransGen (fun a n => ∃ s t, spot s = a ∧ spot t = n ∧ GcExpand.sibling graph s = some t) (file,x) (file,y) := by
  have here := (List.getElem?_eq_some_iff.mp holds.1).choose
  obtain ⟨fi,rfl⟩ : ∃ x : GcFileId, x.val = file := ⟨⟨BitVec.ofNat 32 file⟩,Nat.mod_eq_of_lt (by omega)⟩
  have at_ : graph.rings.val[fi.val]? = some graph.rings.val[fi.val] := List.getElem?_eq_getElem _
  obtain ⟨old',f',holds',obj,l,tidy,rings⟩ := fields h at_
  obtain ⟨rfl,rfl⟩ := holds.same holds'
  obtain ⟨g,mg,eq⟩ := member_of l mt kind mx
  have linked : GroupRingProofs.Linked g.members.val (Aeneas.Std.alloc.vec.Vec.val graph.rings.val[fi.val]) (Aeneas.Std.alloc.vec.Vec.val graph.rings.val[fi.val]) :=
    ⟨rfl,rings.linked _ (List.mem_map.mpr ⟨g,mg,rfl⟩),fun _ _ => rfl⟩
  rw [← eq] at mx my
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mx
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp my
  have low : ∀ m ∈ g.members.val, m ≠ Aeneas.Std.core.num.U32.MAX := by
    intro m mm eq_
    have low := tidy.inside t mt kind m.val (by rw [← eq]; exact List.mem_map.mpr ⟨m,mm,rfl⟩)
    have := (numbered holds.2 mt).2.2
    rw [eq_] at low
    have max : Aeneas.Std.core.num.U32.MAX.val = 2^32 - 1 := rfl
    omega
  -- Each step of the ring starts and ends in the group.
  have walk : ∀ z, Relation.ReflTransGen (fun x y : bald_gc_closure.bald_input_types.SectionId =>
      (Aeneas.Std.alloc.vec.Vec.val graph.rings.val[fi.val])[x.val]? = some y) a z → z ∈ g.members.val ∧
        Relation.ReflTransGen (fun a n => ∃ s t, spot s = a ∧ spot t = n ∧ GcExpand.sibling graph s = some t) (fi.val,a.val) (fi.val,z.val) := by
    intro z way
    induction way with
    | refl => exact ⟨ma,.refl⟩
    | @tail p q _ step ih =>
      obtain ⟨mp,before⟩ := ih
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mp
      obtain rfl := Option.some.inj ((linked.ring i hi).symm.trans step)
      have mq : after g.members.val i hi ∈ g.members.val := List.getElem_mem _
      refine ⟨mq,before.tail ⟨⟨fi,g.members.val[i]⟩,⟨fi,after g.members.val i hi⟩,rfl,rfl,?_⟩⟩
      unfold GcExpand.sibling
      simp only [at_,Option.bind_some]
      rw [show (Aeneas.Std.alloc.vec.Vec.val graph.rings.val[fi.val])[g.members.val[i].val]? = _ from step]
      simp only [Option.bind_some]
      rw [ite_eq_right (low _ mq)]
  exact (walk c (visits _ _ _ linked a c ma mc)).2

/-! ### Sections with SHF_LINK_ORDER -/

private theorem owner_flagged (l : Listed obj old f) {i : Nat} {s : Objects.Section} (at_ : f.sections[i]? = some s) (order : s.flags &&& 0x80 ≠ 0) :
    owner obj.sections.val i = if s.link = 0 then none else some s.link := by
  have inside := (Array.getElem?_eq_some_iff.mp at_).choose
  have len := l.headers.length_eq
  have low : i < obj.sections.val.length := by simp only [Array.length_toList] at len; omega
  have both := (List.forall₂_iff_get.mp l.headers).2 i low (by simpa using inside)
  simp only [List.get_eq_getElem,Array.getElem_toList,(Array.getElem?_eq_some_iff.mp at_).choose_spec] at both
  have link := l.links s (by rw [← (Array.getElem?_eq_some_iff.mp at_).choose_spec]; simp) order
  unfold owner
  rw [List.getElem?_eq_getElem low]
  simp only [Option.bind_some,both.1,both.2]
  simp only [Array.length_toList] at len
  by_cases zero : s.link = 0 <;> simp [zero,order,len,link]

/-- What the edges of one file are. -/
theorem Listed.pairs (l : Listed obj old f) {fi : Aeneas.Std.Usize} (small : fi.val < 2^32) (all : f.sections.size < 2^32) :
    ∃ r, bald_gc_closure.bald_gc_unwind.link_order_group fi obj = .ok r ∧ ∀ p, p ∈ (r.map OwnedSections.pairs).getD [] ↔
      ∃ i s, f.sections[i]? = some s ∧ s.flags &&& 0x80 ≠ 0 ∧ s.link ≠ 0 ∧ p = (⟨⟨BitVec.ofNat 32 fi.val⟩,⟨BitVec.ofNat 32 s.link⟩⟩,
        ⟨⟨BitVec.ofNat 32 fi.val⟩,⟨BitVec.ofNat 32 i⟩⟩) := by
  have len : obj.sections.val.length = f.sections.size := by simpa using l.headers.length_eq
  obtain ⟨r,ran,_,is⟩ := group_exact fi obj small (by omega) l.few (by
    intro n mn
    obtain ⟨s,at_,_⟩ := (l.ordered n.val).mp ⟨n,mn,rfl⟩
    have := (Array.getElem?_eq_some_iff.mp at_).choose
    omega)
  refine ⟨r,ran,fun p => ?_⟩
  rw [is]
  by_cases some_ : obj.link_order_sections.val = []
  · have no : obj.may_have_link_order = false := by
      rw [Bool.eq_false_iff]; exact fun yes => l.asks.mp yes some_
    rw [ite_eq_left ⟨no,l.machine⟩]
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨i,s,at_,order,_⟩
    obtain ⟨n,mn,_⟩ := (l.ordered i).mpr ⟨s,at_,order⟩
    rw [some_] at mn; cases mn
  · rw [ite_eq_right (by simp [l.asks.mpr some_]),ite_eq_left ⟨l.machine,some_⟩]
    simp only [owned,List.mem_filterMap,List.mem_map,Option.map_eq_some_iff]
    constructor
    · rintro ⟨i,⟨n,mn,rfl⟩,link,own,rfl⟩
      obtain ⟨s,at_,order⟩ := (l.ordered n.val).mp ⟨n,mn,rfl⟩
      rw [owner_flagged l at_ order] at own
      split at own
      · cases own
      rename_i some_
      obtain rfl := Option.some.inj own
      exact ⟨_,s,at_,order,some_,rfl⟩
    · rintro ⟨i,s,at_,order,some_,rfl⟩
      obtain ⟨n,mn,rfl⟩ := (l.ordered i).mpr ⟨s,at_,order⟩
      exact ⟨n.val,⟨n,mn,rfl⟩,s.link,by rw [owner_flagged l at_ order,ite_eq_right some_],rfl⟩

theorem kept_pairs {G : bald_gc_closure.bald_gc_unwind.ArmedFdeGroup} {a c : GcSection} : UnwindPass.Keeps G a c ↔ (a,c) ∈ OwnedSections.pairs G := by
  unfold UnwindPass.Keeps OwnedSections.pairs
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨fde,mem,rfl,here⟩
    exact ⟨fde,mem,c,here,rfl,rfl⟩
  · rintro ⟨fde,mem,_,here,rfl,rfl⟩
    exact ⟨fde,mem,rfl,here⟩

variable {σ : Type} [bald_output_apply_types.Foreign σ] {us : List (Parsed σ)} {b : Binding σ}
open bald_gc_closure.bald_gc_unwind (ArmedFdeGroup)
open ChaseWaiting (Kept)

private theorem spot_of {file i : Nat} (small : file < 2^32) (low : i < 2^32) :
    spot ⟨⟨BitVec.ofNat 32 file⟩,⟨BitVec.ofNat 32 i⟩⟩ = (file,i) := by
  unfold spot
  simp only [Prod.mk.injEq]
  exact ⟨Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt low⟩

/-- The groups of the edges to sections with SHF_LINK_ORDER: one for each file that has any. -/
structure Orders (τ : Type) [bald_gc_closure.Foreign τ] (raw : List ByteArray) (groups : List ArmedFdeGroup) : Prop where
  each : ∀ G ∈ groups, ∃ (fi : Aeneas.Std.Usize) (old : ByteArray) (f : FileInfo) (obj : GcFile τ), Holds raw fi.val old f ∧ Listed obj old f ∧
    bald_gc_closure.bald_gc_unwind.link_order_group fi obj = .ok (some G)
  all : ∀ (fi : Aeneas.Std.Usize) old f, Holds raw fi.val old f → ∃ obj : GcFile τ, Listed obj old f ∧
    ∀ G, bald_gc_closure.bald_gc_unwind.link_order_group fi obj = .ok (some G) → G ∈ groups

/-- `Waits.ordered`: a section keeps those that describe it. -/
theorem Orders.ordered {groups : List ArmedFdeGroup} (h : Orders τ raw groups) (few : raw.length < 2^32) {file : Nat} {s : Objects.Section}
    (holds : Holds raw file old f) (ms : s ∈ f.sections.toList) (order : s.flags &&& 0x80 ≠ 0) (some_ : s.link ≠ 0) :
    ∃ a t, spot a = (file,s.link) ∧ spot t = (file,s.index) ∧ Kept groups a t := by
  have here := (List.getElem?_eq_some_iff.mp holds.1).choose
  have low := numbered holds.2 ms
  obtain ⟨fi,rfl⟩ : ∃ fi : Aeneas.Std.Usize, fi.val = file :=
    ⟨Aeneas.Std.UScalar.cast .Usize (⟨BitVec.ofNat 32 file⟩ : Aeneas.Std.U32),by
      rw [Aeneas.Std.U32.cast_Usize_val_eq]; exact Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨obj,l,mem⟩ := h.all fi old f holds
  obtain ⟨r,ran,is⟩ := l.pairs (fi := fi) (by omega) low.2.2
  have link := l.links s ms order
  have pair := (is _).mpr ⟨s.index,s,low.2.1,order,some_,rfl⟩
  cases r with
  | none => cases pair
  | some G =>
    exact ⟨_,_,spot_of (by omega) (by omega),spot_of (by omega) (by omega),G,mem G ran,kept_pairs.mpr pair⟩

/-- `Waits.edge` for these groups, if each such section and the one that it describes have contents. -/
theorem Orders.edge {groups : List ArmedFdeGroup} (h : Orders τ raw groups) (few : raw.length < 2^32)
    (solid : ∀ file old f s, Holds raw file old f → s ∈ f.sections.toList → s.flags &&& 0x80 ≠ 0 → s.link ≠ 0 →
      Edited.lasting s = true ∧ Solid raw (file,s.link)) {a t : GcSection} (kept : Kept groups a t) : Edge raw us b (spot a) (spot t) := by
  obtain ⟨G,mem,keeps⟩ := kept
  obtain ⟨fi,old,f,obj,holds,l,ran⟩ := h.each G mem
  have here := (List.getElem?_eq_some_iff.mp holds.1).choose
  have size : f.sections.size < 2^32 := (tables holds.2).2.1
  obtain ⟨r,ran',is⟩ := l.pairs (fi := fi) (by omega) size
  obtain rfl : some G = r := by simpa using ran.symm.trans ran'
  obtain ⟨i,s,at_,order,some_,eq⟩ := (is _).mp (kept_pairs.mp keeps)
  have number := Edited.read_sections holds.2 at_
  have ms : s ∈ f.sections.toList := by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_
  have low := (Array.getElem?_eq_some_iff.mp at_).choose
  have link := l.links s ms order
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [spot_of (by omega) (by omega),spot_of (by omega) (by omega),← number]
  obtain ⟨lasts,owner⟩ := solid _ old f s holds ms order some_
  exact .ordered holds ms lasts order owner

/-- What the group of the markers such as `__start_x` was made from: which section refers to which name, and what each name selects. -/
structure Referred (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (names : List (List Nat)) (targets : List (List GcSection))
    (referrers : List (GcSection × Nat)) : Prop where
  uses : ∀ file old f q s sym y g x stop, Holds raw file old f → q ∈ f.sections.toList → q.relocations = true → s ∈ f.sections.toList →
    q.info = s.index → s.flags &&& 2 ≠ 0 → Edited.unwinds old f s = false →
    (∀ w, Edited.called old f s = some w → ¬Equivalence.Traced w) → sym ∈ Edited.symbolsOf old q → sym ≠ 0 → f.symbols[sym]? = some y →
    y.binding ≠ 0 → Edited.base y.name = Edited.base (SectionBounds.spelling x stop) → b.of us file sym = some g → Open g.def →
    sectionIdentifier x = true → (∃ n old' f' s', Shows raw n old' f' s' x ∧ b.dropped n.1 n.2 ≠ true) →
      ∃ (a : GcSection) (k : Nat), spot a = (file,s.index) ∧ names[k]? = some x ∧ (a,k) ∈ referrers
  /-- Nothing else refers to a name. -/
  only_ : ∀ (a : GcSection) (k : Nat), (a,k) ∈ referrers → ∃ x : List Nat, names[k]? = some x ∧ ∃ file old f q s sym y stop, Holds raw file old f ∧ q ∈ f.sections.toList ∧
    q.relocations = true ∧ s ∈ f.sections.toList ∧ Edited.lasting s = true ∧ q.info = s.index ∧ Edited.followed old f s = true ∧
    Edited.unwinds old f s = false ∧ sym ∈ Edited.symbolsOf old q ∧ sym ≠ 0 ∧ f.symbols[sym]? = some y ∧ y.binding ≠ 0 ∧
    Edited.base y.name = Edited.base (SectionBounds.spelling x stop) ∧ spot a = (file,s.index)
  picks : ∀ (k : Nat) (x : List Nat), names[k]? = some x → ∃ T : List GcSection, targets[k]? = some T ∧ ∀ n old f s, Shows raw n old f s x → b.dropped n.1 n.2 ≠ true → ∃ t ∈ T, spot t = n
  picked : ∀ (k : Nat) (x : List Nat) (T : List GcSection), names[k]? = some x → targets[k]? = some T → ∀ t ∈ T, ∃ old f s, Shows raw (spot t) old f s x ∧ Edited.lasting s = true

/-- All conditional edges are as `Marking` wants them. `frames` are the groups of unwind records, `marker` is the group of the markers. -/
theorem waits_exact {frames orders : List ArmedFdeGroup} {marker : Option ArmedFdeGroup} {named : GcSection → GcSection → Prop} (few : raw.length < 2^32)
    (order : Orders τ raw orders) (solid : ∀ file old f s, Holds raw file old f → s ∈ f.sections.toList → s.flags &&& 0x80 ≠ 0 → s.link ≠ 0 →
      Edited.lasting s = true ∧ Solid raw (file,s.link))
    (silent : ∀ G ∈ frames, ∀ a t, ¬UnwindPass.Keeps G a t) (metadata : ∀ s t, named s t → Edge raw us b (spot s) (spot t))
    {names : List (List Nat)} {targets : List (List GcSection)} {referrers : List (GcSection × Nat)} (refers : Referred raw us b names targets referrers)
    (rows : ∀ a t, (∃ G ∈ marker, UnwindPass.Keeps G a t) ↔ ∃ k T, (a,k) ∈ referrers ∧ targets[k]? = some T ∧ t ∈ T) :
    Waits raw us b (frames ++ orders ++ marker.toList) named := by
  have split {a t} : Kept (frames ++ orders ++ marker.toList) a t ↔ Kept orders a t ∨ ∃ G ∈ marker, UnwindPass.Keeps G a t := by
    unfold ChaseWaiting.Kept
    simp only [List.mem_append,Option.mem_toList]
    constructor
    · rintro ⟨G,(mem | mem) | mem,keeps⟩
      · exact (silent G mem a t keeps).elim
      · exact .inl ⟨G,mem,keeps⟩
      · exact .inr ⟨G,mem,keeps⟩
    · rintro (⟨G,mem,keeps⟩ | ⟨G,mem,keeps⟩)
      · exact ⟨G,.inl (.inr mem),keeps⟩
      · exact ⟨G,.inr mem,keeps⟩
  refine ⟨?_,?_,?_⟩
  · rintro s t (kept | name_)
    · rcases split.mp kept with kept | kept
      · exact order.edge few solid kept
      · obtain ⟨k,T,mem,at_,mt⟩ := (rows s t).mp kept
        obtain ⟨x,named_,file,old,f,q,s',sym,y,stop,holds,mq,rel,ms,ls,info,on,plain,used,some_,row,global,spelled,is⟩ := refers.only_ s k mem
        obtain ⟨old',f',s'',shows,ls'⟩ := refers.picked k x T named_ at_ t mt
        rw [is]
        exact .use holds mq rel ms ls info on plain used some_ row (.bound global shows ls' spelled)
    · exact metadata s t name_
  · intro file old f s holds ms flag some_
    obtain ⟨a,t,one,two,kept⟩ := order.ordered few holds ms flag some_
    exact ⟨a,t,one,two,split.mpr (.inl kept)⟩
  · intro file old f q s sym y g x stop n old' f' s' holds mq rel ms info on plain bare mem some_ row global spelled bound open_ word shows safe
    obtain ⟨a,k,is,named_,ref⟩ := refers.uses file old f q s sym y g x stop holds mq rel ms info on plain bare mem some_ row global spelled bound open_ word
      ⟨n,old',f',s',shows,safe⟩
    obtain ⟨T,at_,all⟩ := refers.picks k x named_
    obtain ⟨t,mt,there⟩ := all n old' f' s' shows safe
    exact ⟨a,t,is,there,split.mpr (.inr ((rows a t).mpr ⟨k,T,ref,at_,mt⟩))⟩

#print axioms waits_exact
#print axioms Orders.ordered
#print axioms Orders.edge
#print axioms Listed.ring
#print axioms Ringed.sibling
#print axioms Ringed.rings
#print axioms Listed.pairs
end BaldStage
