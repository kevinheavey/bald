import HeadStage
import LoadBuild

/-! Static x86-64 LOADs in section order. The same permission can recur
after an intervening change, so we do not assume a fixed number of LOADs. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverRoutePages
open LoadStage

/-- Nonempty, file-backed read-only data or code. -/
structure Direct (s : Step.Section) : Prop where
  flags : s.flags = 2#u64 ∨ s.flags = 6#u64
  file : s.sh_type = 1#u32
  bytes : 0 < s.size.val
  aligned : valid s.align.val

def policy : bald_layout_segments.Grouping := ⟨false,true,true,false,false⟩

variable {ss : List Step.Section} {xs : Slice Step.Section} {order : Slice LoadBody.Id}
  {v : alloc.vec.Vec Seg.Segment}

theorem Direct.bits {s : Step.Section} (d : Direct s) :
    loaded s ∧ SectionLoads.writable (grouped s) = false ∧
    LoadPlace.zero s = false ∧ SectionLoads.owns (grouped s) = true := by
  have nz : s.size ≠ 0#u64 := fun e => by have h := d.bytes; rw [e] at h; exact Nat.lt_irrefl _ h
  have z : LoadPlace.zero s = false := by
    rw [LoadPlace.zero,d.file]; decide
  have owns : SectionLoads.owns (grouped s) = true := by
    simp [SectionLoads.owns,SectionLoads.zeroFill,grouped,nz,d.file]
  refine ⟨?_,?_,z,owns⟩
  · rw [allocated_bit]; rcases d.flags with f|f <;> rw [f] <;> decide
  · change (s.flags &&& 1#u64 != 0#u64) = false
    rcases d.flags with f|f <;> rw [f] <;> decide

theorem usual (d : ∀ s ∈ ss, Direct s) : Usual ss :=
  { aligns := fun s m => (d s m).aligned
    front := fun _ _ s _ _ f _ _ => (d s (List.mem_of_getElem? f)).bits.1
    split := fun s m _ w => by rw [(d s m).bits.2.1] at w; cases w
    zeros := fun s m _ z => by rw [(d s m).bits.2.2.1] at z; cases z
    threads := fun _ _ s _ _ f _ _ z => by
      rw [(d s (List.mem_of_getElem? f)).bits.2.2.1] at z; cases z }

abbrev Groups (ss : List Step.Section) (v : alloc.vec.Vec Seg.Segment) :=
  LoadGroups.Loads policy (ss.map grouped) (ss.map grouped).length v.val

theorem build (row : LoadBody.Ordered xs order ss) (d : ∀ s ∈ ss, Direct s)
    (base : Std.U64) (starts : Slice (String × Std.U64)) (empty : starts.val = []) :
    ∃ v, bald_layout_segments.default_segments (over grouped xs) order policy = ok v ∧ Groups ss v ∧
      bald_layout_segments.build_load_segments () (over grouped xs) order (.Normal,.X86_64,false)
        true 4096#u64 starts (false,false,false) (false,none,true,base) = ok (v,false) := by
  have u := usual d
  exact LoadBuild.built (ss := ss.map grouped) {
    front := fun i j s t lt f g al => by
      obtain ⟨x,h,rfl⟩ : ∃ x, ss[i]? = some x ∧ grouped x = s := by simpa using f
      exact (d x (List.mem_of_getElem? h)).bits.1
    split := List.forall_mem_map.mpr u.split
    zeros := List.forall_mem_map.mpr u.zeros } (ordered row) () .X86_64 false false true 4096#u64 base starts empty

theorem inside (l : Groups ss v) (g) (m : g ∈ v.val) :
    g.first.val ≤ g.last.val ∧ g.last.val < ss.length := by
  obtain ⟨a,b⟩ := l.each g m
  obtain ⟨_,h⟩ := a.starts
  exact ⟨h.2.1,by simpa using b⟩

theorem permission (d : ∀ s ∈ ss, Direct s) (l : Groups ss v)
    (g) (m : g ∈ v.val) :
    g.flags.val.testBit 1 = false ∧ ∀ i x, g.first.val ≤ i → i ≤ g.last.val →
      ss[i]? = some x → SectionLoads.perm (grouped x) = g.flags := by
  have a := (l.each g m).1
  have no : ¬LoadGroups.writes g.flags := by
    obtain ⟨s,h⟩ := a.starts
    have z : ∀ x ∈ ss.map grouped, SectionLoads.allocated x = true → SectionLoads.zeroFill x = true →
        SectionLoads.writable x = true := List.forall_mem_map.mpr (usual d).zeros
    intro w
    have b := (a.apart z _ s h).mp w
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h.2.2.1)
    rw [(d t mt).bits.2.1] at b; cases b
  exact ⟨Bool.eq_false_iff.mpr no,fun i x lo hi f =>
    a.separate rfl no i _ ⟨lo,hi,by simp [f],(d _ (List.mem_of_getElem? f)).bits.1⟩⟩

/-- A change forces a boundary, and equal permissions extend the current LOAD. -/
theorem transition (d : ∀ s ∈ ss, Direct s) (l : Groups ss v)
    {i : Nat} {x y} (f : ss[i]? = some x) (h : ss[i+1]? = some y)
    (g) (m : g ∈ v.val) (lo : g.first.val ≤ i) (hi : i ≤ g.last.val) :
    i + 1 ≤ g.last.val ↔ SectionLoads.perm (grouped x) = SectionLoads.perm (grouped y) := by
  have p := (permission d l g m).2
  refine ⟨fun q => (p i x lo hi f).trans (p _ y (by omega) q h).symm,fun e => ?_⟩
  have dx := d x (List.mem_of_getElem? f)
  exact l.together i _ _ (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp h).1)
    (by simp [f]) (by simp [h]) dx.bits.1 (d y (List.mem_of_getElem? h)).bits.1 e
    (by simp [SectionLoads.zeroTail,SectionLoads.zeroFill,grouped,dx.file]) g m lo hi

/-- Count the ends of permission runs. The last real permission
differs from the absent successor, so it too contributes one. -/
def runs (ss : List Step.Section) : Nat :=
  let p := fun i : Nat => ss[i]?.map (fun s => SectionLoads.perm (grouped s))
  ((List.range ss.length).filter fun i => p i != p (i+1)).length

theorem exactRuns (d : ∀ s ∈ ss, Direct s) (l : Groups ss v) : v.val.length = runs ss := by
  let p := fun i : Nat => ss[i]?.map (fun s => SectionLoads.perm (grouped s))
  have last (i : Nat) (lt : i < ss.length) (g) (m : g ∈ v.val)
      (lo : g.first.val ≤ i) (hi : i ≤ g.last.val) : g.last.val = i ↔ p i ≠ p (i+1) := by
    have f := List.getElem?_eq_getElem lt
    by_cases next : i+1 < ss.length
    · have h := List.getElem?_eq_getElem next
      have e := transition d l f h g m lo hi
      simp only [p,f,h,Option.map_some,ne_eq,Option.some.injEq,← e]
      omega
    · have := (inside l g m).2
      simp [p,f,List.getElem?_eq_none (Nat.le_of_not_gt next)]
      omega
  have once : (v.val.map fun g => g.last.val).Nodup := by
    refine List.pairwise_map.mpr (l.order.imp_of_mem fun {a b} _ mb lt => ?_)
    have := (inside l b mb).1
    omega
  have perm : (v.val.map fun g => g.last.val).Perm
      ((List.range ss.length).filter fun i => p i != p (i+1)) := by
    apply (List.perm_ext_iff_of_nodup once (List.nodup_range.filter _)).mpr
    intro i
    rw [List.mem_filter,List.mem_range,bne_iff_ne]
    constructor
    · intro m
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
      obtain ⟨le,lt⟩ := inside l g mg
      exact ⟨lt,(last _ lt g mg le le_rfl).mp rfl⟩
    · rintro ⟨lt,diff⟩
      obtain ⟨g,m,lo,hi⟩ := l.every i (grouped ss[i]) (by simpa using lt)
        (by rw [List.getElem?_map,List.getElem?_eq_getElem lt]; rfl) (d _ (List.getElem_mem lt)).bits.1
      exact List.mem_map.mpr ⟨g,m,(last i lt g m lo hi).mpr diff⟩
  exact (List.length_map _).symm.trans perm.length_eq

theorem count (row : LoadBody.Ordered xs order ss) (d : ∀ s ∈ ss, Direct s)
    (ne : ss ≠ []) (l : Groups ss v) (apart : Bool) :
    ∃ n, bald_layout_segments.mapped_load_count v.slice (over grouped xs) order (!apart) = ok n ∧
      n.val = v.val.length ∧ 0 < n.val ∧ n.val ≤ order.val.length ∧
      ∃ g, v.val[0]? = some g ∧ g.flags.val.testBit 1 = false := by
  have pos := List.length_pos_iff.mpr ne
  obtain ⟨g,m,_⟩ := l.every 0 (grouped ss[0]) (by simpa using pos) (by rw [List.getElem?_map,List.getElem?_eq_getElem pos]; rfl)
    (d _ (List.getElem_mem pos)).bits.1
  have hv := List.length_pos_of_mem m
  obtain ⟨n,run,eq⟩ := LoadCounts.counted v.slice _ _ _ (!apart) (ordered row) fun s ms => (l.each s ms).2
  have all_ : ∀ p ∈ v.val.zipIdx, (p.2 == 0 && !apart || LoadCounts.maps (ss.map grouped) p.1) = true := by
    rintro ⟨s,i⟩ mp
    have ms := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mp)
    obtain ⟨x,h⟩ := (l.each s ms).1.starts
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h.2.2.1)
    exact Bool.or_eq_true_iff.mpr (.inr ((LoadCounts.maps_iff _ _).mpr
      ⟨_,_,h.1,h.2.1,h.2.2.1,(d y my).bits.2.2.2⟩))
  have size : n.val = v.val.length := eq.trans ((List.countP_eq_length.mpr all_).trans List.length_zipIdx)
  refine ⟨n,run,size,by rw [size]; exact hv,?_,_,List.getElem?_eq_getElem hv,
    (permission d l _ (List.getElem_mem hv)).1⟩
  rw [size,row.length]
  exact HeadStage.count (inside l) l.order

#print axioms Direct.bits
#print axioms usual
#print axioms build
#print axioms inside
#print axioms permission
#print axioms transition
#print axioms exactRuns
#print axioms count
end DriverRoutePages
