import FrameGather
import FrameParallel
import FrameParse

/-! What the collectors return for the records that the walk gives of each section. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
open bald_input_types
open FrameGather (isFde Item items link)
namespace FrameSerial
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {K : Type} [DecidableEq K]

/-- An input section with one CIE of this key: its FDEs, and which of them stay. -/
structure Input (K : Type) where
  file : InputSectionId
  cie : CachedCie
  stop : Std.Usize
  key : K
  fdes : List FrameParse.Item

def Input.kept (x : Input K) : List Rec := FrameParse.kept x.cie x.fdes

/-- The FDEs that the output takes from the section. -/
def Input.live (x : Input K) : List (Item K) := x.kept.map fun r => ⟨x.file,r,x.key⟩

/-- What the walk returns for it, by `FrameParse.parsed`. -/
def Gives (x : Input K) (p : InputSectionId × alloc.vec.Vec Rec × alloc.vec.Vec K) : Prop :=
  p.1 = x.file ∧ x.cie.key = 0#u32 ∧ if x.kept = [] then p.2.1.val = [] ∧ p.2.2.val = []
    else p.2.1.val = FrameParse.cie x.cie x.stop :: x.kept ∧ p.2.2.val = [x.key]

omit [DecidableEq K] in
private theorem named (s : InputSectionId) (k : K) : ∀ rs : List Rec, (∀ r ∈ rs, isFde r = true ∧ r.payload = 0#u32) →
    items s [k] rs [] = some (rs.map fun r => ⟨s,r,k⟩)
  | [], _ => rfl
  | r :: rs, h => by
    obtain ⟨fde,zero⟩ := h r (by simp)
    have rest := named s k rs fun r m => h r (by simp [m])
    simp [items,fde,zero,rest]

omit [DecidableEq K] in
private theorem fdes_only (x : Input K) (zero : x.cie.key = 0#u32) : ∀ r ∈ x.kept, isFde r = true ∧ r.payload = 0#u32 := by
  intro r m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact ⟨rfl,zero⟩

/-- An item of this section, of which some FDE stays: its CIE or one of its FDEs. -/
def From (x : Input K) (i : Item K) : Prop := x.kept ≠ [] ∧ i.file = x.file ∧ i.key = x.key ∧ (isFde i.record = false → i.record = FrameParse.cie x.cie x.stop)

omit [DecidableEq K] in
theorem linked : ∀ {xs : List (Input K)} {ps : List (InputSectionId × alloc.vec.Vec Rec × alloc.vec.Vec K)}, List.Forall₂ Gives xs ps →
    ∃ its, link ps = some its ∧ (its.filter fun x => isFde x.record) = xs.flatMap Input.live ∧ ∀ i ∈ its, ∃ x ∈ xs, From x i
  | _, _, .nil => ⟨[],rfl,rfl,by simp⟩
  | _, _, .cons (a := x) (b := (s,rs,ks)) one more => by
    obtain ⟨its,run,are,from_⟩ := linked more
    obtain ⟨file,zero,holds⟩ := one
    simp only at file holds
    subst file
    by_cases none_ : x.kept = []
    · rw [ite_eq_left none_] at holds
      refine ⟨its,by simp [link,holds.1,items,run],by simp [are,Input.live,none_],fun i m => (from_ i m).imp fun _ h => h.imp_left (List.mem_cons_of_mem _)⟩
    · rw [ite_eq_right none_] at holds
      have fdes_ := fdes_only x zero
      have head : isFde (FrameParse.cie x.cie x.stop) = false := by unfold FrameParse.cie FrameParse.record isFde; cases x.cie.relative <;> rfl
      refine ⟨⟨x.file,FrameParse.cie x.cie x.stop,x.key⟩ :: x.live ++ its,?_,?_,?_⟩
      · simp [link,holds.1,holds.2,items,head,named x.file x.key x.kept fdes_,run,Input.live]
      · have all : (x.live.filter fun y => isFde y.record) = x.live := by
          refine List.filter_eq_self.mpr fun y m => ?_
          obtain ⟨r,member,rfl⟩ := List.mem_map.mp m
          exact (fdes_ r member).1
        simp [head,all,are]
      · intro i m
        rcases List.mem_append.mp m with m | m
        · refine ⟨x,by simp,?_⟩
          rcases List.mem_cons.mp m with rfl | m
          · exact ⟨none_,rfl,rfl,fun _ => rfl⟩
          · obtain ⟨r,member,rfl⟩ := List.mem_map.mp m
            exact ⟨none_,rfl,rfl,fun no => by rw [(fdes_ r member).1] at no; cases no⟩
        · exact (from_ i m).imp fun _ h => h.imp_left (List.mem_cons_of_mem _)

/-- **The output keeps every live FDE and no other**, in the order of the inputs. Each names an equal CIE before it, and the
records lie one after another. -/
def Made (eh : bald_layout_script_types.EhFrames) (xs : List (Input K)) : Prop :=
  ∃ out, FrameGather.Collected eh out ∧ FrameGather.Linked out ∧ FrameGather.fdes out = xs.flatMap Input.live ∧ ∀ e ∈ out, ∃ x ∈ xs, From x e.1

omit [ForeignCalls σ] in
theorem made {eh : bald_layout_script_types.EhFrames} {xs : List (Input K)} {its : List (Item K)} {out : List (Item K × Nat)} (good : FrameGather.Collected eh out)
    (whole : FrameGather.Whole [] its out) (are : (its.filter fun x => isFde x.record) = xs.flatMap Input.live) (from_ : ∀ i ∈ its, ∃ x ∈ xs, From x i) :
    Made eh xs :=
  ⟨out,good,whole.linked,by rw [whole.fdes,are]; rfl,fun e m => from_ e.1 ((whole.from_ e m).resolve_left (by simp))⟩

/-- **A small link** gives that. -/
theorem serial (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (all : Slice InputSectionId) (parsed : alloc.vec.Vec (alloc.vec.Vec Rec × alloc.vec.Vec K)) (long : all.val.length = parsed.val.length)
    (xs : List (Input K)) (gives : List.Forall₂ Gives xs (all.val.zip parsed.val)) (few : FrameGather.count parsed.val < 2^32)
    (small : FrameGather.total parsed.val+4 < 2^64) :
    ∃ eh, collect_serial eq hash all parsed = ok (.Ok eh) ∧ Made eh xs := by
  obtain ⟨its,run,are,from_⟩ := linked gives
  obtain ⟨eh,out,all_,good,whole⟩ := FrameGather.collected eq hash same all parsed long its run few small
  exact ⟨eh,all_,made good whole are from_⟩

omit [DecidableEq K] in
/-- Each section has a key for its CIE. -/
theorem keyed : ∀ {xs : List (Input K)} {ss : List InputSectionId} {ps : List (alloc.vec.Vec Rec × alloc.vec.Vec K)}, ss.length = ps.length →
    List.Forall₂ Gives xs (ss.zip ps) → ∀ p ∈ ps, (FrameShare.rows 0 p.1.val).length = p.2.val.length := by
  intro xs ss ps long gives p m
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem m
  have here : i < (ss.zip ps).length := by simp [long,lt]
  obtain ⟨_,zero,is⟩ := (List.forall₂_iff_get.mp gives).2 i (by rw [gives.length_eq]; exact here) here
  simp only [List.get_eq_getElem,List.getElem_zip] at is
  split at is
  · rw [is.1,is.2]; rfl
  · have head : ∀ c stop, isFde (FrameParse.cie c stop) = false := by intro c stop; unfold FrameParse.cie FrameParse.record isFde; cases c.relative <;> rfl
    have rest : ∀ (rs : List Rec) (n : Nat), (∀ r ∈ rs, isFde r = true) → FrameShare.rows n rs = [] := by
      intro rs
      induction rs with
      | nil => intro n _; rfl
      | cons r rs ih => intro n h; simp [FrameShare.rows,h r (by simp),ih (n+1) fun r m => h r (by simp [m])]
    rw [is.1,is.2]
    simp only [FrameShare.rows,head,Bool.false_eq_true,ite_false,List.length_cons,List.length_nil]
    exact congrArg (·.length+1) (rest _ 0 fun r m => (fdes_only _ zero r m).1)

/-- **A large link** gives the same, whatever its workers do. -/
theorem parallel (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (par : bald_par.Par) (all : Slice InputSectionId) (parsed : Slice (alloc.vec.Vec Rec × alloc.vec.Vec K)) (long : all.val.length = parsed.val.length)
    (xs : List (Input K)) (gives : List.Forall₂ Gives xs (all.val.zip parsed.val)) (few : FrameGather.count parsed.val < 2^32)
    (small : FrameGather.total parsed.val+4 < 2^64) (room : parsed.val.length < Std.Usize.max) :
    ∃ eh, bald_eh_frame_collect.parallel.collect_parallel eq hash par all parsed = ok (.Ok eh) ∧ Made eh xs := by
  obtain ⟨its,run,are,from_⟩ := linked gives
  obtain ⟨eh,out,all_,good,whole⟩ := FrameParallel.gathered eq hash same par all parsed long its run (keyed long gives) few small room
  exact ⟨eh,all_,made good whole are from_⟩

/-- **If all CIEs are equal, the output has one, before all FDEs.** -/
theorem shared {out : List (Item K × Nat)} (linked : FrameGather.Linked out) {k : K} (same : ∀ e ∈ out, e.1.key = k) :
    out = [] ∨ ∃ c, isFde c.record = false ∧ out = (c,0) :: (FrameGather.fdes out).map (·,0) := by
  cases out with
  | nil => exact .inl rfl
  | cons e rest =>
    obtain ⟨c,n⟩ := e
    have first := linked 0 c n rfl
    have key := same (c,n) (by simp)
    simp only at key
    have no : isFde c.record = false := by
      cases h : isFde c.record with
      | false => rfl
      | true => have := first.2; rw [h,ite_eq_left rfl] at this; omega
    have zero : n = 0 := by have := first.2; rw [no] at this; simpa using this
    subst zero
    have others : ∀ e ∈ rest, isFde e.1.record = true ∧ e.2 = 0 := by
      intro e m
      obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem m
      have at_ := linked (i+1) rest[i].1 rest[i].2 (by simp [lt])
      rw [same rest[i] (List.mem_cons_of_mem _ (List.getElem_mem lt)),← key,first.1] at at_
      obtain ⟨num,kind⟩ := at_
      have num : 0 = rest[i].2 := by simpa using num
      rw [← num] at kind ⊢
      refine ⟨?_,rfl⟩
      by_contra h
      rw [ite_eq_right h] at kind; omega
    refine .inr ⟨c,no,congrArg _ ?_⟩
    have fdes_ : FrameGather.fdes ((c,0) :: rest) = rest.map (·.1) := by
      unfold FrameGather.fdes
      rw [List.map_cons,List.filter_cons,ite_eq_right (by simp [no])]
      refine List.filter_eq_self.mpr fun x m => ?_
      obtain ⟨e,member,rfl⟩ := List.mem_map.mp m
      exact (others e member).1
    rw [fdes_,List.map_map]
    refine ((List.map_congr_left fun e m => ?_).trans (List.map_id rest)).symm
    exact Prod.ext rfl (others e m).2.symm

#print axioms serial
#print axioms parallel
#print axioms shared
end FrameSerial
