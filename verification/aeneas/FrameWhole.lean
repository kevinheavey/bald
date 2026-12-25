import FrameRun

/-! The output of the collector for small links, section by section. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types bald_eh_frame_collect.bald_input_types
open FrameGather FrameShare FrameCount FrameFirsts
namespace FrameWhole

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {K : Type} [DecidableEq K]

abbrev Section (K : Type) := alloc.vec.Vec Rec × alloc.vec.Vec K

omit [DecidableEq K] in
theorem items_length (s : InputSectionId) : ∀ (rs : List Rec) (ks met : List K) (its : List (Item K)),
    items s met rs ks = some its → its.length = rs.length
  | [], _, _, _, is => by cases is; rfl
  | r :: rs, ks, met, _, is => by
    rcases items_cons is with ⟨_,k,rest,_,is',rfl⟩ | ⟨_,k,ks',rest,rfl,is',rfl⟩ <;> simp [items_length s rs _ _ rest is']

theorem adds_le : ∀ (its : List (Item K)) (out : List (Item K × Nat)), (adds out its).length ≤ its.length
  | [], _ => Nat.le_refl _
  | x :: xs, out => by
    have := adds_le xs (place out x)
    rw [adds,List.length_append,List.length_cons]
    split <;> [skip; split] <;> simp <;> omega

omit [DecidableEq K] in
/-- The records of the link are those of its sections in turn. -/
theorem split : ∀ (ss : List InputSectionId) (ps : List (Section K)) (its : List (Item K)), ss.length = ps.length → link (ss.zip ps) = some its →
    ∃ each_ : List (List (Item K)), each_.length = ps.length ∧ its = each_.flatten ∧
      ∀ (i : Nat) s p, ss[i]? = some s → ps[i]? = some p → ∃ a, each_[i]? = some a ∧ items s [] p.1.val p.2.val = some a
  | [], [], its, _, is => by cases is; exact ⟨[],rfl,rfl,by simp⟩
  | [], _ :: _, _, len, _ => by cases len
  | _ :: _, [], _, len, _ => by cases len
  | s :: ss, p :: ps, its, len, is => by
    simp only [List.zip_cons_cons,link,Option.bind_eq_bind,Option.bind_eq_some_iff] at is
    obtain ⟨a,first,b,later,is⟩ := is
    cases is
    obtain ⟨each_,long,rfl,all⟩ := split ss ps b (by simpa using len) later
    refine ⟨a :: each_,by simp [long],rfl,fun i s' p' hs hp => ?_⟩
    cases i with
    | zero => simp at hs hp; subst hs hp; exact ⟨a,rfl,first⟩
    | succ i => simpa using all i s' p' (by simpa using hs) (by simpa using hp)

/-- A link that has been read. `F` says which CIE is the first for a key. -/
structure Read (ss : List InputSectionId) (ps : List (Section K)) (each_ : List (List (Item K))) (F : K → Option (Nat × Nat)) : Prop where
  long : ss.length = ps.length
  same : each_.length = ps.length
  items : ∀ (i : Nat) s p, ss[i]? = some s → ps[i]? = some p → ∃ a, each_[i]? = some a ∧ items s [] p.1.val p.2.val = some a
  keyed : ∀ p ∈ ps, (rows 0 p.1.val).length = p.2.val.length
  first : ∀ k p, F k = some p ↔ First (keys ps) 0 k p

/-- The output after `i` sections. -/
def outs (each_ : List (List (Item K))) (i : Nat) : List (Item K × Nat) := (each_.take i).flatten.foldl place []

/-- Which CIEs of section `i` are the first of their kind. -/
def mine (F : K → Option (Nat × Nat)) (i : Nat) (ks : List K) (j : Nat) : Bool := decide ((ks[j]?.bind F) = some (i,j))

variable {ss : List InputSectionId} {ps : List (Section K)} {each_ : List (List (Item K))} {F : K → Option (Nat × Nat)}

omit [DecidableEq K] in
theorem Read.get (h : Read ss ps each_ F) {i : Nat} {p : Section K} (at_ : ps[i]? = some p) :
    ∃ s a, ss[i]? = some s ∧ each_[i]? = some a ∧ FrameGather.items s [] p.1.val p.2.val = some a := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have there := List.getElem?_eq_getElem (l := ss) (i := i) (by rw [h.long]; exact lt)
  obtain ⟨a,x,y⟩ := h.items i _ p there at_
  exact ⟨_,a,there,x,y⟩

theorem outs_succ {i : Nat} {a : List (Item K)} (at_ : each_[i]? = some a) : outs each_ (i+1) = a.foldl place (outs each_ i) := by
  unfold outs; rw [List.take_add_one,at_]; simp

theorem outs_grow {i j : Nat} (le : i ≤ j) : ∃ more, outs each_ j = outs each_ i ++ more := by
  induction le with
  | refl => exact ⟨[],by simp⟩
  | @step j _ ih =>
    obtain ⟨more,is⟩ := ih
    cases at_ : each_[j]? with
    | none => exact ⟨more,by unfold outs at is ⊢; rw [List.take_add_one,at_]; simpa using is⟩
    | some a => exact ⟨more ++ adds (outs each_ j) a,by rw [outs_succ at_,fold_adds,is,List.append_assoc]⟩

omit [DecidableEq K] in
private theorem keys_get {i : Nat} {ks : List K} : (keys ps)[i]? = some ks ↔ ∃ p, ps[i]? = some p ∧ p.2.val = ks := by
  unfold keys; rw [List.getElem?_map,Option.map_eq_some_iff]

/-- The keys that are new in section `i` are those that no earlier CIE has. -/
theorem Read.new (h : Read ss ps each_ F) {i : Nat} {p : Section K} (at_ : ps[i]? = some p)
    (known : ∀ k, (owner (outs each_ i) k).isSome ↔ ∃ i' < i, ∃ ks, (keys ps)[i']? = some ks ∧ k ∈ ks) :
    New (mine F i p.2.val) (outs each_ i) 0 p.2.val := by
  intro j k is
  have old := known k
  unfold mine
  rw [Nat.zero_add,is,Option.bind_some,decide_eq_true_eq,h.first]
  constructor
  · rintro ⟨_,ks,here,_,fresh,before⟩
    obtain ⟨q,hq,rfl⟩ := keys_get.mp here
    simp only at hq fresh before
    rw [at_] at hq; cases hq
    refine ⟨?_,fresh⟩
    rw [Bool.eq_false_iff,Ne,old]
    rintro ⟨i',lt,ks',there,mem⟩
    exact before i' ks' (Nat.zero_le _) lt there mem
  · rintro ⟨none_,fresh⟩
    refine ⟨Nat.zero_le _,_,keys_get.mpr ⟨p,at_,rfl⟩,is,fresh,fun i' ks' _ lt there mem => ?_⟩
    rw [Bool.eq_false_iff,Ne,old] at none_
    exact none_ ⟨i',lt,ks',there,mem⟩

theorem Read.known (h : Read ss ps each_ F) : ∀ i ≤ ps.length, ∀ k,
    (owner (outs each_ i) k).isSome ↔ ∃ i' < i, ∃ ks, (keys ps)[i']? = some ks ∧ k ∈ ks := by
  intro i
  induction i with
  | zero => intro _ k; simp [outs,owner]
  | succ i ih =>
    intro le k
    have at_ := List.getElem?_eq_getElem (l := ps) (i := i) (by omega)
    obtain ⟨s,a,_,here,is⟩ := h.get at_
    have before := ih (by omega)
    obtain ⟨_,_,_,all⟩ := section_size _ s _ _ _ a (outs each_ i) 0 0 is (h.keyed _ (List.mem_of_getElem? at_)) (h.new at_ before)
    rw [outs_succ here,all,before]
    constructor
    · rintro (⟨i',lt,x⟩ | mem)
      · exact ⟨i',by omega,x⟩
      · exact ⟨i,by omega,_,keys_get.mpr ⟨_,at_,rfl⟩,mem⟩
    · rintro ⟨i',lt,ks,there,mem⟩
      rcases Nat.lt_or_ge i' i with low | high
      · exact .inl ⟨i',low,ks,there,mem⟩
      · obtain rfl : i' = i := by omega
        obtain ⟨q,hq,rfl⟩ := keys_get.mp there
        rw [at_] at hq; cases hq; exact .inr mem

/-- **How much each section adds.** -/
theorem Read.size (h : Read ss ps each_ F) {i : Nat} {p : Section K} (at_ : ps[i]? = some p) :
    (outs each_ (i+1)).length = (outs each_ i).length+fdeCount p.1.val+(FrameShare.first (mine F i p.2.val) 0 p.2.val.length).length ∧
      lengths (outs each_ (i+1)) = lengths (outs each_ i)+fdeBytes p.1.val+firstBytes (mine F i p.2.val) 0 (rows 0 p.1.val) ∧
      ((outs each_ (i+1)).filter fun x => isFde x.1.record).length = ((outs each_ i).filter fun x => isFde x.1.record).length+fdeCount p.1.val := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨s,a,_,here,is⟩ := h.get at_
  obtain ⟨x,y,z,_⟩ := section_size _ s _ _ _ a (outs each_ i) 0 0 is (h.keyed _ (List.mem_of_getElem? at_)) (h.new at_ (h.known i (by omega)))
  rw [outs_succ here,fold_adds]
  refine ⟨by rw [List.length_append,x]; omega,by rw [lengths_append,y]; omega,by rw [List.filter_append,List.length_append,z]⟩

omit [DecidableEq K] in
private theorem parts (i : Nat) (ps : List (Section K)) : FrameGather.count ps = FrameGather.count (ps.take i)+FrameGather.count (ps.drop i) ∧
    total ps = total (ps.take i)+total (ps.drop i) := by
  have cut := List.take_append_drop i ps
  constructor
  · rw [← congrArg FrameGather.count cut]; simp only [FrameGather.count,List.map_append,List.sum_append]
  · rw [← congrArg total cut]; simp only [total,List.map_append,List.sum_append]

theorem Read.before (h : Read ss ps each_ F) : ∀ i ≤ ps.length,
    (outs each_ i).length ≤ FrameGather.count (ps.take i) ∧ lengths (outs each_ i) ≤ total (ps.take i) := by
  intro i
  induction i with
  | zero => simp [outs,lengths,FrameGather.count,total]
  | succ i ih =>
    intro le
    have at_ := List.getElem?_eq_getElem (l := ps) (i := i) (by omega)
    obtain ⟨s,a,_,here,is⟩ := h.get at_
    have ⟨x,y⟩ := ih (by omega)
    have more := adds_le a (outs each_ i)
    rw [items_length _ _ _ _ _ is] at more
    have bytes_ := FrameRun.lengths_le s _ _ _ _ (outs each_ i) is
    rw [outs_succ here,fold_adds,List.length_append,lengths_append,List.take_add_one,at_]
    simp only [FrameGather.count,total,Option.toList_some,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at x y ⊢
    omega

theorem Read.bound (h : Read ss ps each_ F) : ∀ i ≤ ps.length, (outs each_ i).length ≤ FrameGather.count ps ∧ lengths (outs each_ i) ≤ total ps := by
  intro i le
  have ⟨a,b⟩ := h.before i le
  have ⟨x,y⟩ := parts i ps
  omega

/-- What a section may still add fits. -/
theorem Read.fits (h : Read ss ps each_ F) {i : Nat} {p : Section K} (at_ : ps[i]? = some p) : lengths (outs each_ i)+bytes p.1.val ≤ total ps := by
  have ⟨_,b⟩ := h.before i (Nat.le_of_lt (List.getElem?_eq_some_iff.mp at_).1)
  have ⟨_,y⟩ := parts (i+1) ps
  rw [List.take_add_one,at_] at y
  have : total (ps.take i ++ (some p).toList) = total (ps.take i)+bytes p.1.val := by simp [total]
  omega

/-- **Where the output has the first CIE for a key.** -/
theorem Read.place (h : Read ss ps each_ F) {k : K} {a b : Nat} (own : F k = some (a,b)) :
    ∃ p row, ps[a]? = some p ∧ b < p.2.val.length ∧ (rows 0 p.1.val)[b]? = some row ∧
      owner (outs each_ ps.length) k = some ((outs each_ a).length+row.1+(FrameShare.first (mine F a p.2.val) 0 b).length) := by
  obtain ⟨_,ks,there,is,_,_⟩ := (h.first k _).mp own
  obtain ⟨p,at_,rfl⟩ := keys_get.mp there
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨s,x,_,here,is'⟩ := h.get at_
  obtain ⟨row,q,hr,hq,eq⟩ := section_place _ s _ _ _ x (outs each_ a) 0 0 is' (h.keyed _ (List.mem_of_getElem? at_)) (h.new at_ (h.known a (Nat.le_of_lt lt)))
    b k is (by unfold mine; rw [Nat.zero_add,is,Option.bind_some,own]; simp)
  refine ⟨p,row,at_,(List.getElem?_eq_some_iff.mp is).1,hr,?_⟩
  obtain ⟨more,grow⟩ := outs_grow (each_ := each_) (show a+1 ≤ ps.length from lt)
  rw [grow,outs_succ here,owner_more hq]
  exact congrArg some eq

end FrameWhole
