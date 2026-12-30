import PeImportRole
import PeImportKey

/-! **The pieces of a DLL's import table are next to each other**: in Bald's order of sections come the front, the imports by the names of their members, and the
end, with nothing of another DLL between them. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_section_order
open PeNameSort (Row bytes text_is byPlace within)
open PeImportRole (Ranked about before)
open PeImportKey (key Upto together)
open StableLists (sorted)
namespace PeImportPieces

/-! ## Lists in order -/

/-- Elements of one kind are together if nothing else is between two of them. -/
theorem contiguous {T : Type} {le : T → T → Prop} {P : T → Bool} : ∀ {l : List T}, l.Pairwise le →
    (∀ a ∈ l, ∀ y ∈ l, ∀ c ∈ l, P a = true → P c = true → le a y → le y c → P y = true) →
    ∃ pre post, l = pre ++ l.filter P ++ post ∧ (∀ x ∈ pre, P x = false) ∧ ∀ x ∈ post, P x = false
  | [], _, _ => ⟨[],[],rfl,by simp,by simp⟩
  | a :: l, order, convex => by
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    obtain ⟨pre,post,is,hpre,hpost⟩ := contiguous rest fun a ma y my c mc => convex a (List.mem_cons_of_mem _ ma) y (List.mem_cons_of_mem _ my) c (List.mem_cons_of_mem _ mc)
    cases pa : P a with
    | false =>
      refine ⟨a :: pre,post,?_,fun x mem => ?_,hpost⟩
      · rw [List.filter_cons_of_neg (by simp [pa]),List.cons_append,List.cons_append,← is]
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact pa
        · exact hpre x mem
    | true =>
      rw [List.filter_cons_of_pos pa]
      cases mine : l.filter P with
      | nil => exact ⟨[],l,by simp,by simp,fun x mem => by simpa using List.filter_eq_nil_iff.mp mine x mem⟩
      | cons c more =>
        cases pre with
        | nil => exact ⟨[],post,by rw [mine] at is; simpa using is,by simp,hpost⟩
        | cons y pre =>
          exfalso
          have mc : c ∈ l.filter P := by rw [mine]; exact List.mem_cons_self
          have my : y ∈ l := by rw [is]; simp
          rw [is] at rest
          have before_ := (List.pairwise_append.mp (List.pairwise_append.mp rest).1).2.2 y List.mem_cons_self c mc
          have := convex a List.mem_cons_self y (List.mem_cons_of_mem _ my) c (List.mem_cons_of_mem _ (List.mem_filter.mp mc).1) pa (List.mem_filter.mp mc).2 (first y my) before_
          rw [hpre y List.mem_cons_self] at this
          cases this

variable {T : Type} {cmp : T → T → Ordering} [Std.TransCmp cmp]

private theorem ties_filter (P : T → Bool) (l : List T) (x : T) : ((sorted cmp l).filter P).filter (fun y => cmp x y == .eq) = (l.filter P).filter fun y => cmp x y == .eq := by
  rw [List.filter_filter,List.filter_filter]
  have : ∀ l : List T, l.filter (fun y => (cmp x y == .eq) && P y) = (l.filter fun y => cmp x y == .eq).filter P := fun l => by
    rw [List.filter_filter]
    exact List.filter_congr fun y _ => Bool.and_comm _ _
  rw [this,this,StableLists.ties]

/-- Sorting and leaving things out can change places. -/
theorem filter_sorted (P : T → Bool) (l : List T) : (sorted cmp l).filter P = sorted cmp (l.filter P) :=
  StableLists.unique ((StableLists.ordered l).filter _) (StableLists.ordered _) (((StableLists.perm l).filter P).trans (StableLists.perm _).symm) fun x => by
    rw [ties_filter,StableLists.ties]

/-- One kind and then the other. -/
theorem split_sorted {P : T → Bool} {l : List T} (apart : ∀ x ∈ l, P x = true → ∀ y ∈ l, P y = false → cmp x y = .lt) :
    sorted cmp l = sorted cmp (l.filter P) ++ sorted cmp (l.filter fun x => !P x) := by
  refine StableLists.unique (StableLists.ordered l) ?_ ((StableLists.perm l).trans ((List.filter_append_perm P l).symm.trans
    ((StableLists.perm _).append (StableLists.perm _)).symm)) fun x => ?_
  · refine List.pairwise_append.mpr ⟨StableLists.ordered _,StableLists.ordered _,fun a ma b mb => ?_⟩
    obtain ⟨la,pa⟩ := List.mem_filter.mp ((StableLists.perm _).mem_iff.mp ma)
    obtain ⟨lb,pb⟩ := List.mem_filter.mp ((StableLists.perm _).mem_iff.mp mb)
    rw [apart a la pa b lb (by simpa using pb)]
    rfl
  · rw [StableLists.ties,List.filter_append,StableLists.ties,StableLists.ties]
    -- No element of one kind is equal to one of the other.
    by_cases some_ : ∃ a ∈ l, P a = true ∧ cmp x a = .eq
    · obtain ⟨a,ma,pa,ea⟩ := some_
      have all (y : T) (my : y ∈ l) (ey : (cmp x y == .eq) = true) : P y = true := by
        by_contra no
        have := apart a ma pa y my (by simpa using no)
        rw [← Std.TransCmp.congr_left ea,show cmp x y = .eq by simpa using ey] at this
        cases this
      have none_ : (l.filter fun x => !P x).filter (fun y => cmp x y == .eq) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ey => by
          obtain ⟨my,ny⟩ := List.mem_filter.mp hy
          simp [all y my ey] at ny
      rw [none_,List.append_nil,List.filter_filter]
      exact List.filter_congr fun y my => by
        cases e : cmp x y == .eq with
        | false => rfl
        | true => rw [all y my e]; rfl
    · have none_ : (l.filter P).filter (fun y => cmp x y == .eq) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ey => by
          obtain ⟨my,py⟩ := List.mem_filter.mp hy
          exact some_ ⟨y,my,py,by simpa using ey⟩
      rw [none_,List.nil_append,List.filter_filter]
      exact List.filter_congr fun y my => by
        cases e : cmp x y == .eq with
        | false => rfl
        | true =>
          cases p : P y with
          | false => rfl
          | true => exact absurd ⟨y,my,p,by simpa using e⟩ some_

/-! ## The pieces -/

/-- What Bald knows of the objects of import libraries: their keys and places, for names without a zero byte. Objects that are not of a library have none. -/
def Made (keys : List (Option (alloc.vec.Vec Std.U8))) (roles : List Std.U8) : Prop :=
  ∀ (i : Nat) (k : alloc.vec.Vec Std.U8), keys[i]? = some (some k) → ∃ archive dll member role, 0#u8 ∉ archive ∧ 0#u8 ∉ dll ∧ roles[i]? = some role ∧ k.val = key archive dll role member

/-- The object `i` is a piece of the DLL `dll` of an archive. -/
def IsPiece (keys : List (Option (alloc.vec.Vec Std.U8))) (archive dll : List Std.U8) (i : Nat) : Prop :=
  ∃ k role member, keys[i]? = some (some k) ∧ k.val = key archive dll role member

variable {keys : List (Option (alloc.vec.Vec Std.U8))} {roles : List Std.U8} {ranks : List Std.Usize} {long : List Std.U64}
  {named : bald_pe_write_types.InputSectionRef → List Std.U8}

/-- The sections of one table: one output section and key, and one name if names count. -/
structure Table (long : List Std.U64) (named : bald_pe_write_types.InputSectionRef → List Std.U8) (ranks : List Std.Usize) (rows : List Row)
    (p : bald_pe_write_types.OutputSectionId × Std.U64) : Prop where
  imports : grouped_import_key p.2 = ok true
  called : ∀ a ∈ rows, ∀ b ∈ rows, a.2 = p → b.2 = p → PeNameOrder.whole p.2 (named a.1) = PeNameOrder.whole p.2 (named b.1)
  objects : ∀ a ∈ rows, a.1.object.val < ranks.length

/-- **Sections of one table are in the order of their objects' keys and places.** -/
theorem table_order {rows : List Row} {p} (t : Table long named ranks rows p) (ranked : Ranked keys roles ranks) {a b : Row} (ma : a ∈ rows) (mb : b ∈ rows)
    (ha : a.2 = p) (hb : b.2 = p) : PeNameSort.order long ranks named a b = before (about keys roles a.1.object.val) (about keys roles b.1.object.val) := by
  classical
  have la := t.objects a ma
  have lb := t.objects b mb
  have some_ : ranks ≠ [] := by rintro rfl; simp at la
  have place_ : byPlace a b = .eq := (PeNameSort.place_eq a b).mpr (ha.trans hb.symm)
  have names : (within long ranks named a).1 = (within long ranks named b).1 := by
    unfold within
    dsimp only
    rw [ha,hb,t.called a ma b mb ha hb]
  have rank {x : Row} (hx : x.2 = p) (lt : x.1.object.val < ranks.length) : (within long ranks named x).2 = ranks[x.1.object.val].val := by
    unfold within
    dsimp only
    rw [ite_eq_left ⟨some_,by rw [hx]; exact t.imports⟩,List.getElem?_eq_getElem lt]
    rfl
  unfold PeNameSort.order
  simp only [compareLex,compareOn,place_,names,rank ha la,rank hb lb]
  rw [show compare (within long ranks named b).1 (within long ranks named b).1 = .eq from Std.ReflCmp.compare_self]
  exact ranked.order _ _ _ _ (List.getElem?_eq_getElem la) (List.getElem?_eq_getElem lb)

private theorem about_of {i : Nat} {k : alloc.vec.Vec Std.U8} {r : Std.U8} (hk : keys[i]? = some (some k)) (hr : roles[i]? = some r) : about keys roles i = (some (bytes k.val),r.val) := by
  simp [about,hk,hr]

/-- An object between two of a DLL is one of it too. -/
private theorem between {i j k : Nat} {archive dll : List Std.U8} (made : Made keys roles) (clean : 0#u8 ∉ archive) (clean' : 0#u8 ∉ dll)
    (one : IsPiece keys archive dll i) (two : IsPiece keys archive dll k)
    (le : (before (about keys roles i) (about keys roles j)).isLE = true) (le' : (before (about keys roles j) (about keys roles k)).isLE = true) :
    IsPiece keys archive dll j := by
  obtain ⟨x,r,m,hx,kx⟩ := one
  obtain ⟨z,r',m',hz,kz⟩ := two
  obtain ⟨_,_,_,u,_,_,ru,_⟩ := made i x hx
  obtain ⟨_,_,_,v,_,_,rv,_⟩ := made k z hz
  rw [about_of hx ru] at le
  rw [about_of hz rv] at le'
  cases hy : keys[j]?.join with
  | none =>
    -- An object without a key is before all others.
    unfold about before at le
    rw [hy] at le
    dsimp only [Option.map_none] at le
    rw [show compare (some (bytes x.val)) (none : Option (List Nat)) = .gt from rfl] at le
    cases le
  | some y =>
    have hy : keys[j]? = some (some y) := by
      cases h : keys[j]? with
      | none => rw [h] at hy; cases hy
      | some o => rw [h] at hy; exact congrArg some hy
    obtain ⟨archive',dll',m'',r'',ca,cd,rr,ky⟩ := made j y hy
    rw [about_of hy rr] at le le'
    have upto {a b : List Std.U8} {s t : Nat} (h : (before (some (bytes a),s) (some (bytes b),t)).isLE = true) : Upto a b := by
      unfold Upto
      rw [text_is]
      intro gt
      unfold before at h
      rw [show compare (some (bytes a)) (some (bytes b)) = compare (bytes a) (bytes b) from rfl,gt] at h
      cases h
    have a := upto le
    have b := upto le'
    rw [kx,ky] at a
    rw [ky,kz] at b
    obtain ⟨rfl,rfl,_,_⟩ := together clean clean' ca cd a b
    exact ⟨y,_,_,hy,ky⟩

open Classical in
/-- The section belongs to the DLL's pieces of a table. -/
noncomputable def mine (keys : List (Option (alloc.vec.Vec Std.U8))) (archive dll : List Std.U8) (p : bald_pe_write_types.OutputSectionId × Std.U64) (a : Row) : Bool :=
  decide (a.2 = p ∧ IsPiece keys archive dll a.1.object.val)

/-- The section is the DLL's piece at one place. -/
def at_ (roles : List Std.U8) (n : Nat) (a : Row) : Bool := decide (roles[a.1.object.val]?.map (·.val) = some n)

private theorem text_prefix (p : List Std.U8) (a b : List Std.U8) : PeNameOrder.text (p++a) (p++b) = PeNameOrder.text a b := by
  induction p with
  | nil => rfl
  | cons x p ih => rw [List.cons_append,List.cons_append,PeNameOrder.text_cons,Nat.compare_eq_eq.mpr rfl]; exact ih

/-- The place decides between two pieces of one DLL. -/
private theorem places {i j : Nat} {archive dll : List Std.U8} (made : Made keys roles) (clean : 0#u8 ∉ archive) (clean' : 0#u8 ∉ dll)
    (one : IsPiece keys archive dll i) (two : IsPiece keys archive dll j) :
    ∃ r u, roles[i]? = some r ∧ roles[j]? = some u ∧ (r.val < u.val → before (about keys roles i) (about keys roles j) = .lt) := by
  have own {i : Nat} (h : IsPiece keys archive dll i) : ∃ k r member, keys[i]? = some (some k) ∧ roles[i]? = some r ∧ k.val = key archive dll r member := by
    obtain ⟨k,r,m,hk,is⟩ := h
    obtain ⟨archive',dll',m',r',ca,cd,hr,is'⟩ := made i k hk
    have up (x : List Std.U8) : Upto x x := by unfold Upto; rw [text_is,show compare (bytes x) (bytes x) = .eq from Std.ReflCmp.compare_self]; simp
    obtain ⟨rfl,rfl,_⟩ := together (r := r) (m := m) (r'' := r) (m'' := m) clean clean' ca cd (by rw [← is,is']; exact up _) (by rw [← is,is']; exact up _)
    exact ⟨k,r',m',hk,hr,is'⟩
  obtain ⟨x,r,m,hx,hr,kx⟩ := own one
  obtain ⟨y,u,m',hy,hu,ky⟩ := own two
  refine ⟨r,u,hr,hu,fun lt => ?_⟩
  have shape (r : Std.U8) (m : List Std.U8) : key archive dll r m = (archive ++ 0#u8 :: (dll ++ [0#u8])) ++ (r :: if r = 1#u8 then m else []) := by simp [key]
  rw [about_of hx hr,about_of hy hu]
  unfold before
  rw [show compare (some (bytes x.val)) (some (bytes y.val)) = compare (bytes x.val) (bytes y.val) from rfl,← text_is,kx,ky,shape,shape,text_prefix,PeNameOrder.text_cons,
    Nat.compare_eq_lt.mpr lt]
  rfl

/-- **In Bald's order the pieces of a DLL are together**: the front, the imports and the end. -/
theorem pieces {rows : List Row} {p} {archive dll : List Std.U8} (t : Table long named ranks rows p) (ranked : Ranked keys roles ranks) (made : Made keys roles)
    (three : ∀ r ∈ roles, r.val ≤ 2) (clean : 0#u8 ∉ archive) (clean' : 0#u8 ∉ dll) :
    let order := PeNameSort.order long ranks named
    let part := fun n => sorted order ((rows.filter (mine keys archive dll p)).filter (at_ roles n))
    ∃ pre post, sorted order rows = pre ++ (part 0 ++ (part 1 ++ part 2)) ++ post ∧ ∀ x, x ∈ pre ∨ x ∈ post → mine keys archive dll p x = false := by
  classical
  intro order part
  have in_rows {x : Row} : x ∈ sorted order rows ↔ x ∈ rows := (StableLists.perm rows).mem_iff
  have is_mine {x : Row} : mine keys archive dll p x = true ↔ x.2 = p ∧ IsPiece keys archive dll x.1.object.val := by unfold mine; exact decide_eq_true_iff
  have places_le {a b : Row} (h : (order a b).isLE = true) : (byPlace a b).isLE = true := by
    change ((byPlace a b).then _).isLE = true at h
    cases e : byPlace a b <;> rw [e] at h <;> first | rfl | cases h
  obtain ⟨pre,post,is,hpre,hpost⟩ := contiguous (P := mine keys archive dll p) (StableLists.ordered (cmp := order) rows) fun a ma y my c mc pa pc ay yc => by
    rw [in_rows] at ma my mc
    rw [is_mine] at pa pc ⊢
    have here : y.2 = p := by
      have back : (byPlace y a).isLE = true := by
        have same_ : byPlace c a = .eq := (PeNameSort.place_eq c a).mpr (pc.1.trans pa.1.symm)
        exact Std.TransCmp.isLE_trans (places_le yc) (by rw [same_]; rfl)
      have eq : byPlace a y = .eq := Std.OrientedCmp.isLE_antisymm (places_le ay) back
      exact ((PeNameSort.place_eq a y).mp eq).symm.trans pa.1
    refine ⟨here,between made clean clean' pa.2 pc.2 ?_ ?_⟩
    · rw [← table_order t ranked ma my pa.1 here]; exact ay
    · rw [← table_order t ranked my mc here pc.1]; exact yc
  refine ⟨pre,post,is.trans ?_,fun x h => h.elim (hpre x) (hpost x)⟩
  congr 2
  rw [filter_sorted]
  have own {x : Row} (h : x ∈ rows.filter (mine keys archive dll p)) : x ∈ rows ∧ x.2 = p ∧ IsPiece keys archive dll x.1.object.val := by
    obtain ⟨mem,m⟩ := List.mem_filter.mp h
    exact ⟨mem,is_mine.mp m⟩
  have first {x y : Row} (hx : x ∈ rows.filter (mine keys archive dll p)) (hy : y ∈ rows.filter (mine keys archive dll p)) {n : Nat} (nx : at_ roles n x = true)
      (more : ∀ r, roles[y.1.object.val]? = some r → n < r.val) : order x y = .lt := by
    obtain ⟨mx,px,ix⟩ := own hx
    obtain ⟨my,py,iy⟩ := own hy
    obtain ⟨r,u,hr,hu,lt⟩ := places made clean clean' ix iy
    refine (table_order t ranked mx my px py).trans (lt ?_)
    have : r.val = n := by simpa [at_,hr] using nx
    rw [this]
    exact more u hu
  have has {y : Row} (hy : y ∈ rows.filter (mine keys archive dll p)) : ∃ r, roles[y.1.object.val]? = some r ∧ r.val ≤ 2 := by
    obtain ⟨_,_,iy⟩ := own hy
    obtain ⟨r,_,hr,_⟩ := places made clean clean' iy iy
    exact ⟨r,hr,three r (List.mem_of_getElem? hr)⟩
  rw [split_sorted (P := at_ roles 0) fun x mx hx y my hy => first mx my hx fun r hr => by
    have : r.val ≠ 0 := by simpa [at_,hr] using hy
    omega]
  congr 1
  rw [split_sorted (P := at_ roles 1) (l := (rows.filter (mine keys archive dll p)).filter fun x => !at_ roles 0 x) fun x mx hx y my hy => by
    obtain ⟨mx,_⟩ := List.mem_filter.mp mx
    obtain ⟨my,no⟩ := List.mem_filter.mp my
    refine first mx my hx fun r hr => ?_
    have a : r.val ≠ 0 := by simpa [at_,hr] using no
    have b : r.val ≠ 1 := by simpa [at_,hr] using hy
    omega]
  have keep (n : Nat) (P : Row → Bool) (h : ∀ x ∈ rows.filter (mine keys archive dll p), P x = at_ roles n x) :
      (rows.filter (mine keys archive dll p)).filter P = (rows.filter (mine keys archive dll p)).filter (at_ roles n) := List.filter_congr h
  congr 1
  · change sorted order _ = sorted order _
    rw [List.filter_filter,keep 1]
    intro x hx
    obtain ⟨r,hr,_⟩ := has hx
    by_cases e : r.val = 1 <;> simp [at_,hr,e]
  · change sorted order _ = sorted order _
    rw [List.filter_filter,keep 2]
    intro x hx
    obtain ⟨r,hr,le⟩ := has hx
    have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by omega
    rcases this with e | e | e <;> simp [at_,hr,e]

/-- **Two tables have the imports of a DLL in one order.** So an import has the same place among the names (`.idata$4`) as among the addresses (`.idata$5`), if
the sections of both tables are found in the order of their objects. -/
theorem same_objects {rows : List Row} {p q} {archive dll : List Std.U8} (tp : Table long named ranks rows p) (tq : Table long named ranks rows q)
    (ranked : Ranked keys roles ranks) {n : Nat}
    (found : ((rows.filter (mine keys archive dll p)).filter (at_ roles n)).map (·.1.object.val) = ((rows.filter (mine keys archive dll q)).filter (at_ roles n)).map (·.1.object.val)) :
    (sorted (PeNameSort.order long ranks named) ((rows.filter (mine keys archive dll p)).filter (at_ roles n))).map (·.1.object.val) =
      (sorted (PeNameSort.order long ranks named) ((rows.filter (mine keys archive dll q)).filter (at_ roles n))).map (·.1.object.val) := by
  classical
  let by_ := fun i j : Nat => (before (about keys roles i) (about keys roles j)).isLE
  have one {p} (t : Table long named ranks rows p) :
      (sorted (PeNameSort.order long ranks named) ((rows.filter (mine keys archive dll p)).filter (at_ roles n))).map (·.1.object.val) =
        (((rows.filter (mine keys archive dll p)).filter (at_ roles n)).map (·.1.object.val)).mergeSort by_ := by
    have own {x : Row} (h : x ∈ (rows.filter (mine keys archive dll p)).filter (at_ roles n)) : x ∈ rows ∧ x.2 = p := by
      obtain ⟨mem,m⟩ := List.mem_filter.mp (List.mem_filter.mp h).1
      unfold mine at m
      exact ⟨mem,(decide_eq_true_iff.mp m).1⟩
    refine List.map_mergeSort (f := fun a : Row => a.1.object.val) (r := fun a b => (PeNameSort.order long ranks named a b).isLE) (s := by_) fun a ma b mb => ?_
    rw [table_order t ranked (own ma).1 (own mb).1 (own ma).2 (own mb).2]
  rw [one tp,one tq,found]

#print axioms contiguous
#print axioms filter_sorted
#print axioms split_sorted
#print axioms table_order
#print axioms pieces
#print axioms same_objects
end PeImportPieces
