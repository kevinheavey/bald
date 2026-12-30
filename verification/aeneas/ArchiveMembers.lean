import ArchiveLongNames

/-! **Bald finds the members of an archive that the Lean linker finds,** with the same contents. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_archive_walk
open Stub (field)
open CoreLink.Archive (Spelt value Blank Digits ascii Says Own Short8 step steps bsdIndex longName)
open ArchiveFields ArchiveEntry
namespace ArchiveMembers
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The 16 bytes for a name. -/
abbrev name16 (d : List Std.U8) (p : Nat) : List Nat := nums (field d p 16)

/-- What Bald says about the member at `p` with `size` in its header. -/
structure Read (d : List Std.U8) (p size : Nat) (l : Slice Std.U8) (m : Member) : Prop where
  contents : ((name16 d p).take 3 = ascii "#1/" ∧ m.start.val = p+60+value ((name16 d p).drop 3) ∧ m.size.val = size-value ((name16 d p).drop 3) ∧
      (value ((name16 d p).drop 3) ≤ size → m.name.val = upto (field d (p+60) (value ((name16 d p).drop 3))))) ∨
    ((name16 d p).take 3 ≠ ascii "#1/" ∧ m.start.val = p+60 ∧ m.size.val = size ∧ ((name16 d p)[0]? ≠ some 47 → ∀ title, Spelt (name16 d p) title →
      47 ∉ title.toList.map Char.toNat → (∀ c ∈ name16 d p, c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13) → nums m.name.val = title.toList.map Char.toNat))
  slash : (name16 d p)[0]? = some 47 → ∃ c, (name16 d p)[1]? = some c ∧ 48 ≤ c ∧ c < 58
  long : (name16 d p)[0]? = some 47 → ∀ pre post, (nums l.val).drop (value ((name16 d p).drop 1)) = pre ++ 47 :: 10 :: post → 10 ∉ pre → nums m.name.val = pre
  digits : ∀ r o, nums (Slice.val r) = (name16 d p).drop 3 → (name16 d p).take 3 = ascii "#1/" → bald_ar.decimal_field r = ok o → o ≠ none

theorem slash_ok {f l : Slice Std.U8} {o} (h : bald_ar.gnu_member_name f l = ok (some o)) (slash : (nums f.val)[0]? = some 47) : ∃ c, (nums f.val)[1]? = some c ∧ 48 ≤ c ∧ c < 58 := by
  unfold bald_ar.gnu_member_name at h
  peel h with r e1
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Std.Array.make 1#usize [47#u8]).to_slice rfl] at e1
  have e1 := same e1
  have one : (Std.Array.make 1#usize [47#u8]).to_slice.length = 1 := by decide +kernel
  have mark : (Std.Array.make 1#usize [47#u8]).to_slice.val = [47#u8] := by decide +kernel
  rw [one,mark] at e1
  obtain ⟨b,t,shape⟩ : ∃ b t, f.val = b::t := by
    cases e : f.val with
    | nil => rw [e] at slash; cases slash
    | cons b t => exact ⟨b,t,rfl⟩
  have b_ : b = 47#u8 := by
    rw [shape] at slash
    exact UScalar.eq_of_val_eq (by simpa [nums] using slash)
  split at e1
  rotate_left
  · rename_i no; exact absurd (by rw [shape,b_]; rfl) no
  subst e1
  try dsimp only at h
  peel h with o1 e2
  pick h with v e3
  subst e3
  unfold bald_ar.leading_decimal at e2
  peel e2 with o2 e4
  cases o2 with
  | none => cases same e2
  | some vc =>
    obtain ⟨some_,fits,digits,_⟩ := prefix_ok e4 _ _ rfl
    have t_ : (f.cutAt 1).2.val = t := by simp [Slice.cutAt,shape]
    rw [t_] at fits digits
    cases t with
    | nil => simp at fits; omega
    | cons c t =>
      refine ⟨c.val,by rw [shape]; rfl,digits _ ?_⟩
      obtain ⟨k,k_⟩ : ∃ k, vc.2.val = k+1 := ⟨vc.2.val-1,by omega⟩
      rw [k_]
      simp [nums]

theorem ends_same {a b u v : List Nat} (h : a ++ u = b ++ v) (hu : ∀ c ∈ u, c = 32) (hv : ∀ c ∈ v, c = 32) (ha : ∀ l c, a = l ++ [c] → c ≠ 32) (hb : ∀ l c, b = l ++ [c] → c ≠ 32) : a = b := by
  have go : ∀ {x y : List Nat}, (∀ c ∈ y, c = 32) → (∀ l c, x ++ y = l ++ [c] → c ≠ 32) → y = [] := by
    intro x y all last
    rcases List.eq_nil_or_concat y with e | ⟨l,c,e⟩
    · exact e
    · rw [List.concat_eq_append] at e
      exact absurd (all c (by rw [e]; simp)) (last (x ++ l) c (by rw [e,List.append_assoc]))
  rcases List.append_eq_append_iff.mp h with ⟨t,e,e'⟩ | ⟨t,e,e'⟩
  · have := go (x := a) (y := t) (fun c m => hu c (by rw [e']; simp [m])) (by rw [← e]; exact hb)
    rw [e,this,List.append_nil]
  · have := go (x := b) (y := t) (fun c m => hv c (by rw [e']; simp [m])) (by rw [← e]; exact ha)
    rw [e,this,List.append_nil]

/-- A name in the header itself: Bald also ends it at the slash or before the spaces. -/
theorem short_ok {f l : Slice Std.U8} {o} (h : bald_ar.gnu_member_name f l = ok (some o)) (other : (nums f.val)[0]? ≠ some 47) {title : String} (spelt : Spelt (nums f.val) title)
    (plain : 47 ∉ title.toList.map Char.toNat) (spaces : ∀ c ∈ nums f.val, c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13) : nums o.val = title.toList.map Char.toNat := by
  obtain ⟨ws,blank,shape⟩ := spelt
  generalize title.toList.map Char.toNat = t at plain shape ⊢
  have inj {x y : List Std.U8} (e : nums x = nums y) : x = y := List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) e
  have all : ∀ c ∈ ws, c ∈ nums f.val → c = 32 := fun c m m' => by have := blank c m; have := spaces c m'; omega
  unfold bald_ar.gnu_member_name at h
  peel h with r e1
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Std.Array.make 1#usize [47#u8]).to_slice rfl] at e1
  have e1 := same e1
  have one : (Std.Array.make 1#usize [47#u8]).to_slice.length = 1 := by decide +kernel
  have mark : (Std.Array.make 1#usize [47#u8]).to_slice.val = [47#u8] := by decide +kernel
  rw [one,mark] at e1
  split at e1
  · rename_i yes
    refine absurd ?_ other
    cases e : f.val with
    | nil => rw [e] at yes; cases yes
    | cons b l =>
      rw [e] at yes
      have : b = 47#u8 := by simpa using yes
      rw [this]; rfl
  subst e1
  try dsimp only at h
  peel h with it e2
  cases same e2
  replace h := bind_ok.mp h
  obtain ⟨⟨o1,u⟩,e3,h⟩ := h
  try dsimp only at h
  rw [core.slice.iter.IteratorSliceIter.position_eq _ () (fun x => decide (x = 47#u8)) (fun _ => rfl)] at e3
  peel h with n e4
  peel h with s e5
  cases same h
  rw [upto_ok e5]
  have key (x : Std.U8) : x = 47#u8 ↔ x.val = 47 := ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  suffices n.val = t.length by
    unfold nums
    rw [this,List.map_take]
    show (nums f.val).take _ = _
    rcases shape with shape | ⟨shape,_⟩ <;> rw [shape,List.take_left]
  rcases shape with shape | ⟨shape,ends⟩
  · obtain ⟨a,b,f_,a_,b_⟩ := List.map_eq_append_iff.mp shape
    obtain ⟨c,b',rfl,c_,_⟩ := List.map_eq_cons_iff.mp b_
    have at_ : f.val.findIdx (fun x => decide (x = 47#u8)) = a.length := by
      rw [f_,List.findIdx_append]
      have none_ : ¬List.findIdx (fun x => decide (x = 47#u8)) a < a.length := by
        intro lt
        have hit := List.findIdx_getElem (w := lt)
        simp only [decide_eq_true_eq] at hit
        refine plain (a_ ▸ List.mem_map.mpr ⟨_,List.getElem_mem lt,?_⟩)
        rw [hit]; rfl
      rw [ite_eq_right none_,List.findIdx_cons]
      simp [(key c).mpr c_]
    have long : a.length = t.length := by rw [← a_,List.length_map]
    split at e3
    · cases same e3
      cases same e4
      rw [← long,← at_]
      exact UScalar.ofNatCore_val_eq _
    · rename_i no
      exact absurd (by rw [at_,f_]; simp) no
  · have never : ∀ x ∈ f.val, decide (x = 47#u8) = false := by
      intro x m
      refine decide_eq_false (fun e => ?_)
      have : (47:Nat) ∈ nums f.val := by rw [← (key x).mp e]; exact List.mem_map_of_mem m
      rw [shape,List.mem_append] at this
      rcases this with m | m
      · exact plain m
      · have := blank _ m; omega
    split at e3
    · rename_i lt
      have := List.findIdx_getElem (w := lt)
      rw [never _ (List.getElem_mem _)] at this
      cases this
    cases same e3
    dsimp only [core.option.Option.unwrap_or_else] at e4
    unfold bald_ar.gnu_member_name.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once at e4
    try dsimp only at e4
    peel e4 with it e5
    cases same e5
    obtain ⟨o2,next,run,last,_,_⟩ := core.slice.iter.IteratorSliceIter.rposition.spec
      bald_ar.gnu_member_name.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ()
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT Std.U8)
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U8)
      (fun x => x != 32#u8) ⟨f,0⟩ (fun _ _ => rfl)
    replace e4 := bind_ok.mp e4
    obtain ⟨_,e6,e4⟩ := e4
    rw [run] at e6
    cases same e6
    dsimp only [List.drop_zero] at last e4
    have space (x : Std.U8) (e : (x != 32#u8) = false) : x.val = 32 := by
      have : x = 32#u8 := by simpa using e
      rw [this]; rfl
    cases o2 with
    | none =>
      have n_ : n.val = 0 := by
        have : n = 0#usize := (same e4).symm
        rw [this]; rfl
      rw [n_]
      rcases List.eq_nil_or_concat t with e | ⟨l,c,e⟩
      · rw [e]; rfl
      · rw [List.concat_eq_append] at e
        have : c ∈ nums f.val := by rw [shape,e]; simp
        obtain ⟨x,m,x_⟩ := List.mem_map.mp this
        exact absurd (x_ ▸ space x (last x m)) (ends l c e)
    | some k =>
      obtain ⟨front,x,back,f_,k_,hit,rest⟩ := last
      have f_ : f.val = front ++ x :: back := f_
      have x_ : x.val ≠ 32 := by
        intro e
        have : x = 32#u8 := UScalar.eq_of_val_eq e
        rw [this] at hit; cases hit
      have whole : t ++ ws = nums (front ++ [x]) ++ nums back := by
        rw [← shape,f_]; simp [nums]
      have same_ := ends_same whole (fun c m => by
          refine all c m ?_
          rw [shape]; simp [m]) (fun c m => by
          obtain ⟨y,m',rfl⟩ := List.mem_map.mp m
          exact space y (rest y m')) ends (fun l c e => by
          have : nums (front ++ [x]) = nums front ++ [x.val] := by simp [nums]
          rw [this] at e
          have := List.append_inj_right' e rfl
          cases this
          exact x_)
      have long : t.length = front.length+1 := by rw [same_]; simp [nums]
      rw [long,← k_]
      dsimp only [core.option.Option.map_or] at e4
      have less : k.val+1 ≤ f.val.length := by rw [k_,f_]; simp
      have : n.val = k.val + (1#usize : Std.Usize).val := by
        first
          | exact plus e4
          | exact wrapped (m := Slice.len f) e4 less
      exact this

theorem member_ok {d : Slice Std.U8} {p size : Std.Usize} {l m} (_fits : p.val+60 ≤ d.val.length) (h : member d (p,size) l = ok (.Ok m)) : Read d.val p.val size.val l m := by
  unfold member at h
  try dsimp only at h
  peel h with i e1
  peel h with f e2
  have i_ : i.val = p.val+16 := by
    have : i.val = p.val + (16#usize : Std.Usize).val := by
      first
        | exact plus e1
        | exact wrapped (m := Slice.len d) e1 (by show _ + 16 ≤ d.val.length; omega)
    exact this
  have f_ : nums f.val = name16 d.val p.val := by
    rw [(cut_ok e2).2.2,i_,Nat.add_sub_cancel_left]
  peel h with o e3
  peel h with r e4
  pass h with q e5
  rw [e5] at e4
  have q_ := supplied e4
  subst q_
  have q_ : q.val = p.val+60 := added e3
  peel h with o1 e6
  obtain ⟨none_,some_⟩ : (o1 = none → (nums f.val).take 3 ≠ ascii "#1/") ∧ ∀ r, o1 = some r → (nums f.val).take 3 = ascii "#1/" ∧ r.val = f.val.drop 3 := strip_ok e6
  cases o1 with
  | none =>
    try dsimp only at h
    peel h with o2 e7
    peel h with r1 e8
    pass h with nm e9
    rw [e9] at e8
    have := supplied e8
    subst this
    cases same h
    have none_ := none_ rfl
    rw [f_] at none_
    exact ⟨.inr ⟨none_,q_,rfl,by rw [← f_]; exact fun a _ b c d => short_ok e7 a b c d⟩,by rw [← f_]; exact slash_ok e7,by rw [← f_]; exact fun a pre post b c => ArchiveLongNames.long_ok e7 a b c,fun _ _ _ e => absurd e none_⟩
  | some r2 =>
    obtain ⟨bsd,r2_⟩ := some_ _ rfl
    try dsimp only at h
    peel h with o2 e7
    peel h with r1 e8
    pass h with n e9
    rw [e9] at e8
    have := supplied e8
    subst this
    have r2_n : nums r2.val = (name16 d.val p.val).drop 3 := by rw [← f_,r2_]; exact List.map_drop
    have n_ := (decimal_ok e7).1
    rw [r2_n] at n_
    peel h with i1 e10
    peel h with o3 e11
    peel h with r3 e12
    pass h with raw e13
    rw [e13] at e12
    have := supplied e12
    subst this
    peel h with o4 e14
    peel h with r4 e15
    pass h with q2 e16
    rw [e16] at e15
    have := supplied e15
    subst this
    have q2_ := added e14
    peel h with s e17
    peel h with i2 e18
    cases same h
    rw [f_] at bsd
    have i2_ : i2.val = size.val - n.val := by
      rw [← same e18]
      show (BitVec.ofNat _ (max 0 (size.val - n.val))).toNat = _
      rw [BitVec.toNat_ofNat,Nat.max_eq_right (Nat.zero_le _)]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) size.bv.isLt)
    refine ⟨.inl ⟨bsd,by rw [q2_,q_,n_],by rw [i2_,n_],fun le => ?_⟩,?_,fun e => ?_,fun r o a _ b => ?_⟩
    · rw [before_ok e17,(body_ok e11).2,q_]
      have : i1.val = n.val := by
        rw [← n_] at le
        rw [← same e10]
        simp only [core.cmp.impls.OrdUsize.min]
        split <;> scalar_tac
      rw [this,n_]
    · intro e
      have := congrArg (·[0]?) bsd
      simp only [List.getElem?_take_of_lt (show 0 < 3 by omega),e] at this
      cases this
    · have := congrArg (·[0]?) bsd
      simp only [List.getElem?_take_of_lt (show 0 < 3 by omega),e] at this
      cases this
    · have : r = r2 := Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) (a.trans r2_n.symm))
      subst this
      rw [e7] at b
      cases same b
      simp

/-- An entry of the Lean linker is for the member at `p` with `size` in its header. -/
structure Held (d : List Std.U8) (p size : Nat) (e : CoreLink.Archive.Entry) : Prop where
  place : e.offset = p
  inside : p+60+size ≤ d.length
  contents : ((name16 d p).take 3 = ascii "#1/" ∧ value ((name16 d p).drop 3) ≤ size ∧ e.data = some (bytes (field d (p+60+value ((name16 d p).drop 3)) (size-value ((name16 d p).drop 3)))) ∧
      e.name.toList.map Char.toNat = nums (upto (field d (p+60) (value ((name16 d p).drop 3))))) ∨
    ((name16 d p).take 3 ≠ ascii "#1/" ∧ e.data = some (bytes (field d (p+60) size)) ∧ ((name16 d p)[0]? ≠ some 47 → Spelt (name16 d p) e.name))

/-- Bald can't read the name. -/
def Bad (d : Slice Std.U8) (p : Std.Usize × Std.Usize) : Prop := ∀ names m, member d p names ≠ ok (.Ok m)

theorem spelled_is {x : ByteArray} {s : String} : CoreLink.spell x = s ↔ CoreLink.Archive.codes x = ascii s := by
  rw [← CoreLink.Archive.spelled]
  exact ⟨fun e => by rw [e]; rfl,fun e => String.toList_injective (List.map_injective_iff.mpr (fun _ _ => Char.toNat_inj.mp) e)⟩

theorem names_same (x : ByteArray) : bsdIndex (CoreLink.spell x) = true ↔ CoreLink.Archive.codes x ∈ indexNames := by
  unfold bsdIndex
  simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq,spelled_is,indexNames,List.mem_cons,List.not_mem_nil,or_false]

theorem member_name {d : List Std.U8} {p : Nat} {f : List Std.U8} (h : f = (field d p 60).take 16) : nums f = name16 d p := by
  rw [h]
  unfold name16 field
  rw [List.take_take]; rfl

theorem kind_ok {d f : Slice Std.U8} {p start size : Std.Usize} {short k} (h : kind d p f (start,size) short = ok k) :
    (k = .LongNames ∧ ascii "// " <+: nums f.val) ∨ (¬ascii "// " <+: nums f.val ∧ ∃ b, Told d p (nums f.val) start size short b ∧ k = if b then .Index else .Member) := by
  unfold kind at h
  peel h with s e1
  peel h with b e2
  have a := starts _ _ e2
  rw [show nums s.val = ascii "// " by rw [← same e1]; decide +kernel] at a
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · exact .inl ⟨(same h).symm,a.mp yes⟩
  peel h with b1 e3
  refine .inr ⟨mt a.mpr no,b1,index_ok e3,?_⟩
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · rw [yes]; exact (same h).symm
  · rw [Bool.eq_false_iff.mpr no]; exact (same h).symm

theorem zero_at {l : List Std.U8} {k : Nat} (lt : k < l.length) : ((bytes l).get! k == 0) = decide (l[k] = 0#u8) := by
  have : (bytes l).get! k = raw l[k] := by
    unfold bytes ByteArray.get!
    simp [lt,getElem!_pos]
  rw [this,Bool.eq_iff_iff]
  simp only [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro e
    refine UScalar.eq_of_val_eq ?_
    have := congrArg UInt8.toNat e
    simpa [raw] using this
  · intro e; rw [e]; rfl

theorem zero_from (l : List Std.U8) : ∀ n p, l.length = p+n → CoreLink.findZero (bytes l) p l.length = p + (upto (l.drop p)).length := by
  intro n
  induction n with
  | zero =>
    intro p e
    unfold CoreLink.findZero
    rw [ite_eq_right (by omega),List.drop_eq_nil_of_le (by omega)]
    exact e
  | succ n ih =>
    intro p e
    have lt : p < l.length := by omega
    unfold CoreLink.findZero
    rw [ite_eq_left lt,List.drop_eq_getElem_cons lt]
    simp only [zero_at lt,decide_eq_true_eq]
    unfold upto
    by_cases z : l[p] = 0#u8
    · simp [z]
    · rw [ite_eq_right z,ih (p+1) (by omega),List.takeWhile_cons]
      simp [z,upto]; omega

/-- A name up to its first zero. -/
theorem text_upto (l : List Std.U8) : CoreLink.Archive.codes ((bytes l).extract 0 (CoreLink.findZero (bytes l) 0 l.length)) = nums (upto l) := by
  rw [zero_from l l.length 0 (by omega),LinkFields.bytes_extract,codes_bytes]
  unfold field
  rw [List.drop_zero]
  exact congrArg nums (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

theorem index_text (l : List Std.U8) : bsdIndex (CoreLink.text (bytes l) 0 l.length) = true ↔ nums (upto l) ∈ indexNames := by
  unfold CoreLink.text
  have : min (bytes l).size (0+l.length) = l.length := by simp
  rw [this,names_same,text_upto]

theorem at_ {x l : List Nat} {i c : Nat} (h : x <+: l) (e : x[i]? = some c) : l[i]? = some c := by
  obtain ⟨t,rfl⟩ := h
  rw [List.getElem?_append_left (by have := List.getElem?_eq_some_iff.mp e; exact this.1)]
  exact e

theorem at_front {l : List Nat} {x : List Nat} {n i c : Nat} (h : l.take n = x) (lt : i < n) (e : x[i]? = some c) : l[i]? = some c := by
  rw [← h,List.getElem?_take_of_lt lt] at e
  exact e

/-- Bald refuses an entry of the archive's own that it takes for a member. -/
theorem own_bad {d : Slice Std.U8} {p sz : Std.Usize} (fits : p.val+60 ≤ d.val.length) (kind : CoreLink.Archive.Own (name16 d.val p.val)) (no2 : ¬ascii "/SYM64/" <+: name16 d.val p.val) : Bad d (p,sz) := by
  have long : (name16 d.val p.val).length = 16 := by simp [name16,nums,ArchiveFields.field_length (show p.val+16 ≤ d.val.length by omega)]
  intro names m run
  have read := (member_ok fits run).slash
  obtain ⟨front,ws,whole,blank,fronts⟩ := kind
  rcases fronts with rfl | rfl | rfl | ⟨rest,rfl⟩
  · obtain ⟨c,e,digit⟩ := read (by rw [whole]; rfl)
    cases ws with
    | nil => rw [whole] at long; cases long
    | cons w ws =>
      rw [whole] at e
      cases e
      have := blank c (by simp)
      omega
  · obtain ⟨c,e,digit⟩ := read (by rw [whole]; rfl)
    rw [whole] at e
    have : c = 47 := Option.some.inj (e.symm.trans rfl)
    omega
  · exact no2 ⟨ws,whole.symm⟩
  · obtain ⟨c,e,digit⟩ := read (by rw [whole]; rfl)
    rw [whole] at e
    have : c = 60 := Option.some.inj (e.symm.trans rfl)
    omega

theorem step_same {d : Slice Std.U8} {p : Std.Usize} {short : Bool} {e : bald_archive_walk.Entry} {s : CoreLink.Archive.Step} {names} (h : bald_archive_walk.entry d p false short = ok (.Ok e))
    (lean : step false (bytes d.val) names p.val = .ok s) (even : p.val % 2 = 0) (first : p.val = 8 → names = none)
    (odd : p.val = 8 → Short8 (name16 d.val p.val) → short = true ∧ name16 d.val p.val ∈ shortNames) :
    e.next.val = s.next ∧ match e.kind with
      | .Member => (∃ y, s.entry = some y ∧ s.names = names ∧ Held d.val p.val e.size.val y ∧ ((name16 d.val p.val)[0]? = some 47 → ∃ t, names = some t ∧ longName t (value ((name16 d.val p.val).drop 1)) = .ok y.name)) ∨ Bad d (p,e.size)
      | .Index => s.entry = none ∧ s.names = names
      | .LongNames => s.entry = none ∧ s.names = some (bytes e.body.val) ∧ ascii "// " <+: name16 d.val p.val := by
  obtain ⟨fits,mark,size,number,room,after,said⟩ := CoreLink.Archive.step_says lean
  have d_ : (bytes d.val).size = d.val.length := by simp
  rw [d_] at fits room
  rw [slice_bytes] at number
  unfold bald_archive_walk.entry at h
  peel h with r e1
  cases r with
  | Err x => exfalso; try dsimp only at h
             cases x <;> cases same h
  | Ok hd =>
  obtain ⟨_,hb,hs⟩ := header_ok e1
  try dsimp only at h
  peel h with sf e2
  peel h with o e3
  cases o with
  | none => cases same h
  | some sz =>
  obtain ⟨sz_,_⟩ := decimal_ok e3
  rw [size_field_ok e2,hb,field_field _ _ _ _ _ (by omega)] at sz_
  have size_ : sz.val = size := by obtain ⟨_,_,_,_,_,_,v⟩ := number; rw [sz_,v]
  try dsimp only at h
  peel h with start e4
  unfold bald_ar.Header.impl.body_start at e4
  have start_ : start.val = p.val+60 := by rw [← same e4]; exact hs
  peel h with nf e5
  have nf_ : nums nf.val = name16 d.val p.val := member_name (by rw [name_field_ok e5,hb])
  peel h with k e6
  simp only [Bool.false_eq_true,ite_false] at h
  peel h with o1 e7
  cases o1 with
  | none =>
    have := no_body e7
    omega
  | some body =>
  try dsimp only at h
  peel h with o2 e8
  cases o2 with
  | none => cases same h
  | some q =>
  have q_ := next_ok e8
  have h := same h
  cases h
  dsimp only
  refine ⟨by omega,?_⟩
  have nm : CoreLink.Archive.slice (bytes d.val) p.val 16 = name16 d.val p.val := slice_bytes _ _ _
  have long : (name16 d.val p.val).length = 16 := by simp [name16,nums,ArchiveFields.field_length (show p.val+16 ≤ d.val.length by omega)]
  have cut (a b : Nat) (le : a ≤ b) : (bytes d.val).extract a b = bytes (field d.val a (b-a)) := by
    have := LinkFields.bytes_extract d.val a (b-a)
    rwa [show a+(b-a) = b by omega] at this
  have kinds := kind_ok e6
  rw [nf_] at kinds
  have data : (bytes d.val).extract (p.val+60) (p.val+60+size) = bytes body.val := by
    rw [cut _ _ (by omega),Nat.add_sub_cancel_left,(body_ok e7).2,start_,size_]
  -- After a slash that doesn't start a position, the entry is the archive's own.
  have none_ : ∀ c, (name16 d.val p.val)[0]? = some 47 → (name16 d.val p.val)[1]? = some c → ¬(48 ≤ c ∧ c < 58) → s.entry = none ∧
      s.names = if c = 47 then some (bytes body.val) else names := by
    intro c a b no
    cases said with
    | own _ none_ table =>
      refine ⟨none_,?_⟩
      obtain ⟨front,ws,whole,blank,fronts,names_⟩ := table
      rw [nm] at whole
      rw [names_,data]
      rw [whole] at b
      rcases fronts with rfl | rfl | rfl | ⟨rest,rfl⟩
      · rw [ite_eq_right (by decide)]
        have : c ≠ 47 := by
          rintro rfl
          have := blank 47 (List.mem_of_getElem? (i := 0) (by simpa [ascii] using b))
          omega
        rw [ite_eq_right this]
      · obtain rfl : c = 47 := Option.some.inj (b.symm.trans rfl)
        rfl
      · obtain rfl : c = 83 := Option.some.inj (b.symm.trans rfl)
        rfl
      · obtain rfl : c = 60 := Option.some.inj (b.symm.trans rfl)
        rw [ite_eq_right (by intro e; have := congrArg (·[1]?) e; simp [ascii] at this),ite_eq_right (by decide)]
    | bsd n kind => rw [nm] at kind; rw [at_front kind (i := 0) (c := 35) (by omega) rfl] at a; cases a
    | long _ digit => obtain ⟨c',e,yes⟩ := digit; rw [nm,b] at e; cases e; exact absurd yes no
    | short kind => rw [nm,List.head?_eq_getElem?] at kind; exact absurd a kind
  rcases kinds with ⟨rfl,pre⟩ | ⟨_,b,told,rfl⟩
  · obtain ⟨a,b⟩ := none_ 47 (at_ pre rfl) (at_ pre rfl) (by omega)
    exact ⟨a,b,pre⟩
  cases b with
  | true =>
    show s.entry = none ∧ s.names = names
    rcases told.yes rfl with pre | pre | ⟨here,⟨bsd,n,raw,n_,le,read,index⟩ | ⟨x,mem,pre⟩⟩
    · exact none_ 32 (at_ pre rfl) (at_ pre rfl) (by omega)
    · exact none_ 83 (at_ pre rfl) (at_ pre rfl) (by omega)
    · have zero := at_front bsd (i := 0) (c := 35) (by omega) rfl
      cases said with
      | own kind _ => 
        obtain ⟨front,ws,whole,_,fronts⟩ := kind
        rw [nm] at whole
        rw [whole] at zero
        rcases fronts with rfl | rfl | rfl | ⟨rest,rfl⟩ <;> cases zero
      | bsd n' kind length le' same entry =>
        have : n' = n.val := by obtain ⟨_,_,_,_,_,_,v⟩ := length; rw [n_,v,nm]
        subst this
        obtain ⟨inside,raw_⟩ := body_ok read
        rw [cut _ _ (by omega),Nat.add_sub_cancel_left,← start_,← raw_] at entry
        have long : raw.val.length = n.val := by rw [raw_]; exact ArchiveFields.field_length inside
        refine ⟨?_,same⟩
        rw [entry,← long,(index_text _).mpr index,here]
        rfl
      | long kind => rw [nm,List.head?_eq_getElem?,zero] at kind; cases kind
      | short _ other => rw [nm] at other; exact absurd bsd other
    · have all : name16 d.val p.val = x := by
        refine (pre.eq_of_length ?_).symm
        rw [long]
        simp only [shortNames,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl <;> decide +kernel
      have zero : (name16 d.val p.val)[0]? = some 95 := by
        rw [all]
        simp only [shortNames,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl <;> rfl
      cases said with
      | own kind _ => 
        obtain ⟨front,ws,whole,_,fronts⟩ := kind
        rw [nm] at whole
        rw [whole] at zero
        rcases fronts with rfl | rfl | rfl | ⟨rest,rfl⟩ <;> cases zero
      | bsd n' kind => rw [nm] at kind; rw [at_front kind (i := 0) (c := 35) (by omega) rfl] at zero; cases zero
      | long kind => rw [nm,List.head?_eq_getElem?,zero] at kind; cases kind
      | short _ _ same title _ _ sure entry =>
        have : bsdIndex title = true := by
          rw [nm,all] at sure
          simp only [shortNames,List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl | rfl | rfl
          · exact sure _ (by simp) rfl
          · exact sure _ (by simp) rfl
          · exact sure _ (by simp) rfl
        refine ⟨?_,same⟩
        rw [entry,this,here]
        rfl
  | false =>
    show (∃ y, s.entry = some y ∧ s.names = names ∧ Held d.val p.val sz.val y ∧ _) ∨ Bad d (p,sz)
    obtain ⟨no1,no2,no3,no4⟩ := told.no rfl
    cases said with
    | own kind _ => exact .inr (own_bad fits (nm ▸ kind) no2)
    | bsd n kind length le same entry =>
      rw [nm] at kind length
      have n_ : n = value ((name16 d.val p.val).drop 3) := by obtain ⟨_,_,_,_,_,_,v⟩ := length; exact v
      by_cases index : p.val = 8 ∧ bsdIndex (CoreLink.text ((bytes d.val).extract (p.val+60) (p.val+60+n)) 0 n) = true
      · right
        intro names m run
        obtain ⟨here,index⟩ := index
        obtain ⟨r,o,r_,field_,rest⟩ := no3 here kind
        have some_ := (member_ok fits run).digits r o r_ kind field_
        cases o with
        | none => exact some_ rfl
        | some n' =>
          have n'_ := (decimal_ok field_).1
          rw [r_,← n_] at n'_
          subst n'_
          obtain ⟨o',body',rest⟩ := rest _ rfl
          cases o' with
          | none =>
            have := no_body body'
            omega
          | some raw =>
            obtain ⟨inside,raw_⟩ := body_ok body'
            refine rest raw rfl (by omega) ((index_text _).mp ?_)
            have long : raw.val.length = n'.val := by rw [raw_]; exact ArchiveFields.field_length inside
            rw [long,raw_,start_]
            rw [cut _ _ (by omega),Nat.add_sub_cancel_left] at index
            exact index
      · left
        rw [ite_eq_right (by simpa using index)] at entry
        refine ⟨_,entry,same,⟨rfl,by omega,.inl ⟨kind,by omega,?_,?_⟩⟩,fun e => by rw [at_front kind (i := 0) (c := 35) (by omega) rfl] at e; cases e⟩
        rotate_left
        · have := text_upto (field d.val (p.val+60) n)
          rw [ArchiveFields.field_length (by omega)] at this
          rw [← n_,← this]
          dsimp only
          unfold CoreLink.text
          rw [CoreLink.Archive.spelled,cut _ _ (by omega),Nat.add_sub_cancel_left,bytes_size,ArchiveFields.field_length (by omega),Nat.zero_add,Nat.min_self]
        dsimp only
        rw [← n_,cut _ _ (by omega),size_,show p.val+60+size-(p.val+60+n) = size-n by omega]
    | long kind _ some_ same title told_ entry =>
      left
      have far : p.val ≠ 8 := fun e => some_ (first e)
      rw [show (p.val == 8) = false by simpa using far] at entry
      refine ⟨_,entry,same,⟨rfl,by omega,.inr ⟨fun bsd => ?_,?_,fun no => absurd (by rwa [nm,List.head?_eq_getElem?] at kind) no⟩⟩,fun _ => ?_⟩
      rotate_left 2
      · obtain ⟨t,t_⟩ := Option.ne_none_iff_exists'.mp some_
        have := told_ t t_
        rw [nm] at this
        exact ⟨t,t_,this⟩
      · rw [nm,List.head?_eq_getElem?,at_front bsd (i := 0) (c := 35) (by omega) rfl] at kind; cases kind
      · dsimp only
        rw [cut _ _ (by omega),Nat.add_sub_cancel_left,size_]
    | short kind other same title spelt front _ entry =>
      left
      rw [nm] at other front spelt
      have plain : (p.val == 8 && bsdIndex title) = false := by
        by_cases here : p.val = 8
        · rcases front with front | front
          · obtain ⟨sh,mem⟩ := odd here front
            exact absurd (List.prefix_refl _) (no4 here other sh _ mem)
          · rw [front,Bool.and_false]
        · rw [show (p.val == 8) = false by simpa using here]; rfl
      rw [plain] at entry
      refine ⟨_,entry,same,⟨rfl,by omega,.inr ⟨other,?_,fun _ => spelt⟩⟩,fun e => absurd e (by rwa [nm,List.head?_eq_getElem?] at kind)⟩
      dsimp only
      rw [cut _ _ (by omega),Nat.add_sub_cancel_left,size_]

/-! ## The whole archive -/

theorem pushed {T : Type} {v w : alloc.vec.Vec T} {x : T} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← same h]; simp
  · exact (failed h).elim

/-- Where the headers of a regular archive are. -/
inductive Header (d : List Std.U8) : Nat → Prop
  | first : Header d 8
  | next {p size : Nat} : Header d p → Digits (nums (field d (p+48) 10)) size → Header d (p+60+size+size%2)

/-- The archive has at most one table of names. -/
def OneTable (d : List Std.U8) : Prop := ∀ p q, Header d p → Header d q → ascii "// " <+: name16 d p → ascii "// " <+: name16 d q → p = q

/-- An entry with its name, if that is in the table `t`. -/
def Named (d : List Std.U8) (names : Option ByteArray) (t : List Std.U8) (m : Std.Usize × Std.Usize) (e : CoreLink.Archive.Entry) : Prop :=
  Held d m.1.val m.2.val e ∧ (OneTable d → (name16 d m.1.val)[0]? = some 47 → names ≠ none ∧ longName (bytes t) (value ((name16 d m.1.val).drop 1)) = .ok e.name)

/-- What `walk` has found so far, and what the Lean linker finds from here on. -/
structure Halfway (d : List Std.U8) (found : List CoreLink.Archive.Entry) (members : List (Std.Usize × Std.Usize)) (long : List Std.U8) (p : Nat) : Prop where
  even : p % 2 = 0
  past : 8 ≤ p
  header : Header d p
  left : ∃ names out, steps false (bytes d) names p out = .ok found ∧ (p = 8 → names = none) ∧
    ((names = none ∨ names = some (bytes long) ∧ ∃ q < p, Header d q ∧ ascii "// " <+: name16 d q) ∧ List.Forall₂ (Named d names long) members out.reverse ∨
      ∃ (s : Slice Std.U8) (m : _), s.val = d ∧ m ∈ members ∧ Bad s m)

theorem walk_ok {d : Slice Std.U8} {short : Bool} {w} {found} (h : walk d false short = ok (.Ok w)) (lean : steps false (bytes d.val) none 8 [] = .ok found)
    (odd : Short8 (name16 d.val 8) → short = true ∧ name16 d.val 8 ∈ shortNames) :
    (∃ names, List.Forall₂ (Named d.val names w.long_names.val) w.members.val found.reverse) ∨ ∃ m ∈ w.members.val, Bad d m := by
  unfold walk at h
  peel h with l e1
  unfold walk_loop at h
  refine loop_ok (Inv := fun x => Halfway d.val found x.1.val x.2.2.1.val x.2.2.2.val) (left := fun x => d.val.length - x.2.2.2.val)
    (Post := fun z => ∀ w, z = .Ok w → ((∃ names, List.Forall₂ (Named d.val names w.long_names.val) w.members.val found.reverse) ∨ ∃ m ∈ w.members.val, Bad d m)) ?_ ?_ _ _ ?_ h w rfl
  · rintro ⟨members,indexes,long,p⟩ ⟨members',indexes',long',p'⟩ ⟨even,past,header,names,out,rest,first,sofar⟩ run
    dsimp only at even past header rest first sofar run ⊢
    unfold walk_loop.body at run
    rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run
    have lt : p.val < d.val.length := lt
    peel run with r e2
    cases r with
    | Err x => cases same run
    | Ok e =>
    try dsimp only at run
    unfold steps at rest
    rw [ite_eq_left (by simpa using lt)] at rest
    split at rest
    · cases rest
    rename_i s step_
    split at rest
    rotate_left
    · cases rest
    obtain ⟨next_,what⟩ := step_same e2 step_ even first (fun here => by rw [here]; exact odd)
    have more : s.next % 2 = 0 := by
      obtain ⟨_,_,size,_,_,after,_⟩ := CoreLink.Archive.step_says step_
      omega
    have header' : Header d.val s.next := by
      obtain ⟨_,_,size,number,_,after,_⟩ := CoreLink.Archive.step_says step_
      rw [slice_bytes] at number
      rw [after]; exact .next header number
    split at run
    · rename_i kind_
      rw [kind_] at what
      dsimp only at what
      peel run with v e3
      cases same run
      have v_ := pushed e3
      refine ⟨⟨by omega,by omega,by rw [next_]; exact header',_,_,by rw [next_]; exact rest,fun e => (by omega),?_⟩,by omega⟩
      rw [v_]
      rcases sofar with ⟨tie,sofar⟩ | ⟨t,m,t_,mem,bad⟩
      · rcases what with ⟨y,y_,held⟩ | bad
        · left
          obtain ⟨same_,held,told⟩ := held
          rw [y_,same_]
          refine ⟨tie.imp_right fun ⟨a,q,b,c⟩ => ⟨a,q,by omega,c⟩,?_⟩
          simp only [Option.toList_some,List.singleton_append,List.reverse_cons]
          refine List.rel_append sofar (.cons ⟨held,fun _ slash => ?_⟩ .nil)
          obtain ⟨t,t_,name_⟩ := told slash
          rcases tie with none_ | ⟨is,_⟩
          · rw [none_] at t_; cases t_
          · rw [is] at t_ ⊢
            cases t_
            exact ⟨by simp,name_⟩
        · exact .inr ⟨d,_,rfl,by simp,bad⟩
      · exact .inr ⟨t,m,t_,by simp [mem],bad⟩
    · rename_i kind_
      rw [kind_] at what
      dsimp only at what
      peel run with v e3
      cases same run
      obtain ⟨what,same_⟩ := what
      rw [what,same_] at rest
      exact ⟨⟨by omega,by omega,by rw [next_]; exact header',_,_,by rw [next_]; exact rest,fun e => (by omega),sofar.imp_left fun ⟨tie,all⟩ => ⟨tie.imp_right fun ⟨a,q,b,c⟩ => ⟨a,q,by omega,c⟩,all⟩⟩,by omega⟩
    · rename_i kind_
      rw [kind_] at what
      dsimp only at what
      cases same run
      obtain ⟨what,table,pre⟩ := what
      rw [what,table] at rest
      refine ⟨⟨by omega,by omega,by rw [next_]; exact header',_,_,by rw [next_]; exact rest,fun e => (by omega),?_⟩,by omega⟩
      -- No name was in a table before.
      refine sofar.imp_left fun ⟨tie,all⟩ => ⟨.inr ⟨rfl,p.val,by omega,header,pre⟩,all.imp fun m e ⟨held,told⟩ => ⟨held,fun one slash => absurd ?_ (told one slash).1⟩⟩
      rcases tie with none_ | ⟨_,q,before,head_,pre'⟩
      · exact none_
      · have := one _ _ head_ header pre' pre; omega
  · rintro ⟨members,indexes,long,p⟩ z ⟨even,past,_,names,out,rest,first,sofar⟩ run w rfl
    dsimp only at even past rest first sofar run
    unfold walk_loop.body at run
    rcases tested run with ⟨_,run⟩ | ⟨ge,run⟩
    · peel run with r e2
      cases r with
      | Err x => cases same run
      | Ok e =>
        try dsimp only at run
        split at run
        · peel run with v e3; cases same run
        · peel run with v e3; cases same run
        · cases same run
    have ge : ¬p.val < d.val.length := ge
    cases same run
    unfold steps at rest
    rw [ite_eq_right (by simpa using ge)] at rest
    cases rest
    rcases sofar with ⟨_,sofar⟩ | ⟨t,m,t_,mem,bad⟩
    · exact .inl ⟨names,sofar⟩
    · obtain rfl : t = d := Slice.ext _ _ t_
      exact .inr ⟨m,mem,bad⟩
  · have eight : (Slice.len bald_ar.ARCHIVE_MAGIC).val = 8 := by rw [magic]; rfl
    exact ⟨by dsimp only; rw [eight],by dsimp only; rw [eight],by dsimp only; rw [eight]; exact .first,none,[],by dsimp only; rw [eight]; exact lean,fun _ => rfl,.inl ⟨.inl rfl,.nil⟩⟩

/-- **Where a regular archive is read by both linkers, Bald has the Lean
linker's members, in the same order and with the same contents.** Bald must
take a name that starts as that of a BSD index for one, which all of its tools
but those of LLD do. -/
theorem members_ok {d : Slice Std.U8} {short : Bool} {w} {found} (h : walk d false short = ok (.Ok w)) (lean : CoreLink.Archive.read (bytes d.val) = .ok found)
    (regular : CoreLink.Archive.isThin (bytes d.val) = false) (odd : Short8 (name16 d.val 8) → short = true ∧ name16 d.val 8 ∈ shortNames)
    (all : ∀ m ∈ w.members.val, ∃ r, member d m w.long_names = ok (.Ok r)) :
    List.Forall₂ (fun m e => ∃ r, member d m w.long_names = ok (.Ok r) ∧ e.offset = m.1.val ∧ r.start.val+r.size.val ≤ d.val.length ∧ e.data = some (bytes (field d.val r.start.val r.size.val)) ∧
      ((name16 d.val m.1.val).take 3 = ascii "#1/" → e.name.toList.map Char.toNat = nums r.name.val) ∧
      ((name16 d.val m.1.val).take 3 ≠ ascii "#1/" → (name16 d.val m.1.val)[0]? ≠ some 47 → 47 ∉ e.name.toList.map Char.toNat → (∀ c ∈ name16 d.val m.1.val, c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13) →
        e.name.toList.map Char.toNat = nums r.name.val) ∧
      (OneTable d.val → (name16 d.val m.1.val)[0]? = some 47 → ∀ pre post, (nums w.long_names.val).drop (value ((name16 d.val m.1.val).drop 1)) = pre ++ 47 :: 10 :: post → (∀ c ∈ pre, c ≠ 10 ∧ c ≠ 0) →
        e.name.toList.map Char.toNat = pre ∧ nums r.name.val = pre)) w.members.val found := by
  unfold CoreLink.Archive.read at lean
  obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨es,lean,shape⟩ := CoreLink.bind_ok.mp lean
  cases shape
  rw [regular] at lean
  obtain ⟨xs,read,shape⟩ := CoreLink.bind_ok.mp lean
  obtain rfl : xs = es := List.reverse_injective (by injection shape)

  rcases walk_ok h read odd with ⟨names,same_⟩ | ⟨m,mem,bad⟩
  rotate_left
  · obtain ⟨r,run⟩ := all m mem
    exact absurd run (bad _ _)
  have := List.forall₂_iff_get.mp same_
  refine List.forall₂_iff_get.mpr ⟨this.1,fun i a b => ?_⟩
  obtain ⟨held,told⟩ := this.2 i a b
  obtain ⟨r,run⟩ := all _ (List.get_mem _ ⟨i,a⟩)
  have inside := held.inside
  have fact := member_ok (by omega) run
  have named : OneTable d.val → (name16 d.val (w.members.val.get ⟨i,a⟩).1.val)[0]? = some 47 → ∀ pre post, (nums w.long_names.val).drop (value ((name16 d.val (w.members.val.get ⟨i,a⟩).1.val).drop 1)) = pre ++ 47 :: 10 :: post →
      (∀ c ∈ pre, c ≠ 10 ∧ c ≠ 0) → (xs.reverse.get ⟨i,b⟩).name.toList.map Char.toNat = pre ∧ nums r.name.val = pre := by
    intro one slash pre post shape plain
    obtain ⟨_,line⟩ := told one slash
    exact ⟨CoreLink.Archive.long_told line (by rw [codes_bytes]; exact shape) plain,fact.long slash pre post shape fun m => (plain 10 m).1 rfl⟩
  refine ⟨r,run,held.place,?_⟩
  rcases held.contents with ⟨bsd,le,data,name_⟩ | ⟨other,data,spelt⟩ <;> rcases fact.contents with ⟨bsd',start,size,name'⟩ | ⟨other',start,size,name'⟩
  · refine ⟨by omega,by rw [data,start,size],fun _ => ?_,fun e => absurd bsd e,named⟩
    rw [name_,name' le]
  · exact absurd bsd other'
  · exact absurd bsd' other
  · exact ⟨by omega,by rw [data,start,size],fun e => absurd e other,fun _ a b c => (name' a _ (spelt a) b c).symm,named⟩

#print axioms short_ok
#print axioms member_ok
#print axioms members_ok
end ArchiveMembers
