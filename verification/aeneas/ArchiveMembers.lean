import ArchiveEntry

/-! **Bald finds the members of an archive that the Lean linker finds,** with the same contents. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_archive_walk
open Stub (field)
open CoreLink.Archive (value Blank Digits ascii Says Own Short8 step steps bsdIndex)
open ArchiveFields ArchiveEntry
namespace ArchiveMembers
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The 16 bytes for a name. -/
abbrev name16 (d : List Std.U8) (p : Nat) : List Nat := nums (field d p 16)

/-- What Bald says about the member at `p` with `size` in its header. -/
structure Read (d : List Std.U8) (p size : Nat) (m : Member) : Prop where
  contents : ((name16 d p).take 3 = ascii "#1/" ∧ m.start.val = p+60+value ((name16 d p).drop 3) ∧ m.size.val = size-value ((name16 d p).drop 3) ∧
      (value ((name16 d p).drop 3) ≤ size → m.name.val = upto (field d (p+60) (value ((name16 d p).drop 3))))) ∨
    ((name16 d p).take 3 ≠ ascii "#1/" ∧ m.start.val = p+60 ∧ m.size.val = size)
  slash : (name16 d p)[0]? = some 47 → ∃ c, (name16 d p)[1]? = some c ∧ 48 ≤ c ∧ c < 58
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

theorem member_ok {d : Slice Std.U8} {p size : Std.Usize} {l m} (_fits : p.val+60 ≤ d.val.length) (h : member d (p,size) l = ok (.Ok m)) : Read d.val p.val size.val m := by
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
    exact ⟨.inr ⟨none_,q_,rfl⟩,by rw [← f_]; exact slash_ok e7,fun _ _ _ e => absurd e none_⟩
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
    refine ⟨.inl ⟨bsd,by rw [q2_,q_,n_],by rw [i2_,n_],fun le => ?_⟩,?_,fun r o a _ b => ?_⟩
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
    · have : r = r2 := Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) (a.trans r2_n.symm))
      subst this
      rw [e7] at b
      cases same b
      simp

/-- An entry of the Lean linker is for the member at `p` with `size` in its header. -/
structure Held (d : List Std.U8) (p size : Nat) (e : CoreLink.Archive.Entry) : Prop where
  place : e.offset = p
  inside : p+60+size ≤ d.length
  contents : ((name16 d p).take 3 = ascii "#1/" ∧ value ((name16 d p).drop 3) ≤ size ∧ e.data = some (bytes (field d (p+60+value ((name16 d p).drop 3)) (size-value ((name16 d p).drop 3))))) ∨
    ((name16 d p).take 3 ≠ ascii "#1/" ∧ e.data = some (bytes (field d (p+60) size)))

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

theorem step_same {d : Slice Std.U8} {p : Std.Usize} {short : Bool} {e : bald_archive_walk.Entry} {s : CoreLink.Archive.Step} {names} (h : bald_archive_walk.entry d p false short = ok (.Ok e))
    (lean : step false (bytes d.val) names p.val = .ok s) (even : p.val % 2 = 0) (first : p.val = 8 → names = none)
    (odd : p.val = 8 → Short8 (name16 d.val p.val) → short = true ∧ name16 d.val p.val ∈ shortNames) :
    e.next.val = s.next ∧ match e.kind with
      | .Member => (∃ y, s.entry = some y ∧ Held d.val p.val e.size.val y) ∨ Bad d (p,e.size)
      | _ => s.entry = none := by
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
  -- After a slash that doesn't start a position, there is never a member.
  have none_ : ∀ c, (name16 d.val p.val)[0]? = some 47 → (name16 d.val p.val)[1]? = some c → ¬(48 ≤ c ∧ c < 58) → s.entry = none := by
    intro c a b no
    cases said with
    | own _ none_ => exact none_
    | bsd n kind => rw [nm] at kind; rw [at_front kind (i := 0) (c := 35) (by omega) rfl] at a; cases a
    | long _ digit => obtain ⟨c',e,yes⟩ := digit; rw [nm,b] at e; cases e; exact absurd yes no
    | short kind => rw [nm,List.head?_eq_getElem?] at kind; exact absurd a kind
  rcases kinds with ⟨rfl,pre⟩ | ⟨_,b,told,rfl⟩
  · exact none_ 47 (at_ pre rfl) (at_ pre rfl) (by omega)
  cases b with
  | true =>
    show s.entry = none
    rcases told.yes rfl with pre | pre | ⟨here,⟨bsd,n,raw,n_,le,read,index⟩ | ⟨x,mem,pre⟩⟩
    · exact none_ 32 (at_ pre rfl) (at_ pre rfl) (by omega)
    · exact none_ 83 (at_ pre rfl) (at_ pre rfl) (by omega)
    · have zero := at_front bsd (i := 0) (c := 35) (by omega) rfl
      cases said with
      | own _ none_ => exact none_
      | bsd n' kind length le' same entry =>
        have : n' = n.val := by obtain ⟨_,_,_,_,_,_,v⟩ := length; rw [n_,v,nm]
        subst this
        obtain ⟨inside,raw_⟩ := body_ok read
        rw [cut _ _ (by omega),Nat.add_sub_cancel_left,← start_,← raw_] at entry
        have long : raw.val.length = n.val := by rw [raw_]; exact ArchiveFields.field_length inside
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
      | own _ none_ => exact none_
      | bsd n' kind => rw [nm] at kind; rw [at_front kind (i := 0) (c := 35) (by omega) rfl] at zero; cases zero
      | long kind => rw [nm,List.head?_eq_getElem?,zero] at kind; cases kind
      | short _ _ _ title _ sure entry =>
        have : bsdIndex title = true := by
          rw [nm,all] at sure
          simp only [shortNames,List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl | rfl | rfl
          · exact sure _ (by simp) rfl
          · exact sure _ (by simp) rfl
          · exact sure _ (by simp) rfl
        rw [entry,this,here]
        rfl
  | false =>
    show (∃ y, s.entry = some y ∧ Held d.val p.val sz.val y) ∨ Bad d (p,sz)
    obtain ⟨no1,no2,no3,no4⟩ := told.no rfl
    cases said with
    | own kind _ =>
      right
      intro names m run
      have read := (member_ok fits run).slash
      obtain ⟨front,ws,whole,blank,fronts⟩ := kind
      rw [nm] at whole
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
    | bsd n kind length le _ entry =>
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
        refine ⟨_,entry,⟨rfl,by omega,.inl ⟨kind,by omega,?_⟩⟩⟩
        dsimp only
        rw [← n_,cut _ _ (by omega),size_,show p.val+60+size-(p.val+60+n) = size-n by omega]
    | long kind _ some_ _ title entry =>
      left
      have far : p.val ≠ 8 := fun e => some_ (first e)
      rw [show (p.val == 8) = false by simpa using far] at entry
      refine ⟨_,entry,⟨rfl,by omega,.inr ⟨fun bsd => ?_,?_⟩⟩⟩
      · rw [nm,List.head?_eq_getElem?,at_front bsd (i := 0) (c := 35) (by omega) rfl] at kind; cases kind
      · dsimp only
        rw [cut _ _ (by omega),Nat.add_sub_cancel_left,size_]
    | short _ other _ title front _ entry =>
      left
      rw [nm] at other front
      have plain : (p.val == 8 && bsdIndex title) = false := by
        by_cases here : p.val = 8
        · rcases front with front | front
          · obtain ⟨sh,mem⟩ := odd here front
            exact absurd (List.prefix_refl _) (no4 here other sh _ mem)
          · rw [front,Bool.and_false]
        · rw [show (p.val == 8) = false by simpa using here]; rfl
      rw [plain] at entry
      refine ⟨_,entry,⟨rfl,by omega,.inr ⟨other,?_⟩⟩⟩
      dsimp only
      rw [cut _ _ (by omega),Nat.add_sub_cancel_left,size_]

end ArchiveMembers
