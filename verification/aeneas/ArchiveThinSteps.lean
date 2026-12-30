import ArchiveSteps
import Batteries.Data.String.Lemmas

/-! What a header of a thin archive says to the Lean linker, in numbers of bytes. -/
namespace CoreLink.Archive

/-! ## Splitting at a colon -/
section
open String
theorem split_aux (c : Char) (l m r : List Char) (acc : List String) :
    splitOnAux (ofList (l++m++r)) (ofList [c]) ⟨utf8Len l⟩ ⟨utf8Len l+utf8Len m⟩ 0 acc = acc.reverse ++ (List.splitOnPPrepend (· == c) r m.reverse).map ofList := by
  induction r generalizing l m acc with
  | nil =>
    have cut := extract_of_valid l m []
    rw [splitOnAux]
    have e : Pos.Raw.atEnd (ofList (l++m++[])) ⟨utf8Len l+utf8Len m⟩ = true := by simp only [atEnd_iff,rawEndPos_ofList,utf8Len_append,Pos.Raw.mk_le_mk,utf8Len_nil]; omega
    rw [ite_eq_left e]
    dsimp only
    rw [cut,List.splitOnPPrepend_nil,List.reverse_reverse,List.reverse_cons]; rfl
  | cons d r ih =>
    have cut := extract_of_valid l m (d::r)
    have get := get_of_valid (l++m) (d::r)
    have next := next_of_valid (l++m) d r
    have get0 : Pos.Raw.get (ofList [c]) 0 = c := get_of_valid [] [c]
    have next0 : Pos.Raw.next (ofList [c]) 0 = ⟨c.utf8Size⟩ := by simpa using next_of_valid [] c []
    have pos := Char.utf8Size_pos d
    rw [utf8Len_append] at get next
    rw [splitOnAux]
    have e : ¬Pos.Raw.atEnd (ofList (l++m++d::r)) ⟨utf8Len l+utf8Len m⟩ = true := by
      simp only [atEnd_iff,rawEndPos_ofList,utf8Len_append,Pos.Raw.mk_le_mk,utf8Len_cons]; omega
    have last : Pos.Raw.atEnd (ofList [c]) ⟨c.utf8Size⟩ = true := by simp only [atEnd_iff,rawEndPos_ofList,Pos.Raw.mk_le_mk,utf8Len_cons,utf8Len_nil]; omega
    rw [ite_eq_right e,get,get0]
    simp only [List.headD_cons]
    by_cases h : d = c
    · subst h
      simp only [beq_self_eq_true,ite_true]
      rw [List.splitOnPPrepend_cons_pos (by simp),List.reverse_reverse]
      simp only [next0,last,ite_true]
      rw [next]
      have back : (⟨utf8Len l+utf8Len m+d.utf8Size⟩ : Pos.Raw).unoffsetBy ⟨d.utf8Size⟩ = ⟨utf8Len l+utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy]
      rw [back,cut]
      have := ih (l++m++[d]) [] (ofList m::acc)
      simp only [List.append_assoc,List.cons_append,List.nil_append,utf8Len_append,utf8Len_cons,utf8Len_nil,Nat.add_zero,Nat.zero_add,List.reverse_nil,List.append_nil,List.reverse_cons,← Nat.add_assoc] at this ⊢
      rw [this]
      simp
    · simp only [beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false]
      rw [List.splitOnPPrepend_cons_neg (by simpa using h)]
      have back : (⟨utf8Len l+utf8Len m⟩ : Pos.Raw).unoffsetBy 0 = ⟨utf8Len l+utf8Len m⟩ := by simp [Pos.Raw.unoffsetBy]
      rw [back,next]
      have := ih l (m++[d]) acc
      simp only [List.append_assoc,List.cons_append,List.nil_append,utf8Len_append,utf8Len_cons,utf8Len_nil,Nat.zero_add,List.reverse_append,List.reverse_cons,List.reverse_nil,← Nat.add_assoc] at this ⊢
      exact this
end

/-- The parts of a text between its colons. -/
theorem split_ok (s : String) : s.splitOn ":" = (List.splitOnP (· == ':') s.toList).map String.ofList := by
  have := split_aux ':' [] [] s.toList []
  unfold String.splitOn
  rw [ite_eq_right (by decide)]
  simpa using this

theorem one_part {p : Char → Bool} {l u : List Char} (h : List.splitOnP p l = [u]) : (∀ x ∈ l, p x = false) ∧ u = l := by
  have none_ : ∀ x ∈ l, p x = false := by
    intro x m
    cases e : p x with
    | false => rfl
    | true =>
      obtain ⟨s,t,rfl⟩ := List.append_of_mem m
      rw [List.splitOnP_append_cons s t e] at h
      have a := List.length_pos_iff.mpr (List.splitOnP_ne_nil p s)
      have b := List.length_pos_iff.mpr (List.splitOnP_ne_nil p t)
      have := congrArg List.length h
      simp only [List.length_append,List.length_singleton] at this
      omega
  rw [List.splitOnP_eq_singleton none_] at h
  exact ⟨none_,(List.cons.inj h).1.symm⟩

theorem two_parts {l u v : List Char} (h : List.splitOnP (· == ':') l = [u,v]) : l = u ++ ':'::v ∧ ':' ∉ u ∧ ':' ∉ v := by
  by_cases m : ':' ∈ l
  · obtain ⟨s,t,rfl⟩ := List.append_of_mem m
    rw [List.splitOnP_append_cons s t (by simp)] at h
    have a := List.length_pos_iff.mpr (List.splitOnP_ne_nil (· == ':') s)
    have b := List.length_pos_iff.mpr (List.splitOnP_ne_nil (· == ':') t)
    obtain ⟨x,x_⟩ := List.length_eq_one_iff.mp (by have := congrArg List.length h; simp only [List.length_append,List.length_cons,List.length_nil] at this; omega : (List.splitOnP (· == ':') s).length = 1)
    rw [x_] at h
    obtain ⟨rfl,y_⟩ := List.cons.inj h
    obtain ⟨n1,rfl⟩ := one_part x_
    obtain ⟨n2,rfl⟩ := one_part y_
    exact ⟨rfl,fun m => by simpa using n1 _ m,fun m => by simpa using n2 _ m⟩
  · rw [List.splitOnP_eq_singleton (fun x h => beq_eq_false_iff_ne.mpr (by rintro rfl; exact m h))] at h
    cases h

/-! ## Headers -/

/-- What a position after the slash in a header says of the archive that the member comes from. -/
def Inner (field : List Nat) (inner : Option Nat) : Prop :=
  (58 ∉ field → inner = none) ∧ ∀ ds at_, field = 47 :: ds ++ 58 :: at_ → (∀ c ∈ ds, 48 ≤ c ∧ c < 58) → 58 ∉ at_ → Digits at_ (value at_) ∧ inner = some (value at_)

/-- What the header at `p` of a thin archive says. -/
inductive Thin (b : ByteArray) (names : Option ByteArray) (p size : Nat) (s : Step) : Prop
  | own (room : p+60+size ≤ b.size) (after : s.next = p+60+size+size%2) (none_ : s.entry = none) (table : ∃ front ws, slice b p 16 = front ++ ws ∧ Blank ws ∧
      (front = ascii "/" ∨ front = ascii "//" ∨ front = ascii "/SYM64/" ∨ ∃ rest, front = ascii "/<" ++ rest) ∧ s.names = if front = ascii "//" then some (b.extract (p+60) (p+60+size)) else names)
  /-- A position in the table of long names. -/
  | long (after : s.next = p+60) (kind : (slice b p 16)[0]? = some 47) (digit : ∃ c, (slice b p 16)[1]? = some c ∧ 48 ≤ c ∧ c < 58) (same : s.names = names)
      (name : String) (told : ∃ t, names = some t ∧ longName t (value ((slice b p 16).drop 1)) = .ok name) (inner : Option Nat) (origin : Inner (slice b p 16) inner) (entry : s.entry = some ⟨name,p,none,inner⟩)
  | short (after : s.next = p+60) (kind : (slice b p 16)[0]? ≠ some 47) (other : (slice b p 16).take 3 ≠ ascii "#1/") (same : s.names = names) (name : String) (entry : s.entry = some ⟨name,p,none,none⟩)

theorem long_short {names : Option ByteArray} {raw name : String} {l : List Char} (h : shortName names raw = .ok name) (slash : raw.toList = '/'::l) :
    ∃ t, names = some t ∧ longName t (value (l.map Char.toNat)) = .ok name ∧ ∃ c rest, l = c::rest ∧ c.isDigit = true := by
  unfold shortName at h
  cases e : raw.dropPrefix? "/" with
  | none =>
    rw [String.dropPrefix?_eq_dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,← String.startsWith_eq_startsWith_toSlice] at e
    have : raw.startsWith "/" = true := String.startsWith_string_iff.mpr ⟨l,by rw [slash]; rfl⟩
    rw [this] at e; cases e
  | some r =>
    rw [e] at h
    dsimp only at h
    split at h
    · rename_i table
      obtain ⟨at_,number,found⟩ := bind_ok.mp h
      obtain ⟨ds,rest,text,some_,digits,_⟩ := decimal_digits number
      have split_ := String.eq_append_of_dropPrefix?_string_eq_some e
      have l_ : l = r.copy.toList := by
        rw [split_,String.toList_append] at slash
        exact (List.cons.inj slash).2.symm
      refine ⟨table,rfl,?_,?_⟩
      · have : value (l.map Char.toNat) = at_ := by
          obtain ⟨_,_,_,_,_,_,v⟩ := digits_of number
          rw [v,l_]
          rcases slash_end r.toString with e' | e'
          · rw [show r.copy.toList = _ from e']
          · rw [show r.copy.toList = _ from e',List.map_append,value_more]
            intro c h; cases h; decide
        rw [this]; exact found
      · cases ds with
        | nil => exact absurd rfl some_
        | cons c ds =>
          rw [l_]
          rcases slash_end r.toString with e' | e' <;> rw [text] at e' <;> rw [show r.copy.toList = _ from e'] <;> exact ⟨_,_,rfl,digits c List.mem_cons_self⟩
    · cases h

theorem thin_says {b : ByteArray} {names : Option ByteArray} {p : Nat} {s : Step} (ok : step true b names p = .ok s) :
    p+60 ≤ b.size ∧ CoreLink.field b (p+58) 2 = .ok 0x0a60 ∧ ∃ size, Digits (slice b (p+48) 10) size ∧ Thin b names p size s := by
  unfold step at ok
  obtain ⟨d,read,ok⟩ := bind_ok.mp ok
  obtain ⟨m,mark,ok⟩ := bind_ok.mp ok
  obtain ⟨_,test,ok⟩ := bind_ok.mp ok
  obtain ⟨e,read',ok⟩ := bind_ok.mp ok
  obtain ⟨size,number,ok⟩ := bind_ok.mp ok
  have fits : p+60 ≤ b.size := by
    have mark := mark
    unfold CoreLink.field at mark
    split at mark
    · omega
    · cases mark
  have m_ : m = 0x0a60 := by simpa using require_ok.mp test
  rw [m_] at mark
  have codes : (spell d).toList.map Char.toNat = slice b p 16 := by rw [spelled,(slice_ok read).2]; rfl
  have number := digits_of number
  have number : Digits (slice b (p+48) 10) size := by rw [spelled,(slice_ok read').2] at number; exact number
  dsimp only at ok ⊢
  obtain ⟨ws,whole,spaces⟩ := trimmed (spell d)
  generalize raw_ : (spell d).trimAsciiEnd.toString = raw at ok whole
  rw [whole,List.map_append] at codes
  have blank : Blank (ws.map Char.toNat) := by
    intro c m; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m; exact space_code (spaces d hd)
  refine ⟨fits,mark,size,number,?_⟩
  split at ok
  · rename_i own_
    obtain ⟨_,cut,ok⟩ := bind_ok.mp ok
    obtain ⟨room,rfl⟩ := slice_ok cut
    cases ok
    refine .own room rfl rfl ⟨_,_,codes.symm,blank,fronts_of own_,?_⟩
    have same_ : (raw == "//") = decide (raw.toList.map Char.toNat = ascii "//") := by
      rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
      exact ⟨fun e => by rw [e]; rfl,fun e => ascii_inj e⟩
    simp only [same_,decide_eq_true_eq]
  split at ok
  · obtain ⟨_,no,_⟩ := bind_ok.mp ok
    cases require_ok.mp no
  rename_i no
  simp only [ite_true] at ok
  obtain ⟨⟨raw',inner⟩,split_,ok⟩ := bind_ok.mp ok
  obtain ⟨name,named,ok⟩ := bind_ok.mp ok
  cases ok
  have bsd := not_bsd codes blank (Option.eq_none_iff_forall_ne_some.mpr no)
  have parts_ := split_ok raw
  have blank58 : 58 ∉ ws.map Char.toNat := fun m => by have := blank 58 m; omega
  have colon_iff : ∀ l : List Char, 58 ∈ l.map Char.toNat ↔ ':' ∈ l := by
    intro l
    refine ⟨fun m => ?_,fun m => List.mem_map.mpr ⟨':',m,rfl⟩⟩
    obtain ⟨c,m,e⟩ := List.mem_map.mp m
    rwa [Char.toNat_inj.mp (show c.toNat = ':'.toNat from e)] at m
  dsimp only at named ⊢
  -- Without a colon, or with more than one, the name is whole.
  have whole_name : shortName names raw = .ok name → inner = none → (∀ l r, raw.toList = '/'::l ++ ':'::r → ':' ∉ l → ':' ∉ r → False) → Thin b names p size ⟨some ⟨name,p,none,inner⟩,names,p+60⟩ := by
    rintro named rfl odd
    cases r : raw.toList with
    | nil =>
      refine .short rfl (fun eq => ?_) bsd rfl name rfl
      rw [← codes,r] at eq
      have := blank 47 (List.mem_of_getElem? eq)
      omega
    | cons c l =>
      by_cases slash : c = '/'
      · subst slash
        obtain ⟨t,t_,long,c,rest,l_,digit⟩ := long_short named r
        have field_ : slice b p 16 = 47 :: (l.map Char.toNat ++ ws.map Char.toNat) := by rw [← codes,r]; rfl
        refine .long rfl (by rw [field_]; rfl) ⟨c.toNat,by rw [field_,l_]; rfl,digit_code.mp digit⟩ rfl name ⟨t,t_,?_⟩ none ⟨fun _ => rfl,fun ds at_ shape digits none_ => ?_⟩ rfl
        · rw [field_]
          simp only [List.drop_succ_cons,List.drop_zero]
          rw [value_more]
          · exact long
          · intro c h
            have := blank c (List.mem_of_head? h)
            omega
        · exfalso
          rw [field_] at shape
          have shape := (List.cons.inj shape).2
          -- The colon is not in the blanks.
          obtain ⟨u,v,l_,u_,v_⟩ : ∃ u v, l = u ++ ':'::v ∧ u.map Char.toNat = ds ∧ v.map Char.toNat ++ ws.map Char.toNat = at_ := by
            rcases List.append_eq_append_iff.mp shape with ⟨a,ds_,ws_⟩ | ⟨a,l_,at'⟩
            · exact absurd (by rw [ws_]; simp) blank58
            · cases a with
              | nil => exact absurd (by rw [← show 58 :: at_ = ws.map Char.toNat from at']; simp) blank58
              | cons x a =>
                obtain ⟨u,v,rfl,u_,v_⟩ := List.map_eq_append_iff.mp l_
                obtain ⟨y,v,rfl,y_,v_⟩ := List.map_eq_cons_iff.mp v_
                have at' := List.cons.inj at'
                refine ⟨u,v,?_,u_,?_⟩
                · rw [Char.toNat_inj.mp (show y.toNat = ':'.toNat from y_.trans at'.1.symm)]
                · rw [v_]; exact at'.2.symm
          refine odd u v (by rw [r,l_]; rfl) ?_ ?_
          · intro m
            have := digits 58 (by rw [← u_]; exact (colon_iff _).mpr m)
            omega
          · intro m
            exact none_ (by rw [← v_]; exact List.mem_append_left _ ((colon_iff _).mpr m))
      · refine .short rfl (fun eq => ?_) bsd rfl name rfl
        rw [← codes,r] at eq
        exact slash (Char.toNat_inj.mp (show c.toNat = '/'.toNat from Option.some.inj eq))
  unfold innerName at split_
  split at split_
  · rename_i first at_ two
    rw [parts_] at two
    -- Two parts have one colon between them.
    obtain ⟨u,v,parts,rfl,rfl⟩ : ∃ u v, List.splitOnP (· == ':') raw.toList = [u,v] ∧ String.ofList u = first ∧ String.ofList v = at_ := by
      obtain ⟨u,more,e,u_,more_⟩ := List.map_eq_cons_iff.mp two
      obtain ⟨v,last,rfl,v_,last_⟩ := List.map_eq_cons_iff.mp more_
      obtain rfl := List.map_eq_nil_iff.mp last_
      exact ⟨u,v,e,u_,v_⟩
    obtain ⟨raw_two,none_u,none_v⟩ := two_parts parts
    split at split_
    · rename_i begins
      obtain ⟨n,number',split_⟩ := bind_ok.mp split_
      cases split_
      obtain ⟨l,l_⟩ := String.startsWith_string_iff.mp begins
      have u_ : u = '/'::l := by rw [show (String.ofList u).toList = u from String.toList_ofList] at l_; exact l_.symm
      subst u_
      obtain ⟨t,t_,long,c,rest,l_,digit⟩ := long_short named String.toList_ofList
      have field_ : slice b p 16 = 47 :: (l.map Char.toNat ++ 58 :: (v.map Char.toNat ++ ws.map Char.toNat)) := by rw [← codes,raw_two]; simp
      refine .long rfl (by rw [field_]; rfl) ⟨c.toNat,by rw [field_,l_]; rfl,digit_code.mp digit⟩ rfl name ⟨t,t_,?_⟩ _ ⟨fun no => absurd (by rw [field_]; simp) no,fun ds at' shape digits none_ => ?_⟩ rfl
      · rw [field_]
        simp only [List.drop_succ_cons,List.drop_zero]
        rw [value_more]
        · exact long
        · intro c h; cases h; decide
      · rw [field_] at shape
        have shape := (List.cons.inj shape).2
        have none_l : 58 ∉ l.map Char.toNat := fun m => none_u (List.mem_cons_of_mem _ ((colon_iff _).mp m))
        have none_ds : 58 ∉ ds := fun m => by have := digits 58 m; omega
        have after : v.map Char.toNat ++ ws.map Char.toNat = at' := by
          rcases List.append_eq_append_iff.mp shape with ⟨a,a_,b_⟩ | ⟨a,a_,b_⟩
          · cases a with
            | nil => exact (List.cons.inj b_).2
            | cons x a => exact absurd (by rw [a_,(List.cons.inj b_).1]; simp) none_ds
          · cases a with
            | nil => exact (List.cons.inj b_).2.symm
            | cons x a => exact absurd (by rw [a_,(List.cons.inj b_).1]; simp) none_l
        obtain ⟨ds,ws',a,b_,c,d_,e_⟩ := digits_of number'
        rw [String.toList_ofList] at a e_
        have shape : at' = ds ++ (ws' ++ ws.map Char.toNat) := by rw [← after,a,List.append_assoc]
        have blanks : Blank (ws' ++ ws.map Char.toNat) := fun x m => (List.mem_append.mp m).elim (d_ x) (blank x)
        have v : n = value at' := by rw [shape,value_digits c blanks,← value_digits c d_,← a]; exact e_
        exact ⟨⟨_,_,shape,b_,c,blanks,rfl⟩,by rw [v]⟩
    · rename_i begins
      cases split_
      refine whole_name named rfl fun l r shape _ _ => begins ?_
      cases u with
      | nil => rw [raw_two] at shape; cases shape
      | cons c u =>
        rw [raw_two] at shape
        obtain rfl := (List.cons.inj shape).1
        exact String.startsWith_string_iff.mpr ⟨u,by rw [show (String.ofList ('/'::u)).toList = '/'::u from String.toList_ofList]; rfl⟩
  · rename_i no_two
    cases split_
    refine whole_name named rfl fun l r shape a b => no_two (String.ofList ('/'::l)) (String.ofList r) ?_
    rw [parts_,shape,List.splitOnP_append_cons_of_forall_mem (fun x h => ?_) ':' (by simp),List.splitOnP_eq_singleton (fun x h => ?_)]
    · rfl
    · exact beq_eq_false_iff_ne.mpr fun e => b (e ▸ h)
    · refine beq_eq_false_iff_ne.mpr fun e => ?_
      rcases List.mem_cons.mp h with h | h
      · rw [h] at e; cases e
      · exact a (e ▸ h)

end CoreLink.Archive
