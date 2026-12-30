import ShortArchiveProofs

/-! Which headers of an archive the Lean linker takes for tables of the archive itself. -/
namespace Short
open CoreLink (bind_ok)

/-- A name field without the spaces after it. -/
def unpadded (field : Name) : Name := (field.reverse.dropWhile (· == 32)).reverse

private theorem unpadded_blank (l ws : Name) (blank : ∀ c ∈ ws, c = 32) (last : ∀ c, l.getLast? = some c → c ≠ 32) : unpadded (l ++ ws) = l := by
  unfold unpadded
  rw [List.reverse_append,List.dropWhile_append_of_pos (by intro c hc; simpa using blank c (List.mem_reverse.mp hc))]
  cases h : l.reverse with
  | nil => rw [List.reverse_eq_nil_iff.mp h]; rfl
  | cons c r =>
    have : c ≠ 32 := last c (by rw [List.getLast?_eq_head?_reverse,h]; rfl)
    rw [List.dropWhile_cons_of_neg (by simpa using this),← h,List.reverse_reverse]

/-- A name that is left after trimming doesn't end in a space. -/
private theorem trimmed_last (s : String) (c : Char) (h : s.trimAsciiEnd.toString.toList.getLast? = some c) : c.isWhitespace = false := by
  have := String.Slice.endsWith_dropEndWhile (pat := Char.isWhitespace) (s := s.toSlice)
  rw [String.Slice.endsWith_bool_eq_getLast?] at this
  change (s.toSlice.dropEndWhile Char.isWhitespace).copy.toList.getLast? = some c at h
  rw [h] at this
  exact this

/-- **A header is of a table exactly if its name is one of three.** -/
theorem table_exact {b : ByteArray} {names : Option ByteArray} {p : Nat} {s : CoreLink.Archive.Step} (ok : CoreLink.Archive.step false b names p = .ok s)
    (first : p = 8 → names = none) (gnu : Gnu (slice b p 16) = true) :
    s.entry.bind (·.data) = none ↔ unpadded (slice b p 16) ∈ [ascii "/",ascii "//",ascii "/SYM64/"] := by
  have same := (step_same ok first gnu).2.2
  unfold CoreLink.Archive.step at ok
  obtain ⟨d,read,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨size,_,ok⟩ := bind_ok.mp ok
  obtain ⟨codes,_⟩ := spelled_codes read
  obtain ⟨ws,whole,spaces⟩ := trimmed (CoreLink.spell d)
  have last := trimmed_last (CoreLink.spell d)
  dsimp only at ok
  generalize (CoreLink.spell d).trimAsciiEnd.toString = raw at ok whole last
  rw [whole,List.map_append] at codes
  have wide : (raw.toList.map Char.toNat ++ ws.map Char.toNat).length = 16 := by rw [codes]; simp [slice]
  rw [← codes] at gnu same ⊢
  unfold Gnu at gnu
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at gnu
  obtain ⟨high,bsd,odd,index⟩ := gnu
  have blank : ∀ c ∈ ws, c.toNat = 32 := by
    intro c hc
    have := List.all_eq_true.mp high c.toNat (List.mem_append_right _ (List.mem_map_of_mem hc))
    have := space_code (spaces c hc)
    simp only [decide_eq_true_eq] at *
    omega
  rw [unpadded_blank _ _ (by intro c hc; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc; exact blank x hx) (by
    intro c hc e
    rw [List.getLast?_map] at hc
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hc
    have := last x hx
    rw [show x = ' ' from Char.toNat_inj.mp e] at this
    cases this)]
  have known (t : String) : raw.toList.map Char.toNat = ascii t ↔ raw = t := by
    unfold ascii
    rw [List.map_inj_right fun _ _ => Char.toNat_inj.mp,String.toList_inj]
  simp only [List.mem_cons,List.not_mem_nil,or_false,known]
  rw [same]
  clear same read
  have starts : ∀ {t : String}, raw.startsWith t = true → (ascii t).isPrefixOf (raw.toList.map Char.toNat ++ ws.map Char.toNat) = true := by
    intro t is
    obtain ⟨r,e⟩ := String.startsWith_string_iff.mp is
    rw [← e,List.map_append,List.append_assoc,List.isPrefixOf_iff_prefix]
    exact List.prefix_append _ _
  split at ok
  · rename_i special
    unfold CoreLink.Archive.special at special
    simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at special
    have special : raw = "/" ∨ raw = "//" ∨ raw = "/SYM64/" := by
      rcases special with s | ⟨s,_⟩
      · exact s
      · exact absurd (starts s) odd
    refine ⟨fun _ => special,fun _ => ?_⟩
    rcases special with rfl | rfl | rfl
    · cases ws with
      | nil => simp at wide
      | cons c ws =>
        have := blank c List.mem_cons_self
        simp [this,ascii]
    · simp [ascii]
    · simp [ascii]
  · rename_i ordinary
    have no : ¬ (raw = "/" ∨ raw = "//" ∨ raw = "/SYM64/") := fun h => ordinary (by
      unfold CoreLink.Archive.special
      rcases h with rfl | rfl | rfl <;> decide)
    refine ⟨fun none_ => ?_,fun h => absurd h no⟩
    exfalso
    split at ok
    · rename_i r is
      have := String.eq_append_of_dropPrefix?_string_eq_some is
      exact absurd (starts (String.startsWith_string_iff.mpr ⟨r.copy.toList,by rw [this,String.toList_append]⟩)) bsd
    simp only [Bool.false_eq_true,ite_false] at ok
    obtain ⟨name,named,_⟩ := bind_ok.mp ok
    -- After a slash there has to be a number.
    have second : ∀ c more, raw.toList = '/' :: c :: more → 48 ≤ c.toNat ∧ c.toNat < 58 := by
      intro c more e
      unfold CoreLink.Archive.shortName at named
      cases pre : raw.dropPrefix? "/" with
      | none =>
        rw [String.dropPrefix?_eq_dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,← String.startsWith_eq_startsWith_toSlice] at pre
        rw [String.startsWith_string_iff.mpr ⟨c :: more,by rw [e]; rfl⟩] at pre; cases pre
      | some r =>
        rw [pre] at named
        dsimp only at named
        split at named
        · obtain ⟨_,number,_⟩ := bind_ok.mp named
          obtain ⟨ds,rest,text,some_,digits,_⟩ := decimal_digits number
          have split_ := String.eq_append_of_dropPrefix?_string_eq_some pre
          cases ds with
          | nil => exact absurd rfl some_
          | cons x ds =>
            have digit := digit_code.mp (digits x List.mem_cons_self)
            have : ∃ m, raw.toList = '/' :: x :: m := by
              rw [split_,String.toList_append]
              rcases slash_end r.toString with e' | e' <;> rw [text] at e' <;> rw [show r.copy.toList = _ from e'] <;> exact ⟨_,rfl⟩
            obtain ⟨m,eq⟩ := this
            rw [e] at eq
            cases eq; exact digit
        · cases named
    cases r : raw.toList with
    | nil =>
      rw [r] at none_ wide
      cases ws with
      | nil => simp at wide
      | cons c ws =>
        have := blank c List.mem_cons_self
        simp [this,ascii] at none_
    | cons c rest =>
      rw [r] at none_
      by_cases slash : c = '/'
      · subst slash
        cases rest with
        | nil => exact no (.inl (String.toList_inj.mp r))
        | cons x more =>
          have := second x more r
          simp [ascii] at none_
          omega
      · have : c.toNat ≠ 47 := fun e => slash (Char.toNat_inj.mp e)
        simp [ascii,this] at none_

/-- What a step has read. -/
theorem step_parts {b : ByteArray} {names : Option ByteArray} {p : Nat} {s : CoreLink.Archive.Step} (ok : CoreLink.Archive.step false b names p = .ok s)
    (gnu : Gnu (slice b p 16) = true) : ∃ (d e : ByteArray) (size : Nat), CoreLink.slice b p 16 = .ok d ∧ CoreLink.field b (p+58) 2 = .ok 0x0a60 ∧
      CoreLink.slice b (p+48) 10 = .ok e ∧ CoreLink.Archive.decimal (CoreLink.spell e) = .ok size ∧ p+60+size ≤ b.size ∧ s.next = p+60+size+size%2 := by
  unfold CoreLink.Archive.step at ok
  obtain ⟨d,read,ok⟩ := bind_ok.mp ok
  obtain ⟨m,mark,ok⟩ := bind_ok.mp ok
  obtain ⟨_,is,ok⟩ := bind_ok.mp ok
  obtain ⟨e,read',ok⟩ := bind_ok.mp ok
  obtain ⟨size,number,ok⟩ := bind_ok.mp ok
  have is : m = 0x0a60 := by simpa using CoreLink.require_ok.mp is
  refine ⟨d,e,size,read,is ▸ mark,read',number,?_⟩
  obtain ⟨codes,_⟩ := spelled_codes read
  obtain ⟨ws,whole,_⟩ := trimmed (CoreLink.spell d)
  dsimp only at ok
  generalize (CoreLink.spell d).trimAsciiEnd.toString = raw at ok whole
  rw [whole,List.map_append] at codes
  rw [← codes] at gnu
  unfold Gnu at gnu
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at gnu
  split at ok
  · obtain ⟨_,room,ok⟩ := bind_ok.mp ok
    cases ok
    exact ⟨(CoreLink.slice_ok room).1,rfl⟩
  · split at ok
    · rename_i r is
      have := String.eq_append_of_dropPrefix?_string_eq_some is
      refine absurd ?_ gnu.2.1
      rw [this,String.toList_append,List.map_append,List.append_assoc,List.isPrefixOf_iff_prefix]
      exact List.prefix_append _ _
    · simp only [Bool.false_eq_true,ite_false] at ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,room,ok⟩ := bind_ok.mp ok
      cases ok
      exact ⟨(CoreLink.slice_ok room).1,rfl⟩

#print axioms step_parts
#print axioms table_exact
end Short
