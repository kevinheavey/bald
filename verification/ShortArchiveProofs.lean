import ShortDecodeProofs
import CoreLinkArchive
import Std.Data.String.ToNat

/-! Archives: the short rules find the same files as the Lean linker. -/
namespace Short
open CoreLink (Result bind_ok require_ok spell)

/-- A text without the spaces at its end. -/
theorem trimmed (s : String) : ∃ ws, s.toList = s.trimAsciiEnd.toString.toList ++ ws ∧ ∀ c ∈ ws, c.isWhitespace = true := by
  refine ⟨(s.toSlice.takeEndWhile Char.isWhitespace).copy.toList,?_,?_⟩
  · have := congrArg String.toList (String.Slice.dropEndWhile_append_takeEndWhile (pat := Char.isWhitespace) (s := s.toSlice))
    rw [String.toList_append,String.copy_toSlice] at this
    exact this.symm
  · have := String.Slice.revAll_takeEndWhile (pat := Char.isWhitespace) (s := s.toSlice)
    rw [String.Slice.revAll_bool_eq,List.all_eq_true] at this
    exact this

theorem digit_code {c : Char} : c.isDigit = true ↔ 48 ≤ c.toNat ∧ c.toNat < 58 := by
  simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le,Char.toNat]
  show 48 ≤ _ ∧ _ ≤ 57 ↔ _
  omega

theorem space_code {c : Char} (space : c.isWhitespace = true) : c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13 ∨ c.toNat = 10 := by
  simp only [Char.isWhitespace,Bool.or_eq_true,decide_eq_true_eq] at space
  rcases space with ((rfl | rfl) | rfl) | rfl <;> decide

/-- A number consists of digits, and then only spaces follow. -/
theorem decimal_digits {s : String} {n : Nat} (ok : CoreLink.Archive.decimal s = .ok n) : ∃ ds ws, s.toList = ds ++ ws ∧ ds ≠ [] ∧ (∀ c ∈ ds, c.isDigit = true) ∧
    (∀ c ∈ ws, c.isWhitespace = true) ∧ n = Nat.ofDigitChars 10 ds 0 := by
  unfold CoreLink.Archive.decimal at ok
  dsimp only at ok
  obtain ⟨ws,whole,spaces⟩ := trimmed s
  generalize s.trimAsciiEnd.toString = t at ok whole
  split at ok
  · rename_i m number
    split at ok
    · rename_i digits
      cases ok
      have digits := List.all_eq_true.mp digits
      have nat := String.isNat_of_toNat?_eq_some number
      refine ⟨t.toList,ws,whole,?_,digits,spaces,?_⟩
      · have := (String.isNat_iff.mp nat).1
        simpa using this
      · rw [String.toNat?_eq_some_ofDigitChars nat] at number
        rw [← Option.some.inj number,List.filter_eq_self.mpr]
        intro c hc
        have := digits c hc
        simp only [bne_iff_ne]
        rintro rfl
        cases this
    · cases ok
  · cases ok

/-- Both read the same number from a header. -/
theorem decimal_same {s : String} {n : Nat} (ok : CoreLink.Archive.decimal s = .ok n) : decimal (s.toList.map Char.toNat) = n := by
  obtain ⟨ds,ws,whole,_,digits,spaces,rfl⟩ := decimal_digits ok
  unfold decimal
  rw [whole,List.map_append,List.takeWhile_append_of_pos,Nat.ofDigitChars_eq_foldl]
  · have none_ : (ws.map Char.toNat).takeWhile (fun c => 48 ≤ c && c < 58) = [] := by
      cases ws with
      | nil => rfl
      | cons c ws =>
        have := space_code (spaces c List.mem_cons_self)
        rw [List.map_cons,List.takeWhile_cons_of_neg]
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        omega
    rw [none_,List.append_nil,List.foldl_map]
    rfl
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    have := digit_code.mp (digits d hd)
    simpa using this

/-- The text of some bytes has their numbers. -/
theorem spelled_codes {b d : ByteArray} {p n : Nat} (ok : CoreLink.slice b p n = .ok d) : (spell d).toList.map Char.toNat = slice b p n ∧ p+n ≤ b.size := by
  obtain ⟨le,rfl⟩ := CoreLink.slice_ok ok
  refine ⟨?_,le⟩
  have := CoreLink.letters_exact (codes := (b.extract p (p+n)).data.toList.map UInt8.toNat) (by
    simp only [List.mem_map]; rintro _ ⟨c,_,rfl⟩; exact c.toNat_lt)
  change CoreLink.letters (spell (b.extract p (p+n))) = _
  unfold spell
  rw [this]
  unfold slice
  apply List.ext_getElem
  · have : (b.extract p (p+n)).data.size = n := by
      have : (b.extract p (p+n)).size = n := by simp; omega
      exact this
    simp only [List.length_map,Array.length_toList,this,List.length_range]
  · intro i h1 h2
    simp only [List.length_map,List.length_range] at h2
    simp only [List.getElem_map,List.getElem_range,Array.getElem_toList]
    have small : p+i < b.data.size := by have : b.data.size = b.size := rfl; omega
    unfold byte
    rw [dite_eq_left (show p+i < b.size from small)]
    simp only [ByteArray.data_extract,Array.getElem_extract]
    rfl

/-- The names in headers that archives of GNU `ar` have. Those of BSD tools and of Windows look otherwise. -/
def Gnu (name : Name) : Bool := name.all (32 ≤ ·) && !["#1/","/<","__.SYMDEF"].any fun s => (ascii s).isPrefixOf name

/-- A name loses at most the slash at its end. -/
theorem slash_end (s : String) : s.toList = (s.dropSuffix "/").toString.toList ∨ s.toList = (s.dropSuffix "/").toString.toList ++ ['/'] := by
  unfold String.dropSuffix String.Slice.dropSuffix
  cases e : s.toSlice.dropSuffix? "/" with
  | none => exact .inl (by simp)
  | some r =>
    right
    have := congrArg String.toList (String.Slice.eq_append_of_dropSuffix?_string_eq_some e)
    rw [String.toList_append,String.copy_toSlice] at this
    exact this

/-- What a header of the Lean linker's reader says, in terms of the short rules. -/
theorem step_same {b : ByteArray} {names : Option ByteArray} {p : Nat} {s : CoreLink.Archive.Step} (ok : CoreLink.Archive.step false b names p = .ok s)
    (first : p = 8 → names = none) (gnu : Gnu (slice b p 16) = true) :
    let name := slice b p 16
    let size := decimal (slice b (p+48) 10)
    p+60 ≤ b.size ∧ s.next = p+60+size+size%2 ∧
      s.entry.bind (·.data) = if name.take 2 != ascii "/ " && name.take 2 != ascii "//" && name.take 7 != ascii "/SYM64/" then some (b.extract (p+60) (p+60+size)) else none := by
  unfold CoreLink.Archive.step at ok
  obtain ⟨d,read,ok⟩ := bind_ok.mp ok
  obtain ⟨m,mark,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨e,read',ok⟩ := bind_ok.mp ok
  obtain ⟨size,number,ok⟩ := bind_ok.mp ok
  have fits : p+60 ≤ b.size := by
    unfold CoreLink.field at mark
    split at mark
    · omega
    · cases mark
  obtain ⟨codes,_⟩ := spelled_codes read
  have number := decimal_same number
  rw [(spelled_codes read').1] at number
  dsimp only at ok ⊢
  rw [number]
  obtain ⟨ws,whole,spaces⟩ := trimmed (spell d)
  generalize (spell d).trimAsciiEnd.toString = raw at ok whole
  rw [whole,List.map_append] at codes
  have wide : (raw.toList.map Char.toNat ++ ws.map Char.toNat).length = 16 := by rw [codes]; simp [slice]
  rw [← codes] at gnu ⊢
  unfold Gnu at gnu
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at gnu
  obtain ⟨high,bsd,odd,index⟩ := gnu
  -- Only spaces follow the name.
  have blank : ∀ c ∈ ws, c.toNat = 32 := by
    intro c hc
    have := List.all_eq_true.mp high c.toNat (List.mem_append_right _ (List.mem_map_of_mem hc))
    have := space_code (spaces c hc)
    simp only [decide_eq_true_eq] at *
    omega
  have starts : ∀ {t : String}, raw.startsWith t = true → (ascii t).isPrefixOf (raw.toList.map Char.toNat ++ ws.map Char.toNat) = true := by
    intro t is
    obtain ⟨r,e⟩ := String.startsWith_string_iff.mp is
    rw [← e,List.map_append,List.append_assoc,List.isPrefixOf_iff_prefix]
    exact List.prefix_append _ _
  split at ok
  · rename_i special
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    refine ⟨fits,rfl,?_⟩
    unfold CoreLink.Archive.special at special
    simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at special
    rcases special with (rfl | rfl | rfl) | ⟨no,_⟩
    · cases ws with
      | nil => simp at wide
      | cons c ws =>
        have := blank c List.mem_cons_self
        simp [this,ascii]
    · simp [ascii]
    · simp [ascii]
    · exact absurd (starts no) odd
  · rename_i ordinary
    split at ok
    · -- A name of BSD tools.
      rename_i r is
      have := String.eq_append_of_dropPrefix?_string_eq_some is
      exact absurd (starts (String.startsWith_string_iff.mpr ⟨r.copy.toList,by rw [this,String.toList_append]⟩)) bsd
    · simp only [Bool.false_eq_true,ite_false] at ok
      obtain ⟨name,named,ok⟩ := bind_ok.mp ok
      obtain ⟨data,whole',ok⟩ := bind_ok.mp ok
      obtain ⟨_,rfl⟩ := CoreLink.slice_ok whole'
      cases ok
      refine ⟨fits,rfl,?_⟩
      -- The name isn't one of the archive's own.
      have own : ((raw.toList.map Char.toNat ++ ws.map Char.toNat).take 2 != ascii "/ " && (raw.toList.map Char.toNat ++ ws.map Char.toNat).take 2 != ascii "//" &&
          (raw.toList.map Char.toNat ++ ws.map Char.toNat).take 7 != ascii "/SYM64/") = true ∧ (p == 8 && CoreLink.Archive.bsdIndex name) = false := by
        unfold CoreLink.Archive.shortName at named
        cases e : raw.dropPrefix? "/" with
        | none =>
          rw [e] at named
          cases named
          have no : ∀ cs, raw.toList ≠ '/'::cs := by
            intro cs eq
            rw [String.dropPrefix?_eq_dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,← String.startsWith_eq_startsWith_toSlice] at e
            have : raw.startsWith "/" = true := String.startsWith_string_iff.mpr ⟨cs,eq.symm⟩
            rw [this] at e; cases e
          constructor
          · have head : ∀ cs, raw.toList.map Char.toNat ++ ws.map Char.toNat ≠ 47::cs := by
              intro cs eq
              cases r : raw.toList with
              | nil =>
                rw [r] at eq
                cases ws with
                | nil => cases eq
                | cons c ws =>
                  have := blank c List.mem_cons_self
                  simp only [List.map_nil,List.nil_append,List.map_cons,List.cons.injEq] at eq
                  omega
              | cons c rest =>
                rw [r] at eq
                simp only [List.map_cons,List.cons_append,List.cons.injEq] at eq
                exact no rest (by rw [r,Char.toNat_inj.mp (show c.toNat = '/'.toNat from eq.1)])
            generalize raw.toList.map Char.toNat ++ ws.map Char.toNat = all at head
            cases all with
            | nil => decide
            | cons a rest =>
              have : a ≠ 47 := fun e => head rest (by rw [e])
              simp [ascii,this]
          · rw [Bool.and_eq_false_iff]
            by_cases eight : p = 8
            · right
              rw [Bool.eq_false_iff]
              intro is
              have front : ∃ r, (raw.dropSuffix "/").toString.toList = "__.SYMDEF".toList ++ r := by
                unfold CoreLink.Archive.bsdIndex at is
                simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at is
                rcases is with e | e | e | e <;> rw [e] <;> exact ⟨_,rfl⟩
              obtain ⟨r,front⟩ := front
              have : raw.startsWith "__.SYMDEF" = true := by
                rw [String.startsWith_string_iff]
                rcases slash_end raw with e | e <;> rw [e,front]
                · exact List.prefix_append _ _
                · rw [List.append_assoc]; exact List.prefix_append _ _
              exact absurd (starts this) index
            · exact .inl (by simpa using eight)
        | some r =>
          rw [e] at named
          dsimp only at named
          split at named
          · rename_i table
            obtain ⟨at_,number',_⟩ := bind_ok.mp named
            obtain ⟨ds,rest,text,some_,digits,_⟩ := decimal_digits number'
            have split_ := String.eq_append_of_dropPrefix?_string_eq_some e
            have eight : p ≠ 8 := fun e => by cases first e
            cases ds with
            | nil => exact absurd rfl some_
            | cons c ds =>
              have digit := digit_code.mp (digits c List.mem_cons_self)
              have : ∃ more, raw.toList = '/'::c::more := by
                rw [split_,String.toList_append]
                rcases slash_end r.toString with e' | e' <;> rw [text] at e' <;> rw [show r.copy.toList = _ from e'] <;> exact ⟨_,rfl⟩
              obtain ⟨more,eq⟩ := this
              rw [eq]
              refine ⟨?_,by simp [eight]⟩
              simp [ascii]
              omega
          · cases named
      rw [own.1,own.2]
      rfl

/-- The rest of an archive from a header on. -/
theorem steps_same {b : ByteArray} : ∀ (fuel : Nat) {names : Option ByteArray} {p : Nat} {out es : List CoreLink.Archive.Entry},
    CoreLink.Archive.steps false b names p out = .ok es → b.size-p ≤ fuel → 8 ≤ p → (p = 8 → names = none) → (∀ r ∈ headersIn b false fuel p, Gnu r.1 = true) →
      es.reverse.filterMap (·.data) = out.reverse.filterMap (·.data) ++ ((headersIn b false fuel p).filter fun r =>
        r.1.take 2 != ascii "/ " && r.1.take 2 != ascii "//" && r.1.take 7 != ascii "/SYM64/").map fun r => b.extract r.2.1 (r.2.1+r.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro names p out es ok small _ _ _
    unfold CoreLink.Archive.steps at ok
    rw [ite_eq_right (by omega)] at ok
    cases ok
    simp [headersIn]
  | succ fuel ih =>
    intro names p out es ok small low first gnu
    unfold CoreLink.Archive.steps at ok
    split at ok
    · split at ok
      · cases ok
      · rename_i s step
        split at ok
        · rename_i more
          have here : ¬b.size < p+60 := by
            intro short
            unfold CoreLink.Archive.step at step
            obtain ⟨_,_,step⟩ := bind_ok.mp step
            obtain ⟨m,mark,_⟩ := bind_ok.mp step
            unfold CoreLink.field at mark
            split at mark
            · omega
            · cases mark
          have list : headersIn b false (fuel+1) p = (slice b p 16,p+60,decimal (slice b (p+48) 10)) ::
              headersIn b false fuel (p+60+decimal (slice b (p+48) 10)+decimal (slice b (p+48) 10)%2) := by
            conv => lhs; unfold headersIn
            rw [ite_eq_right here]
            rfl
          rw [list] at gnu ⊢
          obtain ⟨fits,next,entry⟩ := step_same step first (gnu _ List.mem_cons_self)
          rw [next] at ok
          have rest := ih ok (by omega) (by omega) (fun e => by omega) (fun r mr => gnu r (List.mem_cons_of_mem _ mr))
          rw [rest,List.filter_cons]
          cases e : s.entry with
          | none =>
            rw [e] at entry
            split
            · rename_i yes; rw [yes] at entry; cases entry
            · simp
          | some y =>
            rw [e] at entry
            dsimp only [Option.bind_some] at entry
            split
            · rename_i yes
              rw [ite_eq_left yes] at entry
              simp [entry]
            · rename_i no
              rw [ite_eq_right no] at entry
              simp [entry]
        · cases ok
    · rename_i no
      cases ok
      unfold headersIn
      rw [ite_eq_left (by omega)]
      simp

/-- An ordinary archive with names as GNU `ar` writes them. -/
def Plain (b : ByteArray) : Prop := ∀ r ∈ headersIn b false b.size 8, Gnu r.1 = true

/-- **Both find the same files in an archive**, in the same order. -/
theorem members_same {b : ByteArray} {es : List CoreLink.Archive.Entry} (ok : CoreLink.Archive.read b = .ok es) (regular : CoreLink.Archive.isRegular b = true) (plain : Plain b)
    (files : Name → Option ByteArray) (directory : Name) : members files directory b = es.filterMap (·.data) := by
  have front : slice b 0 8 = ascii "!<arch>\n" := by
    unfold CoreLink.Archive.isRegular at regular
    have same := beq_iff_eq.mp regular
    have size : 8 ≤ b.size := by
      have := congrArg ByteArray.size same
      rw [show "!<arch>\n".toUTF8.size = 8 by decide] at this
      simp at this
      omega
    have read : CoreLink.slice b 0 8 = .ok "!<arch>\n".toUTF8 := by
      unfold CoreLink.slice
      rw [ite_eq_left (by omega),← same]
    rw [← (spelled_codes read).1]
    decide
  have thin : CoreLink.Archive.isThin b = false := by
    unfold CoreLink.Archive.isThin
    unfold CoreLink.Archive.isRegular at regular
    rw [beq_iff_eq.mp regular]
    decide
  unfold CoreLink.Archive.read at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨all,went,last⟩ := bind_ok.mp ok
  cases last
  rw [thin] at went
  have := steps_same b.size went (by omega) (by omega) (fun _ => rfl) plain
  rw [this]
  unfold members
  rw [front]
  simp only [show (ascii "!<arch>\n" == ascii "!<thin>\n") = false by decide,Bool.false_eq_true,ite_false,List.reverse_nil,List.filterMap_nil,List.nil_append]
  rw [← List.filterMap_eq_map]
  rfl

end Short
