import CoreLinkArchive
import Std.Data.String.ToNat

/-! What a header of a regular archive says to the Lean linker, in numbers of bytes. -/
namespace CoreLink.Archive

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
theorem decimal_digits {s : String} {n : Nat} (ok : decimal s = .ok n) : ∃ ds ws, s.toList = ds ++ ws ∧ ds ≠ [] ∧ (∀ c ∈ ds, c.isDigit = true) ∧
    (∀ c ∈ ws, c.isWhitespace = true) ∧ n = Nat.ofDigitChars 10 ds 0 := by
  unfold decimal at ok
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

def ascii (s : String) : List Nat := s.toList.map Char.toNat

def codes (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat

/-- The `n` bytes at `p`. -/
def slice (b : ByteArray) (p n : Nat) : List Nat := codes (b.extract p (p+n))

/-- The number that the first digits of a text make. -/
def value (l : List Nat) : Nat := (l.takeWhile fun c => 48 ≤ c && c < 58).foldl (fun n c => 10*n+(c-48)) 0

theorem spelled (d : ByteArray) : (spell d).toList.map Char.toNat = codes d :=
  letters_exact (codes := codes d) (by simp only [codes,List.mem_map]; rintro _ ⟨c,_,rfl⟩; exact c.toNat_lt)

/-- Whitespace, which the Lean linker removes from the ends of fields. -/
def Blank (l : List Nat) : Prop := ∀ c ∈ l, c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10

/-- Digits with nothing but whitespace behind them. -/
def Digits (l : List Nat) (n : Nat) : Prop := ∃ ds ws, l = ds ++ ws ∧ ds ≠ [] ∧ (∀ c ∈ ds, 48 ≤ c ∧ c < 58) ∧ Blank ws ∧ n = value l

theorem value_digits {ds ws : List Nat} (digits : ∀ c ∈ ds, 48 ≤ c ∧ c < 58) (blank : Blank ws) : value (ds ++ ws) = ds.foldl (fun n c => 10*n+(c-48)) 0 := by
  unfold value
  rw [List.takeWhile_append_of_pos (by intro c m; simpa using digits c m)]
  have none_ : ws.takeWhile (fun c => 48 ≤ c && c < 58) = [] := by
    cases ws with
    | nil => rfl
    | cons c ws =>
      have := blank c List.mem_cons_self
      rw [List.takeWhile_cons_of_neg]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega
  rw [none_,List.append_nil]

theorem digits_of {s : String} {n : Nat} (ok : decimal s = .ok n) : Digits (s.toList.map Char.toNat) n := by
  obtain ⟨ds,ws,whole,some_,digits,spaces,_⟩ := decimal_digits ok
  have a : ∀ c ∈ ds.map Char.toNat, 48 ≤ c ∧ c < 58 := by intro c m; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m; exact digit_code.mp (digits d hd)
  have b : Blank (ws.map Char.toNat) := by intro c m; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m; exact space_code (spaces d hd)
  refine ⟨ds.map Char.toNat,ws.map Char.toNat,by rw [whole,List.map_append],by simpa using some_,a,b,?_⟩
  rename_i n_
  rw [whole,List.map_append,value_digits a b,n_,Nat.ofDigitChars_eq_foldl,List.foldl_map]
  rfl

/-- A name of the archive's own members: its indexes and the table of long names. -/
def Own (name : List Nat) : Prop := ∃ front ws, name = front ++ ws ∧ Blank ws ∧ (front = ascii "/" ∨ front = ascii "//" ∨ front = ascii "/SYM64/" ∨ ∃ rest, front = ascii "/<" ++ rest)

/-- The names of an index in the header itself. -/
def Short8 (name : List Nat) : Prop := ascii "__.SYMDEF" <+: name

/-- What trimming leaves doesn't end with whitespace. -/
theorem last_kept (s : String) (l : List Char) (c : Char) (h : s.trimAsciiEnd.toString.toList = l ++ [c]) : c.isWhitespace = false := by
  let t := s.toSlice
  let q := t.skipSuffixWhile Char.isWhitespace
  have h : (t.sliceTo q).copy.toList = l ++ [c] := h
  by_cases z : q = t.startPos
  · rw [z] at h; simp at h
  have := (q.splits_prev_right z).eq_left q.splits
  rw [← this] at h
  simp only [String.toList_push,String.append_singleton] at h
  have := List.append_inj_right' h rfl
  have last := String.Slice.apply_skipSuffixWhile_bool_eq_false (p := Char.isWhitespace) (s := t) (h := z)
  simp only [List.cons.injEq,and_true] at this
  rw [← this]; exact last

/-- The 16 bytes hold a name, perhaps a slash after it, and then only whitespace. -/
def Spelt (field : List Nat) (name : String) : Prop := ∃ ws, Blank ws ∧
  (field = name.toList.map Char.toNat ++ 47 :: ws ∨ (field = name.toList.map Char.toNat ++ ws ∧ ∀ l c, name.toList.map Char.toNat = l ++ [c] → c ≠ 32))

/-- What the header at `p` says. -/
inductive Says (b : ByteArray) (names : Option ByteArray) (p size : Nat) (s : Step) : Prop
  | own (kind : Own (slice b p 16)) (none_ : s.entry = none)
  /-- A name before the contents. -/
  | bsd (n : Nat) (kind : (slice b p 16).take 3 = ascii "#1/") (length : Digits ((slice b p 16).drop 3) n) (le : n ≤ size) (same : s.names = names)
      (entry : s.entry = if p == 8 && bsdIndex (CoreLink.text (b.extract (p+60) (p+60+n)) 0 n) then none
        else some ⟨CoreLink.text (b.extract (p+60) (p+60+n)) 0 n,p,some (b.extract (p+60+n) (p+60+size)),none⟩)
  /-- A position in the table of long names. -/
  | long (kind : (slice b p 16).head? = some 47) (digit : ∃ c, (slice b p 16)[1]? = some c ∧ 48 ≤ c ∧ c < 58) (some_ : names ≠ none) (same : s.names = names)
      (name : String) (entry : s.entry = if p == 8 && bsdIndex name then none else some ⟨name,p,some (b.extract (p+60) (p+60+size)),none⟩)
  | short (kind : (slice b p 16).head? ≠ some 47) (other : (slice b p 16).take 3 ≠ ascii "#1/") (same : s.names = names) (name : String) (spelt : Spelt (slice b p 16) name) (front : Short8 (slice b p 16) ∨ bsdIndex name = false)
      (sure : ∀ x ∈ ["__.SYMDEF       ","__.SYMDEF/      ","__.SYMDEF SORTED"], slice b p 16 = ascii x → bsdIndex name = true)
      (entry : s.entry = if p == 8 && bsdIndex name then none else some ⟨name,p,some (b.extract (p+60) (p+60+size)),none⟩)

theorem step_says {b : ByteArray} {names : Option ByteArray} {p : Nat} {s : Step} (ok : step false b names p = .ok s) :
    p+60 ≤ b.size ∧ CoreLink.field b (p+58) 2 = .ok 0x0a60 ∧ ∃ size, Digits (slice b (p+48) 10) size ∧ p+60+size ≤ b.size ∧ s.next = p+60+size+size%2 ∧ Says b names p size s := by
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
  have codes0 := codes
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
    obtain ⟨room,_⟩ := slice_ok cut
    cases ok
    refine ⟨room,rfl,.own ⟨raw.toList.map Char.toNat,ws.map Char.toNat,codes.symm,blank,?_⟩ rfl⟩
    unfold special at own_
    simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at own_
    rcases own_ with (rfl | rfl | rfl) | ⟨no,_⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · obtain ⟨r,e⟩ := String.startsWith_string_iff.mp no
      exact .inr (.inr (.inr ⟨r.map Char.toNat,by rw [← e,List.map_append]; rfl⟩))
  · split at ok
    · rename_i r is
      have front := String.eq_append_of_dropPrefix?_string_eq_some is
      simp only [Bool.not_false] at ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨n,length,ok⟩ := bind_ok.mp ok
      obtain ⟨_,le,ok⟩ := bind_ok.mp ok
      obtain ⟨whole1,cut1,ok⟩ := bind_ok.mp ok
      obtain ⟨data,cut2,ok⟩ := bind_ok.mp ok
      obtain ⟨_,rfl⟩ := slice_ok cut1
      obtain ⟨room,rfl⟩ := slice_ok cut2
      cases ok
      have le : n ≤ size := by simpa using require_ok.mp le
      have chars : raw.toList = "#1/".toList ++ r.copy.toList := by rw [front,String.toList_append]
      have name_ : slice b p 16 = ascii "#1/" ++ (r.copy.toList.map Char.toNat ++ ws.map Char.toNat) := by rw [← codes,chars,List.map_append,List.append_assoc]; rfl
      refine ⟨by omega,rfl,.bsd n (by rw [name_]; rfl) ?_ le rfl ?_⟩
      · rw [name_]
        obtain ⟨ds,ws',a,b_,c,d_,e_⟩ := digits_of length
        have a : r.copy.toList.map Char.toNat = ds ++ ws' := a
        show Digits (r.copy.toList.map Char.toNat ++ ws.map Char.toNat) n
        refine ⟨ds,ws' ++ ws.map Char.toNat,by rw [a,List.append_assoc],b_,c,?_,?_⟩
        · intro x m; exact (List.mem_append.mp m).elim (d_ x) (blank x)
        · rw [a,List.append_assoc,value_digits c (fun x m => (List.mem_append.mp m).elim (d_ x) (blank x)),← value_digits c d_,← a]; exact e_
      · rw [show p+60+n+(size-n) = p+60+size by omega]
    · rename_i no
      simp only [Bool.false_eq_true,ite_false] at ok
      obtain ⟨name,named,ok⟩ := bind_ok.mp ok
      obtain ⟨data,cut,ok⟩ := bind_ok.mp ok
      obtain ⟨room,rfl⟩ := slice_ok cut
      cases ok
      refine ⟨room,rfl,?_⟩
      unfold shortName at named
      cases e : raw.dropPrefix? "/" with
      | some r =>
        rw [e] at named
        dsimp only at named
        split at named
        · rename_i table
          obtain ⟨at_,number',_⟩ := bind_ok.mp named
          obtain ⟨ds,rest,text,some_,digits,_⟩ := decimal_digits number'
          have split_ := String.eq_append_of_dropPrefix?_string_eq_some e
          cases ds with
          | nil => exact absurd rfl some_
          | cons c ds =>
            have digit := digit_code.mp (digits c List.mem_cons_self)
            have : ∃ more, raw.toList = '/'::c::more := by
              rw [split_,String.toList_append]
              rcases slash_end r.toString with e' | e' <;> rw [text] at e' <;> rw [show r.copy.toList = _ from e'] <;> exact ⟨_,rfl⟩
            obtain ⟨more,eq⟩ := this
            rw [eq] at codes
            exact .long (by rw [← codes]; rfl) ⟨c.toNat,by rw [← codes]; rfl,digit⟩ (by simp) rfl name rfl
        · cases named
      | none =>
        rw [e] at named
        cases named
        have wide : (slice b p 16).length = 16 := by
          have : (b.extract p (p+16)).data.size = 16 := by show (b.extract p (p+16)).size = 16; simp; omega
          simp [slice,Archive.codes]; omega
        have no_slash : (slice b p 16).head? ≠ some 47 := by
          intro eq
          rw [← codes] at eq
          cases r : raw.toList with
          | nil =>
            rw [r] at eq
            cases ws with
            | nil => cases eq
            | cons c ws =>
              have := blank c.toNat (by simp)
              simp at eq
              omega
          | cons c rest =>
            rw [r] at eq
            simp only [List.map_cons,List.cons_append,List.head?_cons,Option.some.injEq] at eq
            rw [String.dropPrefix?_eq_dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,← String.startsWith_eq_startsWith_toSlice] at e
            have : raw.startsWith "/" = true := String.startsWith_string_iff.mpr ⟨rest,by rw [r,Char.toNat_inj.mp (show c.toNat = '/'.toNat from eq)]; rfl⟩
            rw [this] at e; cases e
        have spelt : Spelt (slice b p 16) (raw.dropSuffix "/").toString := by
          refine ⟨ws.map Char.toNat,blank,?_⟩
          rcases slash_end raw with e | e
          · right
            rw [← e]
            refine ⟨codes.symm,fun l c shape space => ?_⟩
            obtain ⟨l',t,both,_,shape'⟩ := List.map_eq_append_iff.mp shape
            obtain ⟨c',rfl,c_⟩ := List.map_eq_singleton_iff.mp shape'
            rw [← raw_] at both
            have := last_kept _ _ _ both
            rw [Char.toNat_inj.mp (show c'.toNat = ' '.toNat by rw [c_,space]; rfl)] at this
            cases this
          · left
            rw [← codes,e]
            simp
        refine .short no_slash ?_ rfl _ spelt ?_ ?_ rfl
        · intro eq
          have three : ∃ more, raw.toList = "#1/".toList ++ more := by
            rw [← codes] at eq
            have blank_ (c : Char) (m : c ∈ ws) := blank c.toNat (List.mem_map_of_mem m)
            have same {c : Char} {n : Nat} (d : Char) (e : c.toNat = n) (h : d.toNat = n) : c = d := Char.toNat_inj.mp (e.trans h.symm)
            match r : raw.toList, ws, blank_ with
            | c1 :: c2 :: c3 :: more, _, _ =>
              rw [r] at eq
              simp [ascii] at eq
              exact ⟨more,by rw [same '#' eq.1 rfl,same '1' eq.2.1 rfl,same '/' eq.2.2 rfl]; rfl⟩
            | [], [], _ => rw [r] at eq; simp [ascii] at eq
            | [], c :: _, h => rw [r] at eq; simp [ascii] at eq; have := h c (by simp); omega
            | [_], [], _ => rw [r] at eq; simp [ascii] at eq
            | [_], c :: _, h => rw [r] at eq; simp [ascii] at eq; have := h c (by simp); omega
            | [_,_], [], _ => rw [r] at eq; simp [ascii] at eq
            | [_,_], c :: _, h => rw [r] at eq; simp [ascii] at eq; have := h c (by simp); omega
          obtain ⟨more,e'⟩ := three
          cases e2 : raw.dropPrefix? "#1/" with
          | some r => exact no _ e2
          | none =>
            rw [String.dropPrefix?_eq_dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,← String.startsWith_eq_startsWith_toSlice] at e2
            have : raw.startsWith "#1/" = true := String.startsWith_string_iff.mpr ⟨more,e'.symm⟩
            rw [this] at e2; cases e2
        · by_cases is : bsdIndex (raw.dropSuffix "/").toString = true
          · left
            unfold bsdIndex at is
            simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at is
            have front : ∃ r, (raw.dropSuffix "/").toString.toList = "__.SYMDEF".toList ++ r := by
              rcases is with e | e | e | e <;> rw [e] <;> exact ⟨_,rfl⟩
            obtain ⟨r,front⟩ := front
            unfold Short8
            rw [← codes]
            rcases slash_end raw with e | e <;> rw [e,front] <;> simp only [List.map_append,List.append_assoc] <;> exact List.prefix_append _ _
          · right; simpa using is
        · intro x mx eq
          have text : spell d = x := by
            apply String.toList_injective
            have e := codes0.trans eq
            exact (List.map_inj_right (fun _ _ => Char.toNat_inj.mp)).mp e
          rw [text] at raw_
          rw [← raw_]
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
          rcases mx with rfl | rfl | rfl <;> cbv
#print axioms step_says
end CoreLink.Archive
