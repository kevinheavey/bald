import DsoRequests

/-! The name of a library, the libraries that it needs and where it looks for them, as the reference and as Bald read them. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_tables
open bald_elf_abi (Shdr Dyn)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Machine SharedFile nameText)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- An entry as the reference has it: the tag, and the value. -/
def tag (x : Dyn) : Nat × Nat := (x.d_tag.bv.toNat,x.d_val.val)

theorem tag_iff (x : Dyn) (n : Nat) (small : n < 2^63) : x.d_tag.val = (n : Int) ↔ (tag x).1 = n := by
  show x.d_tag.bv.toInt = _ ↔ x.d_tag.bv.toNat = n
  have := x.d_tag.bv.isLt
  change x.d_tag.bv.toNat < 2^64 at this
  rw [BitVec.toInt_eq_toNat_cond]
  show (if 2*_ < 2^64 then _ else (_ : Int) - ((2^64 : Nat) : Int)) = _ ↔ _
  split <;> omega

/-- The texts of the entries with a tag. -/
def texts (strings : List Std.U8) (n : Nat) (ts : List (Nat × Nat)) : List (List Std.U8) :=
  (ts.filter fun t => t.1 == n).map fun t => spelled strings t.2

theorem last_cons {α : Type} (t : α) (ys : List α) (o : Option α) : (t :: ys).getLast?.or o = ys.getLast?.or (some t) := by
  rw [List.getLast?_cons]
  cases ys.getLast? <;> rfl

theorem below (l : List Std.U8) : unsigned l < 256^l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    have : b.val < 256 := by scalar_tac
    rw [unsigned,List.length_cons,Nat.pow_succ]; omega

/-- A character for a byte. -/
def char (b : Std.U8) : Char := Char.ofNat b.val

theorem letters_chars (t : List Std.U8) : letters t = String.ofList (t.map char) := by
  unfold letters CoreLink.ofLetters
  rw [List.map_map]; rfl

theorem colon (b : Std.U8) : (char b == ':') = decide (b = 58#u8) := by
  have small : b.val < 256 := by scalar_tac
  have code : (char b).toNat = b.val := by
    unfold char
    rw [Char.toNat_ofNat,ite_eq_left (Or.inl (by omega))]
  by_cases h : b = 58#u8
  · rw [h]; decide
  · rw [decide_eq_false h]
    refine beq_eq_false_iff_ne.mpr fun e => h (UScalar.eq_of_val_eq ?_)
    rw [← code,e]; rfl

theorem parts_split : ∀ (t now : List Std.U8),
    (parts now t).map letters = ((t.map char).splitOnPPrepend (· == ':') (now.map char).reverse).map String.ofList
  | [], now => by simp [parts,letters_chars]
  | b :: t, now => by
    rw [parts,List.map_cons]
    by_cases h : b = 58#u8
    · have c : (char b == ':') = true := by rw [colon]; exact decide_eq_true h
      rw [ite_eq_left h,List.map_cons,parts_split t [],List.splitOnPPrepend_cons_pos (p := (· == ':')) c]
      rw [List.map_cons,letters_chars,List.reverse_reverse]; rfl
    · have c : (char b == ':') = false := by rw [colon]; exact decide_eq_false h
      rw [ite_eq_right h,parts_split t (now ++ [b]),List.splitOnPPrepend_cons_neg (by simpa using c)]
      simp

/-- The folders of a search path are the parts between its colons. -/
theorem folders_split (t : List Std.U8) : (parts [] t).map letters = ((letters t).toList.splitOn ':').map String.ofList := by
  rw [parts_split,letters_chars,String.toList_ofList,List.splitOn_eq_splitOnP,List.splitOnP_eq_splitOnPPrepend]; rfl

/-- What the entries say, by tag. -/
theorem all_texts (strings : List Std.U8) : ∀ (xs : List Dyn) (s : Says),
    let r := xs.foldl (fun s x => s.with false strings x.d_tag.val x.d_val.val) s
    r.soname = (((texts strings 14 (xs.map tag)).filter (· ≠ [])).getLast?).or s.soname ∧
      r.needed = s.needed ++ (texts strings 1 (xs.map tag)).filter (· ≠ []) ∧
      r.runpath = s.runpath ++ (texts strings 29 (xs.map tag)).flatMap (parts []) ∧
      r.rpath = s.rpath ++ (texts strings 15 (xs.map tag)).flatMap (parts [])
  | [], s => by simp [texts]
  | x :: xs, s => by
    obtain ⟨h1,h2,h3,h4⟩ := all_texts strings xs (s.with false strings x.d_tag.val x.d_val.val)
    dsimp only
    rw [List.foldl_cons,h1,h2,h3,h4]
    have cons (n : Nat) : texts strings n ((x :: xs).map tag) =
        (if (tag x).1 = n then [spelled strings x.d_val.val] else []) ++ texts strings n (xs.map tag) := by
      unfold texts
      rw [List.map_cons,List.filter_cons]
      by_cases h : (tag x).1 = n
      · rw [ite_eq_left (beq_iff_eq.mpr h),ite_eq_left h]; rfl
      · rw [ite_eq_right (by simpa using h),ite_eq_right h]; rfl
    have a := tag_iff x 0x6ffffffb (by decide)
    have b := tag_iff x 14 (by decide)
    have c := tag_iff x 1 (by decide)
    have d := tag_iff x 29 (by decide)
    have e := tag_iff x 15 (by decide)
    rw [cons,cons,cons,cons]
    unfold Says.with
    dsimp only
    generalize spelled strings x.d_val.val = text
    generalize (tag x).1 = k at *
    generalize x.d_tag.val = i at *
    rcases eq_or_ne k 0x6ffffffb with rfl | ha
    · simp [a.mpr rfl]
    rcases eq_or_ne k 14 with rfl | hb
    · have hi := b.mpr rfl
      by_cases none_ : text = []
      · simp [hi,none_]
      · have keep : (([text] ++ texts strings 14 (xs.map tag)).filter (· ≠ [])) = text :: (texts strings 14 (xs.map tag)).filter (· ≠ []) := by
          simp [none_]
        rw [ite_eq_left (rfl : 14 = 14),keep,last_cons]
        simp [hi,none_]
    rcases eq_or_ne k 1 with rfl | hc
    · have hi := c.mpr rfl
      by_cases none_ : text = [] <;> simp [hi,none_]
    rcases eq_or_ne k 29 with rfl | hd
    · simp [d.mpr rfl]
    rcases eq_or_ne k 15 with rfl | he
    · simp [e.mpr rfl]
    simp [show i ≠ 0x6ffffffb from fun h => ha (a.mp h),show i ≠ 14 from fun h => hb (b.mp h),show i ≠ 1 from fun h => hc (c.mp h),
      show i ≠ 29 from fun h => hd (d.mp h),show i ≠ 15 from fun h => he (e.mp h),hb,hc,hd,he]

/-- Both read the same entries. -/
theorem tags_same {d : List Std.U8} {n : Nat} {g : Shdr} {xs : List Dyn} (count : xs.length * 16 = g.sh_size.val)
    (rows : Table 16 DynOf d g.sh_offset.val xs) :
    SharedFile.tags .x86 (bytes d) (section_ n g) = (xs.takeWhile fun x => x.d_tag.val ≠ 0).map tag := by
  have num (b : ByteArray) (p n : Nat) : Machine.read .x86 b p n = number b p n := Relr.Elf.Format.number_little {} b p n rfl
  unfold SharedFile.tags
  simp only [num,show Machine.word .x86 = 8 from rfl]
  have all : ((List.range ((section_ n g).size/(2*8))).map fun i => (number (bytes d) ((section_ n g).start+2*8*i) 8,number (bytes d) ((section_ n g).start+2*8*i+8) 8)) =
      xs.map tag := by
    have size : (section_ n g).size/(2*8) = xs.length := by show g.sh_size.val/16 = _; omega
    rw [size]
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map,List.getElem?_map]
    by_cases h : i < xs.length
    · rw [List.getElem?_range h,List.getElem?_eq_getElem h]
      refine congrArg some ?_
      have row := rows.row i xs[i] (List.getElem?_eq_getElem h)
      have room : g.sh_offset.val + i*16 + 16 ≤ d.length := by have := rows.fits; omega
      have place : (section_ n g).start+2*8*i = g.sh_offset.val+i*16 := by show g.sh_offset.val+2*8*i = _; omega
      dsimp only
      rw [place]
      refine Prod.ext ?_ ?_
      · show number (bytes d) (g.sh_offset.val+i*16+0) 8 = xs[i].d_tag.bv.toNat
        rw [number_field d room 0 8 (by decide)]
        have t : xs[i].d_tag.bv.toInt = _ := row.tag
        have t := BitVec.eq_of_toInt_eq t
        rw [t,BitVec.toNat_ofNat]
        refine (Nat.mod_eq_of_lt ?_).symm
        refine Nat.lt_of_lt_of_le (below _) (Nat.le_trans (Nat.pow_le_pow_right (n := 256) (i := _) (j := 8) (by decide) ?_) (by decide))
        simp [field]
      · exact (number_field d room 8 8 (by decide)).trans row.value.symm
    · simp [h]
  rw [all,List.takeWhile_map]
  congr 1
  refine congrArg (fun p => xs.takeWhile p) (funext fun x => ?_)
  have := tag_iff x 0 (by decide)
  by_cases h : (tag x).1 = 0
  · simp [h,this.mpr h]
  · simp [h,show x.d_tag.val ≠ 0 from fun e => h (this.mp e)]

theorem letters_empty (t : List Std.U8) : letters t = "" ↔ t = [] :=
  ⟨fun h => letters_inj (h.trans (by rfl : "" = letters [])),fun h => by rw [h]; rfl⟩

theorem mapM_all {α β : Type} {f : α → CoreLink.Result β} {g : α → β} (is : ∀ a b, f a = .ok b → b = g a) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ys = xs.map g
  | [], ys, ok => by cases ok; rfl
  | x :: xs, ys, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨zs,rest,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    rw [is _ _ first,mapM_all is rest]; rfl

/-- What Bald and the reference say about the library itself. The dynamic section has at most one own name and one search path of each kind. -/
theorem identity_ok {d : List Std.U8} {f : FileInfo} {n k : Nat} {g t : Shdr} {xs : List Dyn} {strings fallback : List Std.U8}
    (isDyn : f.sections.toList.find? (·.kind == 6) = some (section_ n g)) (linked : f.sections[g.sh_link.val]? = some (section_ k t))
    (count : xs.length * 16 = g.sh_size.val) (rows : Table 16 DynOf d g.sh_offset.val xs)
    (text : strings = field d t.sh_offset.val t.sh_size.val ∨ t.sh_size.val = 0)
    (once : ∀ i ∈ [14,15,29], ((SharedFile.tags .x86 (bytes d) (section_ n g)).filter (·.1 == i)).length ≤ 1)
    {own needed path} (run : SharedFile.identity .x86 (letters fallback) (bytes d) f = .ok (own,needed,path)) :
    let x := Says.nothing.all false strings xs
    letters (x.soname.getD fallback) = own ∧ x.needed.map letters = needed.filter (· != "") ∧
      (if x.runpath = [] then x.rpath else x.runpath).map letters = (path.map fun p => (p.toList.splitOn ':').map String.ofList).getD [] := by
  have name_ {v m} (ok : nameText (bytes d) (section_ k t) v = .ok m) : m = letters (spelled strings v) := by
    rcases text with text | none_
    · exact (text_ok (s := section_ k t) text ok).2
    · have := (text_ok (s := section_ k t) rfl ok).1
      have size : (section_ k t).size = 0 := none_
      simp only [field,List.length_take,size] at this
      omega
  unfold SharedFile.identity at run
  rw [isDyn] at run
  dsimp only at run
  rw [show (section_ n g).link = g.sh_link.val from rfl,linked] at run
  dsimp only at run
  obtain ⟨h1,h2,h3,h4⟩ := all_texts strings (xs.takeWhile fun x => x.d_tag.val ≠ 0) .nothing
  rw [← tags_same (n := n) count rows] at h1 h2 h3 h4
  generalize SharedFile.tags .x86 (bytes d) (section_ n g) = ts at run once h1 h2 h3 h4
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨libs,r1,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨way,r2,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨mine,r3,run⟩ : ∃ mine, (match (ts.filter (·.1 == 14)).getLast? with
        | some z => nameText (bytes d) (section_ k t) z.2
        | none => .ok "") = .ok mine ∧
      (pure (if mine.isEmpty = true then letters fallback else mine,libs,way) : CoreLink.Result _) = .ok (own,needed,path) := by
    cases last : (ts.filter (·.1 == 14)).getLast? <;> rw [last] at run <;> exact CoreLink.bind_ok.mp run
  have single (i : Nat) (mem : i ∈ [14,15,29]) : ts.filter (·.1 == i) = (ts.find? (·.1 == i)).toList := by
    have few := once i mem
    rw [← List.head?_filter]
    generalize ts.filter (·.1 == i) = ys at few
    match ys, few with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, few => simp at few
  cases run
  have needs_ := mapM_all (g := fun t : Nat × Nat => letters (spelled strings t.2)) (fun _ _ ok => name_ ok) r1
  dsimp only
  unfold Says.all
  rw [h1,h2,h3,h4]
  unfold texts
  rw [single 14 (by simp),single 15 (by simp),single 29 (by simp)]
  refine ⟨?_,?_,?_⟩
  · rw [single 14 (by simp)] at r3
    cases one : ts.find? (·.1 == 14) with
    | none =>
      rw [one] at r3
      cases r3
      rfl
    | some z =>
      rw [one] at r3
      have r3 := name_ r3
      by_cases none_ : spelled strings z.2 = []
      · have : mine = "" := r3.trans ((letters_empty _).mpr none_)
        rw [this]
        simp [none_,Says.nothing]
      · have : ¬ mine.isEmpty = true := by
          rw [String.isEmpty_iff,r3,letters_empty]; exact none_
        rw [ite_eq_right this,r3]
        simp [none_]
  · rw [needs_]
    show (([] : List (List Std.U8)) ++ _).map letters = _
    rw [List.nil_append,List.filter_map,List.map_map,List.filter_map]
    congr 1
    refine congrArg (fun p => List.filter p _) (funext fun z => ?_)
    have := letters_empty (spelled strings z.2)
    by_cases e : spelled strings z.2 = []
    · simp [e,show letters ([] : List Std.U8) = "" from rfl]
    · simp [e,show letters (spelled strings z.2) ≠ "" from fun h => e (this.mp h)]
  · show (if ([] : List (List Std.U8)) ++ _ = [] then [] ++ _ else [] ++ _).map letters = _
    have some_ (t : List Std.U8) : parts [] t ≠ [] := by
      intro none_
      have := congrArg (List.map letters) none_
      rw [folders_split,List.map_nil,List.map_eq_nil_iff,List.splitOn_eq_splitOnP] at this
      exact List.splitOnPPrepend_ne_nil _ _ _ this
    simp only [List.nil_append]
    cases one : ts.find? (·.1 == 29) with
    | some z =>
      rw [one] at r2
      obtain ⟨p,r4,is⟩ := CoreLink.bind_ok.mp (show (nameText (bytes d) (section_ k t) z.2 >>= fun p => pure (some p)) = .ok path from r2)
      cases is
      simp [some_,folders_split,name_ r4]
    | none =>
      rw [one] at r2
      cases two : ts.find? (·.1 == 15) with
      | none => rw [two] at r2; cases r2; rfl
      | some z =>
        rw [two] at r2
        obtain ⟨p,r4,is⟩ := CoreLink.bind_ok.mp (show (nameText (bytes d) (section_ k t) z.2 >>= fun p => pure (some p)) = .ok path from r2)
        cases is
        simp [folders_split,name_ r4]

#print axioms identity_ok
#print axioms tags_same
#print axioms all_texts

end bald_dynamic
