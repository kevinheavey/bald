import MachoRelocWorld
import MachoLinkBaldStrings
import LinkBytes

/-! Strings: Bald's pieces against the claim's. A piece of Bald's can have several strings, and then all of them move together. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open MachoLink (Resolved Section)
open MachoLink.Bald (Numbered)
namespace MachoRelocRuns
open MachoTargets (Object Sect Entry type shared)
open MachoRelocStrings MachoRelocApart MachoRelocWorld
open MachoRelocLookups (targets)
set_option linter.unusedSimpArgs false

/-- Bald's piece `p` has the bytes of the claim's section from its address on, and whole strings. -/
structure Run (x : Object) (p : Sect) (s : Section) : Prop where
  strings : s.flags%256 = 2
  low : s.address ≤ p.addr.val
  high : p.addr.val+p.size.val ≤ s.address+s.size
  bytes : ∀ b, bald_macho_input.MachoObject.section_bytes x p = ok b → ∀ i < p.size.val, b.val[i]? = some 0#u8 ↔ s.data.get! (p.addr.val-s.address+i) = 0
  starts : p.addr.val = s.address ∨ s.data.get! (p.addr.val-s.address-1) = 0
  ends : 0 < p.size.val → s.data.get! (p.addr.val+p.size.val-s.address-1) = 0

/-- **The same check.** For an address `a` in the piece and any `t` of the section. -/
theorem within_joined {x : Object} {p : Sect} {s : Section} (run : Run x p s) {b : Slice Std.U8} (held : bald_macho_input.MachoObject.section_bytes x p = ok b)
    {a t : Nat} (from_ : p.addr.val ≤ a) (to_ : a < p.addr.val+p.size.val) (low : s.address ≤ t) :
    Within p b.val a t ↔ MachoLink.Read.Joined s.data (a-s.address) (t-s.address) := by
  have start := run.low
  have stop := run.high
  have same := run.bytes b held
  have own : min (a-p.addr.val) (p.size.val-1) = a-p.addr.val := by omega
  unfold Within MachoLink.Read.Joined Joined
  simp only [own]
  constructor
  · rintro ⟨one,two,joined⟩
    split at joined
    · rename_i h
      rw [ite_eq_left (by omega)]
      intro i i1 i2 zero
      exact joined (i-(p.addr.val-s.address)) (by omega) (by omega) ((same _ (by omega)).mpr (by rwa [show p.addr.val-s.address+(i-(p.addr.val-s.address)) = i by omega]))
    · rename_i h
      rw [ite_eq_right (by omega)]
      intro i i1 i2 zero
      exact joined (i-(p.addr.val-s.address)) (by omega) (by omega) ((same _ (by omega)).mpr (by rwa [show p.addr.val-s.address+(i-(p.addr.val-s.address)) = i by omega]))
  · intro joined
    split at joined
    · rename_i h
      have one : p.addr.val ≤ t := by
        by_contra before
        rcases run.starts with first | first
        · omega
        · exact joined (p.addr.val-s.address-1) (by omega) (by omega) first
      refine ⟨one,by omega,?_⟩
      rw [ite_eq_left (by omega)]
      intro i i1 i2 zero
      exact joined (p.addr.val-s.address+i) (by omega) (by omega) ((same i (by omega)).mp zero)
    · rename_i h
      have two : t ≤ p.addr.val+p.size.val := by
        by_contra beyond
        exact joined (p.addr.val+p.size.val-s.address-1) (by omega) (by omega) (run.ends (by omega))
      refine ⟨by omega,two,?_⟩
      rw [ite_eq_right (by omega)]
      intro i i1 i2 zero
      exact joined (p.addr.val-s.address+i) (by omega) (by omega) ((same i (by omega)).mp zero)

/-- **What reading, cutting and layout owe about the strings of an object.** -/
structure Strings (C : RelocContext) (w : World) (o : bald_macho_ids.ObjectId) (f : Nat) (x : Object) : Prop where
  run : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → p.flags.val % 256 = 2 → ∃ s atoms first,
    Numbered w.l.pieces w.l.job.resolved f p.input_section.val s atoms first ∧ Run x p s
  small : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → p.addr.val+p.size.val < 2^63
  kinds : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → ∃ s, (w.l.files[f]?).bind (·.sections[p.input_section.val]?) = some s ∧
    (s.flags%256 = 2 ↔ p.flags.val % 256 = 2)
  /-- A piece has its own places. -/
  own : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → p.flags.val % 256 = 2 → ∀ t, p.addr.val ≤ t → t < p.addr.val+p.size.val → Holds x p t q
  /-- Every place that the claim has in a string is in a piece, and the other way round. -/
  found : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → p.flags.val % 256 = 2 → ∀ t,
    (w.l.pieces.locate w.l.job.resolved f p.input_section.val t).isSome = true ↔ ∃ q' : bald_macho_ids.InputSectionId, Holds x p t q'.val
  /-- It went where the image has it. -/
  went : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → p.flags.val % 256 = 2 → ∀ (t : Nat) (q' : bald_macho_ids.InputSectionId) (p' : Sect) (i off : Nat),
    Holds x p t q'.val → x.sections.val[q'.val]? = some p' → w.l.pieces.locate w.l.job.resolved f p.input_section.val t = some (i,off) →
    ∀ v, (∃ b, w.im.at i = some b ∧ v = b+off) ↔ ∃ start, MachoTargets.Went (targets C) o q' start ∧ v = start+(t-p'.addr.val)

/-- What the symbol says about its piece, in both. -/
structure Placed (x : Object) (i : Nat) (y : Entry) (file : MachoLink.ObjectFile) (s : MachoLink.Symbol) : Prop where
  arch : file.arch = .x64 ↔ x.cputype.val = 16777223
  weak : s.desc &&& 0x80 ≠ 0 ↔ y.n_desc.val/2^7 % 2 = 1
  piece : ∀ (k : bald_macho_ids.InputSectionId) (p : Sect), x.sym_sect.val[i]? = some k → x.sections.val[k.val]? = some p → type y = 7 →
    s.location = .inside p.input_section.val ∧ p.addr.val ≤ y.n_value.val ∧ (p.flags.val % 256 = 2 → y.n_value.val < p.addr.val+p.size.val)

variable {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {f j : Nat} {i : Std.U32} {x : Object} {y : Entry} {id : bald_macho_names.NameId}
  {file : MachoLink.ObjectFile} {s : MachoLink.Symbol}

/-- A symbol whose offsets count from itself. -/
theorem plain_is (same : Same C w o f j y id file s) (placed : Placed x i.val y file s) (strings : Strings C w o f x)
    (sect : type y = 7 → ∃ k p, x.sym_sect.val[i.val]? = some k ∧ x.sections.val[k.val]? = some p) (no : ¬(Counts x y ∧ ∃ k p, x.sym_sect.val[i.val]? = some k ∧
      x.sections.val[k.val]? = some p ∧ p.flags.val % 256 = 2)) (behind : Nat) (a : Int) : w.l.pieces.apart w.l.job.resolved f j behind a = none := by
  have none_ : ∀ a, w.l.pieces.string w.l.job.resolved f j a = none := by
    intro a
    have held : w.l.job.resolved.files[f]? = some file := same.file
    unfold MachoLink.Pieces.string
    simp only [held,same.symbol,Option.bind_eq_bind,Option.bind_some]
    cases place : s.location with
    | inside k =>
      have at_ := same.location
      rw [place] at at_
      obtain ⟨q,p,own,at_p⟩ := sect at_
      obtain ⟨inside,_⟩ := placed.piece q p own at_p at_
      rw [place] at inside
      cases inside
      obtain ⟨sc,has,kind⟩ := strings.kinds q.val p at_p
      have has : file.sections[p.input_section.val]? = some sc := by
        have : (w.l.files[f]?) = some file := same.file
        rw [this] at has; exact has
      simp only [has,Option.bind_some]
      have guard : (!MachoLink.isStrings sc || s.external && (file.arch == .x64 || s.desc &&& 0x80 != 0)) = true := by
        by_cases strings : p.flags.val % 256 = 2
        · have counts : ¬Counts x y := fun h => no ⟨h,q,p,own,at_p,strings⟩
          unfold Counts MachoTargets.weak at counts
          have : shared y ∧ (y.n_desc.val/2^7 % 2 = 1 ∨ x.cputype.val = 16777223) := by
            by_contra h; exact counts ⟨at_,fun g => h ⟨g.1,g.2.imp And.right (fun e => e)⟩⟩
          rw [← same.external,← placed.arch,← placed.weak] at this
          rcases this.2 with h | h
          · simp [this.1,h]
          · simp [this.1,h]
        · have : ¬sc.flags%256 = 2 := mt kind.mp strings
          simp [MachoLink.isStrings,MachoLink.Section.type,this]
      simp [guard]
    | _ => rfl
  simp [MachoLink.Pieces.apart,MachoLink.Pieces.stays,MachoLink.Pieces.other,none_]

/-- At most one piece has a place. -/
theorem holds_one {x : Object} {p : Sect} {t q q' : Nat} (one : Holds x p t q) (two : Holds x p t q') : q = q' := by
  obtain ⟨n,at_,same_,low,_,next⟩ := one
  obtain ⟨n',at',same',low',_,next'⟩ := two
  rcases Nat.lt_trichotomy q q' with h | h | h
  · have := next q' n' h at' same'; omega
  · exact h
  · have := next' q n h at_ same_; omega

/-- Where the image has a place of the claim's section `k`. -/
def there (w : World) (f k t : Nat) : Option Nat :=
  (w.l.pieces.locate w.l.job.resolved f k t).bind fun io => (w.im.at io.1).map (·+io.2)

/-- Bald's pieces say the same, for another piece than the symbol's. -/
def Elsewhere (C : RelocContext) (o : bald_macho_ids.ObjectId) (x : Object) (k : bald_macho_ids.InputSectionId) (p : Sect) (t v : Nat) : Prop :=
  ∃ (q : bald_macho_ids.InputSectionId) (p' : Sect) (start : Nat), q ≠ k ∧ Holds x p t q.val ∧ x.sections.val[q.val]? = some p' ∧
    MachoTargets.Went (targets C) o q start ∧ v = start+(t-p'.addr.val)

/-- **A place in another string.** Either both say where it went, or it is in the symbol's piece and kept its distance. -/
theorem place_is (strings : Strings C w o f x) {k : bald_macho_ids.InputSectionId} {p : Sect} (at_p : x.sections.val[k.val]? = some p)
    (kind : p.flags.val % 256 = 2) {a S : Nat} (low : p.addr.val ≤ a) (high : a < p.addr.val+p.size.val) (home : there w f p.input_section.val a = some S) (t : Nat) :
    (∀ v, there w f p.input_section.val t = some v ↔ Elsewhere C o x k p t v) ∨
      (∀ v, ¬Elsewhere C o x k p t v) ∧ ∃ v, there w f p.input_section.val t = some v ∧ (v : Int) = S+((t : Int)-a) := by
  have found := strings.found k.val p at_p kind t
  cases to_ : w.l.pieces.locate w.l.job.resolved f p.input_section.val t with
  | none =>
    refine .inl fun v => ⟨fun h => by simp [there,to_] at h,?_⟩
    rintro ⟨q,_,_,_,holds,_⟩
    have := found.mpr ⟨q,holds⟩
    simp [to_] at this
  | some io =>
    obtain ⟨i,off⟩ := io
    obtain ⟨q,holds⟩ := found.mp (by simp [to_])
    obtain ⟨p',at',_⟩ := id holds
    have went := strings.went k.val p at_p kind t q p' i off holds at' to_
    have is (v : Nat) : there w f p.input_section.val t = some v ↔ ∃ start, MachoTargets.Went (targets C) o q start ∧ v = start+(t-p'.addr.val) := by
      rw [← went v]
      simp only [there,to_,Option.bind_some,Option.map_eq_some_iff]
      exact ⟨fun ⟨b,h,e⟩ => ⟨b,h,e.symm⟩,fun ⟨b,h,e⟩ => ⟨b,h,e.symm⟩⟩
    by_cases mine : q = k
    · subst mine
      cases Option.some.inj (at_p.symm.trans at')
      refine .inr ⟨?_,?_⟩
      · rintro v ⟨q',_,_,ne,holds',_⟩
        exact ne (UScalar.eq_of_val_eq (holds_one holds' holds))
      · have own := strings.own q.val p at_p kind a low high
        cases from_ : w.l.pieces.locate w.l.job.resolved f p.input_section.val a with
        | none => simp [there,from_] at home
        | some from' =>
          obtain ⟨i0,off0⟩ := from'
          simp only [there,from_,Option.bind_some,Option.map_eq_some_iff] at home
          obtain ⟨b0,h0,e0⟩ := home
          obtain ⟨start,moved,e⟩ := (strings.went q.val p at_p kind a q p i0 off0 own at_p from_ S).mp ⟨b0,h0,e0.symm⟩
          refine ⟨start+(t-p.addr.val),(is _).mpr ⟨start,moved,rfl⟩,?_⟩
          obtain ⟨n,n_at,_,n_low,_⟩ := holds
          cases Option.some.inj (at_p.symm.trans n_at)
          omega
    · refine .inl fun v => (is v).trans ⟨?_,?_⟩
      · rintro ⟨start,moved,e⟩; exact ⟨q,p',start,mine,holds,at',moved,e⟩
      · rintro ⟨q',p'',start,_,holds',at'',moved,e⟩
        cases UScalar.eq_of_val_eq (holds_one holds' holds)
        cases Option.some.inj (at'.symm.trans at'')
        exact ⟨start,moved,e⟩

/-- **A symbol in a string**, for Bald and for the claim. -/
structure Text (C : RelocContext) (w : World) (o : bald_macho_ids.ObjectId) (f j : Nat) (i : Std.U32) (x : Object) (y : Entry) (file : MachoLink.ObjectFile)
    (s : MachoLink.Symbol) (k : bald_macho_ids.InputSectionId) (p : Sect) (b : Slice Std.U8) (sc : Section) (atoms : Array MachoLink.Atom) (first S : Nat) : Prop where
  strings : Strings C w o f x
  at_p : x.sections.val[k.val]? = some p
  kind : p.flags.val % 256 = 2
  held : bald_macho_input.MachoObject.section_bytes x p = ok b
  numbered : Numbered w.l.pieces w.l.job.resolved f p.input_section.val sc atoms first
  run : Run x p sc
  counted : MachoLink.Bald.Counted w.l.job.resolved f p.input_section.val sc file j s
  value : s.value = y.n_value.val
  low : p.addr.val ≤ y.n_value.val
  high : y.n_value.val < p.addr.val+p.size.val
  home : there w f p.input_section.val y.n_value.val = some S

variable {k : bald_macho_ids.InputSectionId} {p : Sect} {b : Slice Std.U8} {sc : Section} {atoms : Array MachoLink.Atom} {first S : Nat}

/-- Bald computes addresses modulo 2^64. -/
theorem wraps {v n : Int} (low : -2^63 ≤ n) (positive : 0 ≤ v) (high : v+n < 2^64) : (0 ≤ v+n → (((v+n)%2^64).toNat : Int) = v+n) ∧ (v+n < 0 → 2^63 ≤ ((v+n)%2^64).toNat) := by
  constructor
  · intro h; omega
  · intro h; omega

/-- Both know when an offset stays in the string. -/
theorem stays_same (text : Text C w o f j i x y file s k p b sc atoms first S) {n : Int} (low : -2^63 ≤ n) (high : (y.n_value.val : Int)+n < 2^64) :
    Within p b.val y.n_value.val (((y.n_value.val : Int)+n)%2^64).toNat ↔ w.l.pieces.stays w.l.job.resolved f j n = true := by
  rw [MachoLink.Bald.stays_joined text.numbered text.counted,text.value]
  obtain ⟨plain,neg⟩ := wraps low (Int.natCast_nonneg _) high
  have small := text.strings.small _ _ text.at_p
  have start := text.run.low
  have stop := text.run.high
  generalize ((y.n_value.val : Int)+n)%2^64 = m at plain neg ⊢
  generalize t_is : m.toNat = t at plain neg ⊢
  by_cases before : (y.n_value.val : Int)+n < 0
  · have := neg before
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have := h.2.1; omega
    · omega
  · have t_is := plain (by omega)
    rw [show ((y.n_value.val : Int)+n-sc.address).toNat = t-sc.address by omega]
    constructor
    · intro h
      have one := h.1
      have two := h.2.1
      exact ⟨by omega,by omega,(within_joined text.run text.held text.low text.high (by omega)).mp h⟩
    · rintro ⟨one,two,joined⟩
      exact (within_joined text.run text.held text.low text.high (by omega)).mpr joined

/-- Where the claim has an offset that leaves the string, if anywhere. -/
theorem other_there (text : Text C w o f j i x y file s k p b sc atoms first S) {n : Int} (low : -2^63 ≤ n) (high : (y.n_value.val : Int)+n < 2^64)
    (leaves : w.l.pieces.stays w.l.job.resolved f j n = false) :
    ((w.l.pieces.other w.l.job.resolved f j n).bind fun io => (w.im.at io.1).map (·+io.2)) =
      there w f p.input_section.val (((y.n_value.val : Int)+n)%2^64).toNat ∧
    ((w.l.pieces.other w.l.job.resolved f j n).isSome = true ↔ ∃ q : bald_macho_ids.InputSectionId, Holds x p (((y.n_value.val : Int)+n)%2^64).toNat q.val) := by
  rw [MachoLink.Bald.other_locate text.numbered text.counted leaves,text.value]
  obtain ⟨plain,neg⟩ := wraps low (Int.natCast_nonneg _) high
  have found := text.strings.found _ _ text.at_p text.kind
  generalize ((y.n_value.val : Int)+n)%2^64 = m at plain neg ⊢
  generalize t_is : m.toNat = t at plain neg ⊢
  by_cases before : (y.n_value.val : Int)+n < 0
  · have big := neg before
    have no : ¬∃ q : bald_macho_ids.InputSectionId, Holds x p t q.val := by
      rintro ⟨q,p',at',same,_,high',_⟩
      have := text.strings.small q.val p' at'
      omega
    have none_ := mt (found t).mp no
    have none_ : w.l.pieces.locate w.l.job.resolved f p.input_section.val t = none := by simpa using none_
    simp only [before,ite_true]
    exact ⟨by simp [there,none_],by simp [no]⟩
  · have t_is := plain (by omega)
    rw [ite_eq_right before,show ((y.n_value.val : Int)+n).toNat = t by omega]
    exact ⟨rfl,found t⟩

/-- The claim's context, for a field so far behind the symbol that is taken away. -/
abbrev here (w : World) (f : Nat) (c : MachoLink.Meaning.Choice) (behind : Nat) : MachoLink.Reloc.Context := w.l.context w.seen w.im f c behind

theorem offset_is {c : MachoLink.Meaning.Choice} {behind : Nat} {S n : Int} : (here w f c behind).offset j S n =
    (((w.l.pieces.apart w.l.job.resolved f j behind n).bind fun (io : Nat × Int) => (w.im.at io.1).map fun (a : Nat) => (a : Int)+io.2)).getD (S+n) := by
  unfold MachoLink.Reloc.Context.offset
  congr 1
  simp only [here,MachoLink.Meaning.Link.context]
  cases w.l.pieces.apart w.l.job.resolved f j behind n with
  | none => rfl
  | some io => cases h : w.im.at io.1 <;> simp [h]

/-- A place in another piece isn't in the symbol's string, and its address is small. -/
theorem elsewhere_out (text : Text C w o f j i x y file s k p b sc atoms first S) {t v : Nat} (at_ : Elsewhere C o x k p t v) :
    (Within p b.val y.n_value.val t ∨ ¬Stays p b.val y.n_value.val t) ∧ v < 2^64 := by
  obtain ⟨q,p',start,ne,holds,at',went,e⟩ := at_
  constructor
  · by_cases stays : Stays p b.val y.n_value.val t
    · obtain ⟨one,two | two⟩ := stays
      · have mine := text.strings.own _ _ text.at_p text.kind t one two
        exact absurd (UScalar.eq_of_val_eq (holds_one holds mine)) ne
      · exact .inl two
    · exact .inr stays
  · have : start < 2^62 := by obtain ⟨_,_,_,_,_,h⟩ := went; exact h
    have := text.strings.small _ _ at'
    obtain ⟨_,at'',_,low,high,_⟩ := holds
    cases Option.some.inj (at'.symm.trans at'')
    omega

/-- **An offset from a symbol leads to the same address**, for an instruction or a pointer. -/
theorem plus_offset (text : Text C w o f j i x y file s k p b sc atoms first S) (row : MachoKnown.Row (targets C) o x i y) (counts : Counts x y)
    (own : x.sym_sect.val[i.val]? = some k) (cut : Cut x) (settled : Settled C o x) (c : MachoLink.Meaning.Choice) {a : Std.I64} (nonzero : a ≠ 0#i64) :
    ∃ u, RelocContext.symbol_plus C o (some i) a = ok u ∧ (∀ v ∈ u, v.val < 2^64) ∧
      (u.map fun v => (v.val : Int)).getD (S+a.val) = (here w f c 0).offset j S a.val := by
  obtain ⟨u,run,is⟩ := plus_is row cut settled a
  refine ⟨u,run,fun v _ => v.bv.isLt,?_⟩
  have low : -2^63 ≤ a.val := a.bv.le_toInt
  have high : a.val < 2^63 := a.bv.toInt_lt
  have small := text.strings.small _ _ text.at_p
  have fits : (y.n_value.val : Int)+a.val < 2^64 := by have := text.high; omega
  have target : (Std.U64.wrapping_add_signed y.n_value a).val = (((y.n_value.val : Int)+a.val)%2^64).toNat := by
    change (BitVec.ofInt 64 (y.n_value.val+a.val)).toNat = _
    rw [BitVec.toNat_ofInt]; rfl
  rw [target] at is
  have stays := stays_same text low fits
  have there_ := other_there text low fits
  generalize t_is : (((y.n_value.val : Int)+a.val)%2^64).toNat = t at is stays there_
  -- What Bald finds.
  have leads (v : Std.U64) : u = some v ↔ ¬Stays p b.val y.n_value.val t ∧ Elsewhere C o x k p t v.val := by
    rw [is v]
    constructor
    · rintro ⟨_,_,k',own',p1,b1,q,p',start,at1,kind,held,leaves,ne,holds,at',went,e⟩
      cases Option.some.inj (own.symm.trans own')
      cases Option.some.inj (text.at_p.symm.trans at1)
      cases MachoRelocSites.ok_inj (text.held.symm.trans held)
      exact ⟨leaves,q,p',start,ne,holds,at',went,e⟩
    · rintro ⟨leaves,q,p',start,ne,holds,at',went,e⟩
      exact ⟨nonzero,counts,k,own,p,b,q,p',start,text.at_p,text.kind,text.held,leaves,ne,holds,at',went,e⟩
  rw [offset_is]
  unfold MachoLink.Pieces.apart
  simp only [Int.natCast_zero,Int.add_zero,Bool.or_self,Int.sub_zero]
  by_cases stay : w.l.pieces.stays w.l.job.resolved f j a.val = true
  · have out : u = none := by
      cases u with
      | none => rfl
      | some v => 
        have inside := stays.mpr stay
        exact absurd ⟨inside.1,.inr inside⟩ ((leads v).mp rfl).1
    simp [stay,out]
  · have stay : w.l.pieces.stays w.l.job.resolved f j a.val = false := by simpa using stay
    obtain ⟨at_,some_⟩ := there_ stay
    have outside : ¬Within p b.val y.n_value.val t := by rw [stays,stay]; simp
    have claim : ((if w.l.pieces.stays w.l.job.resolved f j a.val = true then none else match w.l.pieces.other w.l.job.resolved f j a.val with
        | some p => some (p.1,(p.2 : Int))
        | none => Option.map (fun p => (p.1,(p.2 : Int))) (w.l.pieces.other w.l.job.resolved f j a.val)).bind
          fun (io : Nat × Int) => (w.im.at io.1).map fun (a : Nat) => (a : Int)+io.2) = (there w f p.input_section.val t).map (fun (v : Nat) => (v : Int)) := by
      rw [stay,← at_]
      cases w.l.pieces.other w.l.job.resolved f j a.val with
      | none => rfl
      | some io => cases h : w.im.at io.1 <;> simp [h]
    refine Eq.trans ?_ (congrArg (fun q => q.getD ((S : Int)+a.val)) claim).symm
    rcases place_is text.strings text.at_p text.kind text.low text.high text.home t with same | ⟨none_,v,has,e⟩
    · cases u with
      | none =>
        cases h : there w f p.input_section.val t with
        | none => rfl
        | some v =>
          have there_ := (same v).mp h
          obtain ⟨out,lt⟩ := elsewhere_out text there_
          let z : Std.U64 := UScalar.ofNatCore v (by simpa using lt)
          exact absurd ((leads z).mpr ⟨out.resolve_left outside,by simpa [z] using there_⟩) nofun
      | some v =>
        rw [(same v.val).mpr ((leads v).mp rfl).2]
        rfl
    · have out : u = none := by
        cases u with
        | none => rfl
        | some v => exact absurd ((leads v).mp rfl).2 (none_ _)
      rw [out,has]
      simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some]
      -- The place is one that a piece holds.
      obtain ⟨q,p',at',_,_,high',_⟩ : ∃ q : bald_macho_ids.InputSectionId, Holds x p t q.val := (text.strings.found _ _ text.at_p text.kind t).mp (by
        cases h : w.l.pieces.locate w.l.job.resolved f p.input_section.val t with
        | none => simp [there,h] at has
        | some _ => rfl)
      have := text.strings.small _ _ at'
      rcases (show (t : Int) = y.n_value.val+a.val ∨ 2^63 ≤ t by rw [← t_is]; omega) with same | big
      · rw [e]; omega
      · omega

/-- Bald's answer for a difference, once it is known which place is meant. -/
private theorem meant (text : Text C w o f j i x y file s k p b sc atoms first S) {u : Option Std.I128} {t : Nat} {n less : Int} (low : -2^63 ≤ n+less)
    (high : (y.n_value.val : Int)+(n+less) < 2^64) (le : 0 ≤ less ∧ less < 2^62) (t_is : (((y.n_value.val : Int)+(n+less))%2^64).toNat = t)
    (leads : ∀ v, u = some v ↔ ∃ v' : Nat, Elsewhere C o x k p t v' ∧ v.val = (v' : Int)-less) :
    (∀ v ∈ u, -2^65 ≤ v.val ∧ v.val < 2^65) ∧
      (u.map (·.val)).getD (S+n) = ((there w f p.input_section.val t).map fun (v : Nat) => (v : Int)-less).getD (S+n) := by
  have near : ∀ v ∈ u, -2^65 ≤ v.val ∧ v.val < 2^65 := by
    rintro v ⟨⟩
    obtain ⟨v',at_,e⟩ := (leads v).mp rfl
    have := (elsewhere_out text at_).2
    omega
  refine ⟨near,?_⟩
  rcases place_is text.strings text.at_p text.kind text.low text.high text.home t with same | ⟨none_,v,has,e⟩
  · cases u with
    | none =>
      cases h : there w f p.input_section.val t with
      | none => rfl
      | some v =>
        have there_ := (same v).mp h
        obtain ⟨_,lt⟩ := elsewhere_out text there_
        let z : Std.I128 := IScalar.ofIntCore ((v : Int)-less) ⟨by simp; omega,by simp; omega⟩
        exact absurd ((leads z).mpr ⟨v,there_,by simp [z]⟩) nofun
    | some v =>
      obtain ⟨v',at_,e⟩ := (leads v).mp rfl
      rw [(same v').mpr at_]
      exact e
  · have out : u = none := by
      cases u with
      | none => rfl
      | some v => obtain ⟨v',at_,_⟩ := (leads v).mp rfl; exact absurd at_ (none_ _)
    rw [out,has]
    simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some]
    obtain ⟨q,p',at',_,_,high',_⟩ : ∃ q : bald_macho_ids.InputSectionId, Holds x p t q.val := (text.strings.found _ _ text.at_p text.kind t).mp (by
      cases h : w.l.pieces.locate w.l.job.resolved f p.input_section.val t with
      | none => simp [there,h] at has
      | some _ => rfl)
    have := text.strings.small _ _ at'
    rcases (show (t : Int) = y.n_value.val+(n+less) ∨ 2^63 ≤ t by rw [← t_is]; omega) with same | big
    · rw [e]; omega
    · omega

/-- **The same for a difference**, whose field is `behind` the symbol that is taken away as the claim sees it. `same` says which addresses are in one atom. -/
theorem minus_offset (text : Text C w o f j i x y file s k p b sc atoms first S) (row : MachoKnown.Row (targets C) o x i y) (counts : Counts x y)
    (own : x.sym_sect.val[i.val]? = some k) (cut : Cut x) (settled : Settled C o x) {same : Nat → Nat → Prop} (atoms_ : Joins C o same)
    {q : bald_macho_ids.InputSectionId} {source : Sect} (sect_ : x.sections.val[q.val]? = some source) {one two : MachoTargets.Info} (low_ : 0 ≤ one.r_address.val)
    (is : MachoTargets.number two = i.val) {behind : Nat} (small_ : behind < 2^62) (far : ∀ d, Distance x source one d →
      d ≠ 0 ∧ same (spot source one-d) (spot source one) ∧ behind = d ∨ ¬(d ≠ 0 ∧ same (spot source one-d) (spot source one)) ∧ behind = 0)
    (c : MachoLink.Meaning.Choice) (a : Std.I64) :
    ∃ u, RelocContext.symbol_minus C o q one two a = ok u ∧ (∀ v ∈ u, -2^65 ≤ v.val ∧ v.val < 2^65) ∧
      (u.map (·.val)).getD (S+a.val) = (here w f c behind).offset j S a.val := by
  obtain ⟨u,run,d,distance,is⟩ := minus_is row cut settled atoms_ sect_ low_ is a
  refine ⟨u,run,?_⟩
  have low : -2^63 ≤ a.val := a.bv.le_toInt
  have high : a.val < 2^63 := a.bv.toInt_lt
  have small := text.strings.small _ _ text.at_p
  have value : y.n_value.val < 2^62 := by
    obtain ⟨_,_,_,_,_,h⟩ := row.inside counts.1; exact h
  have fits : (y.n_value.val : Int)+a.val < 2^64 := by omega
  have fits' : (y.n_value.val : Int)+(a.val+behind) < 2^64 := by omega
  have target : (Std.U64.wrapping_add_signed y.n_value a).val = (((y.n_value.val : Int)+a.val)%2^64).toNat := by
    change (BitVec.ofInt 64 (y.n_value.val+a.val)).toNat = _
    rw [BitVec.toNat_ofInt]; rfl
  have chosen := far d distance
  -- What Bald finds, in fewer words.
  have leads (v : Std.I128) : u = some v ↔ ∃ (q : bald_macho_ids.InputSectionId) (p' : Sect) (t less start : Nat),
      ¬Within p b.val y.n_value.val (((y.n_value.val : Int)+a.val)%2^64).toNat ∧ ¬Within p b.val y.n_value.val (((y.n_value.val : Int)+(a.val+behind))%2^64).toNat ∧
      q ≠ k ∧ Holds x p t q.val ∧
      (behind ≠ 0 ∧ t = (((y.n_value.val : Int)+(a.val+behind))%2^64).toNat ∧ less = behind ∨
        (behind = 0 ∨ ∀ q' : bald_macho_ids.InputSectionId, ¬Holds x p (((y.n_value.val : Int)+(a.val+behind))%2^64).toNat q'.val) ∧
          t = (((y.n_value.val : Int)+a.val)%2^64).toNat ∧ less = 0) ∧
      x.sections.val[q.val]? = some p' ∧ MachoTargets.Went (targets C) o q start ∧ v.val = (start+(t-p'.addr.val) : Nat)-(less : Int) := by
    rw [is v,target]
    have join : ((((y.n_value.val : Int)+a.val)%2^64).toNat+behind)%2^64 = (((y.n_value.val : Int)+(a.val+behind))%2^64).toNat := by omega
    constructor
    · rintro ⟨_,k',p1,b1,own',at1,_,held,d',d_is,rest⟩
      cases Option.some.inj (own.symm.trans own')
      cases Option.some.inj (text.at_p.symm.trans at1)
      cases MachoRelocSites.ok_inj (text.held.symm.trans held)
      have : d' = behind := by
        rcases chosen with ⟨h,h',e⟩ | ⟨h,e⟩ <;> rcases d_is with ⟨g,g',e'⟩ | ⟨g,e'⟩ <;>
          first | omega | exact (g ⟨h,h'⟩).elim | exact (h ⟨g,g'⟩).elim
      subst this
      simpa only [join] using rest
    · intro rest
      refine ⟨counts,k,p,b,own,text.at_p,text.kind,text.held,behind,chosen,?_⟩
      simpa only [join] using rest
  have stays := stays_same text low fits
  have stays' := stays_same text (show -2^63 ≤ a.val+behind by omega) fits'
  have there_ := other_there text low fits
  have there' := other_there text (show -2^63 ≤ a.val+behind by omega) fits'
  rw [offset_is]
  unfold MachoLink.Pieces.apart
  by_cases stay : (w.l.pieces.stays w.l.job.resolved f j a.val || w.l.pieces.stays w.l.job.resolved f j (a.val+behind)) = true
  · have out : u = none := by
      cases u with
      | none => rfl
      | some v =>
        obtain ⟨_,_,_,_,_,no,no',_⟩ := (leads v).mp rfl
        rcases (Bool.or_eq_true _ _).mp stay with h | h
        · exact absurd (stays.mpr h) no
        · exact absurd (stays'.mpr h) no'
    simp [stay,out]
  · obtain ⟨one_,two_⟩ : w.l.pieces.stays w.l.job.resolved f j a.val = false ∧ w.l.pieces.stays w.l.job.resolved f j (a.val+behind) = false := by simpa using stay
    have outside : ¬Within p b.val y.n_value.val (((y.n_value.val : Int)+a.val)%2^64).toNat := by rw [stays,one_]; simp
    have outside' : ¬Within p b.val y.n_value.val (((y.n_value.val : Int)+(a.val+behind))%2^64).toNat := by rw [stays',two_]; simp
    obtain ⟨at_,_⟩ := there_ one_
    obtain ⟨at',some_⟩ := there' two_
    simp only [one_,two_,Bool.or_self,Bool.false_eq_true,ite_false]
    cases other : w.l.pieces.other w.l.job.resolved f j (a.val+behind) with
    | some io =>
      rw [other] at at' some_
      obtain ⟨q0,holds0⟩ := some_.mp rfl
      have := meant (u := u) (n := a.val) (less := behind) text (by omega) fits' ⟨by omega,by omega⟩ rfl fun v => (leads v).trans ⟨?_,?_⟩
      · refine ⟨this.1,this.2.trans ?_⟩
        rw [← at']
        cases h : w.im.at io.1 <;> simp [h]; omega
      · rintro ⟨q,p',t,less,start,_,_,ne,holds,cases_,at3,went,e⟩
        rcases cases_ with ⟨_,rfl,rfl⟩ | ⟨zero | none_,rfl,rfl⟩
        · exact ⟨_,⟨q,p',start,ne,holds,at3,went,rfl⟩,e⟩
        · subst zero
          simp only [Int.natCast_zero,Int.add_zero] at holds ⊢
          exact ⟨_,⟨q,p',start,ne,holds,at3,went,rfl⟩,by simpa using e⟩
        · exact absurd holds0 (none_ q0)
      · rintro ⟨v',⟨q,p',start,ne,holds,at3,went,rfl⟩,e⟩
        by_cases zero : behind = 0
        · subst zero
          simp only [Int.natCast_zero,Int.add_zero] at holds e outside' ⊢
          exact ⟨q,p',_,0,start,outside,outside',ne,holds,.inr ⟨.inl trivial,rfl,rfl⟩,at3,went,by simpa using e⟩
        · exact ⟨q,p',_,behind,start,outside,outside',ne,holds,.inl ⟨zero,rfl,rfl⟩,at3,went,e⟩
    | none =>
      rw [other] at some_
      have no : ∀ q' : bald_macho_ids.InputSectionId, ¬Holds x p (((y.n_value.val : Int)+(a.val+behind))%2^64).toNat q'.val := fun q' h => by
        have := some_.mpr ⟨q',h⟩; simp at this
      have := meant (u := u) (n := a.val) (less := 0) text (by omega) (by omega) ⟨by omega,by omega⟩ rfl fun v => (leads v).trans ⟨?_,?_⟩
      · refine ⟨this.1,this.2.trans ?_⟩
        simp only [Int.add_zero,Int.sub_zero]
        rw [← at_]
        cases w.l.pieces.other w.l.job.resolved f j a.val with
        | none => rfl
        | some io => cases h : w.im.at io.1 <;> simp [h]
      · simp only [Int.add_zero,Int.sub_zero]
        rintro ⟨q,p',t,less,start,_,_,ne,holds,cases_,at3,went,e⟩
        rcases cases_ with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
        · exact absurd holds (no q)
        · exact ⟨_,⟨q,p',start,ne,holds,at3,went,rfl⟩,by simpa using e⟩
      · simp only [Int.add_zero,Int.sub_zero]
        rintro ⟨v',⟨q,p',start,ne,holds,at3,went,rfl⟩,e⟩
        exact ⟨q,p',_,0,start,outside,outside',ne,holds,.inr ⟨.inr no,rfl,rfl⟩,at3,went,by simpa using e⟩

/-! ### Any symbol -/

/-- The symbol's piece is one of strings, and offsets from it can lead to others. -/
def Stringy (x : Object) (i : Nat) (y : Entry) : Prop := Counts x y ∧ ∃ k p, x.sym_sect.val[i]? = some k ∧ x.sections.val[k.val]? = some p ∧ p.flags.val % 256 = 2

/-- The parts of `Text` for such a symbol, whose address the claim knows. -/
theorem text_is (same : Same C w o f j y id file s) (placed : Placed x i.val y file s) (strings : Strings C w o f x) (cut : Cut x) (stringy : Stringy x i.val y)
    {c : MachoLink.Meaning.Choice} {via} {d : MachoLink.Reloc.Resolved} (known : w.l.resolve w.im w.seen.view.base c (w.l.job.resolved.referent f j) via = some d) :
    ∃ k p b sc atoms first S, x.sym_sect.val[i.val]? = some k ∧ Text C w o f j i x y file s k p b sc atoms first S ∧ d.home = .image (S : Nat) := by
  obtain ⟨counts,k,p,own,at_p,kind⟩ := stringy
  obtain ⟨location,low,high⟩ := placed.piece k p own at_p counts.1
  obtain ⟨sc,atoms,first,numbered,run⟩ := strings.run k.val p at_p kind
  obtain ⟨b,held,_⟩ := cut.held p (List.mem_of_getElem? at_p) kind
  have value := same.value
  have guard : (s.external && (file.arch == .x64 || s.desc &&& 0x80 != 0)) = false := by
    have no := counts.2
    unfold MachoTargets.weak at no
    rw [← same.external,← placed.arch,← placed.weak] at no
    cases e : s.external with
    | false => rfl
    | true =>
      have no : ¬((type y = 7 ∧ s.desc &&& 0x80 ≠ 0) ∨ file.arch = .x64) := fun h => no ⟨e,h⟩
      have one : ¬file.arch = .x64 := fun h => no (.inr h)
      have two : s.desc &&& 0x80 = 0 := by by_contra h; exact no (.inl ⟨counts.1,h⟩)
      simp [one,two]
  have home : w.l.job.resolved.home (w.l.job.resolved.referent f j) = .inside f p.input_section.val y.n_value.val := by
    have own : MachoLink.Resolved.symbolHome f s = .inside f p.input_section.val y.n_value.val := by
      unfold MachoLink.Resolved.symbolHome; rw [location]; simp [value]
    by_cases out : shared y
    · rw [named_is same out,same.strong out (.inl counts.1) fun k => counts.2 ⟨out,.inl k⟩,own]
    · rw [(local_is same out).2,own]
  obtain ⟨-,-,-,-,found⟩ := MachoLink.Bald.resolve_is known
  rw [home] at found
  obtain ⟨i0,off0,b0,of_,there_,is,_⟩ := found
  refine ⟨k,p,b,sc,atoms,first,b0+off0,own,⟨strings,at_p,kind,held,numbered,run,⟨same.file,same.symbol,location,run.strings,guard,?_,?_⟩,value,low,high kind,?_⟩,is⟩
  · have := run.low; omega
  · have := run.high; have := high kind; omega
  · have of_ : w.l.pieces.locate w.l.job.resolved f p.input_section.val y.n_value.val = some (i0,off0) := of_
    simp [there,of_,there_]

/-- What Bald finds is an address of the image. -/
theorem there_low (tables : Tables C w) {k t v : Nat} (h : there w f k t = some v) : v < 2^62 := by
  unfold there at h
  cases e : w.l.pieces.locate w.l.job.resolved f k t with
  | none => simp [e] at h
  | some io =>
    obtain ⟨i0,off⟩ := io
    simp only [e,Option.bind_some,Option.map_eq_some_iff] at h
    obtain ⟨b,at_,rfl⟩ := h
    exact tables.low (.inside f k t) i0 off b e at_

/-- **Offsets from any symbol**, in the form of `answers_is`. -/
theorem apart_is (tables : Tables C w) (same : Same C w o f j y id file s) (placed : Placed x i.val y file s) (strings : Strings C w o f x) (cut : Cut x)
    (settled : Settled C o x) (row : MachoKnown.Row (targets C) o x i y) {c : MachoLink.Meaning.Choice} {via} {d : MachoLink.Reloc.Resolved}
    (known : w.l.resolve w.im w.seen.view.base c (w.l.job.resolved.referent f j) via = some d) (a : Std.I64) (nonzero : a ≠ 0#i64) :
    ∃ u, RelocContext.symbol_plus C o (some i) a = ok u ∧ (∀ v ∈ u, MachoRelocNames.Low v) ∧ match d.home with
      | .image b => (u.map (fun v => (v.val : Int))).getD (b+a.val) = (here w f c 0).offset j b a.val
      | _ => u = none := by
  by_cases stringy : Stringy x i.val y
  · obtain ⟨k,p,b,sc,atoms,first,S,own,text,home⟩ := text_is same placed strings cut stringy known
    obtain ⟨u,run,_,is⟩ := plus_offset text row stringy.1 own cut settled c nonzero
    refine ⟨u,run,?_,by rw [home]; exact is⟩
    rintro v ⟨⟩
    obtain ⟨u',run',which⟩ := plus_is row cut settled a
    cases MachoRelocSites.ok_inj (run.symm.trans run')
    obtain ⟨_,_,k',own',p1,b1,q,p',start,at1,_,_,_,ne,holds,at',went,e⟩ := (which v).mp rfl
    cases Option.some.inj (own.symm.trans own')
    cases Option.some.inj (text.at_p.symm.trans at1)
    rcases place_is strings text.at_p text.kind text.low text.high text.home _ with same | ⟨no,_⟩
    · exact there_low tables ((same v.val).mpr ⟨q,p',start,ne,holds,at',went,e⟩)
    · exact absurd ⟨q,p',start,ne,holds,at',went,e⟩ (no v.val)
  · obtain ⟨u,run,which⟩ := plus_is row cut settled a
    have out : u = none := by
      cases u with
      | none => rfl
      | some v =>
        obtain ⟨_,counts,k,own,p,_,_,_,_,at_p,kind,_⟩ := (which v).mp rfl
        exact absurd ⟨counts,k,p,own,at_p,kind⟩ stringy
    subst out
    have none_ := plain_is (behind := 0) same placed strings (fun seven => by
      obtain ⟨k,p,own,⟨x',ob,at_p⟩,_⟩ := row.inside seven
      cases Option.some.inj (row.object.symm.trans ob)
      exact ⟨k,p,own,at_p⟩) stringy a.val
    refine ⟨none,run,by simp,?_⟩
    cases d.home with
    | image b =>
      change ((none : Option Std.U64).map (fun v => (v.val : Int))).getD (b+a.val) = (here w f c 0).offset j b a.val
      rw [offset_is,none_]; rfl
    | _ => rfl

/-- **A symbol that a relocation names.** Bald's tables have for it what the claim asks, also for offsets into strings. -/
theorem symbol_answers (tables : Tables C w) (cells : Cells C w) (same : Same C w o f j y id file s) (placed : Placed x i.val y file s) (strings : Strings C w o f x)
    (cut : Cut x) (settled : Settled C o x) (row : MachoKnown.Row (targets C) o x i y) (named : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok id)
    (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n)) {r : MachoTargets.Info} (ext : MachoTargets.external r) (is : MachoTargets.number r = i.val)
    {d : MachoLink.Reloc.Resolved} {reach : MachoLink.Reloc.Reach} {addend : Int}
    (known : (here w f (w.given.choice (MachoLink.Bald.key s o.val i.val)) 0).symbol j = some d) (needs : Needs d reach addend) :
    MachoRelocLookups.Answers C o i y id r (here w f (w.given.choice (MachoLink.Bald.key s o.val i.val)) 0) j d reach addend :=
  answers_is tables cells same row named plain ext is known needs (apart_is tables same placed strings cut settled row known) (by
    simp only [MachoLink.Meaning.Link.context,Int.natCast_zero]
    rw [show w.l.pieces.apart w.l.job.resolved f j 0 0 = none from MachoLink.Pieces.apart_start ..]
    rfl)

#print axioms within_joined
#print axioms symbol_answers
#print axioms minus_offset
#print axioms plus_offset
#print axioms place_is

end MachoRelocRuns
