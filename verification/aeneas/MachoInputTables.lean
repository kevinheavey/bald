import MachoInputSymbols

/-! What each load command adds to Bald's tables. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open bald_macho_types (Nlist64 SymtabCommand)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- The tables that the proofs are about are unchanged. -/
structure Kept (t t' : Tables) : Prop where
  sections : t'.sections = t.sections
  reserved1 : t'.reserved1 = t.reserved1
  symbols : t'.symbols = t.symbols
  strings : t'.strings = t.strings
  indirect : t'.indirect = t.indirect

/-- Any run that returns a result ends in tables that are `Kept`. -/
macro "settle " h:ident : tactic =>
  `(tactic| repeat' first
      | exact (ParseRun.failed $h:ident).elim
      | (cases ParseRun.same $h:ident; done)
      | (cases ParseRun.same $h:ident; exact ⟨rfl,rfl,rfl,rfl,rfl⟩)
      | (cases ParseRun.same $h:ident; exfalso; exact MachoInput.residual_ok (by assumption))
      | (replace $h:ident := ParseRun.bind_ok.mp $h:ident
         obtain ⟨_,e,$h:ident⟩ := $h:ident
         first
         | (rcases ParseRun.branched.mp e with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> dsimp only at $h:ident)
         | (split at e <;> first | (cases ParseRun.same e) | (obtain ⟨_,_,e⟩ := ParseRun.bind_ok.mp e; cases ParseRun.same e))
         | skip)
      | split at $h:ident)

/-- What the symbol table command says. -/
structure Tabled (d command : List Std.U8) (t t' : Tables) : Prop where
  room : num command 8 4 + 16*num command 12 4 ≤ d.length
  rows : Rowed d (num command 8 4) (num command 12 4) 0 t.symbols.val t'.symbols.val
  strings : t'.strings.1.val = num command 16 4 ∧ t'.strings.2.val = num command 20 4
  within : num command 16 4 + num command 20 4 ≤ d.length
  sections : t'.sections = t.sections
  reserved1 : t'.reserved1 = t.reserved1
  indirect : t'.indirect = t.indirect

structure Segmented (d command : List Std.U8) (t t' : Tables) : Prop where
  room : 72 + 80*num command 64 4 ≤ command.length
  added : Added d command (num command 64 4) 0 t.sections.val t'.sections.val t.reserved1.val t'.reserved1.val
  symbols : t'.symbols = t.symbols
  strings : t'.strings = t.strings
  indirect : t'.indirect = t.indirect

structure Listed (command : List Std.U8) (t t' : Tables) : Prop where
  indirect : ∃ a n, t'.indirect = some (a,n) ∧ a.val = num command 56 4 ∧ n.val = num command 60 4
  sections : t'.sections = t.sections
  reserved1 : t'.reserved1 = t.reserved1
  symbols : t'.symbols = t.symbols
  strings : t'.strings = t.strings

theorem command_ok (pods : Pods σ) {nm : Str} {d command : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} {code : Std.U32} {t t' : Tables}
    (wide : ¬ hdr.magic = bald_macho_types.MH_MAGIC) (h : read_command (σ := σ) nm d hdr code command t = ok (.Ok (),t')) :
    (code.val = 0x19 → Segmented d.val command.val t t') ∧ (code.val = 2 → Tabled d.val command.val t t') ∧
    (code.val = 0xb → Listed command.val t t') ∧ (code.val ≠ 0x19 → code.val ≠ 2 → code.val ≠ 0xb → Kept t t') := by
  have wide_ : (hdr.magic = bald_macho_types.MH_MAGIC) = False := eq_false wide
  unfold read_command at h
  split at h
  -- The segments and the two symbol tables are at 6, 7, 11 and 12.
  case h_6 =>
    refine ⟨fun _ => ?_,fun c => absurd c (by decide),fun c => absurd c (by decide),fun c => (c rfl).elim⟩
    have go : bald_macho_types.LC_SEGMENT_64 = 25#uscalar := by unfold bald_macho_types.LC_SEGMENT_64; rfl
    simp only [wide_,go,decide_true,decide_false,Bool.true_bne,Bool.not_false,ite_true] at h
    peel h with x run
    obtain ⟨r,v,v1⟩ := x
    peel h with cf tried
    rcases branched.mp tried with ⟨u,rfl,rfl⟩ | ⟨_,_,rfl⟩
    case inr => settle h
    cases same h
    obtain ⟨room,added_⟩ := segment_ok pods run
    exact ⟨room,added_,rfl,rfl,rfl⟩
  case h_7 =>
    refine ⟨fun c => absurd c (by decide),fun c => absurd c (by decide),fun c => absurd c (by decide),fun _ _ _ => ?_⟩
    split at h
    · rename_i c
      exfalso
      simp only [wide_,decide_false,Bool.bne_false,decide_eq_true_eq] at c
      unfold bald_macho_types.LC_SEGMENT_64 at c
      exact absurd (congrArg UScalar.val c) (by decide)
    · settle h
  case h_11 =>
    refine ⟨fun c => absurd c (by decide),fun c => absurd c (by decide),fun _ => ?_,fun _ _ c => (c rfl).elim⟩
    peel h with r read
    peel h with cf tried
    rcases branched.mp tried with ⟨u,rfl,rfl⟩ | ⟨_,_,rfl⟩
    case inr => settle h
    cases same h
    obtain ⟨_,a,b⟩ := read_ok pods.dysymtab read
    rw [num_part _ _ _ _ _ (by decide)] at a b
    exact ⟨⟨_,_,rfl,by simpa using a,by simpa using b⟩,rfl,rfl,rfl,rfl⟩
  case h_12 =>
    refine ⟨fun c => absurd c (by decide),fun _ => ?_,fun c => absurd c (by decide),fun _ c => (c rfl).elim⟩
    simp only [wide_,decide_false] at h
    peel h with r read
    peel h with cf tried
    rcases branched.mp tried with ⟨table,rfl,rfl⟩ | ⟨_,_,rfl⟩
    case inr => settle h
    obtain ⟨_,is⟩ := read_ok pods.symtab read
    peel h with x run
    obtain ⟨r1,v⟩ := x
    peel h with cf1 tried1
    rcases branched.mp tried1 with ⟨u,rfl,rfl⟩ | ⟨_,_,rfl⟩
    case inr => settle h
    obtain ⟨room,rows⟩ := symbols_ok pods run
    dsimp only at h
    peel h with a wa
    obtain rfl := same wa
    peel h with b wb
    obtain rfl := same wb
    peel h with r2 bound
    peel h with cf2 tried2
    rcases branched.mp tried2 with ⟨stop,rfl,rfl⟩ | ⟨_,_,rfl⟩
    case inr => settle h
    obtain ⟨sum,le⟩ := array_ok bound
    rw [widened,widened] at sum
    have e1 : table.symoff.val = num command.val 8 4 := by rw [is.symoff,num_part _ _ _ _ _ (by decide)]; simp
    have e2 : table.nsyms.val = num command.val 12 4 := by rw [is.nsyms,num_part _ _ _ _ _ (by decide)]; simp
    have e3 : table.stroff.val = num command.val 16 4 := by rw [is.stroff,num_part _ _ _ _ _ (by decide)]; simp
    have e4 : table.strsize.val = num command.val 20 4 := by rw [is.strsize,num_part _ _ _ _ _ (by decide)]; simp
    rw [e1,e2] at room rows
    dsimp only at h
    peel h with s cut
    peel h with r3 valid
    peel h with cf3 tried3
    rcases branched.mp tried3 with ⟨u,rfl,rfl⟩ | ⟨_,_,rfl⟩
    case inr => settle h
    cases same h
    exact ⟨room,rows,⟨by rw [widened]; exact e3,by rw [widened]; exact e4⟩,by simp at sum; omega,rfl,rfl,rfl⟩
  all_goals
    refine ⟨fun c => ?_,fun c => ?_,fun c => ?_,fun _ _ _ => ?_⟩
    case refine_4 => settle h
    all_goals first
      | exact absurd c (by decide)
      | (exfalso; rename_i no6 no7 _ _ _ no11 no12; first
          | exact no12 (UScalar.eq_of_val_eq c)
          | exact no11 (UScalar.eq_of_val_eq c)
          | exact no6 (UScalar.eq_of_val_eq c)
          | exact no7 (UScalar.eq_of_val_eq c))
      | skip

#print axioms command_ok

/-! ## All commands together -/

open MachoLink.Read (Command)

/-- The sections that the segments of these commands add. -/
inductive Sectioned (d : List Std.U8) : List Command → List MachoSection → List Std.U32 → Prop
  | nil : Sectioned d [] [] []
  | other {c rest s r} (is : c.code ≠ 0x19) (more : Sectioned d rest s r) : Sectioned d (c :: rest) s r
  | segment {c rest s r s1 r1 command} (is : c.code = 0x19) (data : bytes command = c.data) (room : 72 + 80*num command 64 4 ≤ command.length)
      (added : Added d command (num command 64 4) 0 [] s1 [] r1) (more : Sectioned d rest s r) : Sectioned d (c :: rest) (s1++s) (r1++r)

theorem steps_sections (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} (wide : ¬ hdr.magic = bald_macho_types.MH_MAGIC)
    {cs : List Command} {t t' : Tables} (all : Steps σ nm d hdr t cs t') :
    ∃ s r, Sectioned d.val cs s r ∧ t'.sections.val = t.sections.val ++ s ∧ t'.reserved1.val = t.reserved1.val ++ r := by
  induction all with
  | nil => exact ⟨[],[],.nil,by simp,by simp⟩
  | @cons t t1 t2 c rest code command is data run _ ih =>
    obtain ⟨s,r,more,hs,hr⟩ := ih
    obtain ⟨seg,sym,lst,other⟩ := command_ok pods wide run
    by_cases one : c.code = 0x19
    · obtain ⟨room,⟨s1,r1,ha,hb,rest_⟩,_,_,_⟩ := seg (is.trans one)
      exact ⟨s1++s,r1++r,.segment one data room ⟨s1,r1,by simp,by simp,rest_⟩ more,by rw [hs,ha]; simp,by rw [hr,hb]; simp⟩
    · have same_ : t1.sections = t.sections ∧ t1.reserved1 = t.reserved1 := by
        by_cases two : c.code = 2
        · have := sym (is.trans two); exact ⟨this.sections,this.reserved1⟩
        by_cases three : c.code = 0xb
        · have := lst (is.trans three); exact ⟨this.sections,this.reserved1⟩
        have := other (by rw [is]; exact one) (by rw [is]; exact two) (by rw [is]; exact three)
        exact ⟨this.sections,this.reserved1⟩
      exact ⟨s,r,.other one more,by rw [hs,same_.1],by rw [hr,same_.2]⟩

/-- With one symbol table, its rows are the symbols. -/
theorem steps_symbols (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} (wide : ¬ hdr.magic = bald_macho_types.MH_MAGIC)
    {cs : List Command} {t t' : Tables} (all : Steps σ nm d hdr t cs t') : ((cs.filter (·.code == 2)) = [] → t'.symbols = t.symbols ∧ t'.strings = t.strings) ∧
    ∀ c, cs.filter (·.code == 2) = [c] → ∃ command, bytes command = c.data ∧ num command 8 4 + 16*num command 12 4 ≤ d.val.length ∧
      Rowed d.val (num command 8 4) (num command 12 4) 0 t.symbols.val t'.symbols.val ∧
      t'.strings.1.val = num command 16 4 ∧ t'.strings.2.val = num command 20 4 ∧ num command 16 4 + num command 20 4 ≤ d.val.length := by
  induction all with
  | nil => exact ⟨fun _ => ⟨rfl,rfl⟩,fun c h => by simp at h⟩
  | @cons t t1 t2 c rest code command is data run _ ih =>
    obtain ⟨seg,sym,lst,other⟩ := command_ok pods wide run
    by_cases two : c.code = 2
    · have here := sym (is.trans two)
      refine ⟨fun h => by simp [two] at h,fun c' h => ?_⟩
      rw [List.filter_cons_of_pos (by simp [two]),List.cons.injEq] at h
      obtain ⟨rfl,none_⟩ := h
      obtain ⟨a,b⟩ := ih.1 none_
      exact ⟨command.val,data,here.room,by rw [a]; exact here.rows,by rw [b]; exact here.strings.1,by rw [b]; exact here.strings.2,here.within⟩
    · have same_ : t1.symbols = t.symbols ∧ t1.strings = t.strings := by
        by_cases one : c.code = 0x19
        · have := seg (is.trans one); exact ⟨this.symbols,this.strings⟩
        by_cases three : c.code = 0xb
        · have := lst (is.trans three); exact ⟨this.symbols,this.strings⟩
        have := other (by rw [is]; exact one) (by rw [is]; exact two) (by rw [is]; exact three)
        exact ⟨this.symbols,this.strings⟩
      rw [List.filter_cons_of_neg (by simpa using two),← same_.1,← same_.2]
      exact ih

theorem steps_indirect (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : bald_macho_types.MachHeader64} (wide : ¬ hdr.magic = bald_macho_types.MH_MAGIC)
    {cs : List Command} {t t' : Tables} (all : Steps σ nm d hdr t cs t') : ((cs.filter (·.code == 0xb)) = [] → t'.indirect = t.indirect) ∧
    ∀ c, cs.filter (·.code == 0xb) = [c] → ∃ command a n, bytes command = c.data ∧ t'.indirect = some (a,n) ∧ a.val = num command 56 4 ∧ n.val = num command 60 4 := by
  induction all with
  | nil => exact ⟨fun _ => rfl,fun c h => by simp at h⟩
  | @cons t t1 t2 c rest code command is data run _ ih =>
    obtain ⟨seg,sym,lst,other⟩ := command_ok pods wide run
    by_cases three : c.code = 0xb
    · obtain ⟨⟨a,n,here,ha,hn⟩,_⟩ := lst (is.trans three)
      refine ⟨fun h => by simp [three] at h,fun c' h => ?_⟩
      rw [List.filter_cons_of_pos (by simp [three]),List.cons.injEq] at h
      obtain ⟨rfl,none_⟩ := h
      exact ⟨command.val,a,n,data,by rw [ih.1 none_]; exact here,ha,hn⟩
    · have same_ : t1.indirect = t.indirect := by
        by_cases one : c.code = 0x19
        · exact (seg (is.trans one)).indirect
        by_cases two : c.code = 2
        · exact (sym (is.trans two)).indirect
        exact (other (by rw [is]; exact one) (by rw [is]; exact two) (by rw [is]; exact three)).indirect
      rw [List.filter_cons_of_neg (by simpa using three),← same_]
      exact ih

end MachoInput
