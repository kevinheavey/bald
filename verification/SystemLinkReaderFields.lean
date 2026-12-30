import SystemLinkReaderRows
import LinkMovedRows
import LinkPreparedRows
import ShortRelocProofs
import LinkReferenceMalformed
import LinkReferenceGroups

/-! What the reader of the whole-link model checks and keeps of each section, symbol and group, field by field.
A proof about another reader of the same bytes can compare its records with these. -/
namespace SystemLink.Reader
open Relr.Elf Relr.Elf.Objects LinkObjects
open CoreLink (bind_ok ofLetters letters)
open LinkReference.Equivalence (Malformed)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
attribute [local irreducible] Relr.Elf.number

/-- Every rule for a section header that the reader applies, and what it keeps. -/
structure Header (b : ByteArray) (names s : Section) (c : Contribution) : Prop where
  name : ∃ n, nameAt b names (number b (number b 40 8 + 64*s.index) 4) = .ok n ∧ c.name = ofLetters n
  align : c.align = max 1 (number b (number b 40 8 + 64*s.index + 48) 8)
  power : ∃ k, c.align = 2^k
  stored : s.flags &&& 0x800 = 0 ∨ s.flags &&& 2 = 0
  stride : c.stride = s.stride
  link : c.link = s.link
  loaded : c.alloc = (s.flags &&& 2 != 0 && s.flags &&& 0x80000000 == 0)
  flags : c.alloc = true → c.flags = s.flags

theorem header_read {b : ByteArray} {f : FileInfo} {names s : Section} {tables} {c : Contribution}
    (ok : readSection .x86 b f tables names s = .ok c) : Header b names s c := by
  unfold readSection at ok
  dsimp only at ok
  have dead : ((s.flags ^^^ (s.flags &&& 2)) &&& 2 != 0) = false := by
    simp only [bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases Nat.testBit s.flags k <;> cases Nat.testBit 2 k <;> rfl
  obtain ⟨n,named,ok⟩ := bind_ok.mp ok
  obtain ⟨good,ok⟩ := need_ok ok
  obtain ⟨plain,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  have kept : c.name = ofLetters n ∧ c.align = max 1 (number b (number b 40 8 + 64*s.index + 48) 8) ∧ c.stride = s.stride ∧ c.link = s.link ∧
      c.flags = if (s.flags &&& 2 != 0 && s.flags &&& 0x80000000 == 0) = true then s.flags else s.flags ^^^ (s.flags &&& 2) := by
    split at ok
    all_goals
      obtain ⟨rs,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,ok⟩ := need_ok ok
      cases ok
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨name,align,stride,link,flags⟩ := kept
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  simp only [Bool.or_eq_true,beq_iff_eq] at plain
  have power : ∃ k, c.align = 2^k := ⟨_,align.trans good.1.symm⟩
  by_cases live : (s.flags &&& 2 != 0 && s.flags &&& 0x80000000 == 0) = true
  · rw [ite_eq_left live] at flags
    refine ⟨⟨n,named,name⟩,align,power,plain,stride,link,?_,fun _ => flags⟩
    rw [Contribution.alloc,flags,live]
    exact (Bool.and_eq_true_iff.mp live).1
  · rw [ite_eq_right live] at flags
    have none_ : c.alloc = false := by rw [Contribution.alloc,flags]; exact dead
    exact ⟨⟨n,named,name⟩,align,power,plain,stride,link,none_.trans (Bool.eq_false_iff.mpr live).symm,fun yes => by rw [none_] at yes; cases yes⟩

/-- What a row of the symbol table becomes. -/
structure Row (n : Nat) (z : Symbol) (y : InputSymbol) : Prop where
  name : y.name = ofLetters z.name
  binding : y.binding = z.binding
  kind : y.kind = z.kind
  visibility : y.visibility = z.other % 4
  other : y.other = z.other / 4 * 4
  location : y.location = if n = 0 then .undefined else Short.placed z.sect
  value : y.value = z.value
  size : y.size = z.size
  /-- Only a local symbol can lack a name. -/
  named : n = 0 ∨ z.binding = 0 ∨ z.name ≠ []

/-- The name is a string of bytes. -/
theorem empty_iff (xs : List Nat) : (ofLetters xs).isEmpty = xs.isEmpty := by
  cases xs <;> simp [ofLetters,String.isEmpty_iff]

/-- Sections and symbols of a decoded object, all with the rules that they passed. -/
theorem decode_fields {b : ByteArray} {o : ObjectFile} (ok : ObjectFile.decode b = .ok o) (x86 : o.machine = .x86) :
    ∃ f names, Format.readInfo {} 1 62 b = .ok f ∧ f.sections[sectionNames b]? = some names ∧ names.kind = 3 ∧
      (∀ (n : Nat) c, o.sections[n]? = some c → ∃ s, f.sections[n]? = some s ∧ Header b names s c) ∧
      ∀ (n : Nat) z, f.symbols[n]? = some z → ∃ y, o.symbols[n]? = some y ∧ Row n z y := by
  unfold ObjectFile.decode at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i m machine
  obtain ⟨f,info,ok⟩ := bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  rename_i names named
  obtain ⟨table,ok⟩ := need_ok ok
  obtain ⟨sections,ss,ok⟩ := bind_ok.mp ok
  obtain ⟨symbols,ys,ok⟩ := bind_ok.mp ok
  have final : o.machine = m ∧ o.sections = sections ∧ o.symbols = symbols := by
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨rfl,rfl,rfl⟩
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨rfl,rfl,rfl⟩
  obtain ⟨mx,rfl,rfl⟩ := final
  rw [x86] at mx
  subst mx
  obtain ⟨size,each⟩ := Short.array_mapM_ok ss
  obtain ⟨count,rows⟩ := Short.array_mapM_ok ys
  simp only [Array.size_range] at count
  refine ⟨f,names,info,named,by simpa using table,fun n c hc => ?_,fun n z hz => ?_⟩
  · have lt : n < f.sections.size := size ▸ (Array.getElem?_eq_some_iff.mp hc).1
    obtain ⟨d,hd,read⟩ := each n _ (Array.getElem?_eq_getElem lt)
    cases Option.some.inj (hc.symm.trans hd)
    exact ⟨_,Array.getElem?_eq_getElem lt,header_read read⟩
  · have lt := (Array.getElem?_eq_some_iff.mp hz).1
    obtain ⟨y,hy,read⟩ := rows n n (by simp [lt])
    rw [show f.symbols[n]! = z by rw [getElem!_def,hz]] at read
    refine ⟨y,hy,?_⟩
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    obtain ⟨shown,read⟩ := need_ok read
    have shown : n = 0 ∨ z.binding = 0 ∨ z.name ≠ [] := by
      simpa [empty_iff,or_assoc] using shown
    have last : ∀ {place : Location}, (pure (⟨ofLetters z.name,z.binding,z.kind,z.other%4,place,z.value,z.size,z.other/4*4⟩ : InputSymbol) :
        CoreLink.Result InputSymbol) = .ok y → place = (if n = 0 then .undefined else Short.placed z.sect) → Row n z y :=
      fun h e => by cases h; exact ⟨rfl,rfl,rfl,rfl,rfl,e,rfl,rfl,shown⟩
    dsimp only at read
    by_cases zero : (n == 0) = true
    · have : n = 0 := by simpa using zero
      simp only [zero,ite_true] at read
      repeat' split at read
      all_goals first
        | exact last read (by simp [this])
        | (obtain ⟨_,_,read⟩ := bind_ok.mp read
           first
             | exact last read (by simp [this])
             | (obtain ⟨_,_,read⟩ := bind_ok.mp read
                exact last read (by simp [this])))
    · have no : n ≠ 0 := by simpa using zero
      simp only [zero,Bool.false_eq_true,ite_false] at read
      repeat' split at read
      all_goals first
        | exact last read (by rw [ite_eq_right no]; rfl)
        | (obtain ⟨_,_,read⟩ := bind_ok.mp read
           first
             | exact last read (by rw [ite_eq_right no]; rfl)
             | (obtain ⟨_,_,read⟩ := bind_ok.mp read
                exact last read (by rw [ite_eq_right no]; rfl)))

/-- The relocations of a section are the active rows of all its tables, whichever form these have. -/
theorem rows_listed {b : ByteArray} {f : FileInfo} {s : Section} {rs : Array Reloc} (good : ¬Malformed b f)
    (ok : readRelocs .x86 b f ((relocTables f).getD s.index #[]) s = .ok rs) :
    ∃ xs, LinkReference.Edited.rowsFor b f s = some xs ∧ rs.toList = active xs := by
  open LinkReference.Edited in
  have each : ∀ t ∈ f.sections, t.relocations = true → ∃ xs, rowsIn b f t = some xs ∧ (t.kind ≠ crelKind → xs = ordinary b t) ∧
      (t.kind = crelKind → LinkReference.StaticRelocations.records b f t = .ok xs) := by
    intro t mem is
    unfold rowsIn
    by_cases four : t.kind = 4
    · have stride : t.stride = 24 := Classical.byContradiction fun no => good (.stride mem four (.inl no))
      rw [ite_eq_left (by simp [four]),ite_eq_left (by simp [stride])]
      exact ⟨_,rfl,fun _ => rfl,fun no => by rw [four] at no; cases no⟩
    · have nine : t.kind ≠ 9 := fun e => good (.implicit mem e)
      have kind : t.kind = crelKind := by simpa [Section.relocations,four,nine] using is
      rw [ite_eq_right (by simpa using four)]
      cases read : LinkReference.StaticRelocations.records b f t with
      | error e => exact (good (.compact mem kind fun rs h => by rw [read] at h; cases h)).elim
      | ok xs => exact ⟨xs,rfl,fun no => (no kind).elim,fun _ => rfl⟩
  have tables : ((relocTables f).getD s.index #[]).toList = tablesFor f s := by
    rw [Short.tables_same]
    exact List.filter_congr fun t _ => Bool.and_comm _ _
  let r := fun t => (LinkReference.Edited.rowsIn b f t).getD []
  have same := agreement_by r (fun t mem no => by
      obtain ⟨m,_⟩ := tables_listed mem
      have is : t.relocations = true := by
        rw [← Array.mem_toList_iff,tables,tablesFor,List.mem_filter,Bool.and_eq_true] at mem; exact mem.2.2
      obtain ⟨xs,at_,eq,_⟩ := each t m is
      simp only [r,at_,Option.getD_some]; exact eq no) (fun t mem kind xs read => by
      obtain ⟨m,_⟩ := tables_listed mem
      obtain ⟨ys,at_,_,old⟩ := each t m (by simp [Section.relocations,kind])
      simp only [r,at_,Option.getD_some]
      unfold readCrel at read
      obtain ⟨_,read⟩ := need_ok read
      obtain ⟨table,decoded,read⟩ := bind_ok.mp read
      obtain ⟨addends,read⟩ := need_ok read
      rw [explicit_rows kind decoded addends (old kind)]
      refine mapped_rows _ (fun a b ok => ?_) read
      obtain ⟨_,ok⟩ := need_ok ok
      cases ok; rfl) ok
  have all : ∀ ts : List Section, (∀ t ∈ ts, t ∈ f.sections ∧ t.relocations = true) → ts.mapM (LinkReference.Edited.rowsIn b f) = some (ts.map r) := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons t ts ih =>
      intro h
      obtain ⟨m,is⟩ := h t List.mem_cons_self
      obtain ⟨xs,at_,_⟩ := each t m is
      rw [List.mapM_cons,at_,ih fun t m => h t (List.mem_cons_of_mem _ m)]
      simp [r,at_]
  refine ⟨((tablesFor f s).map r).flatten,?_,?_⟩
  · unfold LinkReference.Edited.rowsFor
    rw [all _ fun t mem => by
      rw [tablesFor,List.mem_filter,Bool.and_eq_true] at mem
      exact ⟨Array.mem_toList_iff.mp mem.1,mem.2.2⟩]
    rfl
  · rw [same,tables]
    generalize tablesFor f s = ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons,ih]
      simp only [List.map_cons,List.flatten_cons,active,List.map_append,List.filter_append]

#print axioms rows_listed
/-- The signature of a group is the name of its symbol, or that of a section. -/
theorem signature_signs {b : ByteArray} {o : ObjectFile} {f : FileInfo} {i : Nat} {z : Symbol} {names : Section}
    (old : readInfoAs 8 1 b = .ok f) (table : f.sections[sectionNames b]? = some names) (strings : names.kind = 3)
    (sections : ∀ (n : Nat) c, o.sections[n]? = some c → ∃ s, f.sections[n]? = some s ∧ Header b names s c)
    (at_ : f.symbols[i]? = some z) (row : Row i z o.symbols[i]!)
    (named : (Short.signature o.sections o.symbols[i]!).isEmpty = false) :
    ∃ n, Signs b f z n ∧ letters (Short.signature o.sections o.symbols[i]!) = n := by
  have tables := LinkObjects.tables old
  generalize o.symbols[i]! = y at *
  by_cases none_ : z.name = []
  · have blank : y.name.isEmpty = true := by rw [row.name,empty_iff,none_]; rfl
    have nz : i ≠ 0 := by
      rintro rfl
      have loc : y.location = .undefined := row.location
      rw [Short.signature,loc] at named
      simp only [blank] at named
      cases named
    have loc := row.location
    rw [ite_eq_right nz] at loc
    -- Only a symbol in a section gets another name.
    obtain ⟨k,inside⟩ : ∃ k, y.location = .inside k := by
      cases h : y.location with
      | inside k => exact ⟨k,rfl⟩
      | _ => rw [Short.signature,h] at named; simp only [blank] at named; cases named
    have three : y.kind = 3 := Classical.byContradiction fun no => by
      rw [Short.signature,inside] at named
      simp [no,String.isEmpty_iff.mp blank] at named
    have place : z.sect = k := by
      rw [inside] at loc
      unfold Short.placed at loc
      repeat' split at loc
      all_goals cases loc
      rfl
    have info : z.info = 3 := by
      have low := row.kind.symm.trans three
      have high := (row.named.resolve_left nz).resolve_right (fun h => h none_)
      unfold Symbol.binding at high
      unfold Symbol.kind at low
      omega
    have full : (o.sections[k]!).name.isEmpty = false := by
      rw [Short.signature,inside] at named
      simpa [blank,three] using named
    have lt : k < o.sections.size := Classical.byContradiction fun no => by
      rw [getElem!_neg o.sections k no] at full
      cases full
    have hc := Array.getElem?_eq_getElem lt
    obtain ⟨s,hs,head⟩ := sections k _ hc
    obtain ⟨n,read,name⟩ := head.name
    refine ⟨n,.place none_ info (place ▸ hs) table strings read,?_⟩
    have bytes : ∀ c ∈ n, c < 256 := (string_iff.mp read).small
    simp only [Short.signature,inside,blank,three,beq_self_eq_true,Bool.and_self,ite_true]
    rw [getElem!_pos o.sections k lt,name,CoreLink.letters_exact bytes]
  · have full : y.name.isEmpty = false := by rw [row.name,empty_iff]; simpa using none_
    refine ⟨z.name,.own none_ rfl,?_⟩
    have : Short.signature o.sections y = y.name := by
      unfold Short.signature
      split
      · simp [full]
      · rfl
    obtain ⟨_,_,_,_,_,_,_,_,small⟩ := tables.symbol at_
    rw [this,row.name,CoreLink.letters_exact small]

#print axioms signature_signs
#print axioms header_read
#print axioms decode_fields
end SystemLink.Reader
