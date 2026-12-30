import MachoLinkRead
import MachoLinkRelocRecord

/-! How Bald's record of a Mach-O object is read in the words of the Lean linker. See clanker-docs/macho-link-claim.md.

Bald keeps every row of the symbol table, also those for debuggers, and the relocation records as they are in the file. The Lean linker leaves
these rows out and joins the records. `Held` is Bald's record in plain types, and `Held.Means` says which `ObjectFile` it stands for. -/
namespace MachoLink
open CoreLink

namespace Read

/-- The `n` commands from `p` on. -/
inductive Walk (table : ByteArray) : Nat → Nat → List Command → Prop
  | nil {p} : Walk table 0 p []
  | cons {n p length code data rest} (size : field table (p+4) 4 = .ok length) (least : 8 ≤ length) (is : field table p 4 = .ok code)
      (cut : slice table p length = .ok data) (more : Walk table n (p+length) rest) : Walk table (n+1) p (⟨code,data⟩ :: rest)

theorem walk {table : ByteArray} : ∀ {n p : Nat} {found all : Array Command}, readCommands table n p found = .ok all →
    ∃ cs, Walk table n p cs ∧ all = found++cs.toArray
  | 0, _, _, _, h => by cases h; exact ⟨[],.nil,by simp⟩
  | n+1, p, found, all, h => by
    unfold readCommands at h
    obtain ⟨length,size,h⟩ := bind_ok.mp h
    obtain ⟨_,test,h⟩ := bind_ok.mp h
    obtain ⟨code,is,h⟩ := bind_ok.mp h
    obtain ⟨data,cut,h⟩ := bind_ok.mp h
    obtain ⟨cs,more,rfl⟩ := walk h
    have test := require_ok.mp test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    exact ⟨_ :: cs,.cons size test.1 is cut more,by simp⟩

/-- A header with its commands. -/
theorem header_walk {b : ByteArray} {h : Header} (run : readHeader b = .ok h) : ∃ cpu subtype size count table,
    field b 0 4 = .ok 0xfeedfacf ∧ field b 4 4 = .ok cpu ∧ field b 8 4 = .ok subtype ∧ archOf cpu subtype = some h.arch ∧ field b 20 4 = .ok size ∧
    slice b 32 size = .ok table ∧ field b 16 4 = .ok count ∧ Walk table count 0 h.commands.toList ∧ field b 12 4 = .ok h.kind ∧ field b 24 4 = .ok h.flags := by
  unfold readHeader at run
  obtain ⟨magic,hm,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,test,run⟩ := bind_ok.mp run
  obtain ⟨cpu,hc,run⟩ := bind_ok.mp run
  obtain ⟨subtype,hs,run⟩ := bind_ok.mp run
  have : magic = 0xfeedfacf := by simpa using require_ok.mp test
  rw [this] at hm
  split at run
  · rename_i arch known
    obtain ⟨size,hz,run⟩ := bind_ok.mp run
    obtain ⟨table,ht,run⟩ := bind_ok.mp run
    obtain ⟨count,hn,run⟩ := bind_ok.mp run
    obtain ⟨commands,hw,run⟩ := bind_ok.mp run
    obtain ⟨kind,hk,run⟩ := bind_ok.mp run
    obtain ⟨flags,hf,run⟩ := bind_ok.mp run
    cases run
    obtain ⟨cs,go,rfl⟩ := walk hw
    exact ⟨cpu,subtype,size,count,table,hm,hc,hs,known,hz,ht,hn,by simpa using go,hk,hf⟩
  · cases run

/-- For each row the number of its symbol, which counts only rows that are not for debuggers. -/
def numbering (rows : List Row) (next : Nat) : List (Option Nat) :=
  match rows with
  | [] => []
  | r :: rest => if r.stab then none :: numbering rest next else some next :: numbering rest (next+1)

theorem numbering_length (rows : List Row) (next : Nat) : (numbering rows next).length = rows.length := by
  induction rows generalizing next with
  | nil => rfl
  | cons r rest ih => unfold numbering; split <;> simp [ih]

/-- A number leads to the row among those that are kept. -/
theorem numbering_kept {rows : List Row} {next k i : Nat} (h : (numbering rows next)[k]? = some (some i)) :
    next ≤ i ∧ ∃ r, rows[k]? = some r ∧ r.stab = false ∧ (rows.filter (!·.stab))[i-next]? = some r := by
  induction rows generalizing next k with
  | nil => simp [numbering] at h
  | cons r rest ih =>
    unfold numbering at h
    split at h
    · rename_i stab
      cases k with
      | zero => simp at h
      | succ k =>
        obtain ⟨le,q,at_,plain,there⟩ := ih (by simpa using h)
        exact ⟨le,q,by simpa using at_,plain,by simpa [stab] using there⟩
    · rename_i stab
      have stab : r.stab = false := by simpa using stab
      cases k with
      | zero =>
        have : next = i := by simpa using h
        subst this
        exact ⟨Nat.le_refl _,r,by simp,stab,by simp [stab]⟩
      | succ k =>
        obtain ⟨le,q,at_,plain,there⟩ := ih (next := next+1) (by simpa using h)
        refine ⟨by omega,q,by simpa using at_,plain,?_⟩
        rw [List.filter_cons_of_pos (by simp [stab]),show i-next = (i-(next+1))+1 by omega]
        simpa using there

/-- Every other row has a number. -/
theorem numbering_some {rows : List Row} {k : Nat} {r : Row} (next : Nat) (h : rows[k]? = some r) :
    (numbering rows next)[k]? = some none ∧ r.stab = true ∨ ∃ i, (numbering rows next)[k]? = some (some i) ∧ r.stab = false := by
  induction rows generalizing next k with
  | nil => simp at h
  | cons q rest ih =>
    cases k with
    | zero =>
      have : q = r := by simpa using h
      subst this
      unfold numbering
      cases s : q.stab <;> simp
    | succ k =>
      have h : rest[k]? = some r := by simpa using h
      unfold numbering
      split
      · simpa using ih next h
      · simpa using ih (next+1) h

/-- Every row that is kept has its number. -/
theorem numbering_onto {rows : List Row} {next i : Nat} (h : i < (rows.filter (!·.stab)).length) : ∃ k : Nat, (numbering rows next)[k]? = some (some (next+i)) := by
  induction rows generalizing next i with
  | nil => simp at h
  | cons r rest ih =>
    unfold numbering
    cases stab : r.stab with
    | true =>
      obtain ⟨k,at_⟩ := ih (next := next) (by simpa [stab] using h)
      exact ⟨k+1,by simpa using at_⟩
    | false =>
      cases i with
      | zero => exact ⟨0,by simp⟩
      | succ i =>
        obtain ⟨k,at_⟩ := ih (next := next+1) (i := i) (by simpa [stab] using h)
        exact ⟨k+1,by simpa [show next+1+i = next+(i+1) by omega] using at_⟩

/-- `ObjectFile.parse` numbers rows like this. -/
theorem numberRows_is (rows : Array Row) : numberRows rows = ((numbering rows.toList 0).toArray,rows.filter (!·.stab)) := by
  have go : ∀ (rows : List Row) (numbers : Array (Option Nat)) (kept : Array Row),
      rows.foldl (fun (x : Array (Option Nat) × Array Row) r =>
        if r.stab then (x.1.push none,x.2) else (x.1.push (some x.2.size),x.2.push r)) (numbers,kept) =
      (numbers ++ (numbering rows kept.size).toArray,kept ++ (rows.filter (!·.stab)).toArray) := by
    intro rows
    induction rows with
    | nil => simp [numbering]
    | cons r rest ih =>
      intro numbers kept
      rw [List.foldl_cons]
      unfold numbering
      cases s : r.stab <;> simp [ih,s]
  rw [numberRows,← Array.foldl_toList]
  refine (go rows.toList #[] #[]).trans ?_
  simp only [List.size_toArray,List.length_nil,Array.empty_append]
  exact congrArg (Prod.mk _) (by apply Array.ext'; simp)

end Read

namespace Bald
open Read

/-- The same relocation record in the two forms that the Lean linker knows. -/
def raw (r : Reloc.Record) : Raw := ⟨r.offset,r.number,r.pcrel,2^r.length,r.external,r.code⟩

/-- **What Bald has read of an object.** -/
structure Held where
  arch : Arch
  /-- MH_SUBSECTIONS_VIA_SYMBOLS. -/
  atoms : Bool
  /-- Without fixups. The contents have zeros where Bald cleared a lazy pointer. -/
  sections : List Section
  /-- For each section, with those that Bald adds for pointers of the indirect symbol table. -/
  records : List (List Reloc.Record)
  /-- Every row of the symbol table. Bald's numbers of symbols count these. -/
  rows : List Row
  deriving Inhabited

namespace Held
variable (h : Held)

/-- The Lean linker's number for a symbol of Bald. -/
def number (k : Nat) : Option Nat := ((numbering h.rows 0)[k]?).join

/-- What the relocations of a section refer to. -/
def target (r : Raw) : Result Target := r.target h.sections.length (numbering h.rows 0).toArray

end Held

/-- Debug information, whose relocations Bald leaves out since only debuggers read it. -/
def debug (s : Section) : Prop := s.segment = "__DWARF"

/-- A section of Bald and the same one of the Lean linker, which has the fixups. Literals are aligned to their size in Bald, whatever the file says. -/
structure SameSection (s p : Section) : Prop where
  segment : p.segment = s.segment
  name : p.name = s.name
  flags : p.flags = s.flags
  address : p.address = s.address
  size : p.size = s.size
  /-- Debug information has no pointers of the indirect symbol table, so nothing is said about their contents there. -/
  data : ¬(debug p ∧ [6,7,0x14].contains (p.flags % 256)) → p.data = s.data
  align : p.align ∣ s.align
  exact : p.flags % 256 ∉ [0x3,0x4,0xe] → p.align = s.align

/-- Join the records of a section, as `foldFixups` does. -/
def joined (arch : Arch) (resolve : Raw → Result Target) (pending : Option Pending) : List Raw → Result (List Fixup)
  | [] => do
    require pending.isNone "the last relocation is half of a pair"
    return []
  | r :: rest => do
    match ← joinRecord arch resolve pending r with
    | .inl half => joined arch resolve (some half) rest
    | .inr fixup => return fixup :: (← joined arch resolve none rest)

/-- **The object that Bald's record stands for.** -/
structure Held.Means (h : Held) (f : ObjectFile) : Prop where
  arch : f.arch = h.arch
  atoms : f.atoms = h.atoms
  count : f.sections.size = h.sections.length
  records : h.records.length = h.sections.length
  sections : ∀ (n : Nat) (s p : Section), h.sections[n]? = some s → f.sections[n]? = some p → SameSection s p
  /-- Joined, the records are the fixups, in the same order. -/
  fixups : ∀ (n : Nat) (rs : List Reloc.Record) (p : Section), h.records[n]? = some rs → f.sections[n]? = some p → ¬debug p →
    joined h.arch h.target none (rs.map raw) = .ok p.fixups.toList
  /-- The symbols are the rows that are not for debuggers, in the same order. -/
  symbols : ∀ (k : Nat) (r : Row), h.rows[k]? = some r → r.stab = false →
    ∃ i s, h.number k = some i ∧ f.symbols[i]? = some s ∧ readSymbol r h.sections.toArray = .ok s
  total : f.symbols.size = (h.rows.filter (!·.stab)).length

/-- The Lean linker's numbers are those that a row has. -/
theorem Held.Means.numbered {h : Held} {f : ObjectFile} (means : h.Means f) (i : Nat) : i < f.symbols.size ↔ ∃ k, h.number k = some i := by
  rw [means.total]
  constructor
  · intro lt
    obtain ⟨k,at_⟩ := numbering_onto (next := 0) lt
    exact ⟨k,by rw [Held.number,at_]; simp⟩
  · rintro ⟨k,at_⟩
    have at_ : (numbering h.rows 0)[k]? = some (some i) := by
      unfold Held.number at at_
      cases e : (numbering h.rows 0)[k]? with
      | none => rw [e] at at_; cases at_
      | some x => rw [e] at at_; exact congrArg some at_
    obtain ⟨_,_,_,_,there⟩ := numbering_kept at_
    exact (List.getElem?_eq_some_iff.mp there).1

/-! ## Joining the records -/

/-- What `Reloc.fold` has seen before a record, as the reader keeps it. -/
inductive Halfway : Option Pending → Reloc.Before → Prop
  | nothing : Halfway none .nothing
  | addend (r : Reloc.Record) : Halfway (some { record := raw r, addend := some (signed 3 r.number) }) (.addend r.offset (Reloc.signed24 r.number))
  | minus (r : Reloc.Record) (t : Target) : Halfway (some { record := raw r, minus := some t }) (.minus r.offset r.length 0 t)

theorem signed_same (n : Nat) : signed 3 n = Reloc.signed24 n := by
  unfold signed Reloc.signed24
  split <;> rename_i h <;> simp only [show 8*3-1 = 23 from rfl] at h <;> simp

/-- A record that Bald and the relocation of fields accept. -/
def Shaped (arch : Arch) (size : Nat) (r : Reloc.Record) : Prop :=
  if arch ≠ .x64 ∧ r.code = Reloc.ADDEND then r.pcrel = false else Reloc.check arch size r = .ok ()

private theorem power_inj {a b : Nat} (h : 2^a = 2^b) : a = b := (Nat.pow_right_inj (by decide)).mp h

private theorem target_same {numbers : Array (Option Nat)} {sections : Nat} {r : Reloc.Record} {t : Target}
    (h : (raw r).target sections numbers = .ok t) : Reloc.Numbering.target ⟨fun k => numbers[k]?.join,sections⟩ r = .ok t := by
  unfold Raw.target at h
  unfold Reloc.Numbering.target
  cases e : r.external
  · simp only [raw,e,Bool.false_eq_true,ite_false] at h ⊢
    obtain ⟨_,test,h⟩ := bind_ok.mp h
    have test := require_ok.mp test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    rw [ite_eq_left test]
    exact h
  · simp only [raw,e,ite_true] at h ⊢
    split at h
    · rename_i row at_
      split at h
      · rename_i i
        simp only [at_,Option.join]
        exact h
      · cases h
    · cases h

private theorem fold_cons (arch : Arch) (n : Reloc.Numbering) (size : Nat) (before : Reloc.Before) (r : Reloc.Record) (rest : List Reloc.Record) :
    Reloc.fold arch n size before (r :: rest) = if arch ≠ .x64 ∧ r.code = Reloc.ADDEND then
        match before with
        | .nothing => if r.pcrel then .error "ADDEND has the wrong PC-relative bit"
            else Reloc.fold arch n size (.addend r.offset (Reloc.signed24 r.number)) rest
        | _ => .error "ADDEND inside another pair"
      else do
        Reloc.check arch size r
        let target ← n.target r
        match before with
        | .minus offset length value from_ =>
            require (r.code == 0 && r.offset == offset && r.length == length) "SUBTRACTOR is not followed by its UNSIGNED"
            let tail ← Reloc.fold arch n size .nothing rest
            return ⟨r.offset,⟨0,2^r.length,false,some from_⟩,target,value⟩ :: tail
        | .addend offset value =>
            require (r.offset == offset) "ADDEND is not followed by its relocation"
            if r.code = Reloc.subtractor arch then Reloc.fold arch n size (.minus r.offset r.length value target) rest
            else
              let tail ← Reloc.fold arch n size .nothing rest
              return ⟨r.offset,⟨r.code,2^r.length,r.pcrel,none⟩,target,value⟩ :: tail
        | .nothing =>
            if r.code = Reloc.subtractor arch then Reloc.fold arch n size (.minus r.offset r.length 0 target) rest
            else
              let tail ← Reloc.fold arch n size .nothing rest
              return ⟨r.offset,⟨r.code,2^r.length,r.pcrel,none⟩,target,0⟩ :: tail := by
  conv => lhs; rw [Reloc.fold.eq_def]
  cases before <;> rfl

theorem fold_joined {arch : Arch} {resolve : Raw → Result Target} {raws fixups} (h : foldFixups arch raws resolve = .ok fixups) :
    joined arch resolve none raws.toList = .ok fixups.toList := by
  have go : ∀ (rs : List Raw) (pending pending' : Option Pending) (out fs : Array Fixup), rs.foldlM (foldRecord arch resolve) (pending,out) = .ok (pending',fs) →
      pending'.isNone = true → ∃ tail, joined arch resolve pending rs = .ok tail ∧ fs.toList = out.toList ++ tail := by
    intro rs
    induction rs with
    | nil =>
      intro pending pending' out fs h last
      cases h
      exact ⟨[],by unfold joined; rw [last]; rfl,by simp⟩
    | cons r rest ih =>
      intro pending pending' out fs h last
      rw [List.foldlM_cons] at h
      obtain ⟨state,step,h⟩ := bind_ok.mp h
      unfold foldRecord at step
      obtain ⟨x,join,step⟩ := bind_ok.mp step
      unfold joined
      rw [join]
      cases x with
      | inl half =>
        cases step
        exact ih _ _ _ _ h last
      | inr fixup =>
        cases step
        obtain ⟨tail,run,same⟩ := ih _ _ _ _ h last
        refine ⟨fixup :: tail,?_,by rw [same]; simp⟩
        show (joined arch resolve none rest >>= _) = _
        rw [run]; rfl
  unfold foldFixups at h
  obtain ⟨⟨pending,out⟩,run,h⟩ := bind_ok.mp h
  obtain ⟨_,last,h⟩ := bind_ok.mp h
  cases h
  rw [← Array.foldlM_toList] at run
  obtain ⟨tail,run,same⟩ := go _ _ _ _ _ run (require_ok.mp last)
  rw [run,same]; simp

theorem fold_records {arch : Arch} {numbers : Array (Option Nat)} {sections size : Nat} : ∀ {rs : List Reloc.Record} {pending : Option Pending}
    {before : Reloc.Before} {fs : List Fixup}, Halfway pending before → (∀ r ∈ rs, Shaped arch size r) →
    joined arch (·.target sections numbers) pending (rs.map raw) = .ok fs → Reloc.fold arch ⟨fun k => numbers[k]?.join,sections⟩ size before rs = .ok fs
  | [], _, _, _, half, _, h => by
    obtain ⟨_,last,h⟩ := bind_ok.mp h
    have last := require_ok.mp last
    cases h
    cases half <;> simp at last
    rw [Reloc.fold.eq_def]
  | r :: rs, pending, before, fs, half, shaped, all => by
    rw [List.map_cons] at all
    unfold joined at all
    obtain ⟨x,step,h⟩ := bind_ok.mp all
    clear all
    have shape := shaped r (by simp)
    have more := fun {p b fs} (half : Halfway p b) (h : joined arch (·.target sections numbers) p (rs.map raw) = .ok fs) =>
      fold_records (size := size) half (fun r m => shaped r (List.mem_cons_of_mem _ m)) h
    unfold joinRecord at step
    unfold Shaped at shape
    rw [fold_cons]
    by_cases states : arch ≠ .x64 ∧ r.code = Reloc.ADDEND
    · have test : (some (raw r).code == addendCode arch) = true := by
        obtain ⟨a,b⟩ := states
        cases arch <;> first | exact absurd rfl a | (simp [raw,b,Reloc.ADDEND,addendCode])
      simp only [states,ne_eq,not_false_eq_true,and_self,ite_true] at shape ⊢
      simp only [test,ite_true] at step
      obtain ⟨_,_,step⟩ := bind_ok.mp step
      obtain ⟨_,none_,step⟩ := bind_ok.mp step
      have none_ := require_ok.mp none_
      cases step
      cases half <;> simp at none_
      simp only [shape,Bool.false_eq_true,ite_false]
      exact more (.addend r) h
    · rw [ite_eq_right states] at shape ⊢
      have plain : (some (raw r).code == addendCode arch) = false := by
        cases arch <;> simp [raw,Reloc.ADDEND,addendCode] at states ⊢ <;> exact states
      have sub : subtractorCode arch = Reloc.subtractor arch := by cases arch <;> rfl
      simp only [plain,Bool.false_eq_true,ite_false,sub] at step
      simp only [shape,bind,Except.bind]
      obtain ⟨_,near,step⟩ := bind_ok.mp step
      have near := require_ok.mp near
      by_cases first : r.code = Reloc.subtractor arch
      · have : ((raw r).code == Reloc.subtractor arch) = true := by simpa [raw] using first
        simp only [this,ite_true] at step
        obtain ⟨_,none_,step⟩ := bind_ok.mp step
        obtain ⟨_,_,step⟩ := bind_ok.mp step
        obtain ⟨t,named,step⟩ := bind_ok.mp step
        have none_ := require_ok.mp none_
        cases step
        cases half <;> simp at none_
        simp only [target_same named,first,ite_true]
        exact more (.minus r t) h
      · have : ((raw r).code == Reloc.subtractor arch) = false := by simpa [raw] using first
        simp only [this,Bool.false_eq_true,ite_false] at step
        obtain ⟨_,pair,step⟩ := bind_ok.mp step
        obtain ⟨t,named,step⟩ := bind_ok.mp step
        have pair := require_ok.mp pair
        cases step
        obtain ⟨tail,run,h⟩ := bind_ok.mp h
        cases h
        have run := more .nothing run
        cases half with
        | nothing => simp only [target_same named,first,ite_false,run]; rfl
        | addend q =>
          have near : r.offset = q.offset := (show q.offset = r.offset by simpa [raw] using near).symm
          simp only [target_same named,first,ite_false,run,near,beq_self_eq_true,require,ite_true]
          simp [raw,near,signed_same]; rfl
        | minus q u =>
          have near : r.offset = q.offset := (show q.offset = r.offset by simpa [raw] using near).symm
          simp only [Option.bind_some,Option.isNone_some,Bool.false_or,Bool.and_eq_true,Option.any_some,beq_iff_eq,raw] at pair
          have long : r.length = q.length := (power_inj pair.2).symm
          have zero : r.code = 0 := pair.1.1
          have flat : r.pcrel = false := by simpa using pair.1.2
          simp only [target_same named,run,near,long,zero,beq_self_eq_true,Bool.and_self,require,ite_true]
          simp [raw,near,long,zero,flat]; rfl

/-- **`Reloc.fold`, which the proofs about single relocations speak of, joins records as the reader does.** -/
theorem Held.Means.fold {h : Held} {f : ObjectFile} (means : h.Means f) {n size : Nat} {rs : List Reloc.Record} {p : Section} (hr : h.records[n]? = some rs)
    (hp : f.sections[n]? = some p) (used : ¬debug p) (shaped : ∀ r ∈ rs, Shaped h.arch size r) :
    Reloc.fold h.arch ⟨h.number,h.sections.length⟩ size .nothing rs = .ok p.fixups.toList := by
  have := fold_records .nothing shaped (means.fixups n rs p hr hp used)
  simp only [List.getElem?_toArray] at this
  exact this

/-- A symbol only depends on where the sections are. -/
theorem symbol_same {r : Row} {xs ys : Array Section} {s : Symbol} (size : ys.size = xs.size)
    (each : ∀ (n : Nat) (x y : Section), xs[n]? = some x → ys[n]? = some y → y.address = x.address ∧ y.size = x.size) (h : readSymbol r xs = .ok s) : readSymbol r ys = .ok s := by
  unfold readSymbol at h ⊢
  obtain ⟨location,found,h⟩ := bind_ok.mp h
  refine bind_ok.mpr ⟨location,?_,h⟩
  unfold symbolLocation at found ⊢
  split at found
  · exact found
  · exact found
  · exact found
  · split at found
    · rename_i x at_
      have lt : r.sect-1 < ys.size := by rw [size]; exact (Array.getElem?_eq_some_iff.mp at_).1
      obtain ⟨e1,e2⟩ := each _ _ _ at_ (Array.getElem?_eq_getElem lt)
      obtain ⟨_,a,found⟩ := bind_ok.mp found
      obtain ⟨_,b,found⟩ := bind_ok.mp found
      rw [Array.getElem?_eq_getElem lt]
      refine bind_ok.mpr ⟨(),require_ok.mpr (require_ok.mp a),bind_ok.mpr ⟨(),require_ok.mpr ?_,found⟩⟩
      rw [e1,e2]; exact require_ok.mp b
    · cases found
  · cases found

/-! ## What the Lean linker's reader does -/

/-- The parts of a successful `ObjectFile.parse` that `Held.Means` is about. -/
structure Parsed (b : ByteArray) (f : ObjectFile) (head : Header) (parts : Array (Section × Nat × Nat)) (rows : Array Row) (indirect : ByteArray) : Prop where
  header : readHeader b = .ok head
  kind : head.kind = 1
  sectionsRead : head.sections b = .ok parts
  rowsRead : head.rows b = .ok rows
  indirectRead : head.indirect b = .ok indirect
  arch : f.arch = head.arch
  atoms : f.atoms = (head.flags &&& 0x2000 != 0)
  hints : head.hints b = .ok f.hints
  platforms : head.platforms = .ok f.platforms
  dataInCode : head.dataInCode b = .ok f.dataInCode
  options : ∃ o, (head.commands.filter (·.code == 0x2d)).mapM readOption = .ok o ∧ f.options = o.toList
  sections : f.sections.toList.length = parts.toList.length ∧ ∀ (n : Nat) (s : Section) (start count : Nat), parts[n]? = some (s,start,count) →
    ∃ p, f.sections[n]? = some p ∧ readFixups head.arch b (parts.map (·.1)) (numbering rows.toList 0).toArray indirect s start count = .ok p
  symbols : ∀ (i : Nat) (r : Row), (rows.toList.filter (!·.stab))[i]? = some r → ∃ s, f.symbols[i]? = some s ∧ readSymbol r (parts.map (·.1)) = .ok s
  total : f.symbols.size = (rows.toList.filter (!·.stab)).length

theorem list_mapM_ok {α β : Type} {g : α → Result β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = .ok ys →
    ys.length = xs.length ∧ ∀ (n : Nat) (x : α), xs[n]? = some x → ∃ y, ys[n]? = some y ∧ g x = .ok y
  | [], ys, h => by cases h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    obtain ⟨zs,hz,h⟩ := bind_ok.mp h
    cases h
    obtain ⟨len,all⟩ := list_mapM_ok hz
    refine ⟨by simp [len],fun n a ha => ?_⟩
    cases n with
    | zero => cases ha; exact ⟨y,rfl,hy⟩
    | succ n => simpa using all n a (by simpa using ha)

theorem array_mapM_ok {α β : Type} {g : α → Result β} {xs : Array α} {ys : Array β} (h : xs.mapM g = .ok ys) :
    ys.toList.length = xs.toList.length ∧ ∀ (n : Nat) (x : α), xs[n]? = some x → ∃ y, ys[n]? = some y ∧ g x = .ok y := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases e : xs.toList.mapM g with
  | error => rw [e] at h; cases h
  | ok zs =>
    rw [e] at h
    cases h
    obtain ⟨len,all⟩ := list_mapM_ok e
    exact ⟨by simpa using len,fun n x hx => by simpa using all n x (by simpa using hx)⟩

theorem label_ok {α : Type} {path : String} {r : Result α} {a : α} (h : label path r = .ok a) : r = .ok a := by
  cases r <;> simp_all [label,Except.mapError]

theorem parsed {path : String} {b : ByteArray} {f : ObjectFile} (h : ObjectFile.parse path b = .ok f) :
    ∃ head parts rows indirect, Parsed b f head parts rows indirect := by
  unfold ObjectFile.parse at h
  obtain ⟨head,hh,h⟩ := bind_ok.mp h
  obtain ⟨_,kind,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨parts,hp,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨rows,hr,h⟩ := bind_ok.mp h
  rw [numberRows_is] at h
  obtain ⟨symbols,hs,h⟩ := bind_ok.mp h
  obtain ⟨indirect,hi,h⟩ := bind_ok.mp h
  obtain ⟨sections,hn,h⟩ := bind_ok.mp h
  obtain ⟨o,hw,h⟩ := bind_ok.mp h
  obtain ⟨_,hd,h⟩ := bind_ok.mp h
  obtain ⟨_,ho,h⟩ := bind_ok.mp h
  obtain ⟨_,hl,h⟩ := bind_ok.mp h
  cases h
  refine ⟨head,parts,rows,indirect,hh,by simpa using require_ok.mp kind,hp,hr,hi,rfl,rfl,ho,hl,hd,⟨o,hw,rfl⟩,⟨(array_mapM_ok hn).1,fun n s start count at_ => ?_⟩,
    fun i r at_ => (array_mapM_ok hs).2 i r ?_,by simpa using (array_mapM_ok hs).1⟩
  · obtain ⟨p,there,run⟩ := (array_mapM_ok hn).2 n _ at_
    exact ⟨p,there,label_ok run⟩
  · rw [← Array.getElem?_toList,Array.toList_filter]
    exact at_

end Bald
end MachoLink
