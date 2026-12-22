import MachoLinkRelocField

/-! A section's relocation table. Each record is eight bytes, but some
relocations take two or three: ARM64_RELOC_ADDEND states the addend of
the record after it, and SUBTRACTOR names what to take away from the
target of the UNSIGNED after it. `fold` joins them into one `Fixup`,
`records` splits one again, and `fold_records` proves they agree. -/
namespace MachoLink.Reloc
open CoreLink

structure Record where
  /-- From the start of the section. -/
  offset : Nat
  /-- A symbol, a section counted from one, or a 24-bit addend. -/
  number : Nat
  pcrel : Bool
  /-- log2 of the field's width. -/
  length : Nat
  /-- `number` is a symbol. -/
  external : Bool
  code : Nat
  deriving DecidableEq, Repr, Inhabited

def Record.decode (b : ByteArray) (p : Nat) : Result Record := do
  let offset ← field b p 4
  let info ← field b (p+4) 4
  require (offset < 2^31) "scattered relocations are not used on 64-bit targets"
  return ⟨offset,info % 2^24,info/2^24 % 2 == 1,info/2^25 % 4,info/2^27 % 2 == 1,info/2^28⟩

/-- What the records of one type must look like. -/
structure Shape where
  name : String
  pcrel : Bool
  /-- In bytes. -/
  widths : List Nat
  /-- Whether the record must name a symbol and not a section. -/
  symbol : Bool := false
  deriving Repr

def ADDEND := 10

def subtractor : Arch → Nat
  | .x64 => 5
  | _ => 1

/-- Both formats can state one- and two-byte numbers. No linker takes
them, since no address fits. -/
def shape : Arch → Nat → Option Shape
  | .x64, 0 => some ⟨"UNSIGNED",false,[4,8],false⟩
  | .x64, 1 => some ⟨"SIGNED",true,[4],false⟩
  | .x64, 2 => some ⟨"BRANCH",true,[4],false⟩
  | .x64, 3 => some ⟨"GOT_LOAD",true,[4],true⟩
  | .x64, 4 => some ⟨"GOT",true,[4],true⟩
  | .x64, 5 => some ⟨"SUBTRACTOR",false,[4,8],false⟩
  | .x64, 6 => some ⟨"SIGNED_1",true,[4],false⟩
  | .x64, 7 => some ⟨"SIGNED_2",true,[4],false⟩
  | .x64, 8 => some ⟨"SIGNED_4",true,[4],false⟩
  | .x64, 9 => some ⟨"TLV",true,[4],true⟩
  | .x64, _ => none
  | _, 0 => some ⟨"UNSIGNED",false,[4,8],false⟩
  | _, 1 => some ⟨"SUBTRACTOR",false,[4,8],false⟩
  | _, 2 => some ⟨"BRANCH26",true,[4],true⟩
  | _, 3 => some ⟨"PAGE21",true,[4],true⟩
  | _, 4 => some ⟨"PAGEOFF12",false,[4],true⟩
  | _, 5 => some ⟨"GOT_LOAD_PAGE21",true,[4],true⟩
  | _, 6 => some ⟨"GOT_LOAD_PAGEOFF12",false,[4],true⟩
  | _, 7 => some ⟨"POINTER_TO_GOT",true,[4],true⟩
  | _, 8 => some ⟨"TLVP_LOAD_PAGE21",true,[4],true⟩
  | _, 9 => some ⟨"TLVP_LOAD_PAGEOFF12",false,[4],true⟩
  | .arm64e, 11 => some ⟨"AUTHENTICATED_POINTER",false,[8],false⟩
  | _, _ => none

/-- How record numbers become targets, and back. The reader drops
debugging symbols, so its numbers differ from the file's. -/
structure Numbering where
  symbol : Nat → Option Nat
  sections : Nat

def Numbering.target (n : Numbering) (r : Record) : Result Target :=
  if r.external then
    match n.symbol r.number with
    | some i => .ok (.symbol i)
    | none => .error s!"relocation names symbol {r.number}, which does not exist"
  else if 0 < r.number ∧ r.number ≤ n.sections then .ok (.section_ (r.number-1))
  else .error s!"relocation names section {r.number}, which does not exist"

/-- What the records before this one have said about it. -/
inductive Before where
  | nothing
  | addend (offset : Nat) (value : Int)
  | minus (offset length : Nat) (value : Int) (target : Target)
  deriving Repr, Inhabited

def check (arch : Arch) (size : Nat) (r : Record) : Result Unit := do
  let some s := shape arch r.code | throw s!"unknown relocation type {r.code}"
  require (r.pcrel == s.pcrel) s!"{s.name} has the wrong PC-relative bit"
  require (s.widths.contains (2^r.length)) s!"{s.name} cannot have a {2^r.length}-byte field"
  require (r.external || !s.symbol) s!"{s.name} must name a symbol"
  require (r.offset+2^r.length ≤ size) s!"{s.name} field is outside the section"

def signed24 (n : Nat) : Int := if n < 2^23 then n else (n : Int)-2^24

/-- Join the records of a section of `size` bytes, in file order. -/
def fold (arch : Arch) (n : Numbering) (size : Nat) : Before → List Record → Result (List Fixup)
  | .nothing, [] => .ok []
  | _, [] => .error "paired relocation has no following record"
  | before, r :: rest =>
    if arch ≠ .x64 ∧ r.code = ADDEND then
      match before with
      | .nothing =>
          if r.pcrel then .error "ADDEND has the wrong PC-relative bit"
          else fold arch n size (.addend r.offset (signed24 r.number)) rest
      | _ => .error "ADDEND inside another pair"
    else do
      check arch size r
      let target ← n.target r
      match before with
      | .minus offset length value from_ =>
          require (r.code == 0 && r.offset == offset && r.length == length)
            "SUBTRACTOR is not followed by its UNSIGNED"
          let tail ← fold arch n size .nothing rest
          return ⟨r.offset,⟨0,2^r.length,false,some from_⟩,target,value⟩ :: tail
      | .addend offset value =>
          require (r.offset == offset) "ADDEND is not followed by its relocation"
          if r.code = subtractor arch then
            fold arch n size (.minus r.offset r.length value target) rest
          else
            let tail ← fold arch n size .nothing rest
            return ⟨r.offset,⟨r.code,2^r.length,r.pcrel,none⟩,target,value⟩ :: tail
      | .nothing =>
          if r.code = subtractor arch then
            fold arch n size (.minus r.offset r.length 0 target) rest
          else
            let tail ← fold arch n size .nothing rest
            return ⟨r.offset,⟨r.code,2^r.length,r.pcrel,none⟩,target,0⟩ :: tail

/-- The fixups of a whole relocation table. -/
def fixups (arch : Arch) (n : Numbering) (size : Nat) (table : ByteArray) : Result (Array Fixup) := do
  require (table.size % 8 == 0) "relocation table has part of a record"
  let rows ← (List.range (table.size/8)).mapM fun i => Record.decode table (8*i)
  return (← fold arch n size .nothing rows).toArray

/-! ### Writing records, and the proof -/

/-- The number and kind of a target, given the file's symbol numbers. -/
def name (symbol : Nat → Nat) : Target → Nat × Bool
  | .symbol i => (symbol i,true)
  | .section_ i => (i+1,false)

/-- The first half of a difference. -/
def taken (arch : Arch) (symbol : Nat → Nat) (offset length : Nat) : Option Target → List Record
  | none => []
  | some m => [⟨offset,(name symbol m).1,false,length,(name symbol m).2,subtractor arch⟩]

/-- The records that state one fixup. `length` is log2 of its width. -/
def records (arch : Arch) (symbol : Nat → Nat) (length : Nat) (f : Fixup) : List Record :=
  let (number,external) := name symbol f.target
  (if f.addend = 0 then [] else
    [⟨f.offset,(f.addend % 2^24).toNat,false,2,false,ADDEND⟩]) ++
  taken arch symbol f.offset length f.kind.minus ++
  [⟨f.offset,number,f.kind.pcrel,length,external,f.kind.code⟩]

def Known (n : Numbering) (symbol : Nat → Nat) : Target → Prop
  | .symbol i => n.symbol (symbol i) = some i
  | .section_ i => i < n.sections

theorem target_name {n : Numbering} {symbol : Nat → Nat} {t : Target} (h : Known n symbol t)
    (offset length code : Nat) (pcrel : Bool) :
    n.target ⟨offset,(name symbol t).1,pcrel,length,(name symbol t).2,code⟩ = .ok t := by
  cases t with
  | symbol i => simp only [Known] at h; simp [Numbering.target,name,h]
  | section_ i => simp only [Known] at h; simp [Numbering.target,name]; omega

theorem signed24_exact {v : Int} (lo : -2^23 ≤ v) (hi : v < 2^23) :
    signed24 (v % 2^24).toNat = v := by
  unfold signed24
  split <;> omega

/-- A fixup that can be written as records. -/
structure Writable (arch : Arch) (n : Numbering) (symbol : Nat → Nat) (size length : Nat)
    (f : Fixup) : Prop where
  width : f.kind.width = 2^length
  target : Known n symbol f.target
  /-- The last record is legal, and is not half of a pair by itself. -/
  legal : check arch size ⟨f.offset,(name symbol f.target).1,f.kind.pcrel,length,
    (name symbol f.target).2,f.kind.code⟩ = .ok ()
  whole : f.kind.code ≠ subtractor arch
  /-- Only arm64 can state an addend, in 24 bits. -/
  addend : f.addend = 0 ∨ (arch ≠ .x64 ∧ -2^23 ≤ f.addend ∧ f.addend < 2^23)
  minus : ∀ m, f.kind.minus = some m → Known n symbol m ∧ f.kind.code = 0 ∧ f.kind.pcrel = false

theorem legal_code {arch : Arch} {size : Nat} {r : Record} (h : check arch size r = .ok ()) :
    ¬ (arch ≠ .x64 ∧ r.code = ADDEND) := by
  rintro ⟨a,b⟩
  unfold check at h
  rw [b] at h
  cases arch <;> first | exact a rfl | cases h

/-- A pair's two records are legal together. -/
theorem legal_minus {arch : Arch} {size offset length a b : Nat} {x y : Bool}
    (h : check arch size ⟨offset,a,false,length,x,0⟩ = .ok ()) :
    check arch size ⟨offset,b,false,length,y,subtractor arch⟩ = .ok () := by
  unfold check at h ⊢
  cases arch <;> (
    simp only [shape,subtractor] at h ⊢
    obtain ⟨p,h⟩ := require_then h
    obtain ⟨w,h⟩ := require_then h
    obtain ⟨_,h⟩ := require_then h
    have o : (decide (offset+2^length ≤ size)) = true := by
      cases k : decide (offset+2^length ≤ size) with
      | true => rfl
      | false => rw [k] at h; cases h
    have q : (y || !false) = true := by simp
    rw [p,w,q,o]
    rfl)

/-- The step for a record that is not an ADDEND, after its checks. -/
theorem fold_plain {arch : Arch} {n : Numbering} {size : Nat} {r : Record} {t : Target}
    (legal : check arch size r = .ok ()) (target : n.target r = .ok t)
    (whole : r.code ≠ subtractor arch) (value : Int) (before : Before)
    (start : before = .nothing ∧ value = 0 ∨ before = .addend r.offset value) (rest : List Record) :
    fold arch n size before (r :: rest) =
      (do let tail ← fold arch n size .nothing rest
          return ⟨r.offset,⟨r.code,2^r.length,r.pcrel,none⟩,t,value⟩ :: tail) := by
  rcases start with ⟨rfl,rfl⟩ | rfl <;>
    · rw [fold.eq_def]
      simp only [legal_code legal,ite_false,legal,target,whole,require,beq_self_eq_true,ite_true,
        bind,Except.bind]

theorem fold_minus {arch : Arch} {n : Numbering} {size : Nat} {r : Record} {m : Target}
    (legal : check arch size r = .ok ()) (target : n.target r = .ok m)
    (half : r.code = subtractor arch) (value : Int) (before : Before)
    (start : before = .nothing ∧ value = 0 ∨ before = .addend r.offset value) (rest : List Record) :
    fold arch n size before (r :: rest) =
      fold arch n size (.minus r.offset r.length value m) rest := by
  have single := legal_code legal
  rw [half] at single
  rcases start with ⟨rfl,rfl⟩ | rfl <;>
    · conv => lhs; rw [fold.eq_def]
      simp only [single,ite_false,legal,target,half,require,beq_self_eq_true,ite_true,
        bind,Except.bind]

theorem fold_number {arch : Arch} {n : Numbering} {size : Nat} {r : Record} {t m : Target}
    (legal : check arch size r = .ok ()) (target : n.target r = .ok t) (code : r.code = 0)
    (value : Int) (rest : List Record) :
    fold arch n size (.minus r.offset r.length value m) (r :: rest) =
      (do let tail ← fold arch n size .nothing rest
          return ⟨r.offset,⟨0,2^r.length,false,some m⟩,t,value⟩ :: tail) := by
  have single := legal_code legal
  rw [code] at single
  rw [fold.eq_def]
  simp only [single,ite_false,legal,target,code,require,beq_self_eq_true,
    Bool.and_self,ite_true,bind,Except.bind]

theorem fold_addend {arch : Arch} {n : Numbering} {size offset : Nat} {value : Int}
    (arm : arch ≠ .x64) (lo : -2^23 ≤ value) (hi : value < 2^23) (rest : List Record) :
    fold arch n size .nothing (⟨offset,(value % 2^24).toNat,false,2,false,ADDEND⟩ :: rest) =
      fold arch n size (.addend offset value) rest := by
  conv => lhs; rw [fold.eq_def]
  simp only [arm,ne_eq,not_false_eq_true,and_self,ite_true,signed24_exact lo hi,Bool.false_eq_true,
    ite_false]

/-- Splitting a fixup into records and joining them gives it back, and
the records after it are read as if it were not there. -/
theorem fold_records {arch : Arch} {n : Numbering} {symbol : Nat → Nat} {size length : Nat}
    {f : Fixup} (w : Writable arch n symbol size length f) (rest : List Record) :
    fold arch n size .nothing (records arch symbol length f ++ rest) =
      (do let tail ← fold arch n size .nothing rest; return f :: tail) := by
  obtain ⟨offset,⟨code,width,pcrel,minus⟩,target,addend⟩ := f
  obtain ⟨rfl,known,legal,whole,small,pair⟩ := w
  -- After the ADDEND, if there is one, both cases are alike.
  have finish (before : Before)
      (start : before = .nothing ∧ addend = 0 ∨ before = .addend offset addend) :
      fold arch n size before (taken arch symbol offset length minus ++
        ⟨offset,(name symbol target).1,pcrel,length,(name symbol target).2,code⟩ :: rest) =
      (do let tail ← fold arch n size .nothing rest
          return ⟨offset,⟨code,2^length,pcrel,minus⟩,target,addend⟩ :: tail) := by
    cases minus with
    | none => exact fold_plain legal (target_name known ..) whole addend before start rest
    | some m =>
      obtain ⟨km,rfl,rfl⟩ := pair m rfl
      simp only [taken,List.cons_append,List.nil_append]
      rw [fold_minus (legal_minus legal) (target_name km ..) rfl addend before start]
      exact fold_number (r := ⟨offset,(name symbol target).1,false,length,(name symbol target).2,0⟩)
        legal (target_name known ..) rfl addend rest
  by_cases zero : addend = 0
  · have := finish .nothing (.inl ⟨rfl,zero⟩)
    simp only [records,zero,ite_true,List.nil_append,List.append_assoc,List.cons_append] at this ⊢
    exact this
  · obtain ⟨arm,lo,hi⟩ := small.resolve_left zero
    have := finish (.addend offset addend) (.inr rfl)
    simp only [records,zero,ite_false,List.cons_append,List.nil_append,List.append_assoc]
    rw [fold_addend arm lo hi]
    exact this

end MachoLink.Reloc
