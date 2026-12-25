import ShortMeaningProofs
import ShortConditions

/-! The detailed description of a static program implies the short one. This is the part about thread-local variables:
if `Case.access` accepts the code of an access, the short description does too. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr
open LinkReference.TlsLower (Form gdForm ldForm subForm ieForm descForm apxForm evexForm)

variable {c : Case} {β : Nat} {x : Inputs} {l : Layout} {base file : Nat} {d : SystemLink.Contribution} {r : SystemLink.Reloc} {t : Target}
  {kind size : Nat}

/-- What the two descriptions know about a relocation for a thread-local variable. -/
structure ThreadAgrees (x : Inputs) (l : Layout) (β : Nat) (c : Case) (base file : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc) (t : Target) (kind : Nat) : Prop where
  missing : c.place (c.link.key file r.symbol) = .missing → absent x t = true
  plain : (∃ g n off, c.place (c.link.key file r.symbol) = .inside g n off) → ∀ a n, a < 2^64 → c.stands (c.link.key file r.symbol) a n true = true → (((l.shift β).address x t : Int)-(β+a)) % 2^64 = 0
  spot : ∀ n, spot x t kind n = (t,n)
  function : kind ≠ 10
  pointer : c.block.2 = threadPointer (image c β).headers
  fits : Aligns (image c β) β
  /-- A program with thread-local variables has a template. -/
  some_ : c.view.template.isSome = true → (template (image c β).headers).isSome = true
  /-- The operand counts from the end of its instruction. -/
  operand : r.code ∈ [19,22,34,44,45,50] → r.addend = -4
  quiet : ∀ s, slotAt c base file d r = some s → l.Quiet x s

/-- The address belongs to the variable, or the variable is missing. -/
theorem ThreadAgrees.owned (s : ThreadAgrees x l β c base file d r t kind) {a n : Int} (ok : c.owns (c.link.key file r.symbol) a n = true) :
    absent x t = true ∨ (((l.shift β).address x t : Int)+n-(β+a)) % 2^64 = 0 ∧ threadPointer (running c β).headers = β+c.block.2 := by
  unfold Case.owns at ok
  split at ok
  · rename_i gone; exact .inl (s.missing gone)
  · rename_i place
    right
    simp only [Bool.and_eq_true] at ok
    have := s.plain ⟨_,_,_,place⟩ _ _ (by omega) ok.2
    refine ⟨by omega,?_⟩
    rw [s.pointer]
    exact pointer_lift s.fits (s.some_ ok.1)
  · cases ok

/-- A word with the distance of a variable from the thread pointer. -/
theorem ThreadAgrees.initial (h : Alone c β) (s : ThreadAgrees x l β c base file d r t kind) {site : Nat} {n : Int}
    (ok : c.initial site (c.link.key file r.symbol) n = true) : ∃ v, c.number site 8 = some v ∧ Still c.view site 8 ∧
      (running c β).memory.word (β+site) = some (.number v) ∧ (absent x t = true ∨ (((l.shift β).address x t : Int)+n-threadPointer (running c β).headers-v) % 2^64 = 0) := by
  have word : c.view.machine.word = 8 := by rw [h.reads.machine]; rfl
  unfold Case.initial Case.distance at ok
  cases hit : c.view.sites[site]? with
  | some e =>
    rcases h.code (c.file.read.listed hit).1 with code | code
    · simp only [h.word_indirect hit code,Option.any_none] at ok; cases ok
    · simp only [h.word_relative hit code,Option.any_none] at ok; cases ok
  | none =>
    unfold View.word at ok
    rw [word] at ok
    cases near : c.view.offset c.bytes site 8 with
    | none => simp only [hit,near,Option.map_none,Option.any_none] at ok; cases ok
    | some p =>
      have value : c.view.machine.format.address c.bytes p = num c.bytes p 8 := by rw [h.reads.machine]; exact usual_address _ _
      simp only [hit,near,Option.map_some,value,h.shared,Bool.false_or] at ok
      split at ok
      · cases ok
      · rename_i still
        have still := h.still (by simpa using still)
        refine ⟨num c.bytes p 8,?_,still,(running_word site).trans (by rw [h.word near still]; rfl),?_⟩
        · unfold Case.number
          rw [show c.near site 8 = some p from near]
          simp only [Option.map_some,num_eq]
        · rcases s.owned ok with gone | ⟨same,pointer⟩
          · exact .inl gone
          · right
            omega

/-- The block of a program ends at the thread pointer. -/
theorem program_behind : (running c β).behind = 0 := by
  show (image c β).behind = 0
  unfold image
  split <;> rfl

/-- The field is right as it is. -/
abbrev Kept (x : Inputs) (l : Layout) (β : Nat) (c : Case) (base : Nat) (r : SystemLink.Reloc) (t : Target) (kind size gap : Nat) : Prop :=
  Means x (running c β) (l.shift β) gap t kind size r.code r.addend (β+(base+r.offset))

variable {next : Option SystemLink.Reloc} {from_ : Option Nat} {acc : Case.Access} {gap : Nat}

theorem pointer_access (h : Alone c β) (s : ThreadAgrees x l β c base file d r t kind) (code : r.code = 18)
    (ok : c.access base file d r next from_ = some acc) (good : acc.ok = true) :
    acc.change = (r.offset,8) ∧ acc.joined = false ∧ Kept x l β c base r t kind size gap := by
  unfold Case.access at ok
  rw [code] at ok
  cases ok
  obtain ⟨v,read,still,word,means⟩ := s.initial h good
  have here := h.raised read still
  refine ⟨rfl,rfl,?_⟩
  unfold Kept Means
  simp only [code,formula]
  rcases means with gone | same
  · exact .inl gone
  · exact .inr (holds_wrap (number_small image_small here) here (by rw [program_behind]; omega))

theorem direct_access (h : Alone c β) (s : ThreadAgrees x l β c base file d r t kind) (code : r.code = 23)
    (ok : c.access base file d r next from_ = some acc) (good : acc.ok = true) :
    acc.change = (r.offset,4) ∧ acc.joined = false ∧ Kept x l β c base r t kind size gap := by
  unfold Case.access at ok
  rw [code] at ok
  dsimp only at ok
  obtain ⟨v,dist,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨raw,read,rfl⟩ := Option.map_eq_some_iff.mp dist
  simp only [Bool.and_eq_true] at good
  have here := h.raised read (h.still good.1.2)
  refine ⟨rfl,rfl,?_⟩
  unfold Kept Means
  simp only [code,formula]
  rcases s.owned good.2 with gone | ⟨same,pointer⟩
  · exact .inl gone
  · refine .inr (holds_signed (number_small image_small here) here (.inr (.inr rfl)) ?_)
    rw [program_behind]
    omega

/-- An offset in the block of the thread. It counts from where the code of the section found the block. -/
theorem block_access (h : Alone c β) (s : ThreadAgrees x l β c base file d r t kind) {width : Nat} {range : Range}
    (code : r.code = 17 ∧ width = 8 ∧ range = .wrap ∨ r.code = 21 ∧ width = 4 ∧ range = .signed)
    (start : ((if d.code then from_.getD c.block.2 else c.block.1 : Nat) : Int)+gap = threadPointer (image c β).headers)
    (ok : c.access base file d r next from_ = some acc) (good : acc.ok = true) :
    acc.change = (r.offset,width) ∧ acc.joined = false ∧ Kept x l β c base r t kind size gap := by
  have mine : formula r.code = some (.block,width,range) := by rcases code with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> rw [e] <;> rfl
  let from' : Nat := if d.code then from_.getD (if c.shared then c.block.1 else c.block.2) else c.block.1
  have ok : (c.displacement (base+r.offset) width).bind (fun v => some (Case.Access.mk (r.offset,width)
      (c.file.still (base+r.offset) width && c.owns (c.link.key file r.symbol) ((from' : Int)+v) r.addend) none false none)) = some acc := by
    rw [← ok]
    unfold Case.access
    rcases code with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> rw [e] <;> rfl
  obtain ⟨v,dist,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨raw,read,rfl⟩ := Option.map_eq_some_iff.mp dist
  simp only [from',Bool.and_eq_true,h.shared,Bool.false_eq_true,ite_false] at good
  have here := h.raised read (h.still good.1)
  refine ⟨rfl,rfl,?_⟩
  unfold Kept Means
  simp only [mine]
  rcases s.owned good.2 with gone | ⟨same,pointer⟩
  · exact .inl gone
  · refine .inr (holds_there (number_small image_small here) here ?_ (by have := s.pointer; omega))
    rcases code with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl ⟨.inr (.inr rfl),rfl⟩

/-- The code around the field is one of the replacements of the short description, which can take the call that follows with it. -/
def Swapped (x : Inputs) (l : Layout) (β : Nat) (c : Case) (base : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc) (t : Target) (kind size gap : Nat)
    (call : Bool) (ch : Case.Change) : Prop :=
  ∃ (n : Nat) (e : Short.Change), (changes gap r.code (Elf.bytes d.data) r.offset)[n]? = some e ∧ e.back ≤ r.offset ∧ e.call = call ∧
    ch = (r.offset-e.back,e.code.length) ∧ let a := base+(r.offset-e.back)
    (∀ i < e.code.length, (∀ f ∈ e.field, i < f.1 ∨ f.1+4 ≤ i) → Firm c (a+i) e.code[i]!) ∧
    ∀ f ∈ e.field, Means x (running c β) (l.shift β) gap t kind size f.2.1 (r.addend+f.2.2) (β+(a+f.1))

/-- The number that a replacement stores, if the rest of its code is there. -/
def valueOf (c : Case) (base : Nat) (r : SystemLink.Reloc) (f : Form) : Option Int := do
  let a := base+r.offset
  guard (f.back ≤ r.offset && c.file.still (a-f.back) f.code.length)
  match f.imm with
  | none => if c.has (a-f.back) f.code then some 0 else none
  | some i =>
    guard (c.has (a-f.back) (f.code.take i) && c.has (a-f.back+i+4) (f.code.drop (i+4)))
    c.displacement (a-f.back+i) 4

theorem value_there (h : Alone c β) {f : Form} {n : Int} (ok : valueOf c base r f = some n) (fits : ∀ i ∈ f.imm, i+4 ≤ f.code.length) :
    f.back ≤ r.offset ∧ (∀ i < f.code.length, (∀ j ∈ f.imm, i < j ∨ j+4 ≤ i) → Firm c (base+(r.offset-f.back)+i) f.code[i]!) ∧
      (f.imm = none → n = 0) ∧ ∀ i ∈ f.imm, ∃ raw, (image c β).memory.number (base+(r.offset-f.back)+i) 4 = some raw ∧ n = Case.signed 4 raw := by
  unfold valueOf at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨back,still⟩,ok⟩ := ok
  have still := h.still still
  rw [show base+r.offset-f.back = base+(r.offset-f.back) by omega] at still ok
  refine ⟨back,?_⟩
  cases imm : f.imm with
  | none =>
    rw [imm] at ok
    dsimp only at ok
    split at ok <;> cases ok
    rename_i has
    exact ⟨fun i lt _ => Alone.has_firm has still lt,fun _ => rfl,fun i hi => by cases hi⟩
  | some j =>
    rw [imm] at ok
    simp only [Option.bind_eq_some_iff,guard_some] at ok
    obtain ⟨_,⟨front,rest⟩,dist⟩ := ok
    obtain ⟨raw,read,rfl⟩ := Option.map_eq_some_iff.mp dist
    have le := fits j imm
    refine ⟨fun i lt out => ?_,(fun e => nomatch e),fun i hi => ?_⟩
    · have out := out j rfl
      by_cases low : i < j
      · have := Alone.has_firm front (fun e he => by have := still e he; rw [List.length_take]; omega) (i := i) (by rw [List.length_take]; omega)
        rwa [show (f.code.take j)[i]! = f.code[i]! by simp [low]] at this
      · have := Alone.has_firm rest (fun e he => by have := still e he; rw [List.length_drop]; omega) (i := i-(j+4)) (by rw [List.length_drop]; omega)
        rw [show base+(r.offset-f.back)+j+4+(i-(j+4)) = base+(r.offset-f.back)+i by omega] at this
        rwa [show (f.code.drop (j+4))[i-(j+4)]! = f.code[i]! by simp [List.getElem?_drop,show j+4+(i-(j+4)) = i by omega]] at this
    · cases hi
      exact ⟨raw,h.number read fun e he => by have := still e he; omega,rfl⟩

/-- The bytes of the section before the field, as `Case.access` takes them. -/
def beforeOf (d : SystemLink.Contribution) (r : SystemLink.Reloc) (n : Nat) : List Nat :=
  if n ≤ r.offset then if r.offset-n+n ≤ d.size then (List.range n).map fun i => Elf.bytes d.data (r.offset-n+i) else [] else []

theorem before_same {n : Nat} (some_ : (beforeOf d r n).length = n) (pos : n ≠ 0) : n ≤ r.offset ∧
    beforeOf d r n = (List.range n).map fun i => Elf.bytes d.data (r.offset-n+i) := by
  unfold beforeOf at some_ ⊢
  split at some_
  · split at some_
    · rename_i a b; exact ⟨a,by rw [ite_eq_left a,ite_eq_left b]⟩
    · exact absurd some_.symm pos
  · exact absurd some_.symm pos

/-- The forms of a load of the offset. -/
def loadForm (d : SystemLink.Contribution) (r : SystemLink.Reloc) : Nat × Option Form :=
  match r.code with
  | 22 => (3,ieForm (beforeOf d r 3))
  | 44 => (4,apxForm 0x8b (beforeOf d r 4))
  | _ => (6,evexForm (beforeOf d r 6))

private theorem access_load (code : r.code = 22 ∨ r.code = 44 ∨ r.code = 50) : (c.access base file d r next from_) =
    if ((loadForm d r).1 ≤ r.offset && c.has (base+r.offset-(loadForm d r).1) (beforeOf d r (loadForm d r).1) && c.file.still (base+r.offset) 4) = true then
      some ⟨(r.offset,4),(c.leads (base+r.offset)).any (c.initial · (c.link.key file r.symbol) (r.addend+4)),none,false,none⟩
    else (loadForm d r).2.bind fun f => (valueOf c base r f).bind fun v =>
      some ⟨(r.offset-f.back,f.code.length),!c.shared && c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+v) (r.addend+4),none,false,none⟩ := by
  unfold Case.access loadForm
  rcases code with e | e | e <;> rw [e] <;> rfl

theorem ieForm_shape {b : List Nat} {f : Form} (ok : ieForm b = some f) : b.length = 3 ∧ ∃ i, f.imm = some i ∧ i+4 ≤ f.code.length := by
  unfold ieForm at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some] at ok
    obtain ⟨_,_,r,_,ok⟩ := ok
    refine ⟨rfl,?_⟩
    split at ok
    · cases ok; exact ⟨3,rfl,by simp⟩
    · simp only [Option.bind_eq_some_iff,guard_some] at ok
      obtain ⟨_,_,ok⟩ := ok
      split at ok <;> cases ok <;> exact ⟨3,rfl,by simp⟩
  · cases ok

theorem descForm_shape {b : List Nat} {f : Form} (ok : descForm b = some f) : b.length = 3 ∧ ∃ i, f.imm = some i ∧ i+4 ≤ f.code.length := by
  unfold descForm at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some] at ok
    obtain ⟨_,_,r,_,ok⟩ := ok
    cases ok
    exact ⟨rfl,3,rfl,by simp⟩
  · cases ok

theorem apxForm_shape {op : Nat} {b : List Nat} {f : Form} (ok : apxForm op b = some f) : b.length = 4 ∧ ∃ i, f.imm = some i ∧ i+4 ≤ f.code.length := by
  unfold apxForm at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some] at ok
    obtain ⟨_,_,r,_,ok⟩ := ok
    cases ok
    exact ⟨rfl,4,rfl,by simp⟩
  · cases ok

theorem evexForm_shape {b : List Nat} {f : Form} (ok : evexForm b = some f) : b.length = 6 ∧ ∃ i, f.imm = some i ∧ i+4 ≤ f.code.length := by
  unfold evexForm at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some] at ok
    obtain ⟨_,_,r,_,ok⟩ := ok
    cases ok
    exact ⟨rfl,6,rfl,by simp⟩
  · cases ok

/-- A replacement that stores the offset from the thread pointer. -/
theorem swapped_offset (h : Alone c β) (s : ThreadAgrees x l β c base file d r t kind) {f : Form} {n : Int} {i k : Nat} {call : Bool}
    (add : r.addend = -4) (value : valueOf c base r f = some n) (imm : f.imm = some i) (fits : i+4 ≤ f.code.length)
    (listed : (changes gap r.code (Elf.bytes d.data) r.offset)[k]? = some (.ofForm f call))
    (ok : c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+n) (r.addend+4) = true) :
    Swapped x l β c base d r t kind size gap call (r.offset-f.back,f.code.length) := by
  obtain ⟨back,bytes,_,field⟩ := value_there h value fun j hj => by rw [imm] at hj; cases hj; exact fits
  obtain ⟨raw,read,rfl⟩ := field i imm
  refine ⟨k,_,listed,back,rfl,rfl,?_,?_⟩
  · intro j lt out
    refine bytes j lt fun q hq => ?_
    rw [imm] at hq
    cases hq
    exact out (i,23,4) (by simp [Change.ofForm,imm])
  · intro g hg
    simp only [Change.ofForm,imm,Option.map_some,Option.mem_def,Option.some.injEq] at hg
    subst hg
    unfold Means
    simp only [formula,Change.ofForm]
    rcases s.owned ok with gone | ⟨same,pointer⟩
    · exact .inl gone
    · have read := (lift_number (β := β) ..).trans read
      refine .inr (holds_signed (number_small image_small read) read (.inr (.inr rfl)) ?_)
      rw [program_behind]
      omega

theorem slotAt_load (code : r.code = 22 ∨ r.code = 44 ∨ r.code = 50) (add : r.addend = -4) {site : Nat} (leads : c.leads (base+r.offset) = some site)
    (ok : c.access base file d r none none = some acc) (same : acc.change = (r.offset,4)) : slotAt c base file d r = some site := by
  obtain ⟨n,read,rfl⟩ := Option.map_eq_some_iff.mp leads
  have thread : Case.threadCode r.code = true := by rcases code with e | e | e <;> rw [e] <;> rfl
  have known : SystemLink.X86.rule r.code = some (.whole (.slotRelative .threadOffset) 4 .signed) := by rcases code with e | e | e <;> rw [e] <;> rfl
  have ok : (c.access base file d r none none).any (·.change == (r.offset,4)) = true := by rw [ok]; simpa using same
  unfold slotAt
  simp only [known,thread,read,bind,Option.bind,SystemLink.Rule.whole,ite_true]
  rw [guard_some (u := ()).mpr ok]
  simp only [add,less]
  congr 3
  omega

theorem load_access (h : Alone c β) (s : ThreadAgrees x l β c base file d r t kind) (code : r.code = 22 ∨ r.code = 44 ∨ r.code = 50)
    (ok : c.access base file d r next from_ = some acc) (good : acc.ok = true) : acc.joined = false ∧
    (acc.change = (r.offset,4) ∧ Kept x l β c base r t kind size gap ∨ Swapped x l β c base d r t kind size gap false acc.change) := by
  have add := s.operand (by rcases code with e | e | e <;> simp [e])
  rw [access_load code] at ok
  split at ok
  · rename_i kept
    simp only [Bool.and_eq_true] at kept
    cases ok
    refine ⟨rfl,.inl ⟨rfl,?_⟩⟩
    obtain ⟨site,leads,ok⟩ := any_some good
    have quiet := s.quiet site (slotAt_load code add leads (by rw [access_load code]; simp only [kept.1,kept.2,Bool.and_self,ite_true]; rfl) rfl)
    obtain ⟨v,read,_,word,means⟩ := s.initial h ok
    have names := h.leads leads (h.still kept.2)
    have mine : formula r.code = some (.threadSlot,4,.signed) := by rcases code with e | e | e <;> rw [e] <;> rfl
    unfold Kept Means
    simp only [mine,add]
    rcases means with gone | same
    · exact .inl gone
    · refine .inr ⟨β+site,?_,?_,lift_quiet quiet⟩
      · have := h.small
        have low := h.low_word (a := site) (w := .number v) (by
          have := word
          rw [running_word] at this
          cases at_ : (image c β).memory.word site with
          | none => rw [at_] at this; cases this
          | some w =>
            rw [at_] at this
            cases w with
            | number n => exact this
            | chosen f => cases this)
        refine (lift_names ..).trans ?_
        rw [names,Option.map_some,Nat.mod_eq_of_lt (by omega)]
      rw [word]
      congr 2
      have := number_eight read
      rw [program_behind]
      omega
  · obtain ⟨f,form,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n,value,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    refine ⟨rfl,.inr ?_⟩
    simp only [h.shared,Bool.not_false,Bool.true_and] at good
    have shape : ∃ i, f.imm = some i ∧ i+4 ≤ f.code.length ∧ (changes gap r.code (Elf.bytes d.data) r.offset)[0]? = some (.ofForm f false) := by
      unfold loadForm at form
      rcases code with e | e | e <;> rw [e] at form ⊢
      · obtain ⟨len,i,imm,fits⟩ := ieForm_shape form
        obtain ⟨le,same⟩ := before_same len (by decide)
        refine ⟨i,imm,fits,?_⟩
        replace form : ieForm (beforeOf d r 3) = some f := form
        change ((ieForm (if 3 ≤ r.offset then _ else [])).map (Change.ofForm · false)).toList[0]? = _
        rw [ite_eq_left le,← same,form]
        rfl
      · obtain ⟨len,i,imm,fits⟩ := apxForm_shape form
        obtain ⟨le,same⟩ := before_same len (by decide)
        refine ⟨i,imm,fits,?_⟩
        replace form : apxForm 0x8b (beforeOf d r 4) = some f := form
        change ((apxForm 0x8b (if 4 ≤ r.offset then _ else [])).map (Change.ofForm · false)).toList[0]? = _
        rw [ite_eq_left le,← same,form]
        rfl
      · obtain ⟨len,i,imm,fits⟩ := evexForm_shape form
        obtain ⟨le,same⟩ := before_same len (by decide)
        refine ⟨i,imm,fits,?_⟩
        replace form : evexForm (beforeOf d r 6) = some f := form
        change ((evexForm (if 6 ≤ r.offset then _ else [])).map (Change.ofForm · false)).toList[0]? = _
        rw [ite_eq_left le,← same,form]
        rfl
    obtain ⟨i,imm,fits,listed⟩ := shape
    exact swapped_offset h s add value imm fits listed good

/-! ## Calls that find a variable -/

/-- The bytes behind the field, as `Case.access` takes them. -/
def afterOf (d : SystemLink.Contribution) (r : SystemLink.Reloc) : List Nat :=
  let n := min 15 (d.size-(r.offset+4))
  if r.offset+4+n ≤ d.size then (List.range n).map fun i => Elf.bytes d.data (r.offset+4+i) else []

theorem after_same : ∃ more, (List.range 15).map (fun i => Elf.bytes d.data (r.offset+4+i)) = afterOf d r ++ more := by
  unfold afterOf
  dsimp only
  split
  · have le : min 15 (d.size-(r.offset+4)) ≤ 15 := Nat.min_le_left _ _
    generalize min 15 (d.size-(r.offset+4)) = m at le ⊢
    refine ⟨(List.range (15-m)).map ((fun i => Elf.bytes d.data (r.offset+4+i)) ∘ (m+·)),?_⟩
    rw [← List.map_map,← List.map_append,← List.range_add,show m+(15-m) = 15 by omega]
  · exact ⟨_,rfl⟩

theorem large_more {a e : List Nat} (ok : LinkReference.TlsLower.largeCall a = true) : LinkReference.TlsLower.largeCall (a++e) = true := by
  unfold LinkReference.TlsLower.largeCall at ok
  split at ok
  · simpa [LinkReference.TlsLower.largeCall] using ok
  · cases ok

theorem large_length {a : List Nat} (ok : LinkReference.TlsLower.largeCall a = true) : 15 ≤ a.length := by
  unfold LinkReference.TlsLower.largeCall at ok
  split at ok
  · simp
  · cases ok

theorem gdForm_more {b a e : List Nat} {z : Form × LinkReference.TlsLower.Callee} (ok : gdForm b a = some z) : gdForm b (a++e) = some z := by
  have take : ∀ {n : Nat}, n ≤ a.length → (a++e).take n = a.take n := fun h => List.take_append_of_le_length h
  have long : ∀ {xs : List Nat}, (a.take 4 == xs) = true → xs.length = 4 → 4 ≤ a.length := by
    intro xs eq len
    rw [← beq_iff_eq.mp eq,List.length_take] at len
    omega
  unfold gdForm at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · rename_i yes
    rw [Bool.and_eq_true] at yes
    rw [take (long yes.2 rfl),ite_eq_left (by rw [yes.1,yes.2]; rfl)]
    exact ok
  · rename_i no
    split at ok
    · rename_i yes
      have yes' := yes
      rw [Bool.and_eq_true] at yes'
      rw [take (long yes'.2 rfl),ite_eq_right no,ite_eq_left yes]
      exact ok
    · rename_i no'
      split at ok
      · rename_i yes
        rw [Bool.and_eq_true] at yes
        rw [take (by have := large_length yes.2; omega),ite_eq_right no,ite_eq_right no',ite_eq_left (by rw [yes.1,large_more yes.2]; rfl)]
        exact ok
      · cases ok

/-- Every replacement has one field, and takes the call that follows with it. -/
theorem gdForm_shape {b a : List Nat} {f : Form} {callee : LinkReference.TlsLower.Callee} (ok : gdForm b a = some (f,callee)) :
    f.imm = some 12 ∧ 16 ≤ f.code.length ∧ callee.delta+f.back < f.code.length ∧ 0 < callee.delta := by
  unfold gdForm at ok
  dsimp only at ok
  split at ok
  · cases ok; decide
  · split at ok
    · cases ok; decide
    · split at ok <;> cases ok
      decide

private theorem access_general (code : r.code = 19) : (c.access base file d r next from_) =
    let a := base+r.offset
    let k := c.link.key file r.symbol
    if (3 ≤ r.offset && c.has (a-3) (beforeOf d r 3) && c.file.still a 4) = true then some ⟨(r.offset,4),(c.leads a).any (c.general · k),none,false,none⟩
    else ((gdForm (beforeOf d r 4) (afterOf d r)).or (gdForm (beforeOf d r 3) (afterOf d r))).bind fun (f,callee) =>
      (guard (next.any fun (y : SystemLink.Reloc) => y.offset == r.offset+callee.delta && callee.codes.contains y.code && c.label (c.link.key file y.symbol) == "__tls_get_addr") : Option Unit).bind fun _ =>
        match valueOf c base r f with
        | some n => some ⟨(r.offset-f.back,f.code.length),!c.shared && c.owns k ((c.block.2 : Int)+n) 0,none,true,none⟩
        | none => (valueOf c base r {f with code := LinkReference.TlsLower.loadTP ++ [0x48,0x03,0x05,0,0,0,0] ++ f.code.drop 16}).bind fun _ =>
          some ⟨(r.offset-f.back,f.code.length),(c.leads (a-f.back+12)).any (c.initial · k 0),none,true,none⟩ := by
  unfold Case.access
  rw [code]
  dsimp only
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine Option.bind_congr fun z _ => ?_
  refine Option.bind_congr fun _ _ => ?_
  change (match valueOf c base r z.1 with | some n => _ | x => _) = _
  cases valueOf c base r z.1 <;> rfl

/-- The code that finds one variable became a load of its offset. `lowered` says so: a static program needs no call and no word in the GOT. -/
theorem general_access (h : Alone c β) (s : ThreadAgrees x l β c base file d r t kind) (code : r.code = 19)
    (lowered : (3 ≤ r.offset && c.has (base+r.offset-3) (beforeOf d r 3) && c.file.still (base+r.offset) 4) = false ∧
      ∀ f callee, (gdForm (beforeOf d r 4) (afterOf d r)).or (gdForm (beforeOf d r 3) (afterOf d r)) = some (f,callee) → (valueOf c base r f).isSome = true)
    (ok : c.access base file d r next from_ = some acc) (good : acc.ok = true) :
    acc.joined = true ∧ Swapped x l β c base d r t kind size gap true acc.change ∧
      ∃ y, next = some y ∧ r.offset < y.offset ∧ y.offset < acc.change.1+acc.change.2 := by
  have add := s.operand (by simp [code])
  rw [access_general code] at ok
  dsimp only at ok
  rw [lowered.1,ite_eq_right Bool.false_ne_true] at ok
  obtain ⟨⟨f,callee⟩,form,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,call,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨n,value⟩ := Option.isSome_iff_exists.mp (lowered.2 f callee form)
  rw [value] at ok
  cases ok
  simp only [h.shared,Bool.not_false,Bool.true_and] at good
  obtain ⟨y,rfl,calls⟩ := any_some (guard_some.mp call)
  have empty : ∀ a, gdForm [] a = none := fun a => by simp [gdForm]
  obtain ⟨more,after⟩ := after_same (d := d) (r := r)
  have use : ∀ {n : Nat} {z}, gdForm (beforeOf d r n) (afterOf d r) = some z →
      gdForm (if n ≤ r.offset then (List.range n).map (fun i => Elf.bytes d.data (r.offset-n+i)) else [])
        ((List.range 15).map fun i => Elf.bytes d.data (r.offset+4+i)) = some z := by
    intro n z found
    have same : beforeOf d r n = if n ≤ r.offset then (List.range n).map (fun i => Elf.bytes d.data (r.offset-n+i)) else [] := by
      unfold beforeOf at found ⊢
      split
      · rename_i a
        rw [ite_eq_left a] at found
        split
        · rfl
        · rename_i b; rw [ite_eq_right b,empty] at found; cases found
      · rfl
    rw [← same,after]
    exact gdForm_more found
  have listed : (changes gap r.code (Elf.bytes d.data) r.offset)[0]? = some (.ofForm f true) := by
    rw [code]
    change (((gdForm (if 4 ≤ r.offset then _ else []) _).or (gdForm (if 3 ≤ r.offset then _ else []) _)).toList.flatMap fun f => [Change.ofForm f.1 true,Change.added f.1])[0]? = _
    rcases Option.or_eq_some_iff.mp form with one | ⟨none_,two⟩
    · rw [use one]; rfl
    · have near : ¬4 ≤ r.offset := by
        intro far
        have inside : r.offset ≤ d.size := by
          apply Classical.byContradiction
          intro out
          rw [show beforeOf d r 3 = [] by unfold beforeOf; rw [ite_eq_left (by omega),ite_eq_right (by omega)],empty] at two
          cases two
        have three : beforeOf d r 3 = [Elf.bytes d.data (r.offset-3),Elf.bytes d.data (r.offset-3+1),Elf.bytes d.data (r.offset-3+2)] := by
          unfold beforeOf
          rw [ite_eq_left (by omega),ite_eq_left (by omega)]
          rfl
        have four : beforeOf d r 4 = [Elf.bytes d.data (r.offset-4),Elf.bytes d.data (r.offset-3),Elf.bytes d.data (r.offset-3+1),Elf.bytes d.data (r.offset-3+2)] := by
          unfold beforeOf
          rw [ite_eq_left (by omega),ite_eq_left (by omega)]
          simp [List.range,List.range.loop,show r.offset-4+1 = r.offset-3 by omega,show r.offset-4+2 = r.offset-3+1 by omega,show r.offset-4+3 = r.offset-3+2 by omega]
        rw [three] at two
        rw [four] at none_
        unfold gdForm at two none_
        simp only [List.length_cons,List.length_nil,List.drop,Nat.reduceAdd,Nat.reduceSub] at two none_
        split at two
        · rename_i yes; simp at yes
        · split at two
          · rename_i yes; simp at yes
          · split at two
            · rename_i yes
              rw [yes] at none_
              split at none_
              · cases none_
              · split at none_ <;> cases none_
            · cases two
      rw [ite_eq_right near,empty,use two]
      rfl
  have shape : f.imm = some 12 ∧ 16 ≤ f.code.length ∧ callee.delta+f.back < f.code.length ∧ 0 < callee.delta := by
    rcases Option.or_eq_some_iff.mp form with one | ⟨_,two⟩
    · exact gdForm_shape one
    · exact gdForm_shape two
  refine ⟨rfl,swapped_offset h s add value shape.1 (by have := shape.2.1; dsimp only; omega) listed (by rw [add]; exact good),y,rfl,?_⟩
  have back := (value_there h value fun j hj => by rw [shape.1] at hj; cases hj; exact shape.2.1).1
  have at_ : y.offset = r.offset+callee.delta := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp calls).1).1
  have := shape.2.2
  dsimp only
  omega

/-! ## The start of the block -/

private theorem access_module (code : r.code = 20) : (c.access base file d r next from_) =
    let a := base+r.offset
    if (3 ≤ r.offset && c.has (a-3) (beforeOf d r 3) && c.file.still a 4) = true then (c.leads a).bind fun site =>
      some ⟨(r.offset,4),c.self site && c.view.word c.bytes (site+8) == some (.fixed 0),some c.block.1,false,none⟩
    else (guard (!c.shared) : Option Unit).bind fun _ =>
      [(ldForm (beforeOf d r 3) (afterOf d r),c.block.2),(subForm 0 (beforeOf d r 3) (afterOf d r),c.block.2),
        (subForm (c.block.2-c.block.1) (beforeOf d r 3) (afterOf d r),c.block.1)].findSome? fun (form,from_) => form.bind fun (f,callee) =>
          (valueOf c base r f).bind fun _ =>
          (guard (next.any fun (y : SystemLink.Reloc) => y.offset == r.offset+callee.delta && callee.codes.contains y.code && c.label (c.link.key file y.symbol) == "__tls_get_addr") : Option Unit).bind fun _ =>
            some ⟨(r.offset-f.back,f.code.length),true,some from_,true,none⟩ := by
  unfold Case.access
  rw [code]
  rfl

theorem ldForm_more {b a e : List Nat} {z : Form × LinkReference.TlsLower.Callee} (ok : ldForm b a = some z) : ldForm b (a++e) = some z := by
  have take : ∀ {n : Nat}, n ≤ a.length → (a++e).take n = a.take n := fun h => List.take_append_of_le_length h
  have long : ∀ {n : Nat} {xs : List Nat}, (a.take n == xs) = true → xs.length = n → n ≤ a.length := by
    intro n xs eq len
    rw [← beq_iff_eq.mp eq,List.length_take] at len
    omega
  unfold ldForm at ok ⊢
  split at ok
  · cases ok
  · rename_i no
    rw [ite_eq_right no]
    split at ok
    · rename_i yes
      rw [take (long yes rfl),ite_eq_left yes]; exact ok
    · rename_i no'
      split at ok
      · rename_i yes
        have := long yes rfl
        rw [take (by omega),ite_eq_right no',take this,ite_eq_left yes]; exact ok
      · rename_i no''
        split at ok
        · rename_i yes
          have := large_length yes
          rw [take (by omega),ite_eq_right no',take (by omega),ite_eq_right no'',ite_eq_left (large_more yes)]; exact ok
        · cases ok

theorem subForm_more {gap : Nat} {b a e : List Nat} {z : Form × LinkReference.TlsLower.Callee} (ok : subForm gap b a = some z) : subForm gap b (a++e) = some z := by
  have take : ∀ {n : Nat}, n ≤ a.length → (a++e).take n = a.take n := fun h => List.take_append_of_le_length h
  have long : ∀ {n : Nat} {xs : List Nat}, (a.take n == xs) = true → xs.length = n → n ≤ a.length := by
    intro n xs eq len
    rw [← beq_iff_eq.mp eq,List.length_take] at len
    omega
  -- A longer list only has the call of the large model if the shorter one has it, or if that ended before the end of the call.
  have large : ∀ {n : Nat} {xs : List Nat}, (a.take n == xs) = true → xs.length = n → n ≠ 0 → xs.head? ≠ some 0x48 →
      LinkReference.TlsLower.largeCall (a++e) = false := by
    intro n xs eq len pos head
    rw [Bool.eq_false_iff]
    intro yes
    apply head
    rw [← beq_iff_eq.mp eq]
    cases a with
    | nil => have := long eq len; simp at this; omega
    | cons y ys =>
      unfold LinkReference.TlsLower.largeCall at yes
      split at yes
      · rename_i same
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
        simp only [List.cons_append,List.cons.injEq] at same
        simp [same.1]
      · cases yes
  unfold subForm at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · cases ok
  · rename_i no
    rw [ite_eq_right no]
    split at ok
    · rename_i yes
      rw [ite_eq_left (large_more yes)]; exact ok
    · rename_i small
      split at ok
      · rename_i zero
        by_cases big : LinkReference.TlsLower.largeCall (a++e) = true
        · -- The shorter list has one of the other two calls, so the longer one can't start like this.
          exfalso
          unfold ldForm at ok
          split at ok
          · cases ok
          · split at ok
            · rename_i yes; rw [large yes rfl (by decide) (by decide)] at big; cases big
            · split at ok
              · rename_i yes; rw [large yes rfl (by decide) (by decide)] at big; cases big
              · cases ok
        · rw [ite_eq_right big,ite_eq_left zero]; exact ldForm_more ok
      · rename_i zero
        split at ok
        · rename_i yes
          rw [large yes rfl (by decide) (by decide),ite_eq_right Bool.false_ne_true,ite_eq_right zero,take (long yes rfl),ite_eq_left yes]; exact ok
        · rename_i no'
          split at ok
          · rename_i yes
            have := long yes rfl
            rw [large yes rfl (by decide) (by decide),ite_eq_right Bool.false_ne_true,ite_eq_right zero,take (by omega),ite_eq_right no',take this,ite_eq_left yes]; exact ok
          · cases ok

theorem ldForm_shape {b a : List Nat} {f : Form} {callee : LinkReference.TlsLower.Callee} (ok : ldForm b a = some (f,callee)) :
    b.length = 3 ∧ f.imm = none ∧ f.back = 3 ∧ 0 < callee.delta ∧ callee.delta+3 < f.code.length := by
  unfold ldForm at ok
  split at ok
  · cases ok
  · rename_i three
    have three : b.length = 3 := by simp at three; simp [three]
    refine ⟨three,?_⟩
    split at ok
    · cases ok; decide
    · split at ok
      · cases ok; decide
      · split at ok <;> cases ok
        decide

theorem subForm_shape {gap : Nat} {b a : List Nat} {f : Form} {callee : LinkReference.TlsLower.Callee} (ok : subForm gap b a = some (f,callee)) :
    b.length = 3 ∧ f.imm = none ∧ f.back = 3 ∧ 0 < callee.delta ∧ callee.delta+3 < f.code.length := by
  unfold subForm at ok
  dsimp only at ok
  split at ok
  · cases ok
  · rename_i three
    have three : b.length = 3 := by simp at three; simp [three.1]
    split at ok
    · cases ok; exact ⟨three,by simp [LinkReference.TlsLower.loadTP,LinkReference.TlsLower.largeCallee]⟩
    · split at ok
      · exact ldForm_shape ok
      · split at ok
        · cases ok; exact ⟨three,by simp⟩
        · split at ok <;> cases ok
          exact ⟨three,by simp⟩

/-- The code that finds the block became code for the thread pointer, less `gap`. -/
theorem module_access (h : Alone c β) (code : r.code = 20)
    (lowered : (3 ≤ r.offset && c.has (base+r.offset-3) (beforeOf d r 3) && c.file.still (base+r.offset) 4) = false)
    (gaps : ∀ n, acc.start = some n → gap = c.block.2-n)
    (ok : c.access base file d r next from_ = some acc) :
    acc.joined = true ∧ Swapped x l β c base d r t kind size gap true acc.change ∧
      ∃ y, next = some y ∧ r.offset < y.offset ∧ y.offset < acc.change.1+acc.change.2 := by
  rw [access_module code] at ok
  dsimp only at ok
  rw [lowered,ite_eq_right Bool.false_ne_true] at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨more,after⟩ := after_same (d := d) (r := r)
  have use : ∀ {form : List Nat → List Nat → Option (Form × LinkReference.TlsLower.Callee)} {z}, form (beforeOf d r 3) (afterOf d r) = some z →
      (∀ {b a e z}, form b a = some z → form b (a++e) = some z) → (beforeOf d r 3).length = 3 →
      form (if 3 ≤ r.offset then (List.range 3).map (fun i => Elf.bytes d.data (r.offset-3+i)) else [])
        ((List.range 15).map fun i => Elf.bytes d.data (r.offset+4+i)) = some z := by
    intro form z found grow len
    obtain ⟨le,same⟩ := before_same len (by decide)
    rw [ite_eq_left le,← same,after]
    exact grow found
  -- One form with its place in the list of the short description.
  have one : ∀ {f : Form} {callee : LinkReference.TlsLower.Callee} {start : Nat},
      f.imm = none ∧ f.back = 3 ∧ 0 < callee.delta ∧ callee.delta+3 < f.code.length →
      (gap = c.block.2-start → ∃ k : Nat, (changes gap r.code (Elf.bytes d.data) r.offset)[k]? = some (.ofForm f true)) →
      ((valueOf c base r f).bind fun _ =>
          (guard (next.any fun (y : SystemLink.Reloc) => y.offset == r.offset+callee.delta && callee.codes.contains y.code && c.label (c.link.key file y.symbol) == "__tls_get_addr") : Option Unit).bind fun _ =>
            some (Case.Access.mk (r.offset-f.back,f.code.length) true (some start) true none)) = some acc →
      acc.joined = true ∧ Swapped x l β c base d r t kind size gap true acc.change ∧
        ∃ y, next = some y ∧ r.offset < y.offset ∧ y.offset < acc.change.1+acc.change.2 := by
    intro f callee start ⟨imm,back,pos,inside⟩ listed ok
    obtain ⟨n,value,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,call,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨y,rfl,calls⟩ := any_some (guard_some.mp call)
    have at_ : y.offset = r.offset+callee.delta := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp calls).1).1
    obtain ⟨le,bytes,_,_⟩ := value_there h value fun j hj => by rw [imm] at hj; cases hj
    obtain ⟨k,listed⟩ := listed (gaps start rfl)
    refine ⟨rfl,⟨k,_,listed,le,rfl,rfl,fun i lt _ => bytes i lt (fun j hj => by rw [imm] at hj; cases hj),fun f' hf => ?_⟩,y,rfl,?_⟩
    · simp only [Change.ofForm,imm,Option.map_none] at hf
      cases hf
    · dsimp only
      omega
  have table : ∀ g, changes g r.code (Elf.bytes d.data) r.offset =
      ([subForm g (if 3 ≤ r.offset then (List.range 3).map (fun i => Elf.bytes d.data (r.offset-3+i)) else [])
          ((List.range 15).map fun i => Elf.bytes d.data (r.offset+4+i)),
        if g == 0 then ldForm (if 3 ≤ r.offset then (List.range 3).map (fun i => Elf.bytes d.data (r.offset-3+i)) else [])
          ((List.range 15).map fun i => Elf.bytes d.data (r.offset+4+i)) else none].filterMap id).map fun f => Change.ofForm f.1 true := by
    intro g
    rw [code]
    rfl
  simp only [List.findSome?_cons,List.findSome?_nil] at ok
  split at ok
  · rename_i found
    cases ok
    obtain ⟨⟨f,callee⟩,form,ok⟩ := Option.bind_eq_some_iff.mp found
    have shape := ldForm_shape form
    refine one shape.2 (fun eq => ?_) ok
    rw [Nat.sub_self] at eq
    subst eq
    rw [table,ite_eq_left (show ((0 : Nat) == 0) = true from rfl),use form ldForm_more shape.1]
    cases subForm 0 _ _ with
    | none => exact ⟨0,rfl⟩
    | some z => exact ⟨1,rfl⟩
  · split at ok
    · rename_i found
      cases ok
      obtain ⟨⟨f,callee⟩,form,ok⟩ := Option.bind_eq_some_iff.mp found
      have shape := subForm_shape form
      refine one shape.2 (fun eq => Exists.intro 0 ?_) ok
      rw [Nat.sub_self] at eq
      subst eq
      rw [table,use (form := subForm 0) form subForm_more shape.1]
      rfl
    · split at ok
      · rename_i found
        cases ok
        obtain ⟨⟨f,callee⟩,form,ok⟩ := Option.bind_eq_some_iff.mp found
        have shape := subForm_shape form
        refine one shape.2 (fun eq => Exists.intro 0 ?_) ok
        rw [table,eq,use (form := subForm (c.block.2-c.block.1)) form subForm_more shape.1]
        rfl
      · cases ok

/-! ## Descriptors -/

/-- The forms of code that asks for a descriptor. -/
def descriptorForm (d : SystemLink.Contribution) (r : SystemLink.Reloc) : Nat × Option Form :=
  if r.code == 34 then (3,descForm (beforeOf d r 3)) else (4,apxForm 0x8d (beforeOf d r 4))

private theorem access_descriptor (code : r.code = 34 ∨ r.code = 45) : (c.access base file d r next from_) =
    let a := base+r.offset
    let k := c.link.key file r.symbol
    let n := (descriptorForm d r).1
    let only := c.label k == Case.moduleBase
    if (n ≤ r.offset && c.has (a-n) (beforeOf d r n) && c.file.still a 4) = true then
      (c.leads a).bind fun site => (c.view.sites[site]?).bind fun e => (guard (c.view.machine.request e.code == some .descriptor) : Option Unit).bind fun _ =>
        if (e.row != 0) = true then some ⟨(r.offset,4),(e.addend : Int) == (r.addend+4) % 2^64 && c.finds k e.row,none,false,some true⟩ else
        if only = true then some ⟨(r.offset,4),true,some (c.block.1+e.addend),false,some true⟩ else
        some ⟨(r.offset,4),c.owns k (c.block.1+e.addend) (r.addend+4),none,false,some true⟩ else
    if (n ≤ r.offset && c.has (a-n) ((beforeOf d r n).set (n-2) 0x8b) && c.file.still a 4) = true then
      (c.leads a).bind fun site =>
        if only = true then (c.distance site).bind fun x => some ⟨(r.offset-n,n+4),true,some (x % 2^64).toNat,false,some false⟩ else
        some ⟨(r.offset-n,n+4),c.initial site k (r.addend+4),none,false,some false⟩ else
    (descriptorForm d r).2.bind fun f => (valueOf c base r f).bind fun v => (guard (!c.shared) : Option Unit).bind fun _ =>
      if only = true then some ⟨(r.offset-f.back,f.code.length),true,some (((c.block.2 : Int)+v) % 2^64).toNat,false,some false⟩ else
      some ⟨(r.offset-f.back,f.code.length),c.owns k ((c.block.2 : Int)+v) (r.addend+4),none,false,some false⟩ := by
  unfold Case.access descriptorForm
  rcases code with e | e <;> rw [e] <;> rfl

/-- The code that asks for a descriptor became a load of the offset. -/
theorem descriptor_access (h : Alone c β) (s : ThreadAgrees x l β c base file d r t kind) (code : r.code = 34 ∨ r.code = 45)
    (lowered : ∀ n, r.code = 34 ∧ n = 3 ∨ r.code = 45 ∧ n = 4 → n ≤ r.offset →
      c.has (base+r.offset-n) (beforeOf d r n) = false ∧ c.has (base+r.offset-n) ((beforeOf d r n).set (n-2) 0x8b) = false)
    (only : ∀ n, acc.start = some n → (l.shift β).address x t = β+n ∧ c.view.template.isSome = true)
    (ok : c.access base file d r next from_ = some acc) (good : acc.ok = true) :
    acc.joined = false ∧ Swapped x l β c base d r t kind size gap false acc.change := by
  have add := s.operand (by rcases code with e | e <;> simp [e])
  have which : r.code = 34 ∧ (descriptorForm d r).1 = 3 ∨ r.code = 45 ∧ (descriptorForm d r).1 = 4 := by
    unfold descriptorForm
    rcases code with e | e <;> simp [e]
  have no : ∀ code : List Nat, (∀ (le : (descriptorForm d r).1 ≤ r.offset), c.has (base+r.offset-(descriptorForm d r).1) code = false) →
      ¬(decide ((descriptorForm d r).1 ≤ r.offset) && c.has (base+r.offset-(descriptorForm d r).1) code && c.file.still (base+r.offset) 4) = true := by
    intro code none_ yes
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    rw [none_ yes.1.1] at yes
    cases yes.1.2
  rw [access_descriptor code] at ok
  dsimp only at ok
  rw [ite_eq_right (no _ fun le => (lowered _ which le).1),ite_eq_right (no _ fun le => (lowered _ which le).2)] at ok
  obtain ⟨f,form,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨n,value,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  have shape : ∃ i, f.imm = some i ∧ i+4 ≤ f.code.length ∧ (changes gap r.code (Elf.bytes d.data) r.offset)[0]? = some (.ofForm f false) := by
    unfold descriptorForm at form
    rcases code with e | e <;> rw [e] at form ⊢
    · replace form : descForm (beforeOf d r 3) = some f := form
      obtain ⟨len,i,imm,fits⟩ := descForm_shape form
      obtain ⟨le,same⟩ := before_same len (by decide)
      refine ⟨i,imm,fits,?_⟩
      change ((descForm (if 3 ≤ r.offset then _ else [])).toList.flatMap fun f => [Change.ofForm f false,_])[0]? = _
      rw [ite_eq_left le,← same,form]
      rfl
    · replace form : apxForm 0x8d (beforeOf d r 4) = some f := form
      obtain ⟨len,i,imm,fits⟩ := apxForm_shape form
      obtain ⟨le,same⟩ := before_same len (by decide)
      refine ⟨i,imm,fits,?_⟩
      change ((apxForm 0x8d (if 4 ≤ r.offset then _ else [])).toList.flatMap fun f => [Change.ofForm f false,_])[0]? = _
      rw [ite_eq_left le,← same,form]
      rfl
  obtain ⟨i,imm,fits,listed⟩ := shape
  split at ok <;> cases ok
  · refine ⟨rfl,?_⟩
    obtain ⟨back,bytes,_,field⟩ := value_there h value fun j hj => by rw [imm] at hj; cases hj; exact fits
    obtain ⟨raw,read,rfl⟩ := field i imm
    refine ⟨0,_,listed,back,rfl,rfl,?_,?_⟩
    · intro j lt out
      refine bytes j lt fun q hq => ?_
      rw [imm] at hq
      cases hq
      exact out (i,23,4) (by simp [Change.ofForm,imm])
    · intro g hg
      simp only [Change.ofForm,imm,Option.map_some,Option.mem_def,Option.some.injEq] at hg
      subst hg
      unfold Means
      simp only [formula,Change.ofForm]
      have read := (lift_number (β := β) ..).trans read
      refine .inr (holds_signed (number_small image_small read) read (.inr (.inr rfl)) ?_)
      have ⟨this,some_⟩ := only _ rfl
      have : threadPointer (running c β).headers = _ := pointer_lift s.fits (s.some_ some_)
      have := s.pointer
      rw [program_behind]
      omega
  · exact ⟨rfl,swapped_offset h s add value imm fits listed good⟩

/-- Only the name of the block itself says where offsets count from. -/
theorem descriptor_start (code : r.code = 34 ∨ r.code = 45) (other : (c.label (c.link.key file r.symbol) == Case.moduleBase) = false)
    (ok : c.access base file d r next from_ = some acc) : acc.start = none := by
  rw [access_descriptor code] at ok
  dsimp only at ok
  rw [other] at ok
  simp only [Bool.false_eq_true,ite_false] at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> cases ok <;> rfl
  · split at ok
    · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok; rfl
    · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok; rfl

/-- These accesses don't depend on where offsets count from. -/
theorem access_anywhere (code : r.code = 20 ∨ r.code = 34 ∨ r.code = 45) {to : Option Nat} :
    (c.access base file d r next from_) = c.access base file d r next to := by
  rcases code with e | e
  · rw [access_module e,access_module e]
  · rw [access_descriptor e,access_descriptor e]

private theorem access_marker (code : r.code = 35) : (c.access base file d r next from_) =
    if c.has (base+r.offset) [0xff,0x10] = true then some ⟨(r.offset,0),true,none,false,some true⟩ else
      (guard ((if r.offset+2 ≤ d.size then (List.range 2).map (fun i => Elf.bytes d.data (r.offset+i)) else []) == [0xff,0x10] && c.has (base+r.offset) [0x66,0x90]) : Option Unit).bind fun _ =>
        some ⟨(r.offset,2),true,none,false,some false⟩ := by
  unfold Case.access
  rw [code]
  rfl

/-- The call through a descriptor became an instruction without an effect. -/
theorem marker_access (code : r.code = 35) (lowered : c.has (base+r.offset) [0xff,0x10] = false) (still : Still c.view base d.size)
    (ok : c.access base file d r next from_ = some acc) : acc.joined = false ∧ Swapped x l β c base d r t kind size gap false acc.change := by
  rw [access_marker code,lowered,ite_eq_right Bool.false_ne_true] at ok
  obtain ⟨_,yes,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have yes := Bool.and_eq_true_iff.mp (guard_some.mp yes)
  have inside : r.offset+2 ≤ d.size := by
    apply Classical.byContradiction
    intro out
    rw [ite_eq_right out] at yes
    cases yes.1
  refine ⟨rfl,0,⟨0,[0x66,0x90],none,false⟩,by rw [code]; rfl,Nat.zero_le _,rfl,rfl,fun i lt _ => ?_,fun f hf => by cases hf⟩
  exact Alone.has_firm yes.2 (fun e he => by have := still e he; simp; omega) lt

end Short
