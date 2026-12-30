import SystemLinkReader

/-! Metadata for ordinary x86-64 input objects. The section walk combines
requests. ObjectFile.decode takes the first by name. Keep absence distinct
from a present note with SHF_EXECINSTR clear until the final projection. -/
namespace SystemLink.ReaderFlags
open Relr.Elf Relr.Elf.Objects
open CoreLink (bind_ok letters ofLetters)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
attribute [local irreducible] Relr.Elf.number Short.num

structure Header where
  name : List Nat
  kind : Nat
  flags : Nat

def named (h : Header) := h.name == letters ".note.GNU-stack"
def executable (h : Header) := h.flags &&& 4 != 0

/-- The stack part of SectionFeatures::observe (excluded_modes). -/
def eligible (h : Header) :=
  h.flags &&& 2 == 0 && h.flags &&& 0x80000000 == 0 && (h.kind == 1 || h.kind == 7)

def observe (prior : Option Bool) (h : Header) : Option Bool :=
  if named h && eligible h then some (prior.getD false || executable h) else prior

/-- Repeated notes are fine when their executable bits agree. Neither
the size nor unrelated flags of the note enter the stack request. -/
def Ordinary (hs : List Header) : Prop :=
  (∀ h ∈ hs, named h = true → eligible h = true) ∧
  ∀ h ∈ hs, named h = true → ∀ k ∈ hs, named k = true → executable h = executable k

def note (cs : List Contribution) :=
  (cs.find? (·.name == ".note.GNU-stack")).map Contribution.code

structure Matches (h : Header) (c : Contribution) : Prop where
  name : named h = (c.name == ".note.GNU-stack")
  code : executable h = c.code

private theorem stable {hs : List Header} {x : Bool}
    (same : ∀ k ∈ hs, named k = true → x = executable k) :
    hs.foldl observe (some x) = some x := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.foldl_cons,show observe (some x) h = some x by
      unfold observe
      split
      · rename_i yes
        rw [← same h (by simp) (Bool.and_eq_true_iff.mp yes).1]
        simp
      · rfl]
    exact ih (fun k mem => same k (by simp [mem]))

def Aligned (hs : List Header) (cs : List Contribution) : Prop :=
  hs.length = cs.length ∧ ∀ i (l : i < hs.length) (r : i < cs.length), Matches hs[i] cs[i]

theorem scan {hs cs} (rows : Aligned hs cs) (usual : Ordinary hs) :
    hs.foldl observe none = note cs := by
  induction hs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons => simp [Aligned] at rows
  | cons h hs ih =>
    cases cs with
    | nil => simp [Aligned] at rows
    | cons c cs =>
    have row := rows.2 0 (by simp) (by simp)
    change Matches h c at row
    have tail : Aligned hs cs :=
      ⟨Nat.succ.inj rows.1,fun i l r => rows.2 (i+1) (Nat.succ_lt_succ l) (Nat.succ_lt_succ r)⟩
    rw [List.foldl_cons]
    unfold note
    rw [List.find?_cons,← row.name]
    cases e : named h with
    | false =>
      simpa [observe,e,note] using ih tail
        ⟨fun k m => usual.1 k (by simp [m]),fun k m n j l => usual.2 k (by simp [m]) n j (by simp [l])⟩
    | true =>
      simp only [observe,e,usual.1 h (by simp) e,Bool.and_self,↓reduceIte,Option.getD_none,
        Bool.false_or,Option.map_some]
      rw [stable (fun k m => usual.2 h (by simp) e k (by simp [m])),row.code]

private theorem preserves (flags : Nat) :
    (flags ^^^ (flags &&& 2)) &&& 4 = flags &&& 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have disjoint : ((2 : Nat).testBit i && (4 : Nat).testBit i) = false := by
    rw [← Nat.testBit_and]; exact Nat.zero_testBit i
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases a : Nat.testBit 2 i <;> cases b : Nat.testBit 4 i <;>
    cases Nat.testBit flags i <;> first | rfl | simp [a,b] at disjoint

/-- Fields read at the same offsets as ReadsTables.headers. -/
def labelOffset (b : ByteArray) (i : Nat) := number b (number b 40 8 + 64*i) 4

private theorem section_match {b : ByteArray} {f : FileInfo} {t s : Section} {c : Contribution}
    (ok : readSection .x86 b f (relocTables f) t s = .ok c) :
    ∃ n, nameAt b t (labelOffset b s.index) = .ok n ∧ Matches ⟨n,s.kind,s.flags⟩ c := by
  unfold readSection at ok
  dsimp only at ok
  obtain ⟨n,atName,ok⟩ := bind_ok.mp ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  have place : Machine.x86.read b (Machine.x86.format.sections b + Machine.x86.format.section_*s.index) 4 =
      labelOffset b s.index := by
    rw [Short.machine_read,Short.x86_format,show Format.sections {} b = Short.num b 40 8 from Short.usual_address b 40]
    simp only [labelOffset,Short.num_eq]
    rfl
  rw [place] at atName
  split at ok
  all_goals
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,ok⟩ := need_ok ok
    cases ok
    refine ⟨n,atName,?_,?_⟩
    · change (n == letters ".note.GNU-stack") = (ofLetters n == ".note.GNU-stack")
      have back : letters (ofLetters n) = n := (Short.nameAt_letters atName).trans (Short.stringAt_text atName).symm
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun e => by rw [e]; decide +kernel,fun e => by rw [← back,e]⟩
    · simp only [executable,Contribution.code]
      split <;> simp [preserves]

/-- Each name lookup succeeds. This is also the hook for a parser whose
name slice is separate from the ELF directory. -/
def row (b : ByteArray) (t s : Section) : Header :=
  ⟨(nameAt b t (labelOffset b s.index)).toOption.getD [],s.kind,s.flags⟩

def headers (b : ByteArray) (f : FileInfo) : List Header :=
  match f.sections[sectionNames b]? with
  | some t => f.sections.toList.map (row b t)
  | none => []

def NamedAt (b : ByteArray) (f : FileInfo) (cs : Array Contribution) : Prop :=
  ∃ t, f.sections[sectionNames b]? = some t ∧ cs.size = f.sections.size ∧
    ∀ (i : Nat) c, cs[i]? = some c → ∃ s : Section, ∃ n, f.sections[i]? = some s ∧
      nameAt b t (labelOffset b s.index) = .ok n ∧ Matches ⟨n,s.kind,s.flags⟩ c

private theorem index (b : ByteArray) : Machine.x86.format.sectionNames b = sectionNames b := by
  change (if number b 62 2 == 0xffff then number b (number b 40 8 + 8 + 32) 4 else number b 62 2) = _
  rw [Nat.add_assoc]
  rfl

private theorem decoded {b : ByteArray} {o : ObjectFile} {f : FileInfo}
    (read : ObjectFile.decode b = .ok o) (x86 : o.machine = .x86) (old : readInfoAs 8 1 b = .ok f) :
    NamedAt b f o.sections ∧ o.flags = number b 48 4 ∧ o.execStack = (note o.sections.toList).getD false := by
  unfold ObjectFile.decode at read
  dsimp only at read
  split at read
  case h_2 => cases read
  rename_i m _
  obtain ⟨g,info,read⟩ := bind_ok.mp read
  split at read
  case h_2 => cases read
  rename_i t loc
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨cs,sections,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  have finish : ∀ {α : Type} {x : CoreLink.Result α} {make : α → ObjectFile},
      (∀ a, (make a).machine = m ∧ (make a).sections = cs ∧ (make a).flags = m.format.flags b ∧
        (make a).execStack = (match cs.find? (·.name == ".note.GNU-stack") with
          | some s => s.code | none => false)) →
      (x >>= fun a => pure (make a)) = .ok o →
      NamedAt b f o.sections ∧ o.flags = number b 48 4 ∧ o.execStack = (note o.sections.toList).getD false := by
    intro α x make shape ok
    obtain ⟨a,_,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨machine,stored,flags,stack⟩ := shape a
    rw [machine] at x86
    subst m
    cases (Reader.sharedInfo old info).1
    rw [index] at loc
    rw [stored,flags,stack]
    refine ⟨?_,rfl,?_⟩
    · obtain ⟨len,each⟩ := mapM_each sections
      refine ⟨t,loc,len,fun i c pos => ?_⟩
      obtain ⟨s,here,run⟩ := each i c pos
      obtain ⟨n,found,match_⟩ := section_match run
      exact ⟨s,n,here,found,match_⟩
    · unfold note
      rw [Array.find?_toList]
      cases cs.find? (·.name == ".note.GNU-stack") <;> rfl
  split at read
  · obtain ⟨_,read⟩ := need_ok read
    exact finish (fun _ => ⟨rfl,rfl,rfl,rfl⟩) read
  · exact finish (fun _ => ⟨rfl,rfl,rfl,rfl⟩) read

theorem fields {b : ByteArray} {path : String} {o : ObjectFile} {f : FileInfo}
    (read : ObjectFile.read path b = .ok o) (x86 : o.machine = .x86) (old : readInfoAs 8 1 b = .ok f) :
    NamedAt b f o.sections ∧ o.flags = number b 48 4 ∧ o.execStack = (note o.sections.toList).getD false := by
  have ok := label_ok read
  cases h : ObjectFile.decode b with
  | error => rw [h] at ok; cases ok
  | ok raw =>
    rw [h] at ok
    cases Except.ok.inj ok
    exact decoded (o := raw) h x86 old

theorem aligned {b : ByteArray} {f : FileInfo} {cs : Array Contribution} (h : NamedAt b f cs) :
    Aligned (headers b f) cs.toList := by
  obtain ⟨t,get,size,each⟩ := h
  rw [headers,get]
  dsimp only
  refine ⟨by simp [size],fun i l r => ?_⟩
  have lt : i < cs.size := by simpa using r
  obtain ⟨s,n,atS,atN,m⟩ := each i _ (Array.getElem?_eq_getElem lt)
  obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp atS
  simpa [row,atN,Except.toOption] using m

theorem agreement {b : ByteArray} {path : String} {o : ObjectFile} {f : FileInfo}
    (read : ObjectFile.read path b = .ok o) (x86 : o.machine = .x86) (old : readInfoAs 8 1 b = .ok f)
    (usual : Ordinary (headers b f)) :
    (headers b f).foldl observe none = note o.sections.toList ∧
    ((headers b f).foldl observe none).getD false = o.execStack ∧ number b 48 4 = o.flags := by
  obtain ⟨rows,flags,stack⟩ := fields read x86 old
  have same := scan (aligned rows) usual
  exact ⟨same,by rw [same,stack],flags.symm⟩

#print axioms fields
#print axioms agreement
end SystemLink.ReaderFlags
