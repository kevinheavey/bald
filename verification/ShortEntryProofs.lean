import ShortServeProofs

/-! The detailed description of a static program implies the short one. This part is about mergeable sections: each string or constant that is
in the program has the bytes of the input, is aligned like its section, and can't be written. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {l : Layout}

/-- Character `n` of a string section is zero. Characters have `step` bytes. -/
def zeroAt (data : ByteArray) (step n : Nat) : Bool := (List.range step).all fun j => data[n*step+j]? == some 0

theorem stringStart_same {data : ByteArray} {step n : Nat} (no : zeroAt data step n = false) : Case.stringStart data step (n+1) = Case.stringStart data step n := by
  conv => lhs; unfold Case.stringStart
  unfold zeroAt at no
  rw [no]
  rfl

theorem stringStart_new {data : ByteArray} {step n : Nat} (yes : zeroAt data step n = true) : Case.stringStart data step (n+1) = n+1 := by
  unfold Case.stringStart
  unfold zeroAt at yes
  rw [yes]
  rfl

/-- No string ends between its start and a place in it. -/
theorem stringStart_clear {data : ByteArray} {step : Nat} : ∀ {n m : Nat}, Case.stringStart data step n ≤ m → m < n → zeroAt data step m = false := by
  intro n
  induction n with
  | zero => intro m _ lt; omega
  | succ n ih =>
    intro m low lt
    cases z : zeroAt data step n with
    | true => rw [stringStart_new z] at low; omega
    | false =>
      rw [stringStart_same z] at low
      by_cases e : m = n
      · rw [e]; exact z
      · exact ih low (by omega)

theorem stringStart_le {data : ByteArray} {step : Nat} : ∀ n, Case.stringStart data step n ≤ n
  | 0 => Nat.le_refl 0
  | n+1 => by
    cases z : zeroAt data step n with
    | true => rw [stringStart_new z]; exact Nat.le_refl _
    | false => rw [stringStart_same z]; have := stringStart_le (data := data) (step := step) n; omega

/-- The length of a string goes to its first zero. -/
theorem stringSize_spec {data : ByteArray} {first step n : Nat} (ok : Case.stringSize data first step = some n) :
    ∃ m, n = step*(m+1) ∧ (List.range step).all (fun j => data[first+m*step+j]? == some 0) = true := by
  unfold Case.stringSize at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  generalize List.range' 0 _ = is at ok
  induction is with
  | nil => cases ok
  | cons i is ih =>
    by_cases z : ((List.range step).all fun j => data[first+i*step+j]? == some 0) = true
    · simp only [List.forIn_cons,z,ite_true] at ok
      cases ok
      exact ⟨i,rfl,z⟩
    · simp only [List.forIn_cons,z,ite_false,Bool.false_eq_true] at ok
      exact ih ok

theorem bytes_get {b : ByteArray} {p : Nat} (lt : p < b.size) : b[p]? = some (Elf.bytes b p).toUInt8 := by
  unfold Elf.bytes
  rw [dite_eq_left lt]
  simp [getElem?_pos b p lt]
  rfl

/-- A constant is in memory that nothing changes, or is joined with data that the program writes. -/
def Solid (c : Case) (d : SystemLink.Contribution) (a n : Nat) : Prop :=
  c.constant a n 4 = true ∨ c.joined d = true ∧ c.view.allows 4 a n = true ∧ c.file.still a n = true

theorem solid_of {d : SystemLink.Contribution} {a n : Nat} (ok : (c.constant a n 4 || c.joined d && c.view.allows 4 a n && c.file.still a n) = true) : Solid c d a n := by
  rcases Bool.or_eq_true _ _ |>.mp ok with e | e
  · exact .inl e
  · simp only [Bool.and_eq_true,and_assoc] at e; exact .inr e

/-- What `Case.keeps` says: the bytes of one entry are at `a`. -/
theorem keeps_spec (h : Alone c β) {d : SystemLink.Contribution} {start a : Nat} (reads : d.writes = false) (step : d.stride ≠ 0) (ok : c.keeps d start a = true) :
    (start % d.align = 0 → a % d.align = 0) ∧ ∃ n p, (if d.flags &&& 0x20 == 0 then n = d.stride else Case.stringSize d.data start d.stride = some n) ∧
      c.near a n = some p ∧ Solid c d a n ∧ start+n ≤ d.data.size ∧ ∀ k < n, Elf.bytes c.bytes (p+k) = Elf.bytes d.data (start+k) := by
  unfold Case.keeps at ok
  have one : max d.stride 1 = d.stride := by omega
  rw [one] at ok
  cases r : (do
      guard (start % d.align != 0 || a % d.align == 0)
      let size ← if d.flags &&& 0x20 == 0 then some d.stride else Case.stringSize d.data start d.stride
      let p ← c.near a size
      guard (if d.writes then c.view.allows 6 a size && c.file.still a size else c.constant a size 4 || c.joined d && c.view.allows 4 a size && c.file.still a size)
      return (c.bytes.extract p (p+size)).data == (d.data.extract start (start+size)).data : Option Bool) with
  | none => dsimp only at ok; rw [r] at ok; cases ok
  | some b =>
    dsimp only at ok; rw [r] at ok
    obtain rfl : b = true := ok
    have r : ∃ n p, (if d.flags &&& 0x20 == 0 then n = d.stride else Case.stringSize d.data start d.stride = some n) ∧ (start % d.align = 0 → a % d.align = 0) ∧
        c.near a n = some p ∧ Solid c d a n ∧ (c.bytes.extract p (p+n)).data = (d.data.extract start (start+n)).data := by
      by_cases w : (d.flags &&& 0x20 == 0) = true
      · simp only [w,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,Option.pure_def,Option.some.injEq,reads,Bool.false_eq_true,ite_false] at r
        obtain ⟨_,even,n,rfl,p,near,_,solid,same⟩ := r
        exact ⟨_,p,by rw [ite_eq_left w],fun z => by simpa [z] using even,near,solid_of solid,beq_iff_eq.mp same⟩
      · simp only [w,Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,Option.pure_def,Option.some.injEq,reads,Bool.false_eq_true,ite_false] at r
        obtain ⟨_,even,n,size,p,near,_,solid,same⟩ := r
        exact ⟨n,p,by rw [ite_eq_right w]; exact size,fun z => by simpa [z] using even,near,solid_of solid,beq_iff_eq.mp same⟩
    obtain ⟨n,p,size,even,near,solid,same⟩ := r
    have pos : 0 < n := by
      split at size
      · omega
      · obtain ⟨m,rfl,_⟩ := stringSize_spec size
        exact Nat.mul_pos (by omega) (by omega)
    obtain ⟨g,mem,g1,g2,g3,g4,at_p⟩ := offset_header h.reads near
    have fits := (h.loads.fits g mem).2.2.1
    have len := congrArg Array.size same
    simp only [ByteArray.size_data,ByteArray.size_extract] at len
    refine ⟨even,n,p,size,near,solid,by omega,fun k lt => ?_⟩
    have at_ := congrArg (fun a : Array UInt8 => a[k]?) same
    simp only [ByteArray.data_extract,Array.getElem?_extract] at at_
    have z1 : c.bytes.data.size = c.bytes.size := rfl
    have z2 : d.data.data.size = d.data.size := rfl
    rw [ite_eq_left (by omega),ite_eq_left (by omega)] at at_
    change c.bytes[p+k]? = d.data[start+k]? at at_
    have small : ∀ (b : ByteArray) i, Elf.bytes b i < 256 := fun b i => byte_eq b i ▸ byte_small b i
    rw [bytes_get (by omega),bytes_get (by omega)] at at_
    have := congrArg UInt8.toNat (Option.some.inj at_)
    simpa [Nat.mod_eq_of_lt (small _ _)] using this

/-- A mergeable section of read-only data that linkers take apart. This is about the inputs only. -/
structure Parted (o : Object) (s : Nat) (d : SystemLink.Contribution) : Prop where
  same : Contents o s d
  merges : o.sections[s]!.merges = true
  /-- Linkers only merge sections with a size for the entries, without relocations. -/
  step : d.stride ≠ 0
  relocs : o.relocs[s]! = []
  frames : o.sections[s]!.frames = false
  stored : o.sections[s]!.zeros = false
  writes : o.sections[s]!.writes = false
  code : o.sections[s]!.code = false
  forward : o.sections[s]!.backwards = false

namespace Parted
variable {o : Object} {s : Nat} {d : SystemLink.Contribution}

theorem size (p : Parted o s d) : d.data.size = o.sections[s]!.size := (p.same.length p.stored).trans p.same.size

theorem data_byte (p : Parted o s d) (i : Nat) : byte o.bytes (o.sections[s]!.offset+i) = Elf.bytes d.data i ∨ o.sections[s]!.size ≤ i := by
  by_cases lt : i < o.sections[s]!.size
  · left
    rw [p.same.data p.stored i]
    unfold Object.byteAt
    dsimp only
    rw [ite_eq_left lt]
    unfold Section.source
    rw [p.forward]
    rfl
  · exact .inr (by omega)

theorem zero_iff {data : ByteArray} {i : Nat} (lt : i < data.size) : (data[i]? == some 0) = true ↔ Elf.bytes data i = 0 := by
  rw [bytes_get lt,beq_iff_eq,Option.some.injEq]
  have small : Elf.bytes data i < 256 := byte_eq data i ▸ byte_small data i
  constructor
  · intro e
    have := congrArg UInt8.toNat e
    simpa [Nat.mod_eq_of_lt small] using this
  · intro e; rw [e]; rfl

/-- Where a string or constant ends, in the words of both descriptions. -/
theorem cut_iff (p : Parted o s d) {i : Nat} (pos : i ≠ 0) (le : i ≤ d.data.size) :
    cut o o.sections[s]! i = true ↔ i % d.stride = 0 ∧ ((d.flags &&& 0x20 == 0) = true ∨ zeroAt d.data d.stride (i/d.stride-1) = true) := by
  unfold cut Section.records
  rw [p.frames,p.merges,← p.same.stride]
  have step := p.step
  have strings : (!o.sections[s]!.strings) = (d.flags &&& 0x20 == 0) := by
    unfold Section.strings; rw [p.same.flags]; simp [bne]
  rw [strings]
  simp only [Bool.false_eq_true,ite_false,List.any_nil,Bool.false_or,Bool.true_and,Bool.and_eq_true,bne_iff_ne,ne_eq,step,not_false_eq_true,true_and,beq_iff_eq,Bool.or_eq_true]
  refine and_congr_right fun whole => or_congr_right ?_
  obtain ⟨n,rfl⟩ : ∃ n, i = d.stride*(n+1) := by
    have := Nat.div_add_mod i d.stride
    have q : i/d.stride ≠ 0 := fun e => by rw [e,whole] at this; simp at this; omega
    exact ⟨i/d.stride-1,by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero q)]; omega⟩
  rw [Nat.mul_div_cancel_left _ (by omega),Nat.add_sub_cancel]
  have total : d.stride*(n+1) = n*d.stride+d.stride := by rw [Nat.mul_add,Nat.mul_comm]; omega
  rw [total] at le ⊢
  have size := p.size
  unfold zeroAt
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq (α := Nat)]
  constructor
  · intro all j lt
    have := all (d.stride-1-j) (by omega)
    rw [show o.sections[s]!.offset+(n*d.stride+d.stride)-1-(d.stride-1-j) = o.sections[s]!.offset+(n*d.stride+j) by omega] at this
    rw [zero_iff (by omega),← (p.data_byte _).resolve_right (by omega)]
    exact this
  · intro all k lt
    have := all (d.stride-1-k) (by omega)
    rw [zero_iff (by omega),← (p.data_byte _).resolve_right (by omega)] at this
    rw [show o.sections[s]!.offset+(n*d.stride+d.stride)-1-k = o.sections[s]!.offset+(n*d.stride+(d.stride-1-k)) by omega]
    exact this

theorem one (p : Parted o s d) : max d.stride 1 = d.stride := by have := p.step; omega

/-- The next byte is in the same entry, unless this one ends there. -/
theorem start_next (p : Parted o s d) {i : Nat} (lt : i+1 < d.data.size) (no : cut o o.sections[s]! (i+1) = false) :
    Case.entryStart d (i+1) = Case.entryStart d i := by
  have step := p.step
  have no := mt (p.cut_iff (Nat.succ_ne_zero i) (by omega)).mpr (by rw [no]; simp)
  unfold Case.entryStart
  dsimp only
  rw [p.one]
  by_cases whole : (i+1) % d.stride = 0
  · rw [not_and,not_or] at no
    obtain ⟨text,zero⟩ := no whole
    have q : (i+1)/d.stride = i/d.stride+1 := by rw [Nat.succ_div,ite_eq_left (Nat.dvd_of_mod_eq_zero whole)]
    rw [q,Nat.add_sub_cancel,Bool.not_eq_true] at zero
    rw [ite_eq_right text,ite_eq_right text,q,stringStart_same zero]
  · rw [show (i+1)/d.stride = i/d.stride by rw [Nat.succ_div,ite_eq_right (fun e => whole (Nat.mod_eq_zero_of_dvd e))]; rfl]

/-- An entry starts where another ends. -/
theorem start_cut (p : Parted o s d) {i : Nat} (lt : i < d.data.size) (at_ : i = 0 ∨ cut o o.sections[s]! i = true) : Case.entryStart d i = i := by
  have step := p.step
  by_cases zero : i = 0
  · subst zero
    have := entryStart_le d 0
    omega
  obtain ⟨whole,how⟩ := (p.cut_iff zero (by omega)).mp (at_.resolve_left zero)
  unfold Case.entryStart
  dsimp only
  rw [p.one]
  have back : i/d.stride*d.stride = i := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)
  by_cases text : (d.flags &&& 0x20 == 0) = true
  · rw [ite_eq_left text,back]
  · rw [ite_eq_right text]
    have q : i/d.stride ≠ 0 := fun e => by rw [e] at back; omega
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero q
    have z := how.resolve_left text
    rw [e,Nat.succ_sub_one] at z
    rw [e,stringStart_new z,← Nat.succ_eq_add_one,← e,back]

/-- An entry that is in the program has all bytes from its start to this one. -/
theorem kept_byte (h : Alone c β) (p : Parted o s d) {i a : Nat} (ok : c.keeps d (Case.entryStart d i) a = true) :
    let start := Case.entryStart d i
    (image c β).memory (a+(i-start)) = some (.byte (o.byteAt s i)) ∧ (∃ n, i-start < n ∧ Solid c d a n) ∧ (start % d.align = 0 → a % d.align = 0) := by
  dsimp only
  have step := p.step
  obtain ⟨even,n,q,size,near,solid,fits,same⟩ := keeps_spec h (p.same.writes.trans p.writes) p.step ok
  have le := entryStart_le d i
  have inside : i-Case.entryStart d i < n := by
    unfold Case.entryStart at size le ⊢
    dsimp only at size le ⊢
    rw [p.one] at size le ⊢
    have parts := Nat.div_add_mod i d.stride
    have rest := Nat.mod_lt i (Nat.pos_of_ne_zero step)
    have comm := Nat.mul_comm d.stride (i/d.stride)
    by_cases text : (d.flags &&& 0x20 == 0) = true
    · simp only [text,ite_true] at size ⊢
      omega
    · simp only [text,ite_false,Bool.false_eq_true] at size ⊢
      obtain ⟨m,rfl,zero⟩ := stringSize_spec size
      generalize e : Case.stringStart d.data d.stride (i/d.stride) = f at *
      have here : zeroAt d.data d.stride (f+m) = true := by
        unfold zeroAt
        rw [Nat.add_mul]
        exact zero
      have far : i/d.stride ≤ f+m := by
        apply Classical.byContradiction
        intro no
        rw [stringStart_clear (n := i/d.stride) (by omega) (by omega)] at here
        cases here
      have := Nat.mul_le_mul_right d.stride far
      rw [Nat.add_mul] at this
      have : d.stride*(m+1) = m*d.stride+d.stride := by rw [Nat.mul_add,Nat.mul_comm]; omega
      omega
  have still : Still c.view a n := by
    rcases solid with solid | ⟨_,_,still⟩
    · exact h.constant_still solid near (Nat.le_refl _) (by omega)
    · exact h.still still
  refine ⟨?_,?_,even⟩
  · rw [h.byte_there near still inside,← byte_eq,same _ inside,show Case.entryStart d i+(i-Case.entryStart d i) = i by omega,p.same.data p.stored]
  · exact ⟨n,inside,solid⟩

end Parted

/-- What nothing changes can be read and not written. -/
theorem constant_access (h : Alone c β) {a n k : Nat} (solid : c.constant a n 4 = true) (inside : k < n) :
    (image c β).access (a+k) &&& 4 = 4 ∧ (image c β).access (a+k) &&& 2 = 0 := by
  unfold Case.constant at solid
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at solid
  obtain ⟨⟨reads,closed⟩,_⟩ := solid
  obtain ⟨g,mem,flags,low,high⟩ := allows_header h.reads reads
  have access : (image c β).access (a+k) = g.flags := by rw [image_access]; exact access_header h.loads mem (by omega) (by omega)
  rw [access]
  refine ⟨flags,?_⟩
  rw [c.writable_plain h.plain] at closed
  rw [h.reads.access,List.any_map,List.any_eq_false] at closed
  have := closed g (mem_loads.mp mem).1
  simp only [Function.comp_apply,Header.segment,(mem_loads.mp mem).2] at this
  have inside : (decide (g.address < a+n) && decide (a < g.address+g.size)) = true := by simp; omega
  simp only [Bool.and_assoc,inside,Bool.and_true] at this
  simpa using this

/-! ## The clauses of `Program` for a mergeable section -/

/-- The entries are where the detailed description has them, and entries that it doesn't have are left out. -/
structure Entries_ (l : Layout) (c : Case) (q : Nat × Nat) (d : SystemLink.Contribution) : Prop where
  place : ∀ i < d.data.size, l.place q.1 q.2 i = (entryAt c q (Case.entryStart d i)).getD 0+(i-Case.entryStart d i)
  omits : ∀ i < d.data.size, l.omits q.1 q.2 i = !(entryAt c q (Case.entryStart d i)).any (c.keeps d (Case.entryStart d i))
  last : ∀ i, i+1 = d.data.size → l.place q.1 q.2 (i+1) = l.place q.1 q.2 i+1 ∧ l.omits q.1 q.2 (i+1) = l.omits q.1 q.2 i

namespace Entries_
variable {q : Nat × Nat} {d : SystemLink.Contribution}

theorem whole (e : Entries_ l c q d) (p : Parted x[q.1]! q.2 d) : ∀ i < (x.at_ q).size, cut x[q.1]! (x.at_ q) (i+1) = false →
    l.place q.1 q.2 (i+1) = l.place q.1 q.2 i+1 ∧ l.omits q.1 q.2 (i+1) = l.omits q.1 q.2 i := by
  intro i lt no
  have size := p.size
  change i < x[q.1]!.sections[q.2]!.size at lt
  by_cases last : i+1 = d.data.size
  · exact e.last i last
  · have next := p.start_next (by omega) no
    have := entryStart_le d i
    rw [e.place _ (by omega),e.place _ (by omega),e.omits _ (by omega),e.omits _ (by omega),next]
    exact ⟨by omega,rfl⟩

/-- An entry that is not left out is one that the detailed description has checked. -/
theorem there (e : Entries_ l c q d) {i : Nat} (lt : i < d.data.size) (kept : l.omits q.1 q.2 i = false) : ∃ a, l.place q.1 q.2 i = a+(i-Case.entryStart d i) ∧
    c.keeps d (Case.entryStart d i) a = true := by
  rw [e.omits i lt,Bool.not_eq_false'] at kept
  obtain ⟨a,at_,ok⟩ := any_some kept
  exact ⟨a,by rw [e.place i lt,at_]; rfl,ok⟩

theorem aligned (h : Alone c β) (e : Entries_ l c q d) (p : Parted x[q.1]! q.2 d) : ∀ i < (x.at_ q).size, l.omits q.1 q.2 i = false → i % max 1 (x.at_ q).align = 0 →
    i = 0 ∨ cut x[q.1]! (x.at_ q) i = true → l.place q.1 q.2 i % max 1 (x.at_ q).align = 0 := by
  intro i lt kept even starts
  have lt : i < d.data.size := by rw [p.size]; exact lt
  obtain ⟨a,at_,ok⟩ := e.there lt kept
  have start := p.start_cut lt starts
  have := (p.kept_byte h ok).2.2
  rw [start,p.same.align] at this
  rw [at_,start,Nat.sub_self]
  exact this even

theorem copied (h : Alone c β) (e : Entries_ l c q d) (p : Parted x[q.1]! q.2 d) : ∀ i < (x.at_ q).size, l.omits q.1 q.2 i = false →
    (image c β).memory (l.place q.1 q.2 i) = some (.byte (if (x.at_ q).zeros then 0 else x[q.1]!.byteAt q.2 i)) := by
  intro i lt kept
  obtain ⟨a,at_,ok⟩ := e.there (by rw [p.size]; exact lt) kept
  rw [show (x.at_ q).zeros = false from p.stored,at_]
  exact (p.kept_byte h ok).1

/-- The program can read a constant and do nothing else with it, unless it is joined with other data. -/
theorem allowed (h : Alone c β) (e : Entries_ l c q d) (p : Parted x[q.1]! q.2 d) (joins : c.joined d = true → Joins x (x.at_ q)) : ∀ i < (x.at_ q).size, l.omits q.1 q.2 i = false →
    let f := (image c β).access (l.place q.1 q.2 i)
    f &&& 4 = 4 ∧ ((x.at_ q).writes = true → f &&& 2 = 2) ∧ (f &&& 2 = 2 → (x.at_ q).writes = true ∨ (x.at_ q).zeros = true ∨ Joins x (x.at_ q)) ∧
      ((x.at_ q).code = true → f &&& 1 = 1) ∧ ((x.at_ q).writes = true → f &&& 1 = 0) := by
  intro i lt kept
  dsimp only
  obtain ⟨a,at_,ok⟩ := e.there (by rw [p.size]; exact lt) kept
  obtain ⟨n,inside,solid⟩ := (p.kept_byte h ok).2.1
  rw [at_,show (x.at_ q).writes = false from p.writes,show (x.at_ q).code = false from p.code]
  rcases solid with solid | ⟨together,reads,_⟩
  · obtain ⟨read,write⟩ := constant_access h solid inside
    exact ⟨read,by simp,(fun yes => by rw [write] at yes; cases yes),by simp,by simp⟩
  · obtain ⟨g,mem,flags,low,high⟩ := allows_header h.reads reads
    have access : (image c β).access (a+(i-Case.entryStart d i)) = g.flags := by rw [image_access]; exact access_header h.loads mem (by omega) (by omega)
    rw [access]
    exact ⟨flags,by simp,fun _ => .inr (.inr (joins together)),by simp,by simp⟩

end Entries_

end Short
