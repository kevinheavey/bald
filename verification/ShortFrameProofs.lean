import ShortEntryProofs

/-! The detailed description of a static program implies the short one. This part is about unwind records: each record in the program is that of the
input, apart from padding, and an unwinder finds it. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {l : Layout}

/-- The section of a record without the flag for code, since nothing in a record is an instruction. -/
abbrev plainly (d : SystemLink.Contribution) (r : SystemLink.Frames.Record) : SystemLink.Contribution :=
  {d with flags := d.flags &&& (0xffffffff-4), data := d.data.extract r.start (r.start+r.size)}

theorem near_number {a n p d m v : Nat} (near : c.near a n = some p) (fits : d+m ≤ n) (some_ : 0 < m) (read : c.number (a+d) m = some v) : v = num c.bytes (p+d) m := by
  unfold Case.number at read
  rw [near_part near fits some_] at read
  exact (Option.some.inj read).symm.trans (num_eq _ _ _)

/-- What `Case.recorded` says about a record of `size` bytes at `at_`. -/
structure Recorded (c : Case) (i : Nat) (r : SystemLink.Frames.Record) (at_ size p : Nat) (cs : List Case.Change) : Prop where
  length : c.number at_ 4 = some (size-4)
  long : 8 ≤ size
  solid : c.constant at_ size 4 = true
  near : c.near at_ size = some p
  fields : ∀ s ∈ r.relocs.toList, ∃ rule, ∃ ch ∈ cs, SystemLink.X86.rule s.code = some rule ∧
    c.field at_ c.program.atoms[i]!.file (plainly (c.data i) r) {s with offset := s.offset-r.start} rule = some ch
  made : ∀ ch ∈ cs, ∃ s ∈ r.relocs.toList, ∃ rule, SystemLink.X86.rule s.code = some rule ∧
    c.field at_ c.program.atoms[i]!.file (plainly (c.data i) r) {s with offset := s.offset-r.start} rule = some ch
  same : ∀ q, 8 ≤ q → q < size → q < r.size → (∃ ch ∈ cs, ch.1 ≤ q ∧ q < ch.1+ch.2) ∨ Elf.bytes c.bytes (p+q) = Elf.bytes (c.data i).data (r.start+q)
  added : ∀ q, r.size ≤ q → q < size → Elf.bytes c.bytes (p+q) = 0
  removed : ∀ q, size ≤ q → q < r.size → Elf.bytes (c.data i).data (r.start+q) = 0

theorem mapM_back {f : α → Option γ} : ∀ {xs : List α} {ys : List γ}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  intro xs
  induction xs with
  | nil => intro ys e y mem; cases e; cases mem
  | cons a xs ih =>
    intro ys e y mem
    rw [List.mapM_cons] at e
    obtain ⟨b,here,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨zs,rest,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨a,List.mem_cons_self,here⟩
    · obtain ⟨x,hx,ok⟩ := ih rest y mem
      exact ⟨x,List.mem_cons_of_mem _ hx,ok⟩

theorem getD_true {o : Option Bool} (ok : o.getD false = true) : o = some true := by cases o with
  | none => cases ok
  | some b => exact congrArg some ok

theorem recorded_spec {i first at_ : Nat} {r : SystemLink.Frames.Record} (ok : c.recorded i r first at_ = true) : ∃ size p cs, Recorded c i r at_ size p cs := by
  unfold Case.recorded at ok
  have ok := getD_true ok
  dsimp only at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨n,length,_,⟨solid,long⟩,p,near,cs,changes,_,same,ok⟩ := ok
  refine ⟨4+n,p,cs,by rw [length]; congr 1; omega,long,solid,near,?_,?_,?_,?_,?_⟩
  · intro s mem
    obtain ⟨ch,mch,ok⟩ := mapM_each changes s mem
    obtain ⟨rule,known,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨rule,ch,mch,known,ok⟩
  · intro ch mem
    obtain ⟨s,ms,ok⟩ := mapM_back changes ch mem
    obtain ⟨rule,known,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨s,ms,rule,known,ok⟩
  · intro q low a b
    have := List.all_eq_true.mp same (q-8) (List.mem_range.mpr (by omega))
    rw [show 8+(q-8) = q by omega] at this
    simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at this
    exact this
  · intro q low high
    rw [ite_eq_left (by omega)] at ok
    have := List.all_eq_true.mp (Option.some.inj ok) (q-r.size) (List.mem_range.mpr (by omega))
    rw [beq_iff_eq,show p+r.size+(q-r.size) = p+q by omega] at this
    exact this
  · intro q low high
    rw [ite_eq_right (by omega)] at ok
    have := Option.some.inj ok
    simp only [Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.1.2 (q-(4+n)) (List.mem_range.mpr (by omega))
    rw [beq_iff_eq,show r.start+(4+n)+(q-(4+n)) = r.start+q by omega] at this
    exact this

/-- An invariant of a loop over a list that can fail. It speaks about the part that is done. -/
theorem option_list {α β : Type} {f : α → β → Option (ForInStep β)} {I : List α → β → Prop} : ∀ {xs done : List α} {b c : β},
    (∀ done a b r, a ∈ xs → I done b → f a b = some r → ∃ c, r = .yield c ∧ I (done ++ [a]) c) → forIn xs b f = some c → I done b → I (done ++ xs) c
  | [], done, b, c, _, ok, start => by cases ok; rw [List.append_nil]; exact start
  | a :: xs, done, b, c, step, ok, start => by
    rw [List.forIn_cons] at ok
    obtain ⟨r,first,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨d,rfl,next⟩ := step done a b r List.mem_cons_self start first
    have := option_list (done := done ++ [a]) (fun done a b r mem => step done a b r (List.mem_cons_of_mem _ mem)) ok next
    rwa [List.append_assoc,List.singleton_append] at this

/-! ## What the search of the table finds -/

/-- What `Case.frames` says about one record of a function that the program has. `code` and `size` say which. -/
structure Hit (c : Case) (rows : Array SystemLink.Unwind.Row) (i : Nat) (r header : SystemLink.Frames.Record) (code size : Nat) : Prop where
  row : rows.size ≠ 0 ∧ (SystemLink.Unwind.lookup rows code).1 = code
  alone : SystemLink.Compare.alone rows code size = true
  record : ∃ first, c.recorded i r first (SystemLink.Unwind.lookup rows code).2 = true
  back : ∃ n, c.number ((SystemLink.Unwind.lookup rows code).2+4) 4 = some n ∧ n ≤ (SystemLink.Unwind.lookup rows code).2+4 ∧
    c.number ((SystemLink.Unwind.lookup rows code).2+4-n+4) 4 = some 0 ∧ ∃ first, c.recorded i header first ((SystemLink.Unwind.lookup rows code).2+4-n) = true

/-- The code that a record of the inputs is for, as the detailed description finds it. -/
structure For (c : Case) (i : Nat) (r header : SystemLink.Frames.Record) (code size : Nat) : Prop where
  subject : ∃ s f n off base, r.subject.toOption = some s ∧ c.place (c.link.key c.program.atoms[i]!.file s.symbol) = .inside f n off ∧
    c.home (f,n) off = some base ∧ code = ((base : Int)+s.addend).toNat
  extent : ∃ encoding, (SystemLink.Frames.encoding c.program.atoms[i]!.data.data header.start).toOption = some encoding ∧
    (SystemLink.Frames.extent c.program.atoms[i]!.data.data encoding (r.start+8)).toOption = some size

/-- The records of an atom. -/
def recordsOf (c : Case) (i : Nat) : Option (Array SystemLink.Frames.Record) := (SystemLink.Frames.records c.program.atoms[i]!.data).toOption

theorem frames_spec {rows : Array SystemLink.Unwind.Row} {from_ : Nat} (ok : c.frames rows from_ = true) :
    ((List.range (rows.size-1)).all fun i => decide (rows[i]!.1 < rows[i+1]!.1)) = true ∧
    (∀ row ∈ rows, c.subject row.2 = some row.1) ∧
    ∀ i < c.program.atoms.size, SystemLink.Frames.named c.program.atoms[i]!.data = true → from_ ≤ c.program.atoms[i]!.file → ∃ rs, recordsOf c i = some rs ∧
      ∀ r ∈ rs, ∀ start, r.cie = some start → ∃ header ∈ rs, header.start = start ∧ header.cie = none ∧ ∀ code size, For c i r header code size → size ≠ 0 → Hit c rows i r header code size := by
  unfold Case.frames at ok
  have ok := getD_true ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some] at ok
  obtain ⟨_,ascends,_,named,_,loop,_⟩ := ok
  refine ⟨ascends,fun row mem => beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp named row mem),?_⟩
  have all := option_loop (I := fun n _ => ∀ i < n, SystemLink.Frames.named c.program.atoms[i]!.data = true → from_ ≤ c.program.atoms[i]!.file → ∃ rs, recordsOf c i = some rs ∧
      ∀ r ∈ rs, ∀ start, r.cie = some start → ∃ header ∈ rs, header.start = start ∧ header.cie = none ∧ ∀ code size, For c i r header code size → size ≠ 0 → Hit c rows i r header code size)
    ?_ loop (fun i lt => absurd lt (Nat.not_lt_zero i))
  · exact all
  intro n ln _ res before body
  suffices res = .yield PUnit.unit ∧ (SystemLink.Frames.named c.program.atoms[n]!.data = true → from_ ≤ c.program.atoms[n]!.file → ∃ rs, recordsOf c n = some rs ∧
      ∀ r ∈ rs, ∀ start, r.cie = some start → ∃ header ∈ rs, header.start = start ∧ header.cie = none ∧ ∀ code size, For c n r header code size → size ≠ 0 → Hit c rows n r header code size) by
    refine ⟨_,this.1,fun i lt => ?_⟩
    by_cases e : i = n
    · rw [e]; exact this.2
    · exact before i (by omega)
  split at body
  · rename_i skip
    cases body
    refine ⟨rfl,fun named low => ?_⟩
    simp only [named,Bool.not_true,Bool.false_or,decide_eq_true_eq] at skip
    omega
  obtain ⟨rs,read,body⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨out,inner,body⟩ := Option.bind_eq_some_iff.mp body
  cases body
  refine ⟨rfl,fun _ _ => ⟨rs,read,?_⟩⟩
  rw [← Array.forIn_toList] at inner
  have done := option_list (done := []) (I := fun done (headers : Std.HashMap Nat SystemLink.Frames.Record) => (∀ s h, headers[s]? = some h → h ∈ rs ∧ h.start = s ∧ h.cie = none) ∧
      ∀ r ∈ done, ∀ start, r.cie = some start → ∃ header ∈ rs, header.start = start ∧ header.cie = none ∧ ∀ code size, For c n r header code size → size ≠ 0 → Hit c rows n r header code size)
    ?_ inner ⟨by simp,nofun⟩
  · exact fun r mem => done.2 r (by simpa using mem)
  intro done r headers res mem ⟨known,before⟩ body
  have extend : ∀ headers' : Std.HashMap Nat SystemLink.Frames.Record, (∀ s h, headers'[s]? = some h → h ∈ rs ∧ h.start = s ∧ h.cie = none) →
      (∀ start, r.cie = some start → ∃ header ∈ rs, header.start = start ∧ header.cie = none ∧ ∀ code size, For c n r header code size → size ≠ 0 → Hit c rows n r header code size) →
      (∀ s h, headers'[s]? = some h → h ∈ rs ∧ h.start = s ∧ h.cie = none) ∧ ∀ r' ∈ done ++ [r], ∀ start, r'.cie = some start → ∃ header ∈ rs, header.start = start ∧ header.cie = none ∧
        ∀ code size, For c n r' header code size → size ≠ 0 → Hit c rows n r' header code size := by
    intro headers' known own
    refine ⟨known,fun r' m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · exact before r' m
    · rw [List.mem_singleton.mp m]; exact own
  cases cie : r.cie with
  | none =>
    rw [cie] at body
    cases body
    refine ⟨_,rfl,extend _ (fun s h at_ => ?_) (fun start e => by rw [cie] at e; cases e)⟩
    rw [Std.HashMap.getElem?_insert] at at_
    split at at_
    · rename_i same
      cases at_
      exact ⟨Array.mem_toList_iff.mp mem,beq_iff_eq.mp same,cie⟩
    · exact known s h at_
  | some start =>
    rw [cie] at body
    dsimp only at body
    obtain ⟨header,there,body⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨subject,names,body⟩ := Option.bind_eq_some_iff.mp body
    suffices res = .yield headers ∧ ∀ code size, For c n r header code size → size ≠ 0 → Hit c rows n r header code size by
      refine ⟨_,this.1,extend _ known (fun s e => ?_)⟩
      rw [cie] at e
      cases e
      exact ⟨header,(known _ _ there).1,(known _ _ there).2.1,(known _ _ there).2.2,this.2⟩
    have start_ := (known _ _ there).2.1
    -- A record for something else, or for code that is left out, says nothing.
    have other : ∀ {code size : Nat}, For c n r header code size → ∃ f m off base, c.place (c.link.key c.program.atoms[n]!.file subject.symbol) = .inside f m off ∧
        c.home (f,m) off = some base ∧ code = ((base : Int)+subject.addend).toNat := by
      rintro code size ⟨⟨s,f,m,off,base,e,place,home,at_⟩,_⟩
      cases names.symm.trans e
      exact ⟨f,m,off,base,place,home,at_⟩
    split at body
    · rename_i f m off place
      split at body
      · rename_i base home
        obtain ⟨encoding,enc,body⟩ := Option.bind_eq_some_iff.mp body
        obtain ⟨size,ext,body⟩ := Option.bind_eq_some_iff.mp body
        -- The numbers of the loop are those of the statement.
        have same : ∀ {code' size' : Nat}, For c n r header code' size' → code' = ((base : Int)+subject.addend).toNat ∧ size' = size := by
          intro code' size' w
          obtain ⟨f',m',off',base',place',home',at_⟩ := other w
          cases place.symm.trans place'
          cases home.symm.trans home'
          obtain ⟨encoding',enc',ext'⟩ := w.extent
          rw [start_] at enc'
          cases enc.symm.trans enc'
          cases ext.symm.trans ext'
          exact ⟨at_,rfl⟩
        split at body
        · rename_i zero
          cases body
          exact ⟨rfl,fun code' size' w nz => absurd ((same w).2.trans (beq_iff_eq.mp zero)) nz⟩
        · simp only [Option.bind_eq_some_iff,guard_some,Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq,decide_eq_true_eq] at body
          obtain ⟨_,⟨⟨some_,at_⟩,alone⟩,first,_,_,record,back,read,_,⟨low,zero⟩,_,shared,done_⟩ := body
          cases done_
          refine ⟨rfl,fun code' size' w _ => ?_⟩
          obtain ⟨rfl,rfl⟩ := same w
          exact ⟨⟨some_,at_⟩,alone,⟨first,record⟩,back,read,low,zero,_,shared⟩
      · rename_i home
        cases body
        refine ⟨rfl,fun code size w _ => ?_⟩
        obtain ⟨f',m',off',base',place',home',_⟩ := other w
        cases place.symm.trans place'
        exact (home _ home').elim
    · rename_i no
      cases body
      refine ⟨rfl,fun code size w _ => ?_⟩
      obtain ⟨f',m',off',base',place',_⟩ := other w
      exact absurd place' (no f' m' off')

/-! ## The records of the inputs -/

/-- A record of the Lean linker and one of the short description are the same. -/
def Matches (r : SystemLink.Frames.Record) (f : Frame) : Prop := f.start = r.start ∧ f.stop = r.start+r.size ∧ f.shared = r.cie

/-- Both read the same unwind records from a section. This is about the inputs only. -/
structure Alike (o : Object) (s : Nat) (d : SystemLink.Contribution) (rs : Array SystemLink.Frames.Record) : Prop where
  same : Contents o s d
  frames : o.sections[s]!.frames = true
  merges : o.sections[s]!.merges = false
  stored : o.sections[s]!.zeros = false
  writes : o.sections[s]!.writes = false
  code : o.sections[s]!.code = false
  forward : o.sections[s]!.backwards = false
  there : ∀ r ∈ rs, ∃ f ∈ o.sections[s]!.records o, Matches r f
  back : ∀ f ∈ o.sections[s]!.records o, ∃ r ∈ rs, Matches r f
  long : ∀ r ∈ rs, 8 ≤ r.size ∧ r.start+r.size ≤ d.size
  /-- The word behind the length is zero for a shared record. -/
  id : ∀ r ∈ rs, r.cie = none → ∀ j, 4 ≤ j → j < 8 → Elf.bytes d.data (r.start+j) = 0
  /-- Behind the last record there is nothing but its end. -/
  cover : ∃ stop, (stop = 0 ∨ ∃ r ∈ rs, stop = r.start+r.size) ∧ (∀ r ∈ rs, r.start+r.size ≤ stop) ∧
    ∀ i < stop, ∃ r ∈ rs, r.start ≤ i ∧ i < r.start+r.size
  shared : ∀ r ∈ rs, ∀ s, r.cie = some s → ∃ r' ∈ rs, r'.start = s
  apart : ∀ r ∈ rs, ∀ r' ∈ rs, r = r' ∨ r.start+r.size ≤ r'.start ∨ r'.start+r'.size ≤ r.start
  /-- Each relocation belongs to one record, behind its first 8 bytes, or lies behind the last. -/
  relocs : ∀ s' ∈ d.relocs, (∃ r ∈ rs, s' ∈ r.relocs.toList) ∨ ∀ r ∈ rs, r.start+r.size ≤ s'.offset
  inside : ∀ r ∈ rs, ∀ s' ∈ r.relocs.toList, s' ∈ d.relocs ∧ r.start+8 ≤ s'.offset ∧ s'.offset < r.start+r.size
  /-- Compilers only store addresses and distances in unwind records. -/
  codes : ∀ s' ∈ d.relocs, s'.code ∈ [1,2,10,24]

/-- The records are at the places of the detailed description. `at_` has the address of the record that starts at an offset. -/
structure Laid (x : Inputs) (l : Layout) (c : Case) (q : Nat × Nat) (i : Nat) (rs : Array SystemLink.Frames.Record) (at_ : Nat → Option Nat) : Prop where
  file : c.program.atoms[i]!.file = q.1
  alike : Alike x[q.1]! q.2 (c.data i) rs
  good : ∀ r ∈ rs, ∀ a, at_ r.start = some a → ∃ size p cs, Recorded c i r a size p cs ∧ match r.cie with
    | none => c.number (a+4) 4 = some 0
    | some s => ∃ n, c.number (a+4) 4 = some n ∧ n ≤ a+4 ∧ at_ s = some (a+4-n)
  place : ∀ r ∈ rs, ∀ j < r.size, l.place q.1 q.2 (r.start+j) = (at_ r.start).getD 0+j
  /-- A record without an address is left out, and so is what the linker cut from the end. -/
  omits : ∀ r ∈ rs, ∀ j < r.size, l.omits q.1 q.2 (r.start+j) = !((at_ r.start).any fun a => (c.number a 4).any fun n => decide (j < 4+n))
  rest : ∀ j, (∀ r ∈ rs, r.start+r.size ≤ j) → l.place q.1 q.2 (j+1) = l.place q.1 q.2 j+1 ∧ ((x.at_ q).size ≠ 0 → l.omits q.1 q.2 j = true)
  bare : (x.at_ q).size = 0 → (c.data i).relocs = #[]
  changed : ∀ n, l.changed q.1 q.2 n = none

namespace Laid
variable {q : Nat × Nat} {i : Nat} {rs : Array SystemLink.Frames.Record} {at_ : Nat → Option Nat}

theorem whole (w : Laid x l c q i rs at_) : ∀ j < (x.at_ q).size, cut x[q.1]! (x.at_ q) (j+1) = false → l.place q.1 q.2 (j+1) = l.place q.1 q.2 j+1 := by
  intro j lt no
  obtain ⟨stop,_,ends,cover⟩ := w.alike.cover
  by_cases inside : j < stop
  · obtain ⟨r,mr,low,high⟩ := cover j inside
    by_cases last : j+1 < r.start+r.size
    · have a := w.place r mr (j-r.start) (by omega)
      have b := w.place r mr (j+1-r.start) (by omega)
      rw [show r.start+(j-r.start) = j by omega] at a
      rw [show r.start+(j+1-r.start) = j+1 by omega] at b
      omega
    · exfalso
      obtain ⟨f,mf,_,stop_,_⟩ := w.alike.there r mr
      have : cut x[q.1]! (x.at_ q) (j+1) = true := by
        unfold cut
        rw [Bool.or_eq_true]
        exact .inl (List.any_eq_true.mpr ⟨f,mf,by rw [stop_]; simp; omega⟩)
      rw [this] at no; cases no
  · exact (w.rest j fun r mr => Nat.le_trans (ends r mr) (by omega)).1

/-- A byte that is not left out belongs to a record with an address. -/
theorem kept (w : Laid x l c q i rs at_) {j : Nat} (some_ : (x.at_ q).size ≠ 0) (no : l.omits q.1 q.2 j = false) : ∃ r ∈ rs, ∃ a size p cs, r.start ≤ j ∧ j < r.start+r.size ∧ at_ r.start = some a ∧
    Recorded c i r a size p cs ∧ j-r.start < size ∧ l.place q.1 q.2 j = a+(j-r.start) := by
  obtain ⟨stop,_,ends,cover⟩ := w.alike.cover
  by_cases inside : j < stop
  · obtain ⟨r,mr,low,high⟩ := cover j inside
    have omits := w.omits r mr (j-r.start) (by omega)
    have place := w.place r mr (j-r.start) (by omega)
    rw [show r.start+(j-r.start) = j by omega] at omits place
    rw [no] at omits
    have shown : ((at_ r.start).any fun a => (c.number a 4).any fun n => decide (j-r.start < 4+n)) = true := by simpa using omits.symm
    obtain ⟨a,found,yes⟩ := any_some shown
    obtain ⟨n,length,lt⟩ := any_some yes
    obtain ⟨size,p,cs,rec_,_⟩ := w.good r mr a found
    have := rec_.length
    rw [length] at this
    cases this
    have := rec_.long
    exact ⟨r,mr,a,size,p,cs,low,high,found,rec_,by have := of_decide_eq_true lt; omega,by rw [place,found]; rfl⟩
  · have := (w.rest j fun r mr => Nat.le_trans (ends r mr) (by omega)).2 some_
    rw [this] at no; cases no

theorem _root_.Short.Recorded.still (h : Alone c β) {r : SystemLink.Frames.Record} {a size p : Nat} {cs : List Case.Change} (rec_ : Recorded c i r a size p cs) :
    Still c.view a size := h.constant_still rec_.solid rec_.near (Nat.le_refl _) (by have := rec_.long; omega)

/-- The program can read the records and do nothing else with them. -/
theorem allowed (h : Alone c β) (w : Laid x l c q i rs at_) : ∀ j < (x.at_ q).size, l.omits q.1 q.2 j = false →
    let f := (image c β).access (l.place q.1 q.2 j)
    f &&& 4 = 4 ∧ ((x.at_ q).writes = true → f &&& 2 = 2) ∧ (f &&& 2 = 2 → (x.at_ q).writes = true ∨ (x.at_ q).zeros = true ∨ Joins x (x.at_ q)) ∧
      ((x.at_ q).code = true → f &&& 1 = 1) ∧ ((x.at_ q).writes = true → f &&& 1 = 0) := by
  intro j lt no
  obtain ⟨r,mr,a,size,p,cs,low,high,_,rec_,inside,place⟩ := w.kept (by omega) no
  rw [place,show (x.at_ q).writes = false from w.alike.writes,show (x.at_ q).code = false from w.alike.code]
  obtain ⟨read,write⟩ := constant_access h rec_.solid inside
  exact ⟨read,by simp,(fun yes => by rw [write] at yes; cases yes),by simp,by simp⟩

/-- The two descriptions agree on the relocations of a record: the reference, its size and the names. This is about the inputs only. -/
def Named (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) (q : Nat × Nat) (d : SystemLink.Contribution) : Prop :=
  ∀ s ∈ d.relocs, ∃ t kind size width, Refers x q.1 s.symbol t kind ∧ Sized x q.1 s.symbol size ∧
    (∀ rule, SystemLink.X86.rule s.code = some rule → rule.width = width) ∧ Refer x c common q.1 d s width t kind size

/-- A relocation of a record leads to its definition, in the record at `a`. -/
theorem linked_at (h : Alone c β) (w : Laid x l c q i rs at_) {common : Nat × Nat → Option Name} (ad : Addressed x l c common)
    (named : Named x c common q (c.data i)) (alone : ∀ s, c.foreign s = true → l.Quiet x s) {r : SystemLink.Frames.Record} (mr : r ∈ rs) {a : Nat} {s : SystemLink.Reloc} (ms : s ∈ r.relocs.toList) {rule : SystemLink.Rule} {ch : Case.Change}
    (known : SystemLink.X86.rule s.code = some rule) (ok : c.field a c.program.atoms[i]!.file (plainly (c.data i) r) {s with offset := s.offset-r.start} rule = some ch) (gap : Nat) :
    ch = (s.offset-r.start,rule.width) ∧ (∃ f range, formula s.code = some (f,rule.width,range)) ∧ ∃ t kind size, Refers x q.1 s.symbol t kind ∧ Sized x q.1 s.symbol size ∧
      Means x (running c β) (l.shift β) gap (spot x t kind s.addend).1 kind size s.code (spot x t kind s.addend).2 (β+(a+(s.offset-r.start))) := by
  obtain ⟨md,low,high⟩ := w.alike.inside r mr s ms
  obtain ⟨t,kind,size',width,refers,sized,widths,refer⟩ := named s md
  have code := w.alike.codes s md
  have plain : (plainly (c.data i) r).code = false := by
    unfold SystemLink.Contribution.code
    dsimp only
    rw [Nat.and_assoc,show (0xffffffff-4 : Nat) &&& 4 = 0 by decide,Nat.and_zero]
    rfl
  -- The relocation counts from the record, and nothing in the record is an instruction.
  have refer' : Refer x c common q.1 (plainly (c.data i) r) {s with offset := s.offset-r.start} width t kind size' :=
    ⟨refer.inside,refer.meets,refer.sort_,refer.function,refer.extent,fun _ _ => by unfold calling; rw [plain]; simp,
      (fun gone no => by have := (refer.vain gone no).1; simp only [List.mem_cons,List.not_mem_nil,or_false] at code this; omega),refer.slot,(fun _ yes => by rw [plain] at yes; cases yes),refer.positive,refer.small⟩
  have quiet : ∀ g, slotAt c a q.1 (plainly (c.data i) r) {s with offset := s.offset-r.start} = some g → l.Quiet x g := by
    intro g yes
    unfold slotAt at yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at code
    rcases code with e | e | e | e <;> rw [e] at yes <;> cases yes
  have agree := agrees h ad refer' (fun which => by simp only [List.mem_cons,List.not_mem_nil,or_false] at code which; omega) quiet alone
  rw [w.file] at ok
  have width_ := widths rule known
  subst width_
  have fin : ch = (s.offset-r.start,rule.width) ∧ Right x l β c a {s with offset := s.offset-r.start} t kind size' gap ∧ ∃ f range, formula s.code = some (f,rule.width,range) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at code
    rcases code with e | e | e | e <;> rw [e] at known <;> cases known
    · obtain ⟨b,z⟩ := pointer_right (gap := gap) h agree (by dsimp only; rw [e]; rfl) ok
      exact ⟨b,z,_,_,by rw [e]; rfl⟩
    · obtain ⟨b,z⟩ := relative_right (gap := gap) (range := .signed) h agree (by dsimp only; rw [e]; rfl) (by simp [e]) (.inl ⟨by decide,rfl⟩) ok
      exact ⟨b,z,_,_,by rw [e]; rfl⟩
    · obtain ⟨b,z⟩ := address_right (gap := gap) (range := .unsigned) h agree (by dsimp only; rw [e]; rfl) (by decide) (by simp) ok
      exact ⟨b,z,_,_,by rw [e]; rfl⟩
    · obtain ⟨b,z⟩ := relative_right (gap := gap) (range := .wrap) h agree (by dsimp only; rw [e]; rfl) (by simp [e]) (.inr ⟨rfl,rfl⟩) ok
      exact ⟨b,z,_,_,by rw [e]; rfl⟩
  exact ⟨fin.1,fin.2.2,t,kind,size',refers,sized,fin.2.1⟩

/-- The bytes of a record are those of the input, or belong to a relocation or to the start of the record. -/
theorem copied (h : Alone c β) (w : Laid x l c q i rs at_) {common : Nat × Nat → Option Name} (ad : Addressed x l c common)
    (named : Named x c common q (c.data i)) (alone : ∀ s, c.foreign s = true → l.Quiet x s) :
    ∀ j < (x.at_ q).size, l.omits q.1 q.2 j = false → ¬l.relocated x q.1 q.2 j →
      (image c β).memory (l.place q.1 q.2 j) = some (.byte (if (x.at_ q).zeros then 0 else x[q.1]!.byteAt q.2 j)) := by
  intro j _ no out
  obtain ⟨r,mr,a,size,p,cs,low,high,found,rec_,inside,place⟩ := w.kept (by omega) no
  obtain ⟨f,mf,start,stop,shared⟩ := w.alike.there r mr
  have in_ : (c.data i).data.size = (c.data i).size := w.alike.same.length w.alike.stored
  rw [place,show (x.at_ q).zeros = false from w.alike.stored]
  -- The first bytes are not simply copied.
  have front : f.start+(if f.shared.isSome then 8 else 4) ≤ j := by
    apply Classical.byContradiction
    intro near
    exact out (.inl ⟨f,mf,by omega,by omega⟩)
  rw [start] at front
  rw [h.byte_there rec_.near (rec_.still h) inside,← byte_eq]
  simp only [Bool.false_eq_true,ite_false]
  rw [← w.alike.same.data w.alike.stored]
  congr 2
  by_cases id : 8 ≤ j-r.start
  · rcases rec_.same (j-r.start) id inside (by omega) with ⟨ch,mch,c1,c2⟩ | same
    · exfalso
      obtain ⟨s,ms,rule,known,ok⟩ := rec_.made ch mch
      obtain ⟨rfl,⟨g,range,e⟩,_⟩ := w.linked_at h ad named alone mr ms known ok 0
      obtain ⟨md,low',_⟩ := w.alike.inside r mr s ms
      apply out
      obtain ⟨n,lt,at_n⟩ := Array.mem_iff_getElem.mp md
      have listed : x[q.1]!.relocs[q.2]![n]? = some ⟨s.offset,s.code,s.symbol,s.addend⟩ := by
        rw [w.alike.same.relocs,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem lt,at_n]
        rfl
      refine .inr ⟨(_,n),List.mem_zipIdx_iff_getElem?.mpr listed,?_⟩
      have none_ : l.change x q.1 q.2 n = none := by rw [change_at listed,w.changed]; rfl
      dsimp only
      rw [none_]
      dsimp only at c1 c2 ⊢
      exact ⟨_,e,by omega,by dsimp only; omega⟩
    · rw [same,show r.start+(j-r.start) = j by omega]
  · -- Only a shared record gets here. Its second word is zero.
    have none_ : r.cie = none := by
      cases e : r.cie with
      | none => rfl
      | some s => rw [shared,e] at front; simp at front; omega
    obtain ⟨_,_,_,_,zero⟩ := w.good r mr a found
    rw [none_] at zero
    have := w.alike.id r mr none_ (j-r.start) (by rw [shared,none_] at front; simp at front; omega) (by omega)
    rw [show r.start+(j-r.start) = j by omega] at this
    have word := near_number rec_.near (d := 4) (m := 4) (by have := rec_.long; omega) (by omega) zero
    have parts : ∀ k < 4, byte c.bytes (p+4+k) = 0 := by
      unfold num at word
      simp only [List.range,List.range.loop,List.foldr,Nat.add_zero,Nat.mul_zero] at word
      intro k lt
      match k,lt with | 0,_ | 1,_ | 2,_ | 3,_ => first | (rw [Nat.add_zero]; omega) | omega
    rw [this,byte_eq,show p+(j-r.start) = p+4+(j-r.start-4) by rw [shared,none_] at front; simp at front; omega]
    exact parts _ (by omega)

/-- Every reference in the records that are there leads to its definition. -/
theorem linked (h : Alone c β) (w : Laid x l c q i rs at_) {common : Nat × Nat → Option Name} (ad : Addressed x l c common)
    (named : Named x c common q (c.data i)) (alone : ∀ s, c.foreign s = true → l.Quiet x s)
    (has : ∀ s ∈ (c.data i).relocs, ∀ t kind, Refers x q.1 s.symbol t kind → l.omits q.1 q.2 s.offset = false → (l.shift β).Has x (running c β) (spot x t kind s.addend).1) :
    ∀ r ∈ x[q.1]!.relocs[q.2]!.zipIdx, l.omits q.1 q.2 r.1.offset = true ∨ Linked x (running c β) (l.shift β) q.1 q.2 r.2 r.1 := by
  intro ⟨r',n⟩ mem
  have listed := List.mem_zipIdx_iff_getElem?.mp mem
  rw [w.alike.same.relocs] at listed
  obtain ⟨s,ms,e⟩ := List.mem_map.mp (List.mem_of_getElem? listed)
  subst e
  dsimp only
  cases no : l.omits q.1 q.2 s.offset with
  | true => exact .inl rfl
  | false =>
    right
    have ms := Array.mem_toList_iff.mp ms
    have some_ : (x.at_ q).size ≠ 0 := by
      intro e
      rw [w.bare e] at ms
      simp at ms
    rcases w.alike.relocs s ms with ⟨r,mr,ms'⟩ | behind
    rotate_left
    · rw [(w.rest s.offset behind).2 some_] at no; cases no
    obtain ⟨md,low,high⟩ := w.alike.inside r mr s ms'
    obtain ⟨r2,mr2,a,size,p,cs,low2,high2,found,rec_,inside,place⟩ := w.kept (by omega) no
    -- The record that has the relocation is the one at its place.
    obtain rfl : r = r2 := by
      rcases w.alike.apart r mr r2 mr2 with e | e | e
      · exact e
      · omega
      · omega
    obtain ⟨rule,ch,_,known,ok⟩ := rec_.fields s ms'
    obtain ⟨_,_,t,kind,size',refers,sized,means⟩ := w.linked_at h ad named alone mr ms' known ok (l.gap q.1 q.2)
    refine .inr ⟨t,kind,size',refers,sized,has s ms t kind refers no,?_⟩
    dsimp only
    rw [show (l.shift β).changed q.1 q.2 n = none from w.changed ..]
    dsimp only
    rw [show (l.shift β).place q.1 q.2 s.offset = β+(a+(s.offset-r.start)) from congrArg (β+·) place]
    exact .inl means

/-- A record can lose or get padding at its end. Its length says so, and it has the distance back to its shared record. -/
theorem recorded (h : Alone c β) (w : Laid x l c q i rs at_) : ∀ f ∈ (x.at_ q).records x[q.1]!, l.omits q.1 q.2 f.start = false →
    let p := l.place q.1 q.2 f.start
    ∃ stop, f.start+8 ≤ stop ∧ (image c β).memory.number p 4 = some (stop-f.start-4) ∧
      (∀ i, f.stop ≤ i → i < stop → (image c β).memory (p+(i-f.start)) = some (.byte 0)) ∧
      (∀ i, f.start ≤ i → i < f.stop → l.omits q.1 q.2 i = decide (stop ≤ i) ∧
        (stop ≤ i → byte x[q.1]!.bytes ((x.at_ q).offset+i) = 0)) ∧
      ∀ s ∈ f.shared, l.omits q.1 q.2 s = false ∧ (image c β).memory.holds (p+4) 4 .unsigned ((p+4 : Int)-l.place q.1 q.2 s) := by
  intro f mf no
  dsimp only
  obtain ⟨r,mr,start,stop,shared⟩ := w.alike.back f mf
  have long := (w.alike.long r mr).1
  have lies := (w.alike.long r mr).2
  have in_ : (c.data i).data.size = (c.data i).size := w.alike.same.length w.alike.stored
  have place := w.place r mr 0 (by omega)
  have omits := w.omits r mr 0 (by omega)
  rw [Nat.add_zero] at place omits
  rw [start] at no ⊢
  rw [no] at omits
  have shown : ((at_ r.start).any fun a => (c.number a 4).any fun n => decide (0 < 4+n)) = true := by simpa using omits.symm
  obtain ⟨a,found,_⟩ := any_some shown
  rw [found,Option.getD_some,Nat.add_zero] at place
  obtain ⟨size,p,cs,rec_,back⟩ := w.good r mr a found
  have still := rec_.still h
  have two := rec_.long
  rw [place]
  refine ⟨r.start+size,by omega,?_,?_,?_,?_⟩
  · rw [show r.start+size-r.start-4 = size-4 by omega]
    exact h.number rec_.length (Alone.still_part (d := 0) still (by omega))
  · intro j low high
    rw [h.byte_there rec_.near still (by omega),← byte_eq,rec_.added _ (by omega) (by omega)]
  · intro j low high
    have := w.omits r mr (j-r.start) (by omega)
    rw [show r.start+(j-r.start) = j by omega,found,Option.any_some,rec_.length,Option.any_some] at this
    refine ⟨by rw [this,← decide_not]; exact decide_eq_decide.mpr (by omega),fun cut_ => ?_⟩
    have zero := rec_.removed (j-r.start) (by omega) (by omega)
    rw [show r.start+(j-r.start) = j by omega,w.alike.same.data w.alike.stored] at zero
    unfold Object.byteAt at zero
    dsimp only at zero
    rw [ite_eq_left (by have := w.alike.same.size; omega)] at zero
    unfold Section.source at zero
    rw [w.alike.forward] at zero
    exact zero
  · intro s hs
    rw [shared] at hs
    rw [show r.cie = some s from hs] at back
    obtain ⟨n,read,low,found'⟩ := back
    obtain ⟨r',mr',e⟩ : ∃ r' ∈ rs, r'.start = s := w.alike.shared r mr s hs
    have place' := w.place r' mr' 0 (by have := (w.alike.long r' mr').1; omega)
    have omits' := w.omits r' mr' 0 (by have := (w.alike.long r' mr').1; omega)
    rw [Nat.add_zero,e,found'] at place' omits'
    obtain ⟨_,_,_,rec',_⟩ := w.good r' mr' _ (by rw [e]; exact found')
    rw [Option.any_some,rec'.length] at omits'
    refine ⟨by rw [omits']; simp; omega,?_⟩
    rw [place',Option.getD_some,Nat.add_zero]
    have here := h.number read (Alone.still_part (d := 4) still (by omega))
    refine holds_unsigned (number_small near_small here) here (.inr (.inr rfl)) ?_
    omega

end Laid

end Short
