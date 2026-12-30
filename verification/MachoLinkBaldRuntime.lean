import MachoLinkBaldHeader

/-! What the unwinder, the kernel and debuggers read from Bald's header and load commands. -/
namespace MachoLink.Loads
open CoreLink Tables Image

private theorem run {x : α} {f : α → Result β} : (Except.ok x >>= f) = f x := rfl

private theorem pass {c : Bool} {m : String} {f : Unit → Result β} {r : Result β} (h : c = true) (go : f () = r) : (require c m >>= f) = r := by
  have : require c m = .ok () := by simp [require,h]
  rw [this]; exact go

private theorem got {b : ByteArray} {l : List (Nat × Nat)} {m : List UInt8} {p o n v : Nat} (h : Holds b p (fields l ++ m)) (lies : Lies l o n v)
    (small : v < 256^n) {f : Nat → Result β} {r : Result β} (go : f v = r) : (field b (p+o) n >>= f) = r := by
  rw [read h lies small]; exact go

/-- A loop that adds one item in each round. -/
theorem pushes {f : Nat → Result α} : ∀ (l : List α) (s : Nat) (acc : Array α), (∀ i (hi : i < l.length), f (s+i) = .ok l[i]) →
    forIn (List.range' s l.length) acc (fun i acc => do let x ← f i; pure (.yield (acc.push x))) = (.ok (acc ++ l.toArray) : Result (Array α))
  | [], s, acc, _ => by simp
  | x :: l, s, acc, h => by
    have first : f s = .ok x := h 0 (by simp)
    rw [List.length_cons,List.range'_succ,List.forIn_cons,first]
    have rest := pushes l (s+1) (acc.push x) fun i hi => by
      have := h (i+1) (by simp; omega)
      rw [show s+1+i = s+(i+1) by omega]; simpa using this
    simp only [run,pure,Except.pure]
    simp only [pure,Except.pure] at rest
    rw [rest]
    simp

theorem bit_same (n : Nat) : Runtime.bit n 1 = bit n 0 ∧ Runtime.bit n 2 = bit n 1 ∧ Runtime.bit n 4 = bit n 2 := by
  have one (k : Nat) : (n &&& 2^k != 0) = (n >>> k % 2^1 == 1) := by
    have : n >>> k % 2^1 = if n.testBit k then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
      have := Nat.mod_two_eq_zero_or_one (n/2^k)
      split <;> simp_all
    have only : n &&& 2^k = if n.testBit k then 2^k else 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and,Nat.testBit_two_pow]
      by_cases e : k = i
      · subst e; cases n.testBit k <;> simp
      · split <;> simp [e]
    rw [this,only]
    cases n.testBit k <;> simp
  exact ⟨one 0,one 1,one 2⟩

/-- What the second reader asks of a segment. -/
structure Mapped (size : Nat) (s : Segment) (rows : List Row) : Prop where
  file : s.stored ≤ s.size ∧ s.offset+s.stored ≤ size
  sections : ∀ r ∈ rows, s.address ≤ r.address ∧ r.address+r.size ≤ s.address+s.size ∧
    (Runtime.isZero r.view = true ∨ r.size = 0 ∨ s.view.region.position r.address r.size = some r.offset)

/-- One section of a segment, as this reader takes it. -/
def rowAgain (b : ByteArray) (region : Region) (q : Nat) : Result OutputSection := do
  let s : OutputSection := {
    name := text b q 16, segment := text b (q+16) 16, address := ← field b (q+32) 8
    size := ← field b (q+40) 8, offset := ← field b (q+48) 4, align := 2^(← field b (q+52) 4)
    flags := ← field b (q+64) 4, reserved1 := ← field b (q+68) 4, reserved2 := ← field b (q+72) 4 }
  require (region.address ≤ s.address && s.address+s.size ≤ region.address+region.size)
    s!"{s.segment},{s.name}: section outside its segment"
  require (Runtime.isZero s || s.size == 0 || region.position s.address s.size == some s.offset)
    s!"{s.segment},{s.name}: section and segment disagree about the file"
  return s

theorem segment_again {b : ByteArray} {p : Nat} {s : Segment} {rows : List Row} {d : Draft} (ready : (Load.segment s rows).Ready d)
    (h : Holds b p (Load.segment s rows).bytes) (mapped : Mapped b.size s rows) :
    Runtime.readSegment b p (72+80*rows.length) = .ok (s.view,(rows.map Row.view).toArray) := by
  obtain ⟨title,small,rows_⟩ := ready
  simp only [Small.cons,Small.nil,and_true] at small
  have h : Holds b p (fields [(4,0x19),(4,72+80*rows.length)] ++ (s.title ++ (fields [(8,s.address),(8,s.size),(8,s.offset),(8,s.stored),
    (4,s.maximum),(4,s.protection),(4,rows.length),(4,s.flags)] ++ rows.flatMap Row.bytes))) := by simpa [Load.bytes] using h
  have h2 := holds_append.mp (holds_append.mp h).2
  have name_ : Holds b (p+8) s.title := h2.1
  have h3 := h2.2
  rw [title] at h3
  have h3 : Holds b (p+24) (fields [(8,s.address),(8,s.size),(8,s.offset),(8,s.stored),
    (4,s.maximum),(4,s.protection),(4,rows.length),(4,s.flags)] ++ rows.flatMap Row.bytes) := h3
  have h4 : Holds b (p+72) (rows.flatMap Row.bytes) := (holds_append.mp h3).2
  have long : ∀ r ∈ rows, (Row.bytes r).length = 80 := fun r hr => by
    simp [Row.bytes,fields_length,widths,(rows_ r hr).1,(rows_ r hr).2.1]
  have f (o : Nat) {n v : Nat} (lies : Lies [(8,s.address),(8,s.size),(8,s.offset),(8,s.stored),(4,s.maximum),(4,s.protection),(4,rows.length),(4,s.flags)] (o-24) n v)
      (fit : v < 256^n) (past : 24 ≤ o) : field b (p+o) n = .ok v := by
    have := read (o := o-24) h3 lies fit
    rwa [show p+24+(o-24) = p+o by omega] at this
  have row (i : Nat) (hi : i < rows.length) : rowAgain b s.view.region (p+72+80*i) = .ok rows[i].view := by
    have one := holds_parts h4 long i hi
    obtain ⟨n1,n2,-,align,small⟩ := rows_ rows[i] (List.getElem_mem hi)
    obtain ⟨low,high,place⟩ := mapped.sections rows[i] (List.getElem_mem hi)
    simp only [Small.cons,Small.nil,and_true] at small
    generalize rows[i] = r at *
    generalize p+72+80*i = q at *
    have one : Holds b q (r.name ++ (r.segment ++ (fields [(8,r.address),(8,r.size),(4,r.offset),(4,r.align),(4,0),(4,0),(4,r.flags),
      (4,r.reserved1),(4,r.reserved2),(4,0)] ++ []))) := by simpa [Row.bytes] using one
    have t1 := (holds_append.mp one).1
    have o2 := holds_append.mp (holds_append.mp one).2
    have o3 := o2.2
    rw [n1] at o2 o3
    rw [n2] at o3
    have g (o : Nat) {n v : Nat} (lies : Lies [(8,r.address),(8,r.size),(4,r.offset),(4,r.align),(4,0),(4,0),(4,r.flags),
        (4,r.reserved1),(4,r.reserved2),(4,0)] (o-32) n v) (fit : v < 256^n) (past : 32 ≤ o) : field b (q+o) n = .ok v := by
      have := read (o := o-32) o3 lies fit
      rwa [show q+16+16+(o-32) = q+o by omega] at this
    unfold rowAgain
    rw [text_read t1 n1,text_read o2.1 n2]
    rw [g 32 (v := r.address) (by simp [Lies]) small.1 (by omega),run]
    rw [g 40 (v := r.size) (by simp [Lies]) small.2.1 (by omega),run]
    rw [g 48 (v := r.offset) (by simp [Lies]) small.2.2.1 (by omega),run]
    rw [g 52 (v := r.align) (by simp [Lies]) (by omega) (by omega),run]
    rw [g 64 (v := r.flags) (by simp [Lies]) small.2.2.2.1 (by omega),run]
    rw [g 68 (v := r.reserved1) (by simp [Lies]) small.2.2.2.2.1 (by omega),run]
    rw [g 72 (v := r.reserved2) (by simp [Lies]) small.2.2.2.2.2 (by omega),run]
    refine pass ?_ (pass ?_ rfl)
    · simp only [Bool.and_eq_true,decide_eq_true_eq]; exact ⟨low,high⟩
    · simp only [Bool.or_eq_true,beq_iff_eq]
      exact or_assoc.mpr place
  unfold Runtime.readSegment
  refine pass (by simp) ?_
  rw [f 64 (v := rows.length) (by simp [Lies]) (by omega) (by omega),run]
  refine pass (by simp) ?_
  rw [f 60 (v := s.protection) (by simp [Lies]) small.2.2.2.2.2.1 (by omega),run]
  rw [f 24 (v := s.address) (by simp [Lies]) small.1 (by omega),run]
  rw [f 32 (v := s.size) (by simp [Lies]) small.2.1 (by omega),run]
  rw [f 40 (v := s.offset) (by simp [Lies]) small.2.2.1 (by omega),run]
  rw [f 48 (v := s.stored) (by simp [Lies]) small.2.2.2.1 (by omega),run]
  rw [text_read name_ title]
  refine pass ?_ ?_
  · simp only [Bool.and_eq_true,decide_eq_true_eq]; exact mapped.file
  have loop := pushes (f := fun i => rowAgain b s.view.region (p+72+80*i)) (rows.map Row.view) 0 #[] (fun i hi => by
    rw [Nat.zero_add,List.getElem_map]; exact row i (by simpa using hi))
  rw [List.length_map] at loop
  obtain ⟨b1,b2,b4⟩ := bit_same s.protection
  have region_ : (⟨titled s.title,s.address,s.size,s.offset,s.stored,Runtime.bit s.protection 1,Runtime.bit s.protection 2,Runtime.bit s.protection 4⟩ : Region) =
      s.view.region := by rw [b1,b2,b4]; rfl
  simp only [region_]
  simp only [rowAgain,bind_assoc,pure_bind] at loop
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  refine (congrArg (· >>= _) loop).trans ?_
  rw [run,f 56 (v := s.maximum) (by simp [Lies]) small.2.2.2.2.1 (by omega),run,f 68 (v := s.flags) (by simp [Lies]) small.2.2.2.2.2.2.2 (by omega),run]
  simp [Segment.view]

/-- The addresses that symbols name, without debugging entries. -/
def symbolsNamed (b : ByteArray) (first count : Nat) : List Nat :=
  (List.range count).filterMap fun i =>
    let type := b.get! (first+16*i+4)
    if type &&& 0xe0 == 0 && type &&& 0x0e == 0x0e then some (Relr.Elf.number b (first+16*i+8) 8) else none

/-- What a command adds for this reader. -/
def Load.scanned (b : ByteArray) (x : Runtime.Header.Scan) (l : Load) : Runtime.Header.Scan :=
  let x := { x with next := x.next+l.bytes.length }
  match l with
  | .segment s rows => { x with segments := x.segments.push s.view, sections := x.sections ++ (rows.map Row.view).toArray }
  | .symbols first count _ _ => { x with named := x.named ++ (symbolsNamed b first count).toArray }
  | .table code offset size => if code = 0x26 then { x with starts := some ⟨offset,size⟩ } else if code = 0x1d then { x with signature := some ⟨offset,size⟩ } else x
  | _ => x

/-- Whether it accepts the command. -/
def Load.Again (size : Nat) (x : Runtime.Header.Scan) : Load → Prop
  | .segment s rows => Mapped size s rows
  | .symbols first count _ _ => first+16*count ≤ size
  | .table code _ _ => (code = 0x26 → x.starts = none) ∧ (code = 0x1d → x.signature = none)
  | _ => True

theorem named_loop {b : ByteArray} {first : Nat} : ∀ (count s : Nat) (acc : Array Nat),
    (forIn (List.range' s count) acc fun i named =>
      if b.get! (first+16*i+4) &&& 0xe0 == 0 && b.get! (first+16*i+4) &&& 0x0e == 0x0e then
        (pure (.yield (named.push (Relr.Elf.number b (first+16*i+8) 8))) : Result (ForInStep (Array Nat))) else pure (.yield named)) =
    .ok (acc ++ ((List.range' s count).filterMap fun i => if b.get! (first+16*i+4) &&& 0xe0 == 0 && b.get! (first+16*i+4) &&& 0x0e == 0x0e then
      some (Relr.Elf.number b (first+16*i+8) 8) else none).toArray)
  | 0, s, acc => by simp
  | count+1, s, acc => by
    rw [List.range'_succ,List.forIn_cons,List.filterMap_cons]
    split
    · rename_i yes
      simp only [pure_bind]
      rw [named_loop count (s+1)]
      simp
    · simp only [pure_bind]
      exact named_loop count (s+1) acc

theorem step_again {b : ByteArray} {stop : Nat} {x : Runtime.Header.Scan} {d : Draft} {l : Load} (ready : l.Ready d) (h : Holds b x.next l.bytes)
    (again : l.Again b.size x) (inside : x.next+l.bytes.length ≤ stop) : Runtime.Header.step b stop x = .ok (l.scanned b x) := by
  obtain ⟨code_,size,_,_⟩ := load_starts l ready h
  unfold Runtime.Header.step
  dsimp only
  rw [code_,run,size,run]
  clear code_ size
  refine pass (by simp only [Bool.and_eq_true,decide_eq_true_eq]; omega) ?_
  cases l with
  | segment s rows =>
    have long : (Load.segment s rows).bytes.length = 72+80*rows.length := by
      have : ∀ r ∈ rows, (Row.bytes r).length = 80 := fun r hr => by
        simp [Row.bytes,fields_length,widths,(ready.2.2 r hr).1,(ready.2.2 r hr).2.1]
      simp only [Load.bytes,List.length_append,fields_length,widths,ready.1,parts_length this]; simp
    show (Runtime.readSegment b x.next (Load.segment s rows).bytes.length >>= _) = _
    rw [long,segment_again ready h again,run]
    simp only [Load.scanned,long]; rfl
  | symbols first count names size_ =>
    have r := ready.1
    simp only [Small.cons,Small.nil,and_true] at r
    have h : Holds b x.next (fields [(4,2),(4,24),(4,first),(4,count),(4,names),(4,size_)] ++ []) := by simpa [Load.bytes] using h
    show (field b (x.next+8) 4 >>= _) = _
    rw [read (o := 8) h (v := first) (by simp [Lies]) r.1,run,read (o := 12) h (v := count) (by simp [Lies]) r.2.1,run]
    refine pass (decide_eq_true (show first+16*count ≤ b.size from again)) ?_
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    refine (congrArg (· >>= _) (named_loop (b := b) (first := first) count 0 x.named)).trans ?_
    rw [run,← List.range_eq_range']
    rfl
  | table code offset size_ =>
    have r := ready.1
    simp only [Small.cons,Small.nil,and_true] at r
    have h : Holds b x.next (fields [(4,code),(4,16),(4,offset),(4,size_)] ++ []) := by simpa [Load.bytes] using h
    have o8 := read (o := 8) h (v := offset) (by simp [Lies]) r.1
    have o12 := read (o := 12) h (v := size_) (by simp [Lies]) r.2
    have long : (Load.table code offset size_).bytes.length = 16 := rfl
    rcases ready.2 with rfl | rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · refine pass (by rw [again.1 rfl,long]; rfl) ?_
      rw [o8,run,o12,run]; rfl
    · rfl
    · refine pass (by rw [again.2 rfl,long]; rfl) ?_
      rw [o8,run,o12,run]; rfl
    · rfl
    · rfl
  | info | kinds | install | loader | runpath | uuid | platform | source | main => rfl
  | library loading name current compatibility => cases loading <;> rfl
  | old id minimum sdk =>
    rcases ready.1 with rfl | rfl | rfl | rfl <;> rfl

/-- The whole list of commands. -/
def scanned (b : ByteArray) (ls : List Load) (x : Runtime.Header.Scan) : Runtime.Header.Scan := ls.foldl (Load.scanned b) x

def Agains (b : ByteArray) : List Load → Runtime.Header.Scan → Prop
  | [], _ => True
  | l :: ls, x => l.Again b.size x ∧ Agains b ls (l.scanned b x)

theorem scan_again {b : ByteArray} {stop : Nat} : ∀ {ls : List Load} {x : Runtime.Header.Scan} {d : Draft}, Takes d ls → Holds b x.next (bytes ls) →
    Agains b ls x → x.next+(bytes ls).length ≤ stop → Runtime.Header.scan b stop ls.length x = .ok (scanned b ls x)
  | [], x, _, _, _, _, _ => rfl
  | l :: ls, x, d, .cons ready rest, h, again, inside => by
    have h := holds_append.mp (show Holds b x.next (l.bytes ++ bytes ls) by simpa [bytes] using h)
    have size : (bytes (l :: ls)).length = l.bytes.length+(bytes ls).length := by simp [bytes]
    have next : (l.scanned b x).next = x.next+l.bytes.length := by
      unfold Load.scanned; cases l <;> first | rfl | (dsimp only; split; rfl; split <;> rfl)
    rw [List.length_cons,Runtime.Header.scan,step_again ready h.1 again.1 (by omega),run]
    exact scan_again rest (next ▸ h.2) again.2 (by omega)

theorem agains_append {b : ByteArray} : ∀ {ls ms : List Load} {x : Runtime.Header.Scan}, Agains b (ls ++ ms) x ↔ Agains b ls x ∧ Agains b ms (scanned b ls x)
  | [], ms, x => by simp [Agains,scanned]
  | l :: ls, ms, x => by simp only [List.cons_append,Agains,agains_append (ls := ls),scanned,List.foldl_cons,and_assoc]

theorem scanned_append {b : ByteArray} {ls ms : List Load} {x : Runtime.Header.Scan} : scanned b (ls ++ ms) x = scanned b ms (scanned b ls x) := by simp [scanned]

/-- Commands that this reader passes over. -/
def Load.dull : Load → Bool
  | .segment .. | .symbols .. => false
  | .table code _ _ => code != 0x26 && code != 0x1d
  | _ => true

/-- What a list of commands says, apart from where it ends. -/
def Same (x y : Runtime.Header.Scan) : Prop := { x with next := 0 } = { y with next := 0 }

theorem dull_scanned {b : ByteArray} : ∀ {ls : List Load} {x : Runtime.Header.Scan}, ls.all Load.dull = true → Agains b ls x ∧ Same (scanned b ls x) x
  | [], x, _ => ⟨trivial,rfl⟩
  | l :: ls, x, h => by
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,s⟩ := dull_scanned (b := b) (x := l.scanned b x) h.2
    have one : l.Again b.size x ∧ Same (l.scanned b x) x := by
      have := h.1
      unfold Load.dull at this
      cases l <;> first | exact ⟨trivial,rfl⟩ | (simp at this; done) | skip
      simp only [Bool.and_eq_true,bne_iff_ne] at this
      refine ⟨⟨fun e => absurd e this.1,fun e => absurd e this.2⟩,?_⟩
      unfold Load.scanned Same
      dsimp only
      rw [ite_eq_right this.1,ite_eq_right this.2]
    exact ⟨⟨one.1,a⟩,s.trans one.2⟩

theorem segments_scanned {b : ByteArray} : ∀ {l : List (Segment × List Row)} {x : Runtime.Header.Scan}, (∀ s ∈ l, Mapped b.size s.1 s.2) →
    Agains b (l.map fun s => .segment s.1 s.2) x ∧ Same (scanned b (l.map fun s => .segment s.1 s.2) x)
      { x with segments := x.segments ++ (l.map (·.1.view)).toArray, sections := x.sections ++ (l.flatMap fun s => s.2.map Row.view).toArray }
  | [], x, _ => ⟨trivial,by simp [Same,scanned]⟩
  | s :: l, x, h => by
    obtain ⟨a,same⟩ := segments_scanned (b := b) (l := l) (x := (Load.segment s.1 s.2).scanned b x) fun t ht => h t (List.mem_cons_of_mem _ ht)
    refine ⟨⟨h s List.mem_cons_self,a⟩,same.trans ?_⟩
    simp [Load.scanned]

theorem Same.parts {x y : Runtime.Header.Scan} (h : Same x y) : x.segments = y.segments ∧ x.sections = y.sections ∧ x.named = y.named ∧ x.starts = y.starts ∧ x.signature = y.signature := by
  unfold Same at h
  simpa using h

theorem Same.scanned {b : ByteArray} {x y : Runtime.Header.Scan} (h : Same x y) (l : Load) : Same (l.scanned b x) (l.scanned b y) ∧ (l.Again b.size x ↔ l.Again b.size y) := by
  obtain ⟨a,b,c,d,e⟩ := h.parts
  obtain ⟨x1,x2,x3,x4,x5,x6⟩ := x
  obtain ⟨y1,y2,y3,y4,y5,y6⟩ := y
  dsimp only at a b c d e
  subst a b c d e
  constructor
  · unfold Same Load.scanned; cases l <;> first | rfl | (dsimp only; split; rfl; split <;> rfl)
  · cases l <;> exact Iff.rfl

/-- The reader accepts these commands after `x`, and then knows `y`. -/
def Says (b : ByteArray) (ls : List Load) (x y : Runtime.Header.Scan) : Prop := Agains b ls x ∧ Same (MachoLink.Loads.scanned b ls x) y

theorem Says.same {b : ByteArray} : ∀ {ls : List Load} {x x' y : Runtime.Header.Scan}, Same x x' → Says b ls x' y → Says b ls x y
  | [], _, _, _, h, s => ⟨trivial,Eq.trans h s.2⟩
  | l :: ls, x, x', y, h, s => by
    obtain ⟨k,i⟩ := h.scanned (b := b) l
    obtain ⟨p,q⟩ := Says.same (y := y) k ⟨s.1.2,s.2⟩
    exact ⟨⟨i.mpr s.1.1,p⟩,q⟩

theorem Says.append {b : ByteArray} {ls ms : List Load} {x y z : Runtime.Header.Scan} (h : Says b ls x y) (k : Says b ms y z) : Says b (ls ++ ms) x z := by
  have k := Says.same h.2 k
  exact ⟨agains_append.mpr ⟨h.1,k.1⟩,by rw [scanned_append]; exact k.2⟩

theorem Says.dull {b : ByteArray} {ls : List Load} {x : Runtime.Header.Scan} (h : ls.all Load.dull = true) : Says b ls x x := dull_scanned h

namespace Commands
variable (c : Commands)

/-- What this reader asks of the file, beyond the header. -/
structure Again (b : ByteArray) : Prop where
  segments : ∀ s ∈ c.segments, Mapped b.size s.1 s.2
  symbols : c.symbols.1+16*c.symbols.2.1 ≤ b.size
  /-- The file starts with the header. -/
  mapped : ∃ s ∈ c.segments, s.1.offset = 0 ∧ s.1.stored ≠ 0
  tables : ∀ t ∈ c.starts :: c.signature.toList, t.2 = 0 ∨ ∃ s ∈ c.segments, titled s.1.title = "__LINKEDIT" ∧ s.1.offset ≤ t.1 ∧ t.1+t.2 ≤ s.1.offset+s.1.stored

/-- What it finds. -/
def runtime (arch : Arch) (b : ByteArray) : Runtime.Header where
  arch
  kind := c.kind
  flags := c.flags
  base := c.base
  segments := (c.segments.map (·.1.view)).toArray
  sections := (c.segments.flatMap fun s => s.2.map Row.view).toArray
  named := symbolsNamed b c.symbols.1 c.symbols.2.1
  starts := some ⟨c.starts.1,c.starts.2⟩
  signature := c.signature.map fun s => ⟨s.1,s.2⟩

theorem runtime_scan (g : c.Good) {b : ByteArray} (a : c.Again b) : Agains b c.loads {} ∧ Same (scanned b c.loads {})
    { segments := (c.segments.map (·.1.view)).toArray, sections := (c.segments.flatMap fun s => s.2.map Row.view).toArray
      named := (symbolsNamed b c.symbols.1 c.symbols.2.1).toArray, starts := some ⟨c.starts.1,c.starts.2⟩, signature := c.signature.map fun s => ⟨s.1,s.2⟩ } := by
  -- The commands in between say nothing here.
  have fix_ : c.fixupLoads.all Load.dull = true := by
    rcases c.shape g with ⟨p,q,e⟩ | ⟨p,q,w,l,x,e⟩ <;> unfold fixupLoads <;> rw [e] <;> rfl
  have libs : c.libraryLoads.all Load.dull = true := by
    unfold libraryLoads
    rw [List.all_append,List.all_map,List.all_map]
    simp [Load.dull,Function.comp_def]
  have plat : c.platform.dull = true := by
    have := g.platform.2
    revert this
    cases c.platform <;> simp [Load.dull]
  have split : c.loads = c.segments.map (fun s => .segment s.1 s.2) ++ (c.fixupLoads ++ ([.symbols c.symbols.1 c.symbols.2.1 c.symbols.2.2.1 c.symbols.2.2.2] ++
      (([.kinds c.kinds.1 c.kinds.2.1 c.kinds.2.2.1 c.kinds.2.2.2] ++ c.install.toList.map (fun x => .install x.1 x.2.1 x.2.2) ++ (if c.main.isNone then c.libraryLoads else [])) ++
      ([.table 0x26 c.starts.1 c.starts.2] ++ (([.table 0x29 c.data.1 c.data.2,.uuid c.uuid,c.platform,.source c.source] ++
        c.main.toList.flatMap (fun m => [.loader "/usr/lib/dyld".toUTF8.data.toList,.main m.1 m.2] ++ c.libraryLoads)) ++
      c.signature.toList.map (fun s => .table 0x1d s.1 s.2)))))) := by
    unfold loads; simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [split]
  refine Says.append (segments_scanned a.segments) (Says.append (.dull fix_) (Says.append
    (y := { segments := (c.segments.map (·.1.view)).toArray, sections := (c.segments.flatMap fun s => s.2.map Row.view).toArray, named := (symbolsNamed b c.symbols.1 c.symbols.2.1).toArray })
    ⟨⟨a.symbols,trivial⟩,by simp [scanned,Load.scanned,Same]⟩ (Says.append (.dull ?_) (Says.append
    (y := { segments := (c.segments.map (·.1.view)).toArray, sections := (c.segments.flatMap fun s => s.2.map Row.view).toArray
            named := (symbolsNamed b c.symbols.1 c.symbols.2.1).toArray, starts := some ⟨c.starts.1,c.starts.2⟩ })
    ⟨⟨⟨fun _ => rfl,fun e => absurd e (by decide)⟩,trivial⟩,by simp [scanned,Load.scanned,Same]⟩ (Says.append (.dull ?_) ?_)))))
  · rw [List.all_append,List.all_append,List.all_map]
    split <;> simp [Load.dull,Function.comp_def,libs]
  · rw [List.all_append,List.all_flatMap]
    have : ∀ m : Nat × Nat, ([Load.loader "/usr/lib/dyld".toUTF8.data.toList,.main m.1 m.2] ++ c.libraryLoads).all Load.dull = true := fun m => by
      rw [List.all_append,libs]; rfl
    rw [Bool.and_eq_true]
    refine ⟨?_,List.all_eq_true.mpr fun m _ => this m⟩
    simp only [List.all_cons,plat,List.all_nil]; rfl
  · cases c.signature with
    | none => exact ⟨trivial,by simp [scanned,Same]⟩
    | some s => exact ⟨⟨⟨fun e => absurd e (by decide),fun _ => rfl⟩,trivial⟩,by simp [scanned,Load.scanned,Same]⟩

theorem runtime_read (g : c.Good) {arch : Arch} (arch_ : imageArch c.cpu c.subtype = some arch) {b : ByteArray} (h : Holds b 0 c.bytes) (a : c.Again b) :
    Runtime.Header.read b = .ok (c.runtime arch b) := by
  obtain ⟨again,same⟩ := c.runtime_scan g a
  have h2 := holds_append.mp h
  have head : Holds b 0 (fields [(4,0xfeedfacf),(4,c.cpu),(4,c.subtype),(4,c.kind),(4,c.loads.length),(4,(Loads.bytes c.loads).length),(4,c.flags),(4,0)] ++ []) := by
    simpa using h2.1
  have small := g.machine.1
  simp only [Small.cons,Small.nil,and_true] at small
  have f (o : Nat) {v : Nat} (lies : Lies [(4,0xfeedfacf),(4,c.cpu),(4,c.subtype),(4,c.kind),(4,c.loads.length),(4,(Loads.bytes c.loads).length),(4,c.flags),(4,0)] o 4 v)
      (fit : v < 256^4) : field b o 4 = .ok v := by
    have := read head lies fit
    rwa [Nat.zero_add] at this
  have kind : c.kind < 256^4 := by
    have := g.machine.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    omega
  have machine : Runtime.Header.machine c.cpu c.subtype = .ok arch := by
    revert arch_
    unfold imageArch Runtime.Header.machine
    split <;> intro e <;> cases e <;> simp_all
  have scan : Runtime.Header.scan b (32+(Loads.bytes c.loads).length) c.loads.length {} = .ok (scanned b c.loads {}) :=
    scan_again (c.takes g arch) (by have := h2.2; simpa [fields_length,widths] using this) again (Nat.le_refl _)
  unfold Runtime.Header.read
  rw [f 0 (v := 0xfeedfacf) (by simp [Lies]) (by decide),run]
  refine pass rfl ?_
  rw [f 4 (v := c.cpu) (by simp [Lies]) small.1,run,f 8 (v := c.subtype) (by simp [Lies]) small.2.1,run,machine,run,
    f 20 (v := (Loads.bytes c.loads).length) (by simp [Lies]) g.long.2,run,f 16 (v := c.loads.length) (by simp [Lies]) g.long.1,run,scan,run]
  obtain ⟨s1,s2,s3,s4,s5⟩ := same.parts
  unfold Runtime.Header.finish
  rw [s1,s2,s3,s4,s5]
  dsimp only
  obtain ⟨s,hs,zero,some_⟩ := a.mapped
  have found : ∃ t, c.segments.find? (fun s => s.1.offset == 0 && s.1.stored != 0) = some t := by
    cases e : c.segments.find? (fun s => s.1.offset == 0 && s.1.stored != 0) with
    | some t => exact ⟨t,rfl⟩
    | none =>
      have := List.find?_eq_none.mp e s hs
      simp [zero,some_] at this
  obtain ⟨t,t_⟩ := found
  have view_ : (c.segments.map (·.1.view)).toArray.find? (fun s => s.region.offset == 0 && s.region.stored != 0) = some t.1.view := by
    rw [List.find?_toArray,List.find?_map]
    rw [show ((fun s : MachoLink.Segment => s.region.offset == 0 && s.region.stored != 0) ∘ fun x : Segment × List Row => x.1.view) =
      (fun s => s.1.offset == 0 && s.1.stored != 0) from rfl,t_]; rfl
  have base_ : t.1.view.region.address = c.base := by unfold base; rw [t_]; rfl
  rw [view_]
  dsimp only
  have blob (t : Nat × Nat) (ht : t ∈ c.starts :: c.signature.toList) : (t.2 == 0 || (c.segments.map (·.1.view)).toArray.any fun s => s.region.name == "__LINKEDIT" &&
      s.region.offset ≤ t.1 && t.1+t.2 ≤ s.region.offset+s.region.stored) = true := by
    rcases a.tables t ht with e | ⟨s,hs,e1,e2,e3⟩
    · simp [e]
    · rw [Bool.or_eq_true]
      right
      rw [List.any_toArray,List.any_eq_true]
      exact ⟨s.1.view,List.mem_map.mpr ⟨s,hs,rfl⟩,by simp [Segment.view,e1,e2,e3]⟩
  have one := blob c.starts List.mem_cons_self
  have rest := f 12 (v := c.kind) (by simp [Lies]) kind
  have last := f 24 (v := c.flags) (by simp [Lies]) small.2.2
  unfold runtime
  cases e : c.signature with
  | none =>
    simp only [Option.toList,Option.map_none,List.append_nil,List.forIn_cons,List.forIn_nil,require,one,ite_true,pure_bind,rest,last,run]
    rw [base_]; rfl
  | some t =>
    have two := blob t (by simp [e])
    simp only [Option.toList,Option.map_some,List.cons_append,List.nil_append,List.forIn_cons,List.forIn_nil,require,one,two,ite_true,pure_bind,rest,last,run]
    rw [base_]; rfl

end Commands
end MachoLink.Loads
