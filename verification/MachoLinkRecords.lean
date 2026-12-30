import MachoLinkAtomFixups

/-! What the Lean linker reads in a compact unwind record, by its place in the section. -/
namespace MachoLink
open CoreLink Std Read

namespace Read

/-- What `divide` makes of a part. -/
theorem divided {f : ObjectFile} {index : Nat} {s : Section} {rows : Array Nat} {atoms : Array Atom} (run : divide f index s rows = .ok atoms)
    (wide : ∀ x ∈ s.fixups, 0 < x.kind.width) : ∃ cuts, cutsOf f s rows = .ok cuts ∧ atoms.toList.map (fun a => (a.start,a.size)) = pieces s.size 0 cuts ∧
      ∀ a ∈ atoms, a.fixups.toList = (s.fixups.toList.filter (Fixup.within (a.start,a.size))).map fun x => { x with offset := x.offset-a.start } := by
  have whole := run
  unfold divide at run
  obtain ⟨cuts,cut,run⟩ := bind_ok.mp run
  obtain ⟨fixups,share,run⟩ := bind_ok.mp run
  cases run
  have tiles : Tiles s.size 0 (pieces s.size 0 cuts).toArray.toList := by simpa using pieces_tile cuts (Nat.zero_le s.size)
  obtain ⟨size,each_⟩ := shared share tiles wide
  refine ⟨cuts,cut,?_,fun a m => ?_⟩
  · apply List.ext_getElem <;> simp
  · obtain ⟨k,h,rfl⟩ := Array.mem_iff_getElem.mp m
    simp only [Array.size_mapIdx] at h
    have h' : k < fixups.size := by omega
    simp only [Array.getElem_mapIdx,getElem!_pos fixups k h']
    exact each_ k _ _ (Array.getElem?_eq_getElem h') (Array.getElem?_eq_getElem h)

/-- Pieces of `n` bytes each. -/
theorem even_pieces {n : Nat} (some_ : 0 < n) : ∀ (count i : Nat), pieces (n*(i+1+count)) (n*i) ((List.range' (i+1) count).map (n*·)) =
    (List.range' i (count+1)).map fun k => (n*k,n)
  | 0, i => by simp [pieces,Nat.mul_add]
  | count+1, i => by
    have low : n*i < n*(i+1) := by rw [Nat.mul_add]; omega
    have high : n*(i+1) < n*(i+1+(count+1)) := Nat.mul_lt_mul_of_pos_left (by omega) some_
    rw [List.range'_succ,List.map_cons,pieces,ite_eq_left ⟨low,high⟩,List.range'_succ (s := i),List.map_cons]
    have := even_pieces some_ count (i+1)
    rw [show i+1+1+count = i+1+(count+1) by omega] at this
    rw [this,show n*(i+1)-n*i = n by rw [Nat.mul_add]; omega]

theorem compact_size {s : Section} (is : isUnwind s = true) (plain : s.flags%256 = 0) : recordSize s = some 32 := by
  simp only [isUnwind,Bool.and_eq_true,beq_iff_eq] at is
  unfold recordSize
  rw [plain]
  simp [is.1,is.2]

/-- **Each compact record is an atom of its own.** -/
theorem compact_atoms {f : ObjectFile} {index : Nat} {s : Section} {rows : Array Nat} {atoms : Array Atom} (run : divide f index s rows = .ok atoms)
    (wide : ∀ x ∈ s.fixups, 0 < x.kind.width) (is : isUnwind s = true) (plain : s.flags%256 = 0) : s.size%32 = 0 ∧
      (∀ a ∈ atoms, a.size ≠ 0 → ∃ k, k < s.size/32 ∧ a.start = 32*k ∧ a.size = 32) ∧
      (∀ k, k < s.size/32 → ∃ a ∈ atoms, a.start = 32*k ∧ a.size = 32) := by
  obtain ⟨cuts,cut,parts,-⟩ := divided run wide
  have record : recordCuts s = if s.size%32 = 0 then .ok (some ((List.range (s.size/32)).map (32*·))) else .error s!"size {s.size} is not a multiple of {32}" := by
    unfold recordCuts
    have zero : zeroFilled s.flags = false := by simp [zeroFilled,plain]
    simp only [zero,plain,compact_size is plain]
    by_cases e : s.size%32 = 0 <;> simp [require,e] <;> rfl
  unfold cutsOf at cut
  rw [record] at cut
  split at cut
  case isFalse => cases cut
  next even =>
  cases cut
  refine ⟨even,?_⟩
  obtain ⟨n,size⟩ : ∃ n, s.size = 32*n := ⟨s.size/32,by omega⟩
  have div : s.size/32 = n := by omega
  rw [div] at parts ⊢
  have mem : ∀ p, p ∈ pieces s.size 0 ((List.range n).map (32*·)) ↔ (n = 0 ∧ p = (0,0)) ∨ ∃ k, k < n ∧ p = (32*k,32) := by
    intro p
    cases n with
    | zero => simp [size,pieces]
    | succ n =>
      rw [List.range_eq_range',List.range'_succ,List.map_cons,pieces,ite_eq_right (by omega)]
      have := even_pieces (n := 32) (by decide) n 0
      rw [show 32*(0+1+n) = s.size by omega] at this
      simp only [Nat.mul_zero,Nat.zero_add] at this ⊢
      rw [this]
      simp only [List.mem_map,List.mem_range'_1]
      constructor
      · rintro ⟨k,h,rfl⟩; exact .inr ⟨k,by omega,rfl⟩
      · rintro (h | ⟨k,h,rfl⟩)
        · omega
        · exact ⟨k,by omega,rfl⟩
  constructor
  · intro a m some_
    have : (a.start,a.size) ∈ pieces s.size 0 ((List.range n).map (32*·)) := by rw [← parts]; exact List.mem_map.mpr ⟨a,by simpa using m,rfl⟩
    rcases (mem _).mp this with ⟨_,e⟩ | ⟨k,h,e⟩
    · simp only [Prod.mk.injEq] at e; exact absurd e.2 some_
    · simp only [Prod.mk.injEq] at e; exact ⟨k,h,e⟩
  · intro k h
    have := (mem (32*k,32)).mpr (.inr ⟨k,h,rfl⟩)
    rw [← parts] at this
    obtain ⟨a,m,e⟩ := List.mem_map.mp this
    simp only [Prod.mk.injEq] at e
    exact ⟨a,by simpa using m,e⟩

end Read
/-- The fixup of a section at an offset. -/
def Section.at (s : Section) (i : Nat) : Option Fixup := s.fixups.find? (·.offset == i)

theorem find_shifted {a : Atom} {s : Section} (fixups : a.fixups.toList = (s.fixups.toList.filter (Fixup.within (a.start,a.size))).map fun x => { x with offset := x.offset-a.start })
    {j : Nat} (h : j < a.size) : a.fixups.find? (·.offset == j) = (s.at (a.start+j)).map fun x => { x with offset := j } := by
  unfold Section.at
  rw [← Array.find?_toList,← Array.find?_toList,fixups]
  generalize s.fixups.toList = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons,List.find?_cons]
    by_cases w : Fixup.within (a.start,a.size) x = true
    · rw [ite_eq_left w,List.map_cons,List.find?_cons]
      simp only [Fixup.within,Bool.and_eq_true,decide_eq_true_eq] at w
      by_cases e : x.offset = a.start+j
      · have e' : x.offset-a.start = j := by omega
        have t : (x.offset == a.start+j) = true := by simpa using e
        have t' : (x.offset-a.start == j) = true := by simpa using e'
        simp only [t,Option.map_some,e',beq_self_eq_true]
      · have t : (x.offset == a.start+j) = false := by simpa using e
        have t' : (x.offset-a.start == j) = false := by simp; omega
        simp only [t,t']; exact ih
    · rw [ite_eq_right w]
      have t : (x.offset == a.start+j) = false := by
        simp only [beq_eq_false_iff_ne]; intro e
        exact w (by simp only [Fixup.within,Bool.and_eq_true,decide_eq_true_eq]; omega)
      simp only [t]; exact ih

/-- The pointer at `i` of a section of `f` holds address `v`, in section `k`. -/
def Section.Points (f : ObjectFile) (s : Section) (i k v : Nat) : Prop := ∃ y w, s.at i = some y ∧ y.kind.code = 0 ∧ y.kind.minus = none ∧ field s.data i 8 = .ok w ∧
  ((y.target = .section_ k ∧ v = ((w : Int)+y.addend).toNat) ∨ ∃ j, y.target = .symbol j ∧ (f.symbols[j]!).location = .inside k ∧ v = ((w : Int)+y.addend+(f.symbols[j]!).value).toNat)

/-- **What a compact record says**, which starts at `c` in section `s` of a file. -/
structure Pieces.Says (x : Pieces) (r : Resolved) (file : Nat) (f : ObjectFile) (s : Section) (c : Nat) (g : Function) : Prop where
  own : g.file = file
  function : ∃ k v, s.Points f c k v ∧ x.locate r file k v = some g.place
  length : field s.data (c+8) 4 = .ok g.length
  encoding : ∃ e, field s.data (c+12) 4 = .ok e ∧ g.encoding = e%2^28
  person : match s.at (c+16) with
    | none => g.personality = none
    | some y => y.addend = 0 ∧ field s.data (c+16) 8 = .ok 0 ∧ ∃ j, y.target = .symbol j ∧ g.personality = some (r.referent file j)
  table : match s.at (c+24) with
    | none => g.lsda = none
    | some _ => ∃ k v p, s.Points f (c+24) k v ∧ x.locate r file k v = some p ∧ g.lsda = some p
  plain : g.frame = none

theorem placed {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {s : Section} {c j : Nat} {y : Fixup} (found : s.at (c+j) = some y) {o : Option (Nat × Nat)}
    (run : (do
      require (y.kind.code == 0 && y.kind.minus.isNone) "an unwind record has a relocation that is not a pointer"
      let value := ((← field s.data (c+j) 8) : Int)+y.addend
      match y.target with
      | .section_ k => return x.locate r file k value.toNat
      | .symbol i => match f.symbols[i]!.location with
        | .inside k => return x.locate r file k (value+f.symbols[i]!.value).toNat
        | _ => throw "an unwind record is about a symbol of another file") = Except.ok (ε := String) o) : ∃ k v, s.Points f (c+j) k v ∧ x.locate r file k v = o := by
  obtain ⟨_,test,run⟩ := bind_ok.mp run
  have test := require_ok.mp test
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at test
  obtain ⟨w,read,run⟩ := bind_ok.mp run
  split at run
  · next k to => cases run; exact ⟨k,_,⟨y,w,found,test.1,test.2,read,.inl ⟨to,rfl⟩⟩,rfl⟩
  · next i to =>
    split at run
    · next k inside => cases run; exact ⟨k,_,⟨y,w,found,test.1,test.2,read,.inr ⟨i,to,inside,rfl⟩⟩,rfl⟩
    · cases run

theorem Pieces.says {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {s : Section} {a : Atom} {g : Function} (size : a.size = 32)
    (fixups : a.fixups.toList = (s.fixups.toList.filter (Fixup.within (a.start,a.size))).map fun x => { x with offset := x.offset-a.start })
    (run : x.readFunction r file f a s.data = .ok (some g)) : x.Says r file f s a.start g := by
  unfold Pieces.readFunction at run
  simp only [find_shifted fixups (show 0 < a.size by omega),find_shifted fixups (show 16 < a.size by omega),find_shifted fixups (show 24 < a.size by omega)] at run
  cases f0 : s.at (a.start+0) with
  | none => rw [f0] at run; cases run
  | some y0 =>
  rw [f0] at run
  obtain ⟨p,place0,run⟩ := bind_ok.mp run
  obtain ⟨k0,v0,points0,locate0⟩ := placed f0 place0
  cases p with
  | none => cases run
  | some p =>
  obtain ⟨piece,offset⟩ := p
  obtain ⟨e,encoding,run⟩ := bind_ok.mp run
  -- Both ways to have a personality function lead on to the exception table.
  have rest : ∀ person : Option Referent, (do
      let lsda ← match (s.at (a.start+24)).map fun x => { x with offset := 24 } with
        | none => pure none
        | some q => do
          let some p ← (do
            require (q.kind.code == 0 && q.kind.minus.isNone) "an unwind record has a relocation that is not a pointer"
            let value := ((← field s.data (a.start+q.offset) 8) : Int)+q.addend
            match q.target with
            | .section_ k => return x.locate r file k value.toNat
            | .symbol i => match f.symbols[i]!.location with
              | .inside k => return x.locate r file k (value+f.symbols[i]!.value).toNat
              | _ => throw "an unwind record is about a symbol of another file") | throw "an exception table is not in the output"
          pure (some p)
      return some ({ file, piece, offset, length := ← field s.data (a.start+8) 4, encoding := e%2^28, personality := person, lsda, frame := none } : Function)) = Except.ok (ε := String) (some g) →
      g.file = file ∧ g.personality = person ∧ g.place = (piece,offset) ∧ g.encoding = e%2^28 ∧ g.frame = none ∧ field s.data (a.start+8) 4 = .ok g.length ∧
        match s.at (a.start+24) with
        | none => g.lsda = none
        | some _ => ∃ k v p, s.Points f (a.start+24) k v ∧ x.locate r file k v = some p ∧ g.lsda = some p := by
    intro person run
    cases f3 : s.at (a.start+24) with
    | none =>
      rw [f3] at run
      obtain ⟨_,z,run⟩ := bind_ok.mp run
      cases z
      obtain ⟨n,length,run⟩ := bind_ok.mp run
      cases run
      exact ⟨rfl,rfl,rfl,rfl,rfl,length,rfl⟩
    | some y3 =>
      rw [f3] at run
      obtain ⟨p,place3,run⟩ := bind_ok.mp run
      obtain ⟨k,v,points,locate⟩ := placed f3 place3
      cases p with
      | none => obtain ⟨_,z,_⟩ := bind_ok.mp run; cases z
      | some p =>
        obtain ⟨_,z,run⟩ := bind_ok.mp run
        cases z
        obtain ⟨n,length,run⟩ := bind_ok.mp run
        cases run
        exact ⟨rfl,rfl,rfl,rfl,rfl,length,k,v,p,points,locate,rfl⟩
  cases f2 : s.at (a.start+16) with
  | none =>
    rw [f2] at run
    obtain ⟨w,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨own,person,at_,code,plain,length,table⟩ := rest none run
    exact ⟨own,⟨k0,v0,points0,by rw [locate0,at_]⟩,length,⟨e,encoding,code⟩,by rw [f2]; exact person,table,plain⟩
  | some y2 =>
    rw [f2] at run
    simp only [Option.map_some] at run
    split at run
    · next i to =>
      obtain ⟨w,read,run⟩ := bind_ok.mp run
      obtain ⟨_,test,run⟩ := bind_ok.mp run
      have test := require_ok.mp test
      simp only [Bool.and_eq_true,beq_iff_eq] at test
      obtain ⟨own,person,at_,code,plain,length,table⟩ := rest _ run
      exact ⟨own,⟨k0,v0,points0,by rw [locate0,at_]⟩,length,⟨e,encoding,code⟩,by rw [f2]; exact ⟨test.1,by rw [read,test.2],i,to,person⟩,table,plain⟩
    · cases run

/-- A pointer leads to one place. -/
theorem Section.Points.same {f : ObjectFile} {s : Section} {i k v k' v' : Nat} (a : s.Points f i k v) (b : s.Points f i k' v') : k = k' ∧ v = v' := by
  obtain ⟨y,w,hy,_,_,read,to⟩ := a
  obtain ⟨y',w',hy',_,_,read',to'⟩ := b
  rw [hy] at hy'; cases hy'
  rw [read] at read'; cases read'
  rcases to with ⟨to,rfl⟩ | ⟨j,to,inside,rfl⟩ <;> rcases to' with ⟨to',rfl⟩ | ⟨j',to',inside',rfl⟩ <;> rw [to] at to' <;> cases to'
  · exact ⟨rfl,rfl⟩
  · rw [inside] at inside'; cases inside'; exact ⟨rfl,rfl⟩

/-- A record says one thing. -/
theorem Pieces.Says.same {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {s : Section} {c : Nat} {g g' : Function} (a : x.Says r file f s c g) (b : x.Says r file f s c g') : g = g' := by
  have place : g.place = g'.place := by
    obtain ⟨k,v,p,l⟩ := a.function
    obtain ⟨k',v',p',l'⟩ := b.function
    obtain ⟨rfl,rfl⟩ := p.same p'
    exact Option.some.inj (l.symm.trans l')
  have length := Except.ok.inj (a.length.symm.trans b.length)
  have encoding : g.encoding = g'.encoding := by
    obtain ⟨e,h,is⟩ := a.encoding
    obtain ⟨e',h',is'⟩ := b.encoding
    rw [h] at h'; cases h'; rw [is,is']
  have person : g.personality = g'.personality := by
    have p := a.person; have q := b.person
    split at p
    · next none_ => rw [none_] at q; rw [p,q]
    · next y some_ =>
      rw [some_] at q
      obtain ⟨_,_,j,to,is⟩ := p
      obtain ⟨_,_,j',to',is'⟩ := q
      rw [to] at to'; cases to'; rw [is,is']
  have table : g.lsda = g'.lsda := by
    have p := a.table; have q := b.table
    split at p
    · next none_ => rw [none_] at q; rw [p,q]
    · next some_ =>
      rw [some_] at q
      obtain ⟨k,v,p,to,l,is⟩ := p
      obtain ⟨k',v',p',to',l',is'⟩ := q
      obtain ⟨rfl,rfl⟩ := to.same to'
      rw [is,is',← l,← l']
  cases g; cases g'
  simp only [Function.place,Prod.mk.injEq] at place
  simp only [Function.mk.injEq]
  exact ⟨a.own.trans b.own.symm,place.1,place.2,length,encoding,person,table,a.plain.trans b.plain.symm⟩

#print axioms Pieces.says
#print axioms Read.divided
#print axioms Read.compact_atoms
end MachoLink
