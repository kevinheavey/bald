import SystemLinkAudit
import DynWriter

/-! The claim's reader finds the versions in the bytes that `Writer.needs` and `Writer.defs` describe. `aeneas/VersionTables.lean` proves that
Bald's Rust writes these bytes. -/
namespace SystemLink.VersionBytes
open Relr Relr.Mapping Relr.Dynamic Relr.Dynamic.Writer CoreLink

/-- The file has these bytes from `off` on. -/
def Has (b : ByteArray) (off : Nat) (data : List Nat) : Prop := ∀ i v, data[i]? = some v → Elf.bytes b (off+i) = v

theorem Has.part {b : ByteArray} {off : Nat} {x y z : List Nat} (h : Has b off (x ++ y ++ z)) : Has b (off+x.length) y := by
  intro i v is
  have lt := (List.getElem?_eq_some_iff.mp is).1
  rw [Nat.add_assoc]
  refine h _ v ?_
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left lt]
  exact is

theorem octets_length (w x : Nat) : (octets w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [octets,ih]

theorem Has.value {b : ByteArray} {off n x : Nat} (h : Has b off (octets n x)) (small : x < 256^n) : Elf.number b off n = x := by
  have long := octets_length n x
  have size : (Store.read (Elf.bytes b) off n).length = n := by simp [Store.read]
  have : Store.read (Elf.bytes b) off n = octets n x := by
    apply List.ext_getElem (by omega)
    intro i lt lt'
    rw [← h i _ (List.getElem?_eq_getElem lt')]
    simp [Store.read]
  rw [Elf.number,this,octetsValue _ _ small]

/-- A field after others whose length is known. -/
theorem Has.field {b : ByteArray} {off k n x : Nat} {data pre post : List Nat} (h : Has b off data) (is : data = pre ++ octets n x ++ post) (at_ : pre.length = k)
    (small : x < 256^n) : Elf.number b (off+k) n = x := by
  rw [is] at h
  rw [← at_]
  exact h.part.value small

/-- A loop over numbers, from what each state is. -/
theorem counted {β : Type} {f : Nat → β → Result (ForInStep β)} (st : Nat → β) : ∀ n s, (∀ j < n, f (s+j) (st (s+j)) = .ok (.yield (st (s+j+1)))) →
    forIn (List.range' s n) (st s) f = .ok (st (s+n))
  | 0, _, _ => rfl
  | n+1, s, turn => by
    rw [List.range'_succ,List.forIn_cons,show f s (st s) = _ from turn 0 (by omega)]
    change forIn (List.range' (s+1) n) (st (s+1)) f = _
    rw [counted st n (s+1) fun j lt => by have := turn (j+1) (by omega); rwa [show s+(j+1) = s+1+j by omega] at this,show s+1+n = s+(n+1) by omega]

private theorem ok_bind {α β : Type} (x : α) (f : α → Result β) : ((.ok x : Result α) >>= f) = f x := rfl

/-! # Needed versions -/

def auxBytes (a : Aux) (last : Bool) : List Nat :=
  octets 4 a.hash ++ octets 2 a.flags ++ octets 2 a.index ++ octets 4 a.name ++ octets 4 (if last then 0 else 16)

theorem auxBytes_length (a : Aux) (last : Bool) : (auxBytes a last).length = 16 := by simp [auxBytes,octets_length]

theorem requirements_at : ∀ {l : List Aux} {j : Nat} {a : Aux}, l[j]? = some a →
    ∃ pre post, requirements l = pre ++ auxBytes a (j+1 == l.length) ++ post ∧ pre.length = 16*j
  | x :: l, 0, a, is => by
    obtain rfl : x = a := by simpa using is
    refine ⟨[],requirements l,?_,rfl⟩
    cases l <;> simp [requirements,auxBytes]
  | x :: l, j+1, a, is => by
    obtain ⟨pre,post,eq,long⟩ := requirements_at (l := l) (j := j) (a := a) (by simpa using is)
    refine ⟨auxBytes x l.isEmpty ++ pre,post,?_,by simp [auxBytes_length,long]; omega⟩
    simp only [requirements,eq,List.length_cons]
    simp [auxBytes]

theorem requirements_length : ∀ l : List Aux, (requirements l).length = 16*l.length
  | [] => rfl
  | a :: l => by simp [requirements,octets_length,requirements_length l]; omega

def headBytes (v : VerNeed) (last : Bool) : List Nat :=
  octets 2 1 ++ octets 2 v.auxes.length ++ octets 4 v.file ++ octets 4 16 ++ octets 4 (if last then 0 else 16 + (requirements v.auxes).length)

theorem headBytes_length (v : VerNeed) (last : Bool) : (headBytes v last).length = 16 := by simp [headBytes,octets_length]

/-- So many bytes the records take. -/
def room (l : List VerNeed) : Nat := (l.map fun v => 16+16*v.auxes.length).sum

theorem needs_length : ∀ l : List VerNeed, (Writer.needs l).length = room l
  | [] => rfl
  | v :: l => by simp [Writer.needs,octets_length,requirements_length,needs_length l,room]; omega

theorem needs_at : ∀ {l : List VerNeed} {j : Nat} {v : VerNeed}, l[j]? = some v →
    ∃ pre post, Writer.needs l = pre ++ (headBytes v (j+1 == l.length) ++ requirements v.auxes) ++ post ∧ pre.length = room (l.take j)
  | x :: l, 0, v, is => by
    obtain rfl : x = v := by simpa using is
    refine ⟨[],Writer.needs l,?_,rfl⟩
    cases l <;> simp [Writer.needs,headBytes]
  | x :: l, j+1, v, is => by
    obtain ⟨pre,post,eq,long⟩ := needs_at (l := l) (j := j) (v := v) (by simpa using is)
    refine ⟨headBytes x l.isEmpty ++ requirements x.auxes ++ pre,post,?_,by simp [headBytes_length,requirements_length,long,room]; omega⟩
    simp only [Writer.needs,eq,List.length_cons]
    simp [headBytes]

theorem take_room {l : List VerNeed} {j : Nat} {v : VerNeed} (is : l[j]? = some v) : room (l.take (j+1)) = room (l.take j) + (16+16*v.auxes.length) := by
  rw [List.take_add_one,is]; simp [room]

theorem room_le (l : List VerNeed) (j : Nat) : room (l.take j) ≤ room l := by
  have : room l = room (l.take j) + room (l.drop j) := by
    unfold room
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  omega

variable (b : ByteArray) (strings : Nat)

/-- What the records say. The hashes have to be right, and all numbers fit their fields. -/
structure Good (v : VerNeed) : Prop where
  count : v.auxes.length < 2^16
  file : v.file < 2^32
  each : ∀ a ∈ v.auxes, a.hash = HashIndex.sysvHash (View.text b (strings+a.name)) ∧ a.hash < 2^32 ∧ a.flags < 2^16 ∧ a.index < 2^16 ∧ a.name < 2^32

def entries (v : VerNeed) (l : List Aux) : List (Nat × List Nat × List Nat) :=
  l.map fun a => (a.index,View.text b (strings+v.file),View.text b (strings+a.name))

/-- Indexes of the versions that the loader only warns about. -/
def warned (l : List Aux) : List Nat := (l.filter fun a => a.flags / 2 % 2 == 1).map (·.index)

/-- The reader gets every version of the table, with the names of its library and its own. -/
theorem needs_read {ss : List Mapping.Segment} {first off : Nat} {l : List VerNeed} (layout : layoutOk ss b.size = true)
    (mapped : mapRange ss b.size first (Writer.needs l).length = some off) (has : Has b off (Writer.needs l)) (good : ∀ v ∈ l, Good b strings v) :
    View.needs Elf.number b ss strings first l.length =
      .ok ((l.flatMap fun v => entries b strings v v.auxes).reverse,(l.flatMap fun v => warned v.auxes).reverse) := by
  have sum := needs_length l
  -- What the reader has when it comes to a library.
  let st : Nat → List (Nat × List Nat × List Nat) × List Nat × Nat := fun j =>
    (((l.take j).flatMap fun v => entries b strings v v.auxes).reverse,((l.take j).flatMap fun v => warned v.auxes).reverse,
      first + room (l.take (if j < l.length then j else l.length-1)))
  unfold View.needs
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  have start : (([],[],first) : List (Nat × List Nat × List Nat) × List Nat × Nat) = st 0 := by
    dsimp only [st]
    cases l <;> simp [room]
  rw [start,counted st l.length 0 ?_]
  · simp [st,pure,Except.pure,bind,Except.bind]
  intro j lt
  rw [Nat.zero_add]
  have is := List.getElem?_eq_getElem lt
  obtain ⟨pre,post,eq,long⟩ := needs_at is
  generalize v_ : l[j] = v at is eq
  have ok := good v (List.mem_of_getElem? is)
  have rl := requirements_length v.auxes
  have rc := ok.count
  have next := take_room is
  have most := room_le l (j+1)
  have here : Has b (off+room (l.take j)) (headBytes v (j+1 == l.length) ++ requirements v.auxes) := by rw [eq] at has; rw [← long]; exact has.part
  generalize base_ : off+room (l.take j) = n at here
  have head : Has b n (headBytes v (j+1 == l.length)) := (Has.part (x := []) (by simpa using here))
  have rest : Has b (n+16) (requirements v.auxes) := by
    have := Has.part (x := headBytes v (j+1 == l.length)) (z := []) (by simpa using here)
    rwa [headBytes_length] at this
  have found : mapRange ss b.size (st j).2.2 16 = some n := by
    dsimp only [st]
    rw [ite_eq_left lt,← base_]
    exact mapRange_subrange layout mapped _ 16 (by omega) (by omega)
  have f0 : Elf.number b n 2 = 1 := head.field (k := 0) (pre := []) (by simp [headBytes]; rfl) rfl (by decide)
  have f2 : Elf.number b (n+2) 2 = v.auxes.length := head.field (pre := octets 2 1) (by simp only [headBytes,List.append_assoc]; rfl) (by simp [octets_length]) (by omega)
  have f4 : Elf.number b (n+4) 4 = v.file := head.field (pre := octets 2 1 ++ octets 2 v.auxes.length) (by simp only [headBytes,List.append_assoc]; rfl)
    (by simp [octets_length]) (by have := ok.file; omega)
  have f8 : Elf.number b (n+8) 4 = 16 := head.field (pre := octets 2 1 ++ octets 2 v.auxes.length ++ octets 4 v.file) (by simp only [headBytes,List.append_assoc]; rfl)
    (by simp [octets_length]) (by decide)
  have f12 : Elf.number b (n+12) 4 = if (j+1 == l.length) = true then 0 else 16+16*v.auxes.length := by
    rw [← rl]
    refine head.field (pre := octets 2 1 ++ octets 2 v.auxes.length ++ octets 4 v.file ++ octets 4 16) (post := []) (by simp [headBytes]) (by simp [octets_length]) ?_
    split <;> omega
  simp only [found,ok_bind,f0,f2,f4,f8,f12]
  -- What it has when it comes to a version of this library.
  let at_ : Nat → List (Nat × List Nat × List Nat) × List Nat × Nat := fun k =>
    ((entries b strings v (v.auxes.take k)).reverse ++ (st j).1,(warned (v.auxes.take k)).reverse ++ (st j).2.1,
      (st j).2.2+16+16*(if k < v.auxes.length then k else v.auxes.length-1))
  have begin_ : ((st j).1,(st j).2.1,(st j).2.2+16) = at_ 0 := by
    dsimp only [at_]
    cases v.auxes <;> simp [entries,warned]
  have good_ : (1 == 1 && (j+1 == l.length || (if (j+1 == l.length) = true then 0 else 16+16*v.auxes.length) != 0)) = true := by
    cases j+1 == l.length <;> simp
  rw [good_,begin_,counted at_ v.auxes.length 0 ?_]
  · simp only [CoreLink.require,ite_true,bind,Except.bind,pure,Except.pure,Nat.zero_add]
    congr 2
    dsimp only [st,at_]
    have more : l.take (j+1) = l.take j ++ [v] := by rw [List.take_add_one,is]; rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [more]
    · simp [more]
    · dsimp only
      rw [ite_eq_left lt]
      by_cases last : j+1 = l.length
      · simp [last,show l.length-1 = j by omega]
      · rw [ite_eq_right (by simpa using last),ite_eq_left (by omega),next]; omega
  intro k lt'
  rw [Nat.zero_add]
  have is' := List.getElem?_eq_getElem lt'
  generalize a_ : v.auxes[k] = a at is'
  obtain ⟨pre',post',eq',long'⟩ := requirements_at is'
  obtain ⟨hash,s0,s4,s6,s8⟩ := ok.each a (List.mem_of_getElem? is')
  have here' : Has b (n+16+16*k) (auxBytes a (k+1 == v.auxes.length)) := by rw [eq'] at rest; rw [← long']; exact rest.part
  have found' : mapRange ss b.size (at_ k).2.2 16 = some (n+16+16*k) := by
    dsimp only [at_,st]
    rw [ite_eq_left lt',ite_eq_left lt,← base_]
    have := mapRange_subrange layout mapped (room (l.take j)+16+16*k) 16 (by omega) (by omega)
    simpa only [Nat.add_assoc] using this
  have g0 : Elf.number b (n+16+16*k) 4 = a.hash := here'.field (k := 0) (pre := []) (by simp [auxBytes]; rfl) rfl (by omega)
  have g4 : Elf.number b (n+16+16*k+4) 2 = a.flags := here'.field (pre := octets 4 a.hash) (by simp only [auxBytes,List.append_assoc]; rfl) (by simp [octets_length]) (by omega)
  have g6 : Elf.number b (n+16+16*k+6) 2 = a.index := here'.field (pre := octets 4 a.hash ++ octets 2 a.flags) (by simp only [auxBytes,List.append_assoc]; rfl)
    (by simp [octets_length]) (by omega)
  have g8 : Elf.number b (n+16+16*k+8) 4 = a.name := here'.field (pre := octets 4 a.hash ++ octets 2 a.flags ++ octets 2 a.index)
    (by simp only [auxBytes,List.append_assoc]; rfl) (by simp [octets_length]) (by omega)
  have g12 : Elf.number b (n+16+16*k+12) 4 = if (k+1 == v.auxes.length) = true then 0 else 16 :=
    here'.field (pre := octets 4 a.hash ++ octets 2 a.flags ++ octets 2 a.index ++ octets 4 a.name) (post := []) (by simp [auxBytes]) (by simp [octets_length]) (by split <;> decide)
  have right : (a.hash == HashIndex.sysvHash (View.text b (strings+a.name))) = true := by simpa using hash
  have more : v.auxes.take (k+1) = v.auxes.take k ++ [a] := by rw [List.take_add_one,is']; rfl
  have link : (at_ k).2.2+(if (k+1 == v.auxes.length) = true then 0 else 16) = (at_ (k+1)).2.2 := by
    dsimp only [at_]
    rw [ite_eq_left lt']
    by_cases last : k+1 = v.auxes.length
    · simp [last,show v.auxes.length-1 = k by omega]
    · rw [ite_eq_right (by simpa using last),ite_eq_left (by omega)]; omega
  simp only [found',g0,g4,g6,g8,g12,right,CoreLink.require,ite_true,bind,Except.bind,pure,Except.pure,link]
  have e1 : (entries b strings v (v.auxes.take (k+1))).reverse =
      (a.index,View.text b (strings+v.file),View.text b (strings+a.name)) :: (entries b strings v (v.auxes.take k)).reverse := by
    rw [more]; simp only [entries,List.map_append,List.reverse_append]; rfl
  have e2 : (warned (v.auxes.take (k+1))).reverse = if (a.flags/2%2 == 1) = true then a.index :: (warned (v.auxes.take k)).reverse else (warned (v.auxes.take k)).reverse := by
    rw [more]
    simp only [warned,List.filter_append,List.map_append,List.reverse_append]
    split <;> rename_i w <;> simp [w]
  have whole : at_ (k+1) = ((a.index,View.text b (strings+v.file),View.text b (strings+a.name)) :: (at_ k).1,
      (if (a.flags/2%2 == 1) = true then a.index :: (at_ k).2.1 else (at_ k).2.1),(at_ (k+1)).2.2) := by
    dsimp only [at_]
    rw [e1,e2]
    split <;> rfl
  rw [whole]
  split <;> rfl

/-! # Defined versions -/

def recordBytes (v : VerDef) (last : Bool) : List Nat :=
  octets 2 1 ++ octets 2 v.flags ++ octets 2 v.ndx ++ octets 2 (v.parents.length+1) ++ octets 4 v.hash ++ octets 4 20 ++
    octets 4 (if last then 0 else 20 + (Writer.names (v.name :: v.parents)).length)

theorem recordBytes_length (v : VerDef) (last : Bool) : (recordBytes v last).length = 20 := by simp [recordBytes,octets_length]

theorem names_length : ∀ l : List Nat, (Writer.names l).length = 8*l.length
  | [] => rfl
  | a :: l => by simp [Writer.names,octets_length,names_length l]; omega

/-- So many bytes the records take. -/
def space (l : List VerDef) : Nat := (l.map fun v => 28+8*v.parents.length).sum

theorem defs_length : ∀ l : List VerDef, (Writer.defs l).length = space l
  | [] => rfl
  | v :: l => by simp [Writer.defs,octets_length,names_length,defs_length l,space]; omega

theorem defs_at : ∀ {l : List VerDef} {j : Nat} {v : VerDef}, l[j]? = some v →
    ∃ pre post, Writer.defs l = pre ++ (recordBytes v (j+1 == l.length) ++ Writer.names (v.name :: v.parents)) ++ post ∧ pre.length = space (l.take j)
  | x :: l, 0, v, is => by
    obtain rfl : x = v := by simpa using is
    refine ⟨[],Writer.defs l,?_,rfl⟩
    cases l <;> simp [Writer.defs,recordBytes]
  | x :: l, j+1, v, is => by
    obtain ⟨pre,post,eq,long⟩ := defs_at (l := l) (j := j) (v := v) (by simpa using is)
    refine ⟨recordBytes x l.isEmpty ++ Writer.names (x.name :: x.parents) ++ pre,post,?_,by simp [recordBytes_length,names_length,long,space]; omega⟩
    simp only [Writer.defs,eq,List.length_cons]
    simp [recordBytes]

theorem take_space {l : List VerDef} {j : Nat} {v : VerDef} (is : l[j]? = some v) : space (l.take (j+1)) = space (l.take j) + (28+8*v.parents.length) := by
  rw [List.take_add_one,is]; simp [space]

theorem space_le (l : List VerDef) (j : Nat) : space (l.take j) ≤ space l := by
  have : space l = space (l.take j) + space (l.drop j) := by
    unfold space
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  omega

/-- What the records say. They have the numbers from 1 on, and only the first one names the file. -/
structure Numbered (j : Nat) (v : VerDef) : Prop where
  index : v.ndx = j+1
  base : v.flags % 2 = 1 ↔ j = 0
  hash : v.hash = HashIndex.sysvHash (View.text b (strings+v.name))
  small : v.ndx < 2^16 ∧ v.flags < 2^16 ∧ v.hash < 2^32 ∧ v.name < 2^32 ∧ v.parents.length+1 < 2^16

/-- The versions of the file, without the record that names the file itself. -/
def owned (l : List VerDef) : List (Nat × List Nat) := (l.drop 1).map fun v => (v.ndx,View.text b (strings+v.name))

/-- The reader gets every version that the file defines, with its number and name. -/
theorem defs_read {ss : List Mapping.Segment} {first off : Nat} {l : List VerDef} (layout : layoutOk ss b.size = true)
    (mapped : mapRange ss b.size first (Writer.defs l).length = some off) (has : Has b off (Writer.defs l)) (good : ∀ j v, l[j]? = some v → Numbered b strings j v) :
    View.defs Elf.number b ss strings first l.length = .ok (owned b strings l).reverse := by
  have sum := defs_length l
  -- What the reader has when it comes to a definition.
  let st : Nat → List (Nat × List Nat) × Nat := fun j => ((owned b strings (l.take j)).reverse,first + space (l.take (if j < l.length then j else l.length-1)))
  unfold View.defs
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  have start : (([],first) : List (Nat × List Nat) × Nat) = st 0 := by
    dsimp only [st]
    cases l <;> simp [space,owned]
  rw [start,counted st l.length 0 ?_]
  · simp [st,pure,Except.pure,bind,Except.bind]
  intro j lt
  rw [Nat.zero_add]
  have is := List.getElem?_eq_getElem lt
  obtain ⟨pre,post,eq,long⟩ := defs_at is
  generalize v_ : l[j] = v at is eq
  obtain ⟨index,base,hash,s4,s2,s8,sn,s6⟩ := good j v is
  have rl := names_length (v.name :: v.parents)
  rw [List.length_cons] at rl
  have next := take_space is
  have most := space_le l (j+1)
  have here : Has b (off+space (l.take j)) (recordBytes v (j+1 == l.length) ++ Writer.names (v.name :: v.parents)) := by rw [eq] at has; rw [← long]; exact has.part
  generalize base_ : off+space (l.take j) = n at here
  have head : Has b n (recordBytes v (j+1 == l.length)) := (Has.part (x := []) (by simpa using here))
  have found : mapRange ss b.size (st j).2 28 = some n := by
    dsimp only [st]
    rw [ite_eq_left lt,← base_]
    exact mapRange_subrange layout mapped _ 28 (by omega) (by omega)
  have f0 : Elf.number b n 2 = 1 := head.field (k := 0) (pre := []) (by simp [recordBytes]; rfl) rfl (by decide)
  have f2 : Elf.number b (n+2) 2 = v.flags := head.field (pre := octets 2 1) (by simp only [recordBytes,List.append_assoc]; rfl) (by simp [octets_length]) (by omega)
  have f4 : Elf.number b (n+4) 2 = j+1 := by
    rw [← index]
    exact head.field (pre := octets 2 1 ++ octets 2 v.flags) (by simp only [recordBytes,List.append_assoc]; rfl) (by simp [octets_length]) (by omega)
  have f8 : Elf.number b (n+8) 4 = v.hash := head.field (pre := octets 2 1 ++ octets 2 v.flags ++ octets 2 v.ndx ++ octets 2 (v.parents.length+1))
    (by simp only [recordBytes,List.append_assoc]; rfl) (by simp [octets_length]) (by omega)
  have f12 : Elf.number b (n+12) 4 = 20 := head.field (pre := octets 2 1 ++ octets 2 v.flags ++ octets 2 v.ndx ++ octets 2 (v.parents.length+1) ++ octets 4 v.hash)
    (by simp only [recordBytes,List.append_assoc]; rfl) (by simp [octets_length]) (by decide)
  have f16 : Elf.number b (n+16) 4 = if (j+1 == l.length) = true then 0 else 28+8*v.parents.length := by
    rw [show 28+8*v.parents.length = 20+(Writer.names (v.name :: v.parents)).length by omega]
    refine head.field (pre := octets 2 1 ++ octets 2 v.flags ++ octets 2 v.ndx ++ octets 2 (v.parents.length+1) ++ octets 4 v.hash ++ octets 4 20) (post := [])
      (by simp [recordBytes]) (by simp [octets_length]) ?_
    split <;> omega
  have f20 : Elf.number b (n+20) 4 = v.name := here.field (pre := recordBytes v (j+1 == l.length)) (by simp only [Writer.names,List.append_assoc]; rfl)
    (recordBytes_length ..) (by omega)
  have flag : ((v.flags % 2 == 1) == (j == 0)) = true := by
    rw [beq_iff_eq,Bool.eq_iff_iff]; simpa using base
  have right : (v.hash == HashIndex.sysvHash (View.text b (strings+v.name))) = true := by simpa using hash
  have link : (st j).2+(if (j+1 == l.length) = true then 0 else 28+8*v.parents.length) = (st (j+1)).2 := by
    dsimp only [st]
    rw [ite_eq_left lt]
    by_cases last : j+1 = l.length
    · simp [last,show l.length-1 = j by omega]
    · rw [ite_eq_right (by simpa using last),ite_eq_left (by omega),next]; omega
  have more : l.take (j+1) = l.take j ++ [v] := by rw [List.take_add_one,is]; rfl
  have own : (owned b strings (l.take (j+1))).reverse = if (j != 0) = true then (j+1,View.text b (strings+v.name)) :: (owned b strings (l.take j)).reverse
      else (owned b strings (l.take j)).reverse := by
    rw [more,← index]
    cases j with
    | zero => simp [owned]
    | succ j =>
      have : 1 ≤ (l.take (j+1)).length := by rw [List.length_take]; omega
      simp only [owned,List.drop_append_of_le_length this,List.map_append,List.reverse_append]
      rfl
  have whole : st (j+1) = ((if (j != 0) = true then (j+1,View.text b (strings+v.name)) :: (st j).1 else (st j).1),(st (j+1)).2) := by
    dsimp only [st]
    rw [own]
  rw [whole]
  simp only [found,f0,f2,f4,f8,f12,f16,f20,flag,right,beq_self_eq_true,Bool.and_self,CoreLink.require,ite_true,bind,Except.bind,pure,Except.pure,link]
  split <;> rfl

/-- The version number of symbol `i`. -/
theorem number_read {ss : List Mapping.Segment} {first off : Nat} {l : List Nat} (layout : layoutOk ss b.size = true)
    (mapped : mapRange ss b.size first (Writer.symbols l).length = some off) (has : Has b off (Writer.symbols l)) {i n : Nat} (at_ : l[i]? = some n) (small : n < 2^16) :
    (mapRange ss b.size (first+2*i) 2).map (fun p => Elf.number b p 2) = some n := by
  have long : ∀ l : List Nat, (Writer.symbols l).length = 2*l.length := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp [Writer.symbols,serialize,order,octets_length] at ih ⊢; omega
  have cut : ∀ (l : List Nat) (i : Nat), l[i]? = some n → ∃ pre post, Writer.symbols l = pre ++ octets 2 n ++ post ∧ pre.length = 2*i := by
    intro l
    induction l with
    | nil => intro i h; cases h
    | cons x l ih =>
      intro i h
      cases i with
      | zero => obtain rfl : x = n := by simpa using h
                exact ⟨[],Writer.symbols l,by simp [Writer.symbols,serialize,order],rfl⟩
      | succ i =>
        obtain ⟨pre,post,eq,size⟩ := ih i (by simpa using h)
        refine ⟨octets 2 x ++ pre,post,?_,by simp [octets_length,size]; omega⟩
        change order false (octets 2 x) ++ Writer.symbols l = _
        rw [eq]; simp [order]
  have lt := (List.getElem?_eq_some_iff.1 at_).1
  obtain ⟨pre,post,eq,size⟩ := cut l i at_
  rw [mapRange_subrange layout mapped (2*i) 2 (by rw [long]; omega) (by rw [long]; omega),Option.map_some,has.field eq size small]

#print axioms number_read
#print axioms needs_read
#print axioms defs_read
end SystemLink.VersionBytes
