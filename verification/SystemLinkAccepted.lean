import SystemLinkReader

/-! What an object has to be for the Lean linker to read it, as far as its names go. -/
namespace SystemLink.Accepted
open Relr.Elf Relr.Elf.Objects
open CoreLink (bind_ok)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
attribute [local irreducible] Relr.Elf.number Short.num

theorem placed_inside {n k : Nat} (h : Short.placed n = .inside k) : k = n ∧ n ≠ 0 := by
  unfold Short.placed at h
  repeat' split at h
  all_goals cases h
  rename_i no _ _
  exact ⟨rfl,by simpa using no⟩

private theorem kept_mark (flags : Nat) : (flags ^^^ (flags &&& 2)) &&& 0x80000000 = flags &&& 0x80000000 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have disjoint : ((2 : Nat).testBit i && (0x80000000 : Nat).testBit i) = false := by
    rw [← Nat.testBit_and]; exact Nat.zero_testBit i
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases a : Nat.testBit 2 i <;> cases b : Nat.testBit 0x80000000 i <;>
    cases Nat.testBit flags i <;> first | rfl | simp [a,b] at disjoint

private theorem section_mark {m : Machine} {b : ByteArray} {f : FileInfo} {t s : Section} {c : Contribution}
    (ok : readSection m b f (relocTables f) t s = .ok c) : c.flags &&& 0x80000000 = s.flags &&& 0x80000000 := by
  unfold readSection at ok
  dsimp only at ok
  obtain ⟨n,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  split at ok
  all_goals
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,ok⟩ := need_ok ok
    cases ok
    dsimp only
    split <;> simp [kept_mark]

/-- The names of an object that the Lean linker reads. -/
structure Names (b : ByteArray) (o : ObjectFile) (f : FileInfo) : Prop where
  /-- Which sections never enter an output (SHF_EXCLUDE). -/
  marks : ∀ (n : Nat) s, f.sections[n]? = some s → o.sections[n]!.flags &&& 0x80000000 = s.flags &&& 0x80000000
  /-- Definitions lie in sections of the object. -/
  inside : ∀ (i : Nat) k, i < o.symbols.size → o.symbols[i]!.location = .inside k → k < f.sections.size
  /-- The names of the sections. -/
  titles : ∃ t, f.sections[sectionNames b]? = some t ∧ ∀ (n : Nat) s, f.sections[n]? = some s →
    ∃ x, nameAt b t (number b (number b 40 8 + 64*s.index) 4) = .ok x ∧ o.sections[n]!.name = CoreLink.ofLetters x
  /-- The alignment of tentative storage. -/
  power : ∀ i, i < o.symbols.size → o.symbols[i]!.location = .common → ∃ k, o.symbols[i]!.value = 2^k

private theorem section_title {b : ByteArray} {f : FileInfo} {t s : Section} {c : Contribution} (ok : readSection .x86 b f (relocTables f) t s = .ok c) :
    ∃ x, nameAt b t (number b (number b 40 8 + 64*s.index) 4) = .ok x ∧ c.name = CoreLink.ofLetters x := by
  unfold readSection at ok
  dsimp only at ok
  obtain ⟨n,atName,ok⟩ := bind_ok.mp ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  have place : Machine.x86.read b (Machine.x86.format.sections b + Machine.x86.format.section_*s.index) 4 = number b (number b 40 8 + 64*s.index) 4 := by
    rw [Short.machine_read,Short.x86_format,show Format.sections {} b = Short.num b 40 8 from Short.usual_address b 40]
    simp only [Short.num_eq]
    rfl
  rw [place] at atName
  split at ok
  all_goals
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,ok⟩ := need_ok ok
    cases ok
    exact ⟨n,atName,rfl⟩

private theorem index (b : ByteArray) : Machine.x86.format.sectionNames b = sectionNames b := by
  change (if number b 62 2 == 0xffff then number b (number b 40 8 + 8 + 32) 4 else number b 62 2) = _
  rw [Nat.add_assoc]
  rfl

private theorem decoded {b : ByteArray} {o : ObjectFile} (ok : ObjectFile.decode b = .ok o) (x86 : o.machine = .x86) :
    ∃ f, Format.readInfo {} 1 62 b = .ok f ∧ Names b o f := by
  unfold ObjectFile.decode at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i m _
  obtain ⟨f,info,ok⟩ := bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  rename_i t loc
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨sections,ss,ok⟩ := bind_ok.mp ok
  obtain ⟨symbols,ys,ok⟩ := bind_ok.mp ok
  have mx : m = .x86 ∧ o.sections = sections ∧ o.symbols = symbols := by
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨x86,rfl,rfl⟩
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨x86,rfl,rfl⟩
  obtain ⟨rfl,rfl,rfl⟩ := mx
  obtain ⟨size,each⟩ := mapM_each ss
  obtain ⟨count,rows⟩ := mapM_each ys
  have row : ∀ i, i < o.symbols.size → (∀ k, o.symbols[i]!.location = .inside k → k < o.sections.size) ∧ (o.symbols[i]!.location = .common → ∃ k, o.symbols[i]!.value = 2^k) := by
    intro i lt
    obtain ⟨j,hj,read⟩ := rows i _ (Array.getElem?_eq_getElem lt)
    rw [getElem!_pos o.symbols i lt]
    generalize o.symbols[i] = y at read
    generalize f.symbols[j]! = z at read
    obtain ⟨_,read⟩ := need_ok read
    obtain ⟨_,read⟩ := need_ok read
    obtain ⟨_,read⟩ := need_ok read
    dsimp only at read
    generalize (if (j == 0) = true then Location.undefined else _) = place at read
    have shape : ∀ {i : InputSymbol}, i.location = place → i.value = z.value → (pure i : Result InputSymbol) = .ok y → y.location = place ∧ y.value = z.value := by
      intro i a b h; cases h; exact ⟨a,b⟩
    cases place with
    | undefined => have h := shape rfl rfl read; rw [h.1]; exact ⟨fun _ e => (by cases e),fun e => (by cases e)⟩
    | absolute => have h := shape rfl rfl read; rw [h.1]; exact ⟨fun _ e => (by cases e),fun e => (by cases e)⟩
    | inside k =>
      obtain ⟨lt,read⟩ := need_ok read
      have h := shape rfl rfl read
      rw [h.1]; exact ⟨fun _ e => (by cases e; exact of_decide_eq_true lt),fun e => (by cases e)⟩
    | common =>
      obtain ⟨ok,read⟩ := need_ok read
      have h := shape rfl rfl read
      rw [h.1,h.2]
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      exact ⟨fun _ e => (by cases e),fun _ => ⟨_,ok.1.2.symm⟩⟩
  have part : ∀ (n : Nat) s, f.sections[n]? = some s → readSection .x86 b f (relocTables f) t s = .ok o.sections[n]! := fun n s at_ => by
    have lt : n < o.sections.size := size ▸ (Array.getElem?_eq_some_iff.mp at_).1
    obtain ⟨s',at',read⟩ := each n _ (Array.getElem?_eq_getElem lt)
    cases Option.some.inj (at'.symm.trans at_)
    rw [getElem!_pos o.sections n lt]
    exact read
  rw [index] at loc
  exact ⟨f,info,⟨fun n s at_ => section_mark (part n s at_),fun i k lt e => size ▸ (row i lt).1 k e,⟨t,loc,fun n s at_ => section_title (part n s at_)⟩,fun i lt => (row i lt).2⟩⟩

theorem names {b : ByteArray} {path : String} {o : ObjectFile} {f : FileInfo}
    (read : ObjectFile.read path b = .ok o) (x86 : o.machine = .x86) (old : readInfoAs 8 1 b = .ok f) : Names b o f := by
  have ok := label_ok read
  cases h : ObjectFile.decode b with
  | error => rw [h] at ok; cases ok
  | ok raw =>
    rw [h] at ok
    cases Except.ok.inj ok
    obtain ⟨g,info,n⟩ := decoded h x86
    cases (Reader.sharedInfo old info).1
    exact ⟨n.marks,n.inside,n.titles,n.power⟩

#print axioms names
end SystemLink.Accepted
