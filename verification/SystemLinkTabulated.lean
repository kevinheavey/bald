import SystemLinkSymbols

/-! What the reference reads from the headers and the symbol table of a shared library. -/
namespace SystemLink
open Relr.Elf (Format)
open Relr.Elf.Objects (FileInfo Section Symbol nameAt)
open CoreLink (bind_ok)

private theorem checked {test : Bool} {reason : String} {u : Unit}
    (h : (if test then Except.ok () else Except.error reason : Except String Unit) = .ok u) : test = true := by
  cases test
  · cases h
  · rfl

private theorem singled (st : Section) (g : Section → Except String FileInfo) (e : Array Section → Except String FileInfo) :
    Format.readInfo.match_6 (motive := fun _ => Except String FileInfo) ⟨[st]⟩ g e = g st := rfl

private theorem list_each {α β : Type} {f : α → Except String β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
    ys.length = xs.length ∧ ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = .ok y
  | [], ys, ok => by cases ok; simp
  | x :: xs, ys, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,ok⟩ := bind_ok.mp ok
    obtain ⟨zs,rest,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨len,each⟩ := list_each rest
    refine ⟨by simp [len],fun i z hz => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at hz; exact ⟨x,rfl,hz ▸ first⟩
    | succ i => simpa using each i z (by simpa using hz)

private theorem array_each {α β : Type} {f : α → Except String β} {xs : Array α} {ys : Array β} (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  have ok : xs.toList.mapM f = .ok ys.toList := by
    rw [← Array.toList_mapM,ok]; rfl
  simpa using list_each ok

private theorem usual (b : ByteArray) (p n : Nat) : Format.number {} b p n = Relr.Elf.number b p n := Format.number_little {} b p n rfl

theorem counted (b : ByteArray) : Format.sectionCount {} b = if Relr.Elf.number b 60 2 = 0 ∧ Relr.Elf.number b 40 8 ≠ 0 then
    Relr.Elf.number b (Relr.Elf.number b 40 8+32) 8 else Relr.Elf.number b 60 2 := by
  have one : Format.number {} b (Format.header {}-4) 2 = Relr.Elf.number b 60 2 := usual b 60 2
  have two : Format.sections {} b = Relr.Elf.number b 40 8 := usual b 40 8
  have three (p : Nat) : Format.address {} b (p+8+3*({} : Format).word) = Relr.Elf.number b (p+32) 8 := by
    rw [show p+8+3*({} : Format).word = p+32 from by show p+8+3*8 = _; omega]; exact usual b (p+32) 8
  unfold Format.sectionCount
  dsimp only
  rw [one,two,three]
  generalize Relr.Elf.number b 60 2 = x
  generalize Relr.Elf.number b 40 8 = y
  by_cases h : x = 0 <;> by_cases h' : y = 0 <;> simp [h,h']

theorem read_section (b : ByteArray) (i p : Nat) : Format.readSection {} b i p =
    ⟨i,Relr.Elf.number b (p+4) 4,Relr.Elf.number b (p+8) 8,Relr.Elf.number b (p+24) 8,Relr.Elf.number b (p+32) 8,
      Relr.Elf.number b (p+40) 4,Relr.Elf.number b (p+44) 4,Relr.Elf.number b (p+56) 8⟩ := by
  unfold Format.readSection Format.address
  simp only [usual]

/-- The headers and symbols of a 64-bit little-endian library. -/
structure Tabulated (b : ByteArray) (f : FileInfo) (st strings : Section) : Prop where
  fits : 64 ≤ b.size
  some_ : 0 < Format.sectionCount {} b
  table : Relr.Elf.number b 40 8+64*Format.sectionCount {} b ≤ b.size
  sections : f.sections = (Array.range (Format.sectionCount {} b)).map fun i =>
    Format.readSection {} b i (Relr.Elf.number b 40 8+i*64)
  one : f.sections.toList.filter (·.kind == 11) = [st]
  linked : f.sections[st.link]? = some strings
  text : strings.kind = 3
  inside : strings.start+strings.size ≤ b.size
  stride : st.stride = 24
  whole : st.size % 24 = 0
  room : st.start+st.size ≤ b.size
  count : f.symbols.size = st.size/24
  rows : ∀ i < st.size/24, ∃ n, nameAt b strings (Relr.Elf.number b (st.start+24*i) 4) = .ok n ∧
    f.symbols[i]! = ⟨n,Relr.Elf.number b (st.start+24*i+6) 2,Relr.Elf.number b (st.start+24*i+4) 1,Relr.Elf.number b (st.start+24*i+5) 1,
      Relr.Elf.number b (st.start+24*i+8) 8,Relr.Elf.number b (st.start+24*i+16) 8⟩

theorem tabulated {machine : Nat} {b : ByteArray} {f : FileInfo} (ok : Format.readInfo {} 3 machine b 11 = .ok f) :
    ∃ st strings, Tabulated b f st strings := by
  unfold Format.readInfo at ok
  dsimp only at ok
  obtain ⟨_,c1,ok⟩ := bind_ok.mp ok
  obtain ⟨_,c2,ok⟩ := bind_ok.mp ok
  have c1 := checked c1
  have c2 := checked c2
  simp only [Bool.and_eq_true,decide_eq_true_eq] at c1 c2
  rw [ite_eq_right (show ¬((3 : Nat) == 1) = true by decide)] at ok
  rw [ite_eq_right (show ¬((3 : Nat) == 1) = true by decide)] at ok
  have place : (fun i => Format.readSection {} b i (Format.sections {} b+i*Format.section_ {})) =
      fun i => Format.readSection {} b i (Relr.Elf.number b 40 8+i*64) := funext fun i => by
    rw [show Format.sections {} b = Relr.Elf.number b 40 8 from usual b 40 8]; rfl
  rw [place] at ok
  generalize one : ((Array.range (Format.sectionCount {} b)).map fun i => Format.readSection {} b i (Relr.Elf.number b 40 8+i*64)).filter
    (·.kind == 11) = a at ok
  obtain ⟨l⟩ := a
  match l,one,ok with
  | [],_,ok => cases ok
  | _::_::_,_,ok => cases ok
  | [st],one,ok =>
    rw [singled] at ok
    generalize at_ : ((Array.range (Format.sectionCount {} b)).map fun i => Format.readSection {} b i (Relr.Elf.number b 40 8+i*64))[st.link]? = q at ok
    cases q with
    | none => cases ok
    | some strings =>
      obtain ⟨_,shape,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      have shape := checked shape
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at shape
      obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := shape
      obtain ⟨ys,rows,ok⟩ := bind_ok.mp ok
      cases ok
      obtain ⟨len,each⟩ := array_each rows
      have len : ys.size = st.size/24 := by simpa [Format.symbol] using len
      refine ⟨st,strings,c1.1.1.1.1.1.1,c2.1.1.1,c2.2,rfl,?_,at_,h4,h5,h1,h2,h3,len,fun i lt => ?_⟩
      · rw [← Array.toList_filter,one]
      · obtain ⟨x,hx,read⟩ := each i ys[i]! (by simp [len,lt])
        have : x = i := by simpa [Format.symbol,lt] using hx.symm
        subst this
        obtain ⟨_,same,read⟩ := bind_ok.mp read
        cases same
        obtain ⟨n,named,read⟩ := bind_ok.mp read
        refine ⟨n,?_,(Except.ok.inj read).symm.trans ?_⟩
        · rw [← usual]; exact named
        · simp only [← usual]; rfl

#print axioms tabulated
end SystemLink
