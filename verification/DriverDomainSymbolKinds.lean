import DriverGnuDomain
import ShortDecodeProofs

/-! Binding and type of every input symbol, including the null slot.
The reader treats its location specially but still reads its info byte. -/
namespace LinkReference.Equivalence.DriverDomainSymbolKinds
open DriverGnuDomain Relr.Elf Relr.Elf.Objects SystemLink
open CoreLink (bind_ok)

variable {b : ByteArray} {f : FileInfo} {i : Nat}

def Bounded (binding kind : Nat) : Prop := binding ≤ 2 ∧ kind ≤ 4

theorem Bounded.noIFunc {binding kind : Nat} (h : Bounded binding kind) : kind ≠ 10 := by
  have := h.2
  omega

theorem checked {names len p : Nat} (ok : smallSection b names len p = true)
    (kind : number b (p+4) 4 = 2) (lt : i < number b (p+32) 8 / 24) :
    let info := bytes b (number b (p+24) 8 + 24*i + 4)
    Bounded (info / 16) (info % 16) := by
  simp only [smallSection,kind,Bool.and_eq_true,List.all_eq_true] at ok
  have row := ok.2.2 i (List.mem_range.mpr lt)
  simp only [decide_eq_true_eq] at row
  exact row.1.1

/-- Relate the actual symbol table and its record count to the raw header.
A reader result without a table has no successful symbol lookup. -/
theorem symbol (reg : regular b = true) (tabs : Short.Tables b f)
    {z : Relr.Elf.Objects.Symbol} (slot : f.symbols[i]? = some z) :
    Bounded z.binding z.kind := by
  rcases tabs.symbols with ⟨empty,_⟩ | ⟨st,strings,one,_,_,size,_,rows⟩
  · simp [empty] at slot
  have lt := (Array.getElem?_eq_some_iff.mp slot).1
  rw [size] at lt
  have info := (rows i z slot).info
  have mem : st ∈ f.sections.filter (·.kind == 2) := by rw [one]; simp
  have kind := eq_of_beq (Array.mem_filter.mp mem).2
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq] at reg
  have nz : number b 60 2 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt reg.1.1.1.1.1.2)
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr (Array.mem_filter.mp mem).1)
  rw [Array.getElem?_toList,tabs.sections,Array.getElem?_map,Array.getElem?_range] at at_
  simp only [Short.readSections,Array.size_map,Array.size_range,← Short.num_eq,
    ite_eq_right nz] at at_
  split at at_
  · rename_i valid
    simp only [Option.map_some,Option.some.injEq] at at_
    subst st
    have ok := List.all_eq_true.mp reg.2 _ (List.mem_range.mpr valid)
    rw [Nat.mul_comm 64 j] at ok
    let p := number b 40 8 + j*64
    have k : number b (p+4) 4 = 2 := by
      simpa only [Short.row,Format.readSection,Short.usual_number,← Short.num_eq] using kind
    have sizeEq : (Short.row b j).size = number b (p+32) 8 := by
      simp only [Short.row,Format.readSection,Short.usual_address,← Short.num_eq]
      rfl
    have startEq : (Short.row b j).start = number b (p+24) 8 := by
      simp only [Short.row,Format.readSection,Short.usual_address,← Short.num_eq]
      rfl
    rw [sizeEq] at lt
    unfold Relr.Elf.Objects.Symbol.binding Relr.Elf.Objects.Symbol.kind
    rw [info,Short.byte_num,← Short.byte_eq,startEq]
    exact checked ok k lt
  · contradiction

private theorem machine (reg : regular b = true) : Machine.ofFile b = some .x86 := by
  simp only [regular,DriverGnuDomain.header,Bool.and_eq_true,beq_iff_eq,and_assoc] at reg
  obtain ⟨_,_,_,_,word,little,_,_,_,arch,_⟩ := reg
  have form : Format.of b = {} := by simp [Format.of,word,little]
  unfold Machine.ofFile
  simp only [form,Format.number_little {} b 18 2 rfl,arch]
  rfl

set_option maxHeartbeats 1500000 in
theorem decoded (reg : regular b = true) {o : ObjectFile} (ok : ObjectFile.decode b = .ok o) :
    ∀ y ∈ o.symbols, Bounded y.binding y.kind := by
  unfold ObjectFile.decode at ok
  rw [machine reg] at ok
  dsimp only at ok
  obtain ⟨f,info,ok⟩ := bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨sections,_,ok⟩ := bind_ok.mp ok
  obtain ⟨symbols,ys,ok⟩ := bind_ok.mp ok
  have same : o.symbols = symbols := by
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; rfl
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; rfl
  rw [same]
  intro y mem
  obtain ⟨n,slot⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr mem)
  rw [Array.getElem?_toList] at slot
  obtain ⟨j,pos,read⟩ := (mapM_each ys).2 n y slot
  rw [Array.getElem?_range] at pos
  split at pos
  · rename_i lt
    cases pos
    have bounds := symbol reg (Short.readInfo_tables info) (Array.getElem?_eq_getElem lt)
    rw [getElem!_pos f.symbols n lt] at read
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    dsimp only at read
    repeat' split at read
    all_goals
      repeat' obtain ⟨_,_,read⟩ := bind_ok.mp read
      cases read
      exact bounds
  · contradiction

theorem read (reg : regular b = true) {path : String} {o : ObjectFile}
    (ok : ObjectFile.read path b = .ok o) : ∀ y ∈ o.symbols, Bounded y.binding y.kind := by
  have result := label_ok ok
  cases h : ObjectFile.decode b with
  | error => rw [h] at result; cases result
  | ok raw =>
    rw [h] at result
    cases Except.ok.inj result
    exact decoded (o := raw) reg h

#print axioms symbol
#print axioms read
end LinkReference.Equivalence.DriverDomainSymbolKinds
