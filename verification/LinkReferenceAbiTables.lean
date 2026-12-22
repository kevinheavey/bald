import LinkReferenceDirectory

/-! Publishing the ELFv2 entry convention changes only st_other.
The common symbol numbers, names, and section offsets stay valid. -/
namespace LinkReference.OutputTables
open LinkObjects Relr.Elf

variable (t : OutputTables) (j : Job) (machine : Nat)

theorem abi_names : (t.abi j machine).names = t.names := by
  have keep : Symbol.name ∘ withEntry j (slots j) = Symbol.name := by
    funext s
    simp only [Function.comp_apply,withEntry]
    split <;> rfl
  simp only [abi,names]
  split
  · cases t.symbols <;> simp [List.map_map,keep]
  rfl

theorem abi_length : (t.abi j machine).symbols.length = t.symbols.length := by
  simp only [abi]
  split <;> simp

theorem abi_shoff : (t.abi j machine).shoff = t.shoff := by
  unfold shoff indexStart shstr str
  rw [abi_names,abi_length]
  rfl

theorem abi_st : (t.abi j machine).st = t.st := by
  unfold st symtab
  rw [abi_length]
  rfl

theorem abi_strings : (t.abi j machine).strings = t.strings := by
  unfold strings strtab str
  rw [abi_names,abi_length]
  rfl

theorem abi_slot {i : Nat} {s} (slot : t.symbols[i]? = some s) :
    (t.abi j machine).symbols[i]? =
      some (if machine == 21 then withEntry j (slots j) s else s) := by
  simp only [abi]
  split <;> simp [slot]

/-- Read the ABI byte alongside the type and binding from the actual
symbol table at the common string-table and symbol-table offsets. -/
theorem abi_symbol {i s b} (ok : Present b (t.abi j machine).cells) (space : t.shoff ≤ b.size)
    (slot : t.symbols[i]? = some s) (mem : s.name ∈ t.names ∨ s.name = []) (clean : 0 ∉ s.name) :
    let row := if machine == 21 then withEntry j (slots j) s else s
    Objects.readSymbol b 8 t.st t.strings i = .ok row.raw ∧
      number b (t.symoff+i*24+5) 1 = row.other := by
  intro row
  have name : row.name = s.name := by
    unfold row withEntry
    split
    · split <;> rfl
    rfl
  have atRow : (t.abi j machine).symbols[i]? = some row := abi_slot t j machine slot
  have read := symbol_row ok (Nat.le_trans (Nat.le_of_eq (abi_shoff t j machine)) space)
    atRow (by rw [name,abi_names]; exact mem) (by rw [name]; exact clean)
  rw [abi_st,abi_strings] at read
  exact ⟨read.1,read.2.2⟩

end LinkReference.OutputTables
