import LinkReferencePublished

/-! Static visibility comes from every selected object's declarations,
including references and losing definitions, before section collection.
Neither local labels nor unused archive members contribute. -/
namespace LinkReference
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

variable {r : Request} {j : Job} {out : ByteArray}

/-- An actual nonlocal symbol slot in a selected input file. -/
def Requests (r : Request) (j : Job) (name : Name) (v : Nat) : Prop :=
  ∃ (ms : List ByteArray) (o : Object) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (i : Nat) (sym : Objects.Symbol), r.members = .ok ms ∧
    o ∈ select j.source.input ∧ (r.regular ++ ms)[idx]? = some b ∧
    readInfoAs 8 1 b = .ok f ∧ Tables b f ∧ Declarations idx b f o ∧
    f.symbols[i]? = some sym ∧ sym.binding ≠ 0 ∧ sym.name = name ∧ sym.other = v

theorem request_iff (ok : prepare r = .ok j) (name : Name) {v : Nat} (nz : v ≠ 0) :
    (name,v) ∈ (select j.source.input).flatMap Object.visibility ↔ Requests r j name v := by
  obtain ⟨ms,read,inputs⟩ := input_declarations ok
  constructor
  · intro m
    obtain ⟨o,chosen,request⟩ := List.mem_flatMap.mp m
    rcases inputs.member ((select_exact _ _).mp rfl) chosen with cmd | ⟨idx,b,f,pos,file,raw,rows⟩
    · simp [LinkOptions.extra] at cmd
      subst o
      simp [LinkOptions.command] at request
    rw [rows.visibility,visibilityRequests] at request
    obtain ⟨sym,mem,eq⟩ := List.mem_filterMap.mp request
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at slot
    simp at eq
    exact ⟨ms,o,idx,b,f,i,sym,read,chosen,pos,file,raw,rows,slot,eq.1.1,eq.2⟩
  rintro ⟨_,o,_,_,f,i,sym,_,chosen,_,_,_,rows,slot,global,rfl,rfl⟩
  refine List.mem_flatMap.mpr ⟨o,chosen,?_⟩
  rw [rows.visibility,visibilityRequests]
  exact List.mem_filterMap.mpr ⟨sym,List.mem_iff_getElem?.mpr ⟨i,by simpa using slot⟩,
    by simp [global,nz]⟩

/-- Localizing an input symbol with objcopy can leave its original visibility
tag. Every local slot in the ordinary table has default visibility. -/
theorem local_visibility_byte (ok : prepare r = .ok j) (file : Executable j out)
    {i : Nat} {sym : Objects.Symbol} (slot : (outputTables j).decoded.symbols[i]? = some sym)
    (early : i < (outputTables j).firstGlobal) :
    number out ((outputTables j).st.start + i*24 + 5) 1 = 0 := by
  have binding := row_binding slot
  have local' : sym.info / 16 = 0 := binding.2.mp early
  have zero : sym.other = 0 := by rw [binding.1,Job.other,ite_eq_left local']
  simp only [OutputTables.decoded,List.getElem?_toArray,List.getElem?_map,
    Option.map_eq_some_iff] at slot
  obtain ⟨s,pos,rfl⟩ := slot
  exact (output_symbol ok file pos).2.2.trans zero

/-- Read st_other from the emitted ELF64 row. Internal dominates hidden and protected
independently of extraction order and of the winner's own st_other.
Array boundaries and hidden script assignments are hidden.
Other section markers request protected visibility. -/
theorem visibility_byte (ok : prepare r = .ok j) (file : Executable j out)
    {i : Nat} {sym : Objects.Symbol} (slot : (outputTables j).decoded.symbols[i]? = some sym)
    (global : (outputTables j).firstGlobal ≤ i) :
    let value := number out ((outputTables j).st.start + i*24 + 5) 1
    (value = 2 ↔ (¬ Requests r j sym.name 1 ∧ Requests r j sym.name 2) ∨ j.options.concealed sym.name) ∧
    (value = 1 ↔ Requests r j sym.name 1 ∧ j.options.concealed sym.name = false) ∧
    (value = 3 ↔ ¬ Requests r j sym.name 1 ∧ ¬ Requests r j sym.name 2 ∧
      j.options.concealed sym.name = false ∧ (Requests r j sym.name 3 ∨ j.options.marked sym.name)) ∧
    (value = 0 ↔ ¬ Requests r j sym.name 1 ∧ ¬ Requests r j sym.name 2 ∧ ¬ Requests r j sym.name 3 ∧
      j.options.marked sym.name = false ∧ j.options.hidden.contains sym.name = false) := by
  have binding := row_binding slot
  have ne : sym.info / 16 ≠ 0 := fun h => Nat.not_lt_of_ge global (binding.2.mpr h)
  have raw : number out ((outputTables j).st.start + i*24 + 5) 1 = sym.other := by
    simp only [OutputTables.decoded,List.getElem?_toArray,List.getElem?_map,
      Option.map_eq_some_iff] at slot
    obtain ⟨s,pos,rfl⟩ := slot
    exact (output_symbol ok file pos).2.2
  dsimp only
  rw [raw,binding.1,Job.other,ite_eq_right ne,Job.visibility,
    ← request_iff ok _ (by decide : 1 ≠ 0),
    ← request_iff ok _ (by decide : 2 ≠ 0),← request_iff ok _ (by decide : 3 ≠ 0)]
  simp only [Bool.or_eq_true,List.contains_iff_mem]
  by_cases hidden : j.options.concealed sym.name
  · simp [hidden]
    simp [LinkOptions.concealed,LinkOptions.privateMarker] at hidden
    grind
  by_cases i : (sym.name,1) ∈ (select j.source.input).flatMap Object.visibility
  · simp [hidden,i]
  by_cases h : (sym.name,2) ∈ (select j.source.input).flatMap Object.visibility
  · simp [hidden,i,h]
  by_cases p : (sym.name,3) ∈ (select j.source.input).flatMap Object.visibility <;>
    simp [hidden,i,h,p] <;>
    simp [LinkOptions.concealed] at hidden <;> grind

end LinkReference
