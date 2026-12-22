import LinkReferenceIndexWords
import RelrParsedDual

/-! Round-trip the complete emitted directory through the real reader.
All positions come from the bytes of the executable. -/
namespace LinkReference
open LinkObjects Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem read_array {α β : Type} {xs : List α}
    (f : Nat → ResultOf β) (g : α → β) (all : ∀ i x, xs[i]? = some x → f i = .ok (g x)) :
    (List.range xs.length).mapM f = .ok (xs.map g) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.mapM_cons,List.mapM_map,all 0 x rfl,
      ih (f ∘ Nat.succ) (fun i y pos => all (i+1) y pos)]
    rfl

variable {r : Request} {j : Job} {b : ByteArray}

theorem output_labels (j : Job) {s : Symbol} :
    s ∈ (outputTables j).symbols.tail ↔ s ∈ labels j := by
  simp only [outputTables,List.tail_cons,localRows,globalRows,uniqueGlobals,List.mem_append,
    List.mem_eraseDups,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨m,_⟩ | ⟨m,_⟩) <;> exact m
  · intro m
    exact (Nat.lt_or_ge s.info 16).imp (fun h => ⟨m,h⟩) (fun h => ⟨m,h⟩)

theorem global_boundary {i : Nat} {sym : Symbol} (pos : (outputTables j).symbols[i]? = some sym) :
    i < (outputTables j).firstGlobal ↔ sym.info / 16 = 0 := by
  cases i with
  | zero =>
    simp [outputTables] at pos
    subst sym
    simp [outputTables]
  | succ i =>
    simp only [outputTables,localRows,List.getElem?_cons_succ] at pos
    simp only [outputTables,localRows]
    rcases Nat.lt_or_ge i ((labels j).filter (·.info < 16)).length with less | ge
    · rw [List.getElem?_append_left less] at pos
      have h := (List.mem_filter.mp (List.mem_of_getElem? pos)).2
      simp at h
      omega
    · rw [List.getElem?_append_right ge] at pos
      have h := (List.mem_filter.mp (List.mem_eraseDups.mp (List.mem_of_getElem? pos))).2
      simp at h
      omega

theorem output_symbol (ok : prepare r = .ok j) (image : Executable j b)
    {i : Nat} {sym : Symbol} (pos : (outputTables j).symbols[i]? = some sym) :
    let t := outputTables j
    readSymbol b 8 t.st t.strings i = .ok sym.raw ∧
    number b (t.symoff+i*24+4) 1 = sym.info ∧ number b (t.symoff+i*24+5) 1 = sym.other := by
  intro t
  have cells : Present b t.cells := (Present.append image.1.2).2
  have space : t.shoff ≤ b.size := by rw [image.1.1]; exact Nat.le_add_right ..
  have row : sym ∈ t.symbols.tail ∨ sym.name = [] := by
    cases i with
    | zero =>
      simp [outputTables] at pos
      exact .inr (by rw [← pos])
    | succ i =>
      simp only [outputTables,localRows,List.getElem?_cons_succ] at pos
      exact .inl (List.mem_of_getElem? pos)
  have clean : 0 ∉ sym.name := by
    rcases row with mem | nil
    · exact label_names ok ((output_labels j).mp mem)
    simp [nil]
  have m : sym.name ∈ t.names ∨ sym.name = [] := row.imp_left fun mem => List.mem_map_of_mem mem
  exact OutputTables.symbol_row cells space pos m clean

theorem directory_encoding (image : Executable j b) :
    let t := outputTables j
    sectionCount b = t.count ∧ sectionNames b = t.count-1 ∧ directoryEncoding b := by
  intro t
  have cells : Present b t.cells := (Present.append image.1.2).2
  have count : (directory j).shnum = t.count := rfl
  apply OutputTables.directory_fields cells
  · exact headRead (c := ⟨40,8,(directory j).shoff⟩) image (by simp [elfHeader])
  · exact headRead (c := ⟨60,2,countField t.count⟩) image (by simp [elfHeader,count])
  · exact headRead (c := ⟨62,2,nameField (t.count-1)⟩) image (by simp [elfHeader,count])

private theorem indexed_rows {t : OutputTables} (cells : Present b t.cells)
    (room : t.shoff ≤ b.size) (start : number b 40 8 = t.shoff)
    (each : ∀ i s, t.symbols[i]? = some s →
      indexedSymbol b t.st t.strings t.extra i = .ok s.decoded) :
    indexedSymbols b t.sections t.st t.strings = .ok (t.symbols.map Symbol.decoded) := by
  have len : t.st.size / 24 = t.symbols.length := by
    change t.symbols.length * 24 / 24 = _
    omega
  rw [indexedSymbols,OutputTables.read_index_table cells start room,len]
  change (List.range t.symbols.length).mapM (indexedSymbol b t.st t.strings t.extra) = _
  exact read_array _ _ each

theorem read_symbols (ok : prepare r = .ok j) (image : Executable j b) :
    let t := outputTables j
    indexedSymbols b t.sections t.st t.strings = .ok (t.symbols.map Symbol.decoded) := by
  intro t
  have cells : Present b t.cells := (Present.append image.1.2).2
  have room : t.shoff ≤ b.size := by rw [image.1.1]; exact Nat.le_add_right ..
  have start : number b 40 8 = t.shoff :=
    headRead (c := ⟨40,8,(directory j).shoff⟩) image (by simp [elfHeader])
  exact indexed_rows cells room start fun _ _ pos =>
    OutputTables.indexed_row cells (supported ok).2.1.2.1 (directory_encoding image).1 pos
      (output_symbol ok image pos).1

theorem identification (image : Executable j b) :
    number b 0 4 = 0x464c457f ∧ number b 4 1 = 2 ∧ number b 5 2 = 0x101 ∧
    bytes b 7 = (outputTables j).osabi := by
  have magic : number b 0 8 = elfIdent (outputTables j).osabi :=
    headRead (c := ⟨0,8,elfIdent (outputTables j).osabi⟩) image (by simp [elfHeader])
  have all := (Metadata.number_octets b 0 8).2.symm
  rw [magic] at all
  have parts : Relr.Store.read (bytes b) 0 8 =
      [bytes b 0,bytes b 1,bytes b 2,bytes b 3,bytes b 4,bytes b 5,bytes b 6,bytes b 7] := rfl
  rw [parts] at all
  have ident : Relr.octets 8 (elfIdent (outputTables j).osabi) =
      [127,69,76,70,2,1,1,(outputTables j).osabi] := by
    unfold OutputTables.osabi
    split <;> rfl
  rw [ident] at all
  simp only [List.cons.injEq] at all
  obtain ⟨a,c,d,e,f,g,h,abi,_⟩ := all
  rw [abi]
  simp only [and_true]
  change Relr.value [bytes b 0,bytes b 1,bytes b 2,bytes b 3] = _ ∧
    Relr.value [bytes b 4] = 2 ∧ Relr.value [bytes b 5,bytes b 6] = _
  rw [a,c,d,e,f,g,h]
  decide

private theorem bounds (ok : prepare r = .ok j) (image : Executable j b) :
    let t := outputTables j
    64 ≤ t.shoff ∧ t.shoff + 64*t.count ≤ b.size ∧
      t.count < 2^32 ∧ t.shstr ≤ t.shoff := by
  intro t
  have fit : t.encodable := (supported ok).2.1.2.1
  have n : t.count < 2^32 := of_decide_eq_true ((Bool.and_eq_true ..).mp fit).1
  have lower : 64 ≤ t.start := Nat.le_trans (by unfold headerEnd noteStart; omega : 64 ≤ headerEnd j)
    (Nat.le_trans (up_spec _).1 (Packing.monotone ..).2)
  have top : 64 ≤ t.symoff := Nat.le_trans lower (Nat.le_trans (Nat.le_add_right ..) t.space)
  have a := t.table_space
  have endPos : b.size = t.shoff + t.count*64 := image.1.1
  unfold OutputTables.shstr OutputTables.str at *
  omega

theorem readback (ok : prepare r = .ok j) (image : Executable j b) :
    readInfoAs 8 2 b = .ok (outputTables j).decoded := by
  let t := outputTables j
  have cells : Present b t.cells := (Present.append image.1.2).2
  obtain ⟨magic,cls,version,_⟩ := identification image
  have kind : number b 16 2 = 2 := headRead (c := ⟨16,2,2⟩) image (by simp [elfHeader])
  have machine : number b 18 2 = 62 := headRead (c := ⟨18,2,62⟩) image (by simp [elfHeader])
  have current : number b 20 4 = 1 := headRead (c := ⟨20,4,1⟩) image (by simp [elfHeader])
  have eh : number b 52 2 = 64 := headRead (c := ⟨52,2,64⟩) image (by simp [elfHeader])
  have sh : number b 58 2 = 64 := headRead (c := ⟨58,2,64⟩) image (by simp [elfHeader])
  have start : number b 40 8 = t.shoff :=
    headRead (c := ⟨40,8,(directory j).shoff⟩) image (by simp [elfHeader])
  have ⟨total,_,encoding⟩ := directory_encoding image
  change sectionCount b = t.count at total
  have limits : t.shoff ≥ 64 ∧ t.shoff + 64*t.count ≤ b.size ∧
      t.count < 2^32 ∧ t.shstr ≤ t.shoff := bounds ok image
  obtain ⟨lo,hi,cap,tables⟩ := limits
  change t.count < 0x100000000 at cap
  have enough : 64 ≤ b.size := by omega
  have full : t.strings.start + t.strings.size ≤ b.size := by
    change t.shstr ≤ b.size
    omega
  have table : t.st.start + t.st.size ≤ b.size := by
    change t.str ≤ b.size
    exact Nat.le_trans (Nat.le_add_right ..) full
  have dir := OutputTables.read_sections cells
  have aligned : t.st.size % 24 = 0 := by
    change t.symbols.length * 24 % 24 = _
    omega
  have rows := read_symbols ok image
  change indexedSymbols b t.sections t.st t.strings = _ at rows
  have ordinary : indexedFile 2 = true := rfl
  simp only [readInfoAs,readInfoFor,total,decide_eq_true cap,ordinary,
    show (8 == 8) = true by decide, Bool.and_true,
    beq_self_eq_true,show (8 == 4) = false by decide,Bool.false_eq_true,↓reduceIte,
    Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reduceDiv,magic,cls,version,kind,machine,current,eh,sh,
    start,encoding,decide_eq_true enough,decide_eq_true t.count_pos,decide_eq_true lo,
    decide_eq_true hi,dir,OutputTables.one_table,OutputTables.strtab_slot,
    show t.st.stride = 24 from rfl,aligned,decide_eq_true table,
    show t.strings.kind = 3 from rfl,decide_eq_true full,rows]
  rfl

end LinkReference
