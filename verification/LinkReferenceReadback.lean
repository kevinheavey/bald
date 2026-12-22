import LinkReferenceDirectory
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
  simp only [outputTables,List.tail_cons,localRows,globalRows,List.mem_append,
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
    let locals := (labels j).filter (fun s => s.info < 16)
    let globals := globalRows j
    change (locals ++ globals)[i]? = some sym at pos
    change i+1 < locals.length+1 ↔ _
    rcases Nat.lt_or_ge i locals.length with less | ge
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
    readSymbol b 8 t.st t.strings i = .ok sym.decoded ∧
    number b (t.symoff+i*24+4) 1 = sym.info ∧ number b (t.symoff+i*24+5) 1 = sym.other := by
  intro t
  have cells : Present b t.cells := (Present.append image.1.2).2
  have space : t.shoff ≤ b.size := by rw [image.1.1]; exact Nat.le_add_right ..
  have row : sym ∈ t.symbols.tail ∨ sym.name = [] := by
    cases i with
    | zero =>
      simp [outputTables] at pos
      exact .inr (by rw [← pos])
    | succ i => exact .inl (List.mem_of_getElem? pos)
  have clean : 0 ∉ sym.name := by
    rcases row with mem | nil
    · exact label_names ok ((output_labels j).mp mem)
    simp [nil]
  have m : sym.name ∈ t.names ∨ sym.name = [] := row.imp_left fun mem => List.mem_map_of_mem mem
  exact OutputTables.symbol_row cells space pos m clean

theorem read_symbols (ok : prepare r = .ok j) (image : Executable j b) :
    let t := outputTables j
    (List.range t.symbols.length).mapM (readSymbol b 8 t.st t.strings) =
      .ok (t.symbols.map Symbol.decoded) := by
  intro t
  exact read_array _ _ fun _ _ pos => (output_symbol ok image pos).1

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
    64 ≤ t.shoff ∧ t.shoff + 64*(t.allocated.length+4) ≤ b.size ∧
      t.allocated.length+4 < 0xff00 ∧ t.shstr ≤ t.shoff := by
  intro t
  have n : t.allocated.length+4 < 0xff00 := (supported ok).2.1.2.1
  have lower : 64 ≤ t.start := Nat.le_trans (by unfold headerEnd noteStart; omega : 64 ≤ headerEnd j)
    (Nat.le_trans (up_spec _).1 (Packing.monotone ..).2)
  have top : 64 ≤ t.symoff := Nat.le_trans lower (Nat.le_trans (Nat.le_add_right ..) t.space)
  have a := t.table_space
  have endPos : b.size = t.shoff + (t.allocated.length+4)*64 := image.1.1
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
  have count : number b 60 2 = t.allocated.length+4 :=
    headRead (c := ⟨60,2,(directory j).shnum⟩) image (by simp [elfHeader])
  have limits : t.shoff ≥ 64 ∧ t.shoff + 64*(t.allocated.length+4) ≤ b.size ∧
      t.allocated.length+4 < 0xff00 ∧ t.shstr ≤ t.shoff := bounds ok image
  obtain ⟨lo,hi,cap,tables⟩ := limits
  have enough : 64 ≤ b.size := by omega
  have full : t.strings.start + t.strings.size ≤ b.size := by
    change t.shstr ≤ b.size
    omega
  have table : t.st.start + t.st.size ≤ b.size := by
    change t.str ≤ b.size
    exact Nat.le_trans (Nat.le_add_right ..) full
  have dir := OutputTables.read_sections cells
  have len : t.st.size / 24 = t.symbols.length := by
    change t.symbols.length * 24 / 24 = _
    omega
  have aligned : t.st.size % 24 = 0 := by
    change t.symbols.length * 24 % 24 = _
    omega
  have rows : (List.range t.symbols.length).mapM (readSymbol b 8 t.st t.strings) =
      .ok (t.symbols.map Symbol.decoded) := read_symbols ok image
  have total : sectionCount b = t.allocated.length+4 := by
    simp [sectionCount,count]
  have wide : t.allocated.length+4 < 0x100000000 := by omega
  have ordinary : indexedFile 2 b = false := by simp [indexedFile,count]
  simp only [readInfoAs,readInfoFor,total,decide_eq_true wide,ordinary,
    show (8 == 8) = true by decide,Bool.and_false,Bool.false_and,
    beq_self_eq_true,show (8 == 4) = false by decide,Bool.false_eq_true,↓reduceIte,
    Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reduceDiv,magic,cls,version,kind,machine,current,eh,sh,
    start,count,decide_eq_true enough,decide_eq_true (show t.allocated.length+4 > 0 by omega),
    decide_eq_true cap,decide_eq_true lo,decide_eq_true hi,dir,OutputTables.one_table,
    OutputTables.strtab_slot,show t.st.stride = 24 from rfl,aligned,decide_eq_true table,
    show t.strings.kind = 3 from rfl,decide_eq_true full,len,rows]
  rfl

end LinkReference
