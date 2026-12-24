import LinkReferenceTables

/-! Connect the binding problem to section and symbol rows of the inputs.
The list equalities retain order and multiplicities for weak and strong ties. -/
namespace LinkObjects
open LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def defines (f : FileInfo) (sym : Symbol) : Bool :=
  if sym.sect == inputAbs then sym.binding != 0 || sym.kind != 4
  else sym.sect != 0 && (sym.binding != 0 ||
    f.sections[sym.sect]?.any (fun sec => sec.flags &&& 2 != 0))

def demands (sym : Symbol) : Bool := sym.sect == 0 && sym.binding != 0

def declaration (file : Nat) (f : FileInfo) (row : Nat × Symbol) : Declaration :=
  let (i,sym) := row
  (if defines f sym then some (fromSymbol file i sym) else none,
    if demands sym then some ⟨key sym.name,sym.binding == 2⟩ else none)

/-- Only a global tentative definition can use STT_COMMON. -/
def AllowedType (sym : Symbol) (limit : Nat) :=
  sym.kind ≤ limit ∨ sym.kind = 5 ∧ isCommon sym.sect ∧ sym.binding = 1

theorem AllowedType.ordinary {sym : Symbol} {limit : Nat} (h : AllowedType sym limit)
    (ne : ¬isCommon sym.sect) : sym.kind ≤ limit :=
  h.resolve_right (fun it => ne it.2.1)

def Bounds (f : FileInfo) (sym : Symbol) : Prop :=
  (sym.binding = 0 ∨ ((sym.binding = 1 ∨ sym.binding = 2 ∨ (sym.binding = 10 ∧ sym.kind = 1)) ∧ sym.name ≠ []) ∧ AllowedType sym 2) ∧
  (defines f sym → (sym.other = 0 ∨ sym.other = 1 ∨ sym.other = 2 ∨ sym.other = 3) ∧ AllowedType sym 3 ∧
    (sym.sect = inputAbs ∨ (∃ sec, f.sections[sym.sect]? = some sec ∧ sym.value + sym.size ≤ sec.size) ∨
      isCommon sym.sect ∧ sym.binding = 1 ∧ (sym.kind = 1 ∨ sym.kind = 5) ∧
        sym.value > 0 ∧ maxAlignment % sym.value = 0))

private theorem visibility_cases {v : Nat} (h : v ≤ 3) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega

private theorem row_exact {file f i sym d}
    (ok : readDeclaration file .reference f (i,sym) = .ok d) :
    declaration file f (i,sym) = d ∧ Bounds f sym := by
  dsimp only [readDeclaration] at ok
  have mode : (ReadMode.reference == .reference) = true := rfl
  split at ok
  · rename_i loc
    have local' := beq_iff_eq.mp loc
    split at ok
    · rename_i absolute
      have sh : sym.sect = inputAbs := by simpa [mode] using absolute
      split at ok
      · rename_i label
        simp [pure,Except.pure] at ok
        simp [declaration,defines,demands,Bounds,local',sh,beq_iff_eq.mp label,ok.symm]
      · rename_i constant
        obtain ⟨_,check,last⟩ := bind_read ok
        have other := visibility_cases (of_decide_eq_true ((Bool.and_eq_true _ _).mp (checked check)).2)
        have kind : sym.kind ≤ 3 := by
          have h := checked check
          simp at h
          omega
        simp [pure,Except.pure] at last
        simp [declaration,defines,demands,Bounds,AllowedType,local',sh,kind,other,show sym.kind ≠ 4 by simpa using constant,last.symm]
    rename_i ordinary
    have nonabs : sym.sect ≠ inputAbs := by simpa [mode] using ordinary
    split at ok
    · rename_i positive
      have nonzero := bne_iff_ne.mp ((Bool.and_eq_true _ _).mp positive).2
      split at ok
      · rename_i sec member
        split at ok
        · rename_i alloc
          obtain ⟨_,test,last⟩ := bind_read ok
          have fit := checked test
          simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
          simp only [pure,Except.pure,Except.ok.injEq] at last
          refine ⟨?_,.inl local',fun _ => ⟨visibility_cases fit.2,.inl fit.1.2,.inr (.inl ⟨sec,member,fit.1.1.2⟩)⟩⟩
          simp [declaration,defines,demands,local',nonzero,nonabs,member,alloc,last]
        · rename_i skip
          simp [pure,Except.pure] at ok
          simp [declaration,defines,demands,Bounds,local',nonabs,member,skip,ok.symm]
      · rename_i miss
        have absent : f.sections[sym.sect]? = none := by
          cases h : f.sections[sym.sect]? with
          | none => rfl
          | some sec => exact False.elim (miss sec h)
        simp [pure,Except.pure] at ok
        simp [declaration,defines,demands,Bounds,local',nonabs,absent,ok.symm]
    · rename_i zero
      have empty : sym.sect = 0 := by simpa [mode] using zero
      simp [pure,Except.pure] at ok
      simp [declaration,defines,demands,Bounds,local',empty,inputAbs,ok.symm]
  · rename_i notLoc
    have global : sym.binding ≠ 0 := by simpa using notLoc
    obtain ⟨_,check,next⟩ := bind_read ok
    have ordinary := checked check
    simp [mode,externalBinding] at ordinary
    have allowed : AllowedType sym 2 := ordinary.2
    have bound : AllowedType sym 3 := allowed.imp_left (fun h => by omega)
    have binding : (sym.binding = 1 ∨ sym.binding = 2 ∨ (sym.binding = 10 ∧ sym.kind = 1)) ∧ sym.name ≠ [] := by
      have ext := ordinary.1.1
      grind
    split at next
    · rename_i undef
      have idx := beq_iff_eq.mp undef
      simp [pure,Except.pure] at next
      refine ⟨?_,.inr ⟨binding,allowed⟩,by simp [defines,idx,inputAbs]⟩
      simp [declaration,defines,demands,global,idx,inputAbs,next.symm]
    · rename_i nonzero
      have idx : sym.sect ≠ 0 := by simpa using nonzero
      split at next
      · rename_i constant
        have sh : sym.sect = inputAbs := by simpa [mode] using constant
        simp [pure,Except.pure] at next
        refine ⟨?_,.inr ⟨binding,allowed⟩,fun _ => ⟨ordinary.1.2,bound,.inl sh⟩⟩
        simp [declaration,defines,demands,global,sh,inputAbs,next.symm]
      rename_i sect
      have nonabs : sym.sect ≠ inputAbs := by simpa [mode] using sect
      split at next
      · rename_i common
        have sh : isCommon sym.sect := by simpa [mode] using common
        obtain ⟨_,test,last⟩ := bind_read next
        have fit := checked test
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at fit
        simp [pure,Except.pure] at last
        refine ⟨?_,.inr ⟨binding,allowed⟩,fun _ => ⟨ordinary.1.2,bound,.inr (.inr ⟨sh,fit⟩)⟩⟩
        simp [declaration,defines,demands,global,idx,nonabs,last.symm]
      split at next <;> try contradiction
      rename_i sec member
      obtain ⟨_,test,last⟩ := bind_read next
      have fit := of_decide_eq_true (checked test)
      simp [pure,Except.pure] at last
      refine ⟨?_,.inr ⟨binding,allowed⟩,fun _ => ⟨ordinary.1.2,bound,.inr (.inl ⟨sec,member,fit⟩)⟩⟩
      simp [declaration,defines,demands,global,idx,nonabs,last.symm]

/-- A catalogue contains the exact symbol names and binding strengths,
even for TLS and IFUNC entries. Ordinary type bounds only apply to
records usable by the static linker. -/
private theorem indexed_row {file f i sym d}
    (ok : indexDeclaration file f (i,sym) = .ok d) :
    declaration file f (i,sym) = d ∧ (ordinaryKind sym → Bounds f sym) := by
  dsimp only [indexDeclaration] at ok
  split at ok
  · obtain ⟨a,b⟩ := row_exact ok
    exact ⟨a,fun _ => b⟩
  rename_i other
  refine ⟨?_,fun h => (other h).elim⟩
  obtain ⟨_,_,more⟩ := bind_read ok
  split at more
  · rename_i undef
    obtain ⟨_,test,eq⟩ := bind_read more
    cases eq
    have global := (Bool.and_eq_true ..).mp (checked test) |>.1
    simp [declaration,defines,demands,beq_iff_eq.mp undef,global,inputAbs]
  rename_i nonzero
  split at more <;> try contradiction
  rename_i sec found
  obtain ⟨_,test,eq⟩ := bind_read more
  cases eq
  have allocated := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp (checked test)).1).1
  have ne : sym.sect ≠ 0 := by simpa using nonzero
  have nonfile : sym.kind ≠ 4 := by
    intro h
    simp [ordinaryKind,h] at other
  simp [declaration,defines,demands,ne,found,allocated,nonfile]

private theorem read_declarations {file f rows} {xs : List (Nat × Symbol)}
    (ok : xs.mapM (indexDeclaration file f) = .ok rows) :
    rows = xs.map (declaration file f) ∧ ∀ row ∈ xs, ordinaryKind row.2 → Bounds f row.2 := by
  induction xs generalizing rows with
  | nil => simp [pure,Except.pure] at ok; simp [ok]
  | cons x xs ih =>
    rcases x with ⟨i,sym⟩
    rw [List.mapM_cons] at ok
    obtain ⟨d,hd,rest⟩ := bind_read ok
    obtain ⟨ys,tail,h⟩ := bind_read rest
    change Except.ok (ε := String) (d :: ys) = _ at h
    cases h
    obtain ⟨entry,valid⟩ := indexed_row hd
    obtain ⟨eq,checked⟩ := ih tail
    exact ⟨by simp [entry,eq],List.forall_mem_cons.mpr ⟨valid,checked⟩⟩

def declarationRows (file : Nat) (f : FileInfo) :=
  f.symbols.toList.indexed.map (declaration file f)

/-- The same partition is used by the ELF input reader and by the
file-local and global index operations in the native linker. -/
structure Partitioned (f : FileInfo) : Prop where
  nonempty : 0 < firstNonlocal f
  bound : firstNonlocal f ≤ f.symbols.size
  local_iff : ∀ {i sym}, f.symbols[i]? = some sym → (i < firstNonlocal f ↔ sym.binding = 0)

theorem orderedBindings_iff (f : FileInfo) : orderedBindings f = true ↔ Partitioned f := by
  simp only [orderedBindings, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨pos,size⟩,all⟩
    refine ⟨pos,size,?_⟩
    intro i sym row
    have eq := all (i,sym) (List.mk_mem_indexed_iff_getElem?.mpr (by simpa using row))
    simpa using congrArg (· = true) eq
  · intro valid
    refine ⟨⟨valid.nonempty,valid.bound⟩,?_⟩
    rintro ⟨i,sym⟩ member
    have row : f.symbols[i]? = some sym := by
      simpa using List.mk_mem_indexed_iff_getElem?.mp member
    exact Bool.eq_iff_iff.mpr (by simpa using valid.local_iff row)

/-- Read the boundary at byte 44 of the actual ELF64 section header. -/
theorem firstNonlocal_input {b f} (read : readInfoAs 8 1 b = .ok f) :
    firstNonlocal f = number b (number b 40 8 + f.table*64 + 44) 4 := by
  obtain ⟨_,_,sectionAt,st,_,get,_⟩ := tables read
  obtain ⟨_,_,_,_,_,_,_,info,_⟩ := sectionAt f.table st get
  simp [firstNonlocal,get,info]

structure IndexedDeclarations (file : Nat) (b : ByteArray) (f : FileInfo) (o : Object) : Prop where
  definitions : o.defs = (declarationRows file f).filterMap Prod.fst
  references : o.refs = (declarationRows file f).filterMap Prod.snd
  fileSlot : o.fileSlot = some file
  visibility : o.visibility = visibilityRequests f
  count : f.symbols.size ≤ 2^32
  zero : (f.table = 0 ∧ f.symbols.size = 0 ∧ f.sections.toList.all symbolIndependent) ∨
    ∃ sym, f.symbols[0]? = some sym ∧ nullEntry b f sym
  ordinaryBounds : ∀ (i : Nat) sym, f.symbols[i]? = some sym → ordinaryKind sym → Bounds f sym
  partition : f.table ≠ 0 → Partitioned f
  properties : ∃ strings, f.sections[sectionNames b]? = some strings ∧
    LinkProperty.read b f strings = .ok o.properties
  linkonce : ∃ strings, f.sections[sectionNames b]? = some strings ∧
    o.linkonce = LinkOnce.read key file b f strings o.groups
  groups : (groupHeaders b f true).mapM (readGroup file b f) = .ok o.groups
  ordinary : (groupHeaders b f false).mapM (readGroupAs 0 file b f) = .ok o.ordinaryGroups

theorem catalogue_directory {file b f md} (ok : catalogue file b .reference f = .ok md) :
    IndexedDeclarations file b f md.object ∧ f.sections[sectionNames b]? = some md.strings := by
  unfold catalogue declarationTable at ok
  split at ok <;> try contradiction
  rename_i strings entry
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,groups,more⟩ := bind_read more
  obtain ⟨_,ordinary,more⟩ := bind_read more
  obtain ⟨_,limit,more⟩ := bind_read more
  obtain ⟨_,zero,more⟩ := bind_read more
  obtain ⟨rows,read,more⟩ := bind_read more
  obtain ⟨_,ordered,last⟩ := bind_read more
  obtain ⟨_,properties,h⟩ := bind_read last
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst md
  refine ⟨?_,entry⟩
  obtain ⟨rfl,valid⟩ := read_declarations read
  have boundary : f.table ≠ 0 → Partitioned f := by
    intro present
    exact (orderedBindings_iff f).mp (by
      simpa [present,show (ReadMode.reference == .certificate) = false by rfl] using checked ordered)
  refine ⟨rfl,rfl,rfl,rfl,of_decide_eq_true (((Bool.and_eq_true _ _).mp (checked limit)).1),?_,?_,boundary,⟨strings,entry,properties⟩,⟨strings,entry,rfl⟩,groups,ordinary⟩
  · have z := checked zero
    by_cases absent : f.table = 0
    · left
      simpa [absent,show (ReadMode.reference != .certificate) = true by rfl] using z
    right
    cases h : f.symbols[0]? <;> simp [absent,h,show (ReadMode.reference == .certificate) = false by rfl] at z ⊢
    exact z
  intro i sym found
  exact valid (i,sym) (List.mk_mem_indexed_iff_getElem?.mpr (by simpa using found))

theorem indexed_declarations {file b f md} (ok : catalogue file b .reference f = .ok md) :
    IndexedDeclarations file b f md.object :=
  (catalogue_directory ok).1

theorem metadata_names {file b f md} (ok : metadata file b .reference f = .ok md) :
    f.sections[sectionNames b]? = some md.strings := by
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨m,read,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,eq⟩ := bind_read more
  cases eq
  exact (catalogue_directory read).2

/-- The full decoder excludes catalogue-only rows in any selected file. -/
structure Declarations (file : Nat) (b : ByteArray) (f : FileInfo) (o : Object) : Prop
    extends IndexedDeclarations file b f o where
  bounds : ∀ (i : Nat) sym, f.symbols[i]? = some sym → Bounds f sym

theorem declarations {file b f md} (ok : metadata file b .reference f = .ok md) :
    Declarations file b f md.object := by
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨m,read,more⟩ := bind_read ok
  obtain ⟨_,test,more⟩ := bind_read more
  obtain ⟨_,_,eq⟩ := bind_read more
  cases eq
  have rows := indexed_declarations read
  refine ⟨rows,?_⟩
  intro i sym found
  have all : f.symbols.toList.all ordinaryKind := by
    simpa [show (ReadMode.reference != .reference) = false by rfl] using checked test
  exact rows.ordinaryBounds i sym found (List.all_eq_true.mp all sym
    (List.mem_of_getElem? (i := i) (by simpa using found)))

variable {file : Nat} {b : ByteArray} {f : FileInfo} {o : Object}

theorem Declarations.definition (h : Declarations file b f o) (d : Defn) :
    d ∈ o.defs ↔ ∃ (i : Nat) (sym : Symbol), f.symbols[i]? = some sym ∧ defines f sym ∧
      fromSymbol file i sym = d := by
  rw [h.definitions,declarationRows,List.mem_filterMap]
  constructor
  · rintro ⟨row,member,found⟩
    obtain ⟨⟨i,sym⟩,atRow,rfl⟩ := List.mem_map.mp member
    refine ⟨i,sym,?_,?_⟩
    · simpa using List.mk_mem_indexed_iff_getElem?.mp atRow
    · simpa [declaration] using found
  · rintro ⟨i,sym,atRow,yes,rfl⟩
    refine ⟨_,List.mem_map.mpr ⟨(i,sym),List.mk_mem_indexed_iff_getElem?.mpr ?_,rfl⟩,?_⟩
    · simpa using atRow
    · simp [declaration,yes]

theorem Declarations.reference (h : Declarations file b f o) (r : Ref) :
    r ∈ o.refs ↔ ∃ (i : Nat) (sym : Symbol), f.symbols[i]? = some sym ∧ demands sym ∧
      Ref.mk (key sym.name) (sym.binding == 2) = r := by
  rw [h.references,declarationRows,List.mem_filterMap]
  constructor
  · rintro ⟨row,member,found⟩
    obtain ⟨⟨i,sym⟩,atRow,rfl⟩ := List.mem_map.mp member
    refine ⟨i,sym,?_,?_⟩
    · simpa using List.mk_mem_indexed_iff_getElem?.mp atRow
    · simpa [declaration] using found
  · rintro ⟨i,sym,atRow,yes,rfl⟩
    refine ⟨_,List.mem_map.mpr ⟨(i,sym),List.mk_mem_indexed_iff_getElem?.mpr ?_,rfl⟩,?_⟩
    · simpa using atRow
    · simp [declaration,yes]

end LinkObjects
