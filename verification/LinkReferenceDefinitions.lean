import LinkReferenceTables

/-! Connect the binding problem to section and symbol rows of the inputs.
The list equalities retain order and multiplicities for weak and strong ties. -/
namespace LinkObjects
open LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def defines (f : FileInfo) (sym : Symbol) : Bool :=
  if sym.sect == shnAbs then sym.binding != 0 || sym.kind != 4
  else sym.sect != 0 && (sym.binding != 0 ||
    f.sections[sym.sect]?.any (fun sec => sec.flags &&& 2 != 0))

def demands (sym : Symbol) : Bool := sym.sect == 0 && sym.binding != 0

def declaration (file : Nat) (f : FileInfo) (row : Nat × Symbol) : Declaration :=
  let (i,sym) := row
  (if defines f sym then some (fromSymbol file i sym) else none,
    if demands sym then some ⟨key sym.name,sym.binding == 2⟩ else none)

def Bounds (f : FileInfo) (sym : Symbol) : Prop :=
  (sym.binding = 0 ∨ ((sym.binding = 1 ∨ sym.binding = 2) ∧ sym.name ≠ []) ∧ sym.kind ≤ 2) ∧
  (defines f sym → sym.other = 0 ∧ sym.kind ≤ 3 ∧
    (sym.sect = shnAbs ∨ (∃ sec, f.sections[sym.sect]? = some sec ∧ sym.value + sym.size ≤ sec.size) ∨
      sym.sect = shnCommon ∧ sym.binding = 1 ∧ sym.kind = 1 ∧ sym.size > 0 ∧
        sym.value > 0 ∧ maxAlignment % sym.value = 0))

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
      have sh : sym.sect = shnAbs := by simpa [mode] using absolute
      split at ok
      · rename_i label
        simp [pure,Except.pure] at ok
        simp [declaration,defines,demands,Bounds,local',sh,beq_iff_eq.mp label,ok.symm]
      · rename_i constant
        obtain ⟨_,check,last⟩ := bind_read ok
        have other := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (checked check)).2
        have kind : sym.kind ≤ 3 := by
          have h := checked check
          simp at h
          omega
        simp [pure,Except.pure] at last
        simp [declaration,defines,demands,Bounds,local',sh,kind,other,show sym.kind ≠ 4 by simpa using constant,last.symm]
    rename_i ordinary
    have nonabs : sym.sect ≠ shnAbs := by simpa [mode] using ordinary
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
          refine ⟨?_,.inl local',fun _ => ⟨beq_iff_eq.mp fit.2,fit.1.2,.inr (.inl ⟨sec,member,fit.1.1.2⟩)⟩⟩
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
      simp [declaration,defines,demands,Bounds,local',empty,shnAbs,ok.symm]
  · rename_i notLoc
    have global : sym.binding ≠ 0 := by simpa using notLoc
    obtain ⟨_,check,next⟩ := bind_read ok
    have ordinary := checked check
    simp at ordinary
    have binding : (sym.binding = 1 ∨ sym.binding = 2) ∧ sym.name ≠ [] := ordinary.1.1
    split at next
    · rename_i undef
      have idx := beq_iff_eq.mp undef
      simp [pure,Except.pure] at next
      refine ⟨?_,.inr ⟨binding,ordinary.2⟩,by simp [defines,idx,shnAbs]⟩
      simp [declaration,defines,demands,global,idx,shnAbs,next.symm]
    · rename_i nonzero
      have idx : sym.sect ≠ 0 := by simpa using nonzero
      split at next
      · rename_i constant
        have sh : sym.sect = shnAbs := by simpa [mode] using constant
        simp [pure,Except.pure] at next
        refine ⟨?_,.inr ⟨binding,ordinary.2⟩,fun _ => ⟨ordinary.1.2,by omega,.inl sh⟩⟩
        simp [declaration,defines,demands,global,sh,shnAbs,next.symm]
      rename_i sect
      have nonabs : sym.sect ≠ shnAbs := by simpa [mode] using sect
      split at next
      · rename_i common
        have sh : sym.sect = shnCommon := by simpa [mode] using common
        obtain ⟨_,test,last⟩ := bind_read next
        have fit := checked test
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at fit
        simp [pure,Except.pure] at last
        refine ⟨?_,.inr ⟨binding,ordinary.2⟩,fun _ => ⟨ordinary.1.2,by omega,.inr (.inr ⟨sh,fit⟩)⟩⟩
        simp [declaration,defines,demands,global,idx,nonabs,last.symm]
      split at next <;> try contradiction
      rename_i sec member
      obtain ⟨_,test,last⟩ := bind_read next
      have fit := of_decide_eq_true (checked test)
      simp [pure,Except.pure] at last
      refine ⟨?_,.inr ⟨binding,ordinary.2⟩,fun _ => ⟨ordinary.1.2,by omega,.inr (.inl ⟨sec,member,fit⟩)⟩⟩
      simp [declaration,defines,demands,global,idx,nonabs,last.symm]

private theorem read_declarations {file f rows} {xs : List (Nat × Symbol)}
    (ok : xs.mapM (readDeclaration file .reference f) = .ok rows) :
    rows = xs.map (declaration file f) ∧ ∀ row ∈ xs, Bounds f row.2 := by
  induction xs generalizing rows with
  | nil => simp [pure,Except.pure] at ok; simp [ok]
  | cons x xs ih =>
    rcases x with ⟨i,sym⟩
    rw [List.mapM_cons] at ok
    obtain ⟨d,hd,rest⟩ := bind_read ok
    obtain ⟨ys,tail,h⟩ := bind_read rest
    change Except.ok (ε := String) (d :: ys) = _ at h
    cases h
    obtain ⟨entry,valid⟩ := row_exact hd
    obtain ⟨eq,checked⟩ := ih tail
    exact ⟨by simp [entry,eq],List.forall_mem_cons.mpr ⟨valid,checked⟩⟩

def declarationRows (file : Nat) (f : FileInfo) :=
  f.symbols.toList.indexed.map (declaration file f)

structure Declarations (file : Nat) (b : ByteArray) (f : FileInfo) (o : Object) : Prop where
  definitions : o.defs = (declarationRows file f).filterMap Prod.fst
  references : o.refs = (declarationRows file f).filterMap Prod.snd
  fileSlot : o.fileSlot = some file
  count : f.symbols.size ≤ 2^32
  zero : ∃ sym, f.symbols[0]? = some sym ∧ nullEntry b f sym
  bounds : ∀ (i : Nat) sym, f.symbols[i]? = some sym → Bounds f sym
  groups : (f.sections.toList.filter fun s => s.kind == 17).mapM (readGroup file b f) = .ok o.groups

theorem declarations {file b f md} (ok : metadata file b .reference f = .ok md) :
    Declarations file b f md.object := by
  unfold metadata at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,groups,more⟩ := bind_read more
  obtain ⟨_,limit,more⟩ := bind_read more
  obtain ⟨_,zero,more⟩ := bind_read more
  obtain ⟨rows,read,h⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst md
  obtain ⟨rfl,valid⟩ := read_declarations read
  refine ⟨rfl,rfl,rfl,of_decide_eq_true (checked limit),?_,?_,groups⟩
  · have z := checked zero
    cases h : f.symbols[0]? <;> simp [h,show (ReadMode.reference != .reference) = false by rfl] at z ⊢
    exact z
  intro i sym found
  exact valid (i,sym) (List.mk_mem_indexed_iff_getElem?.mpr (by simpa using found))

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
