import LinkReferenceExports
import LinkReferenceGroups

/-! In the other direction, every published global describes a winner.
A reader can use any matching global row, even in a file also containing
local symbols with that spelling. -/
namespace LinkReference
open LinkObjects LinkLayout LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Request} {j : Job} {out : ByteArray}

/-- Assignment values use the zero relocation base. Their ELF section
association is determined independently, by the winning name. -/
def SectionOf (j : Job) (id number k : Nat) :=
  (id ∈ j.absoluteIds ∧ number = if id = 0 then j.options.assignmentIndex k else inputAbs) ∨
    ∃ s ∈ slots j, s.part.block.id = id ∧ number = s.index + 1

def Details (j : Job) (d : Defn) (sym : Objects.Symbol) :=
  sym.value = target (layout j) d ∧ sym.size = d.size ∧
    sym.binding = d.binding ∧ sym.kind ≤ 2 ∧ sym.sect ≠ 0 ∧
    sym.kind = d.kind ∧ (sym.binding = 1 ∨ sym.binding = 2 ∨ (sym.binding = 10 ∧ sym.kind = 1)) ∧ SectionOf j d.sectionId sym.sect d.key

def Published (j : Job) (sym : Objects.Symbol) :=
  ∃ d, lookup j.source.input (key sym.name) = some d ∧
    Details j d sym

theorem published_label (ok : prepare r = .ok j) (file : Executable j out)
    {s : Symbol} (m : s ∈ labels j) (global : s.decoded.binding ≠ 0) :
    Published j s.decoded := by
  have model := implements file (supported ok)
  rcases List.mem_append.mp m with m | assign
  · rcases List.mem_append.mp m with m | constant
    · obtain ⟨t,mem,label⟩ := List.mem_flatMap.mp m
      obtain ⟨sym,atSym,eq⟩ := List.mem_filterMap.mp label
      split at eq
      case isFalse => cases eq
      rename_i matched
      cases eq
      change sym.binding ≠ 0 at global
      have part := slot_part mem
      obtain ⟨_,_,_,_,parts⟩ := prepared ok
      have ordinary : (sym.binding = 1 ∨ sym.binding = 2 ∨ (sym.binding = 10 ∧ sym.kind = 1)) ∧ sym.kind ≤ 2 := by
        rcases parts _ part with ⟨c,_,eq⟩ | ⟨_,_,_,sec,_,read,atSec,_,_,_,_,⟨_,parsed,cs,q,real,adjusted⟩,_⟩
        · rw [eq] at atSym
          obtain rfl := List.mem_singleton.mp atSym
          change (17 / 16 = 1 ∨ 17 / 16 = 2 ∨ (17 / 16 = 10 ∧ 17 % 16 = 1)) ∧ 17 % 16 ≤ (2:Nat)
          decide
        rw [adjusted, show (Part.realign cs q).labels = q.labels from rfl,
          (part_labels (tables read) real).2] at atSym
        obtain ⟨n,row⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp atSym).1
        rw [Array.getElem?_toList] at row
        have info := ((declarations parsed).bounds n sym row).1.resolve_left global
        obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp atSec
        rw [Array.getElem?_toList] at pos
        have lim := Nat.lt_trans (Array.getElem?_eq_some_iff.mp pos).choose (tables read).2.1
        have idx := ((tables read).2.2.1 _ _ pos).2.1
        have matchedSection := (List.mem_filter.mp atSym).2
        simp at matchedSection
        exact ⟨info.1.1,info.2.ordinary (by apply LinkIndex.physical; omega)⟩
      simp only [labelMatchesBy,beq_iff_eq,ite_eq_right global,Option.any_eq_true,
        Bool.and_eq_true] at matched
      obtain ⟨d,win,⟨⟨⟨id,value⟩,size⟩,binding⟩,kind⟩ := matched
      refine ⟨d,win,?_,size.symm,binding.symm,ordinary.2,Nat.succ_ne_zero _,kind.symm,
        ordinary.1,.inr ⟨t,mem,id.symm,rfl⟩⟩
      · change t.base.address + sym.value = _
        rw [target,id,address file.2.placed mem,value]
    obtain ⟨c,mem,eq⟩ := List.mem_filterMap.mp constant
    split at eq <;> cases eq
    change c.symbol.binding ≠ 0 at global
    obtain ⟨⟨ms,archive,idx,b,f,i,slot,read,row,abs,_,defn⟩,win,addr,size⟩ := absolute_target ok model mem
    obtain ⟨_,loaded,_,_,_,_,files⟩ := input_declarations ok
    rw [archive] at loaded
    cases loaded
    obtain ⟨_,_,_,parsed,_,decl,_⟩ := files _ _ slot
    rw [read] at parsed
    cases parsed
    have ordinary := (decl.ordinaryBounds i c.symbol row (by simp [ordinaryKind,abs])).1.resolve_left global
    refine ⟨c.defn,?_,addr.symm,size.symm,?_,ordinary.2.ordinary (by rw [abs]; decide),by change inputAbs ≠ 0; decide,
      ?_,ordinary.1.1,.inl ⟨?_,?_⟩⟩
    · have nm : c.defn.key = key c.symbol.name := by rw [defn]; simp [fromSymbol,global]
      rw [nm] at win
      exact win
    · rw [defn]; rfl
    · rw [defn]; simp [fromSymbol,abs,isCommon,inputAbs,inputCommon,inputLargeCommon]; rfl
    · rw [Job.absoluteIds,List.mem_eraseDups]
      exact List.mem_append_right _ (List.mem_map_of_mem mem)
    · have nz : c.defn.sectionId ≠ 0 := by
        rw [defn]
        simp only [fromSymbol,abs,inputAbs]
        unfold LinkIndex.stride at *
        omega
      rw [ite_eq_right nz]
      rfl
  obtain ⟨v,assigned,rfl⟩ := List.mem_map.mp assign
  have zero := assignment_base assigned
  rw [options_eq ok] at assigned
  refine ⟨_,assignment_wins ok assigned,?_,rfl,by change (16:Nat) / 16 = 1; decide,
    ?_,v.nonzero,by change (16:Nat) % 16 = 0; decide,
    .inl (by change (16:Nat) / 16 = 1; decide),.inl ⟨zero,?_⟩⟩
  · change v.value = (atId (layout j) 0).address + v.value
    rw [model.1.2.1.1 _ zero,Nat.zero_add]
  · change (16:Nat) % 16 ≤ 2
    decide
  · rw [options_eq ok]
    exact assignment_index ok assigned

theorem label_other {s : Symbol} (m : s ∈ labels j) : s.other = j.other s.name s.info := by
  rcases List.mem_append.mp m with m | assign
  · rcases List.mem_append.mp m with m | constant
    · obtain ⟨⟨_,_⟩,_,atPart⟩ := List.mem_flatMap.mp m
      obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp atPart
      split at eq <;> cases eq
      rfl
    obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp constant
    split at eq <;> cases eq
    rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp assign
  simp only [assignedLabel,label]

theorem row_binding {i : Nat} {sym : Objects.Symbol}
    (row : (outputTables j).decoded.symbols[i]? = some sym) :
    sym.other = j.other sym.name sym.info ∧ (i < (outputTables j).firstGlobal ↔ sym.binding = 0) := by
  simp only [OutputTables.decoded,List.getElem?_toArray,List.getElem?_map,
    Option.map_eq_some_iff] at row
  obtain ⟨s,atRow,rfl⟩ := row
  refine ⟨?_,global_boundary atRow⟩
  cases i with
  | zero =>
    simp [outputTables] at atRow
    subst s
    rfl
  | succ n =>
    rw [← List.getElem?_tail] at atRow
    exact label_other ((output_labels j).mp (List.mem_of_getElem? atRow))

theorem published_global (ok : prepare r = .ok j) (file : Executable j out)
    {i : Nat} {sym : Objects.Symbol} (row : (outputTables j).decoded.symbols[i]? = some sym)
    (global : (outputTables j).firstGlobal ≤ i) : Published j sym := by
  simp only [OutputTables.decoded,List.getElem?_toArray,List.getElem?_map,
    Option.map_eq_some_iff] at row
  obtain ⟨s,atRow,rfl⟩ := row
  have ext : s.decoded.binding ≠ 0 := fun h => Nat.not_lt_of_ge global ((global_boundary atRow).mpr h)
  apply published_label ok file _ ext
  apply (output_labels j).mp
  cases i with
  | zero => simp [outputTables] at global
  | succ n =>
    apply List.mem_of_getElem? (i := n)
    rwa [List.getElem?_tail]

/-- For a live external use, searching only the global rows of
the resulting image is equivalent to resolving the input name. -/
theorem lookup_image (ok : prepare r = .ok j) (file : Executable j out)
    {a : Site} {k : Nat} (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some k) (ext : external k) :
    (lookup j.source.input k).isSome ↔ ∃ i sym,
      (outputTables j).decoded.symbols[i]? = some sym ∧
      (outputTables j).firstGlobal ≤ i ∧ key sym.name = k := by
  constructor
  · intro bound
    obtain ⟨d,win⟩ := Option.isSome_iff_exists.mp bound
    obtain ⟨i,sym,row,first,nm,_⟩ := winner_row ok file (retains_target ok live named win) ext win
    exact ⟨i,sym,row,first,nm⟩
  rintro ⟨i,sym,row,first,rfl⟩
  obtain ⟨d,win,_⟩ := published_global ok file row first
  simp [win]

end LinkReference
