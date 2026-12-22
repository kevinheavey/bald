import LinkReferenceOrigin

/-! Each decoded symbolic site has a particular ELF64 RELA row. Require
a one-to-one correspondence in table order, including repeats, after
skipping only zero-width NONE records. -/
namespace LinkObjects
open LinkPlan LinkLayout Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

def Rela (b : ByteArray) (f : FileInfo) (s : Section) (pos : Nat) :=
  pos + 24 ≤ b.size ∧ ∃ t ∈ f.sections.toList,
    t.kind = 4 ∧ t.info = s.index ∧ t.link = f.table ∧ t.stride = 24 ∧ t.size % 24 = 0 ∧
    ∃ i < t.size / 24, pos = t.start + i*24

def DenotesAt (dst : Nat) (idx : Nat) (b : ByteArray) (f : FileInfo) (id pos : Nat) (a : Site) :=
  let index := number b (pos+12) 4
  ∃ sym, f.symbols[index]? = some sym ∧
    a.owner = id ∧ a.offset = dst ∧
    kindOf (number b (pos+8) 4) = .ok a.kind ∧
    a.key = some (if sym.binding = 0 then localKey idx index else key sym.name) ∧
    a.addend = signed64 (number b (pos+16) 8) ∧
    a.weakUndef = (weakZero sym)

def ZeroRow (b : ByteArray) (id pos : Nat) (a : Site) :=
  number b (pos+12) 4 = 0 ∧
  a.owner = id ∧ a.offset = number b pos 8 ∧
  kindOf (number b (pos+8) 4) = .ok a.kind ∧ a.key = none ∧
  a.addend = signed64 (number b (pos+16) 8) ∧ a.weakUndef = false

def RecordAt (dst : Nat) (idx : Nat) (b : ByteArray) (f : FileInfo) (id pos : Nat) (a : Site) :=
  ZeroRow b id pos a ∨ (number b (pos+12) 4 ≠ 0 ∧ DenotesAt dst idx b f id pos a)

/-- For writers operating directly on the original RELA offsets. -/
abbrev Record (idx : Nat) (b : ByteArray) (f : FileInfo) (id pos : Nat) :=
  RecordAt (number b pos 8) idx b f id pos

theorem RecordAt.owner {dst idx b f id pos a} (row : RecordAt dst idx b f id pos a) : a.owner = id := by
  rcases row with ⟨_,eq,_⟩ | ⟨_,_,_,eq,_⟩ <;> exact eq

/-- A relocation against STN_UNDEF can lack a key, but it still
writes a computed field. It cannot be treated as a literal byte. -/
theorem RecordAt.nonliteral {dst idx b f id pos a} (row : RecordAt dst idx b f id pos a) :
    a.kind ≠ .literal := by
  have code : kindOf (number b (pos+8) 4) = .ok a.kind := by
    rcases row with ⟨_,_,_,h,_⟩ | ⟨_,_,_,_,_,h,_⟩ <;> exact h
  intro h
  rw [h] at code
  unfold kindOf at code
  split at code <;> cases code

def Rows (idx : Nat) (b : ByteArray) (f : FileInfo) (s : Section) (id : Nat) (rs : List Site) :=
  let ps := activeRows b s (rowOffsets f s)
  (∀ pos, pos ∈ rowOffsets f s ↔ Rela b f s pos) ∧
  rs.length = ps.length ∧
  ∀ (i pos : Nat), ps[i]? = some pos → ∃ a, rs[i]? = some a ∧ RecordAt (LinkLegacy.destination b f s pos) idx b f id pos a

theorem row_key {idx f index sym k} (name : rowKey .reference idx f index sym = .ok k) :
    k = if sym.binding = 0 then localKey idx index else key sym.name := by
  unfold rowKey at name
  split at name <;> rename_i h <;> obtain ⟨_,_,same⟩ := bind_read name <;>
    simp [pure,Except.pure,show (ReadMode.reference == .reference) = true by rfl] at same h <;>
      simp [h,same]

theorem row_fields {idx b f s id pos a}
    (ok : readRow .reference idx b f s id pos = .ok (.inl a)) :
    RecordAt (LinkLegacy.destination b f s pos) idx b f id pos a := by
  dsimp only [readRow] at ok
  split at ok <;> try contradiction
  rename_i sym found
  obtain ⟨kind,code,rest⟩ := bind_read ok
  obtain ⟨_,_,branch⟩ := bind_read rest
  have mode : (ReadMode.reference == .reference) = true := rfl
  split at branch
  · rename_i zero
    simp only [mode,Bool.true_and,beq_iff_eq] at zero
    simp only [pure,Except.pure,Except.ok.injEq,Sum.inl.injEq] at branch
    subst a
    left
    simp only [ZeroRow]
    refine ⟨zero,?_,?_,code,?_,?_,?_⟩ <;> trivial
  rename_i nonzero
  simp only [mode,Bool.true_and,beq_iff_eq] at nonzero
  refine .inr ⟨nonzero,?_⟩
  obtain ⟨k,name,same⟩ := bind_read branch
  have keyEq := row_key name
  change Except.ok (α := RelocRow) (ε := String) (.inl
    ⟨id,LinkLegacy.destination b f s pos,kind,some k,signed64 (number b (pos+16) 8),
      weakZero sym⟩) = .ok (.inl a) at same
  simp only [Except.ok.injEq,Sum.inl.injEq] at same
  subst a
  simp only [DenotesAt]
  refine ⟨sym,found,trivial,trivial,code,?_,trivial,rfl⟩
  exact congrArg Option.some keyEq

private theorem ordinary_rows {idx b f s id} {ps : List Nat} {rows : List RelocRow}
    (read : ps.mapM (readRow .reference idx b f s id) = .ok rows)
    (only : rows.filterMap Sum.getRight? = []) :
    let rs := rows.filterMap Sum.getLeft?
    rs.length = ps.length ∧
    ∀ (i pos : Nat), ps[i]? = some pos → ∃ a, rs[i]? = some a ∧ RecordAt (LinkLegacy.destination b f s pos) idx b f id pos a := by
  induction ps generalizing rows with
  | nil => simp [pure,Except.pure] at read; simp [read]
  | cons p ps ih =>
    rw [List.mapM_cons] at read
    obtain ⟨row,src,rest⟩ := bind_read read
    obtain ⟨tail,mapped,eq⟩ := bind_read rest
    change Except.ok (ε := String) (row :: tail) = _ at eq
    cases eq
    cases row with
    | inr => simp [Sum.getRight?] at only
    | inl a =>
      have recurs := ih mapped (by simpa only [List.filterMap_cons,Sum.getRight?] using only)
      simp only [List.filterMap_cons,Sum.getLeft?,List.length_cons]
      refine ⟨congrArg Nat.succ recurs.1,?_⟩
      intro i pos m
      cases i with
      | zero =>
        simp at m
        subst pos
        exact ⟨a,by simp,row_fields src⟩
      | succ i => simpa only [List.getElem?_cons_succ] using recurs.2 i pos m

theorem exact_rows {inputs p idx b f s}
    (src : Origin inputs p idx b f s) (init : p.zeroFill = false) :
    LinkArrays.initialized s.kind ∧ s.start + s.size ≤ b.size ∧
    ∃ rs, p.block.sites = completeSites b s p.block.id rs [] ∧ Rows idx b f s p.block.id rs := by
  obtain ⟨_,file,sec,_,_,_,ty,_,ok⟩ := src
  simp [init] at ty
  have kind := ty
  unfold LinkArrays.initialized at kind
  have span := (input_extent file sec (by omega)).2
  refine ⟨ty,by omega,?_⟩
  dsimp only [sitesOf,readSites] at ok
  simp only [show (s.kind == 8) = false by simp; omega,Bool.false_eq_true,ite_false] at ok
  obtain ⟨_,checks,more⟩ := bind_read ok
  obtain ⟨rows,read,result⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at result
  refine ⟨rows.filterMap Sum.getLeft?,by rw [← result.1,result.2],?_,ordinary_rows read result.2⟩
  have valid := List.all_eq_true.mp (checked checks)
  intro pos
  constructor
  · intro m
    obtain ⟨t,atTable,j⟩ := List.mem_flatMap.mp m
    have ht := valid t atTable
    simp only [Bool.and_eq_true,beq_iff_eq] at ht
    obtain ⟨⟨⟨kind,width⟩,size⟩,link⟩ := ht
    simp only [kind,beq_self_eq_true,ite_true] at j
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp j
    have table := List.mem_filter.mp atTable
    have raw := extent file table.1 (.inr (.inl kind))
    have inside := List.mem_range.mp mi
    exact ⟨by omega,t,table.1,kind,by simpa [Section.relocations,kind] using table.2,link,width,size,i,inside,rfl⟩
  · rintro ⟨_,t,mem,kind,info,_,_,_,i,bound,rfl⟩
    refine List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨mem,by simp [Section.relocations,kind,info]⟩,?_⟩
    simp only [kind,beq_self_eq_true,ite_true]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr bound,rfl⟩

theorem Rows.record {idx b f s id rs} (rows : Rows idx b f s id rs)
    {a : Site} (mem : a ∈ rs) :
    ∃ pos, Rela b f s pos ∧ RecordAt (LinkLegacy.destination b f s pos) idx b f id pos a := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  have h : i < (activeRows b s (rowOffsets f s)).length := rows.2.1 ▸ hi
  obtain ⟨x,eq,known⟩ := rows.2.2 i _ (List.getElem?_eq_getElem h)
  have same := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans eq)
  exact ⟨_,(rows.1 _).mp (List.mem_filter.mp (List.getElem_mem h)).1,same.symm ▸ known⟩

variable {b : ByteArray} {f : FileInfo} {sec : Section} {idx id : Nat}

/-- The sequence of decoded RELA entries retains all physical positions.
Exactly the marker entries have no corresponding field in the image. -/
inductive Records (b : ByteArray) (f : FileInfo) (sec : Section) (idx id : Nat) :
    List Nat → List Site → Prop
  | nil : Records b f sec idx id [] []
  | marker {pos ps rs} : Rela b f sec pos → skipRow b sec pos = true →
      Records b f sec idx id ps rs → Records b f sec idx id (pos :: ps) rs
  | cons {pos a ps rs} : (Rela b f sec pos ∧ RecordAt (LinkLegacy.destination b f sec pos) idx b f id pos a) →
      Records b f sec idx id ps rs → Records b f sec idx id (pos :: ps) (a :: rs)

private theorem records {ps : List Nat} {rs : List Site}
    (physical : ∀ pos ∈ ps, Rela b f sec pos)
    (len : rs.length = (activeRows b sec ps).length)
    (each : ∀ (i pos : Nat), (activeRows b sec ps)[i]? = some pos →
      ∃ a, rs[i]? = some a ∧ RecordAt (LinkLegacy.destination b f sec pos) idx b f id pos a) :
    Records b f sec idx id ps rs := by
  induction ps generalizing rs with
  | nil =>
    have e : rs = [] := List.eq_nil_of_length_eq_zero len
    subst rs
    exact .nil
  | cons pos ps ih =>
    have more : ∀ n ∈ ps, Rela b f sec n := fun n m => physical n (List.mem_cons_of_mem _ m)
    have valid := physical pos List.mem_cons_self
    cases ignore : skipRow b sec pos with
    | true =>
      have eq : activeRows b sec (pos :: ps) = activeRows b sec ps := by simp [activeRows,ignore]
      rw [eq] at len each
      exact .marker valid ignore (ih more len each)
    | false =>
      have eq : activeRows b sec (pos :: ps) = pos :: activeRows b sec ps := by simp [activeRows,ignore]
      rw [eq] at len each
      cases rs with
      | nil => simp at len
      | cons a rest =>
        obtain ⟨x,h,row⟩ := each 0 pos rfl
        have same : a = x := Option.some.inj h
        subst x
        exact .cons ⟨valid,row⟩ (ih more (Nat.succ.inj len) (fun i p atPos => by
          simpa using each (i+1) p (by simpa using atPos)))

theorem Rows.ordered {rs : List Site} (rows : Rows idx b f sec id rs) :
    Records b f sec idx id (rowOffsets f sec) rs :=
  records (fun pos m => (rows.1 pos).mp m) rows.2.1 rows.2.2

theorem RecordAt.active {dst pos a} (row : RecordAt dst idx b f id pos a) :
    skipRow b sec pos = false := by
  have k : kindOf (number b (pos+8) 4) = .ok a.kind := by
    rcases row with ⟨_,_,_,h,_⟩ | ⟨_,_,_,_,_,h,_⟩ <;> exact h
  have ne : number b (pos+8) 4 ≠ 0 := by
    intro z
    rw [z] at k
    contradiction
  simp [skipRow,ne]

theorem Records.count {ps : List Nat} {rs : List Site}
    (h : Records b f sec idx id ps rs) :
    rs.length + (ps.filter (skipRow b sec)).length = ps.length := by
  induction h with
  | nil => rfl
  | marker _ nop _ ih => simp [nop]; omega
  | cons row _ ih => simp [row.2.active (sec := sec)]; omega

end LinkObjects
