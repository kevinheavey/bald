import LinkReferenceOrigin

/-! Each decoded symbolic site has a particular ELF64 RELA row. Require
a one-to-one correspondence in table order, including repeated rows. -/
namespace LinkObjects
open LinkPlan LinkLayout Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

def Rela (b : ByteArray) (f : FileInfo) (s : Section) (pos : Nat) :=
  pos + 24 ≤ b.size ∧ ∃ t ∈ f.sections.toList,
    t.kind = 4 ∧ t.info = s.index ∧ t.link = f.table ∧ t.stride = 24 ∧ t.size % 24 = 0 ∧
    ∃ i < t.size / 24, pos = t.start + i*24

def Denotes (idx : Nat) (b : ByteArray) (f : FileInfo) (id pos : Nat) (a : Site) :=
  let index := number b (pos+12) 4
  ∃ sym, f.symbols[index]? = some sym ∧
    a.owner = id ∧ a.offset = number b pos 8 ∧
    kindOf (number b (pos+8) 4) = .ok a.kind ∧
    a.key = some (if sym.binding = 0 then localKey idx index else key sym.name) ∧
    a.addend = signed64 (number b (pos+16) 8) ∧
    a.weakUndef = (weakZero sym)

def ZeroRow (b : ByteArray) (id pos : Nat) (a : Site) :=
  number b (pos+12) 4 = 0 ∧
  a.owner = id ∧ a.offset = number b pos 8 ∧
  kindOf (number b (pos+8) 4) = .ok a.kind ∧ a.key = none ∧
  a.addend = signed64 (number b (pos+16) 8) ∧ a.weakUndef = false

def Record (idx : Nat) (b : ByteArray) (f : FileInfo) (id pos : Nat) (a : Site) :=
  ZeroRow b id pos a ∨ (number b (pos+12) 4 ≠ 0 ∧ Denotes idx b f id pos a)

theorem Record.owner {idx b f id pos a} (row : Record idx b f id pos a) : a.owner = id := by
  rcases row with ⟨_,eq,_⟩ | ⟨_,_,_,eq,_⟩ <;> exact eq

def Rows (idx : Nat) (b : ByteArray) (f : FileInfo) (s : Section) (id : Nat) (rs : List Site) :=
  let ps := rowOffsets f s
  (∀ pos, pos ∈ ps ↔ Rela b f s pos) ∧
  rs.length = ps.length ∧
  ∀ (i pos : Nat), ps[i]? = some pos → ∃ a, rs[i]? = some a ∧ Record idx b f id pos a

theorem row_fields {idx b f s id pos a}
    (ok : readRow .reference idx b f s id pos = .ok (.inl a)) :
    Record idx b f id pos a := by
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
  have keyEq : k = if sym.binding = 0 then localKey idx (number b (pos+12) 4) else key sym.name := by
    unfold rowKey at name
    split at name <;> rename_i h <;> obtain ⟨_,_,same⟩ := bind_read name <;>
      simp [pure,Except.pure,show (ReadMode.reference == .reference) = true by rfl] at same h <;> simp [h,same]
  change Except.ok (α := RelocRow) (ε := String) (.inl
    ⟨id,number b pos 8,kind,some k,signed64 (number b (pos+16) 8),
      weakZero sym⟩) = .ok (.inl a) at same
  simp only [Except.ok.injEq,Sum.inl.injEq] at same
  subst a
  simp only [Denotes]
  refine ⟨sym,found,trivial,trivial,code,?_,trivial,rfl⟩
  exact congrArg Option.some keyEq

private theorem ordinary_rows {idx b f s id} {ps : List Nat} {rows : List RelocRow}
    (read : ps.mapM (readRow .reference idx b f s id) = .ok rows)
    (only : rows.filterMap Sum.getRight? = []) :
    let rs := rows.filterMap Sum.getLeft?
    rs.length = ps.length ∧
    ∀ (i pos : Nat), ps[i]? = some pos → ∃ a, rs[i]? = some a ∧ Record idx b f id pos a := by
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
    s.kind = 1 ∧ s.start + s.size ≤ b.size ∧
    ∃ rs, p.block.sites = completeSites b s p.block.id rs [] ∧ Rows idx b f s p.block.id rs := by
  obtain ⟨_,file,sec,_,_,_,ty,_,ok⟩ := src
  simp [init] at ty
  refine ⟨ty,extent file sec (.inl ty),?_⟩
  dsimp only [sitesOf] at ok
  simp only [ty,show ((1 : Nat) == 8) = false by decide,Bool.false_eq_true,ite_false] at ok
  obtain ⟨_,checks,more⟩ := bind_read ok
  obtain ⟨rows,read,result⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at result
  refine ⟨rows.filterMap Sum.getLeft?,by rw [← result.1,result.2],?_,ordinary_rows read result.2⟩
  have valid := List.all_eq_true.mp (checked checks)
  intro pos
  constructor
  · intro m
    obtain ⟨t,atTable,j⟩ := List.mem_flatMap.mp m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp j
    have ht := valid t atTable
    simp only [Bool.and_eq_true,beq_iff_eq] at ht
    obtain ⟨⟨⟨kind,width⟩,size⟩,link⟩ := ht
    have table := List.mem_filter.mp atTable
    have raw := extent file table.1 (.inr (.inl kind))
    have inside := List.mem_range.mp mi
    exact ⟨by omega,t,table.1,kind,by simpa [kind] using table.2,link,width,size,i,inside,rfl⟩
  · rintro ⟨_,t,mem,kind,info,_,_,_,i,bound,rfl⟩
    exact List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨mem,by simp [kind,info]⟩,
      List.mem_map.mpr ⟨i,List.mem_range.mpr bound,rfl⟩⟩

theorem Rows.record {idx b f s id rs} (rows : Rows idx b f s id rs)
    {a : Site} (mem : a ∈ rs) :
    ∃ pos, Rela b f s pos ∧ Record idx b f id pos a := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  have h : i < (rowOffsets f s).length := rows.2.1 ▸ hi
  obtain ⟨x,eq,known⟩ := rows.2.2 i _ (List.getElem?_eq_getElem h)
  have same := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans eq)
  exact ⟨_,(rows.1 _).mp (List.getElem_mem h),same.symm ▸ known⟩

end LinkObjects
