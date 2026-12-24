import ReaderSlots
import ExpandKeeps
import BaldStage
import LinkCrelProofs

/-! The rows of a loaded section are the ones that the reference reads. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun
namespace bald_input_parse
open bald_elf_abi (Shdr Rela)
open bald_input_relocations bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

/-- No table of this file is in the form of an image that Bald converted from ELF32. -/
def Wide (d : Slice Std.U8) : Prop := ∀ x, d.val[15]? = some x → x ≠ 1#u8

/-- How the reader decoded a CREL table: explicit addends stand in the table, implicit ones in the target. -/
def Decoded (q : Inputs (σ := σ)) (t : bald_input_relocations.Table) (rows : Relocations) : Prop :=
  ∃ bytes crel, bald_binary_read.slice_u64 q.data t.header.sh_offset t.header.sh_size = ok (some bytes) ∧
    bald_elf_crel.CrelTable.parse (σ := σ) bytes = ok (.Ok crel) ∧
    ((∃ x m, bald_elf_crel.CrelTable.explicit crel = ok (some x) ∧ decoded.retained q.storage crel = ok (.Ok (rows,m))) ∨
      (bald_elf_crel.CrelTable.explicit crel = ok none ∧ ∃ xs m, bald_elf_crel.CrelTable.decode crel = ok (.Ok xs) ∧
        decoded.addends q.storage q.data t.target_header q.machine false xs = ok (.Ok (rows,m))))

theorem kept_ok {α C F : Type} {i1 : anyhow.context.ext.StdError anyhow.Error} {i2 : core.fmt.Display C} {i3 : core.ops.function.FnOnce F Unit C}
    {r : core.result.Result α anyhow.Error} {f : F} {x}
    (h : core.result.Result.Insts.AnyhowContext.with_context i1 i2 i3 r f = ok (.Ok x)) : r = .Ok x := by
  unfold core.result.Result.Insts.AnyhowContext.with_context at h
  cases r with
  | Ok y => cases same h; rfl
  | Err e => cases same h

theorem residual_any {β ε ε' : Type} {inst : core.convert.From ε' ε} {r : core.result.Result Never ε} {v : β}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β inst r = ok (.Ok v)) : False := by
  cases r with
  | Ok n => exact nomatch n
  | Err e => exact residual h

/-- The rows, once decoded, are only checked. -/
macro "decoded_ " h:ident " with " made:ident : tactic =>
  `(tactic| (peel $h with r3 $made
             peel $h with r4 ctx
             peel $h with cf2 go2
             obtain ⟨p,shape,shape'⟩ | ⟨e,shape,shape'⟩ := branched.mp go2
             all_goals subst shape shape'
             case' inr => (peel $h with r1 left; cases same $h; exact (residual left).elim)
             obtain ⟨rows1,m⟩ := p
             have kept := (show Every _ (fun r => ∀ x, r.1 = .Ok x → x = rows1) from by
               paths
               all_goals (intro x e; try dsimp only at e)
               all_goals first | (cases e; done) | (cases e; rfl) | (subst e; exact (residual_any ‹_›).elim)) _ $h _ rfl
             subst kept
             cases kept_ok ctx))

theorem not_wide {d : Slice Std.U8} {o elf32} (wide : Wide d)
    (mark : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) d bald_elf_types.EI_WIDENED_ELF32 = ok o)
    (marked : core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some bald_elf_types.ELFCLASS32) = ok elf32) :
    elf32 = false := by
  have here := got mark
  have fifteen : bald_elf_types.EI_WIDENED_ELF32.val = 15 := by simp [bald_elf_types.EI_WIDENED_ELF32]
  rw [fifteen] at here
  cases o with
  | none => simpa [core.option.PartialEqOption.eq] using (same marked).symm
  | some x =>
    have other := wide x here.symm
    have := same marked
    rw [← same marked]
    simpa [core.cmp.impls.PartialEqU8.eq,bald_elf_types.ELFCLASS32] using other

theorem crel_table_gives {q : Inputs (σ := σ)} {t : bald_input_relocations.Table} {f : Found} {l : Later (σ := σ)} {r rows}
    (wide : Wide q.data) (scanned : t.graph_source = true)
    (h : crel_table (σ := σ) false q t f l = ok (.Ok rows,r)) : Decoded q t rows := by
  unfold crel_table at h
  peel h with o there
  peel h with r named
  peel h with cf go
  obtain ⟨bytes,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => peel h with r1 left; cases same h; exact (residual left).elim
  have whole : o = some bytes := by
    cases o with
    | none => cases same named
    | some b => cases same named; rfl
  subst whole
  peel h with r1 parsed
  peel h with r2 some_
  peel h with cf1 go1
  obtain ⟨crel,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
  case inr => peel h with r1 left; cases same h; exact (residual left).elim
  cases kept_ok some_
  peel h with count _c
  peel h with o1 mark
  peel h with elf32 marked
  have no := not_wide wide mark marked
  subst no
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => by cases no
  obtain ⟨_,h⟩ := h
  peel h with o2 form
  cases o2 with
  | none =>
    replace h := (tested h).resolve_left fun ⟨no,_⟩ => by simp at no
    obtain ⟨_,h⟩ := h
    decoded_ h with made
    replace made := (tested made).resolve_left fun ⟨no,_⟩ => by cases no
    obtain ⟨_,made⟩ := made
    replace made := (tested made).resolve_right fun ⟨no,_⟩ => by simp at no
    obtain ⟨_,made⟩ := made
    peel made with r4 raw
    unfold core.result.Result.and_then at made
    cases r4 with
    | Err e => cases same made
    | Ok xs => exact ⟨bytes,crel,there,parsed,.inr ⟨form,xs,_,raw,made⟩⟩
  | some x =>
    replace h := (tested h).resolve_right fun ⟨no,_⟩ => by simp at no
    obtain ⟨_,h⟩ := h
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · replace h := (tested h).resolve_right fun ⟨no,_⟩ => no scanned
      obtain ⟨_,h⟩ := h
      decoded_ h with made
      replace made := (tested made).resolve_left fun ⟨no,_⟩ => by cases no
      obtain ⟨_,made⟩ := made
      replace made := (tested made).resolve_left fun ⟨no,_⟩ => by simp at no
      exact ⟨bytes,crel,there,parsed,.inl ⟨x,_,form,made.2⟩⟩
    · decoded_ h with made
      replace made := (tested made).resolve_left fun ⟨no,_⟩ => by cases no
      obtain ⟨_,made⟩ := made
      replace made := (tested made).resolve_left fun ⟨no,_⟩ => by simp at no
      exact ⟨bytes,crel,there,parsed,.inl ⟨x,_,form,made.2⟩⟩

open Relr.Elf (number)
open Relr.Elf.Objects (Section FileInfo crelKind)
open LinkCrel (Record)
open LinkReference (StaticRelocations.encoded StaticRelocations.expand StaticRelocations.implicitWord)
open LinkReference.StaticRelocations

/-! ## Rows -/

/-- The rows that a table stands for. -/
def Listed (rows : Relocations) (l : List Rela) : Prop := match rows with
  | .Full s => l = s.val
  | .Compact s => List.Forall₂ (fun c x => CompactRela.decode c = ok x) s.val l

/-- One relocation in both programs. -/
structure SameRecord (x : Rela) (r : Record) : Prop where
  offset : x.r_offset.val = r.offset
  info : x.r_info.val = r.symbol * 2^32 + r.code
  addend : x.r_addend.bv.toNat = r.addend

/-- The RELA record at this place in the file. -/
def SameRow (b : ByteArray) (x : Rela) (p : Nat) : Prop :=
  x.r_offset.val = number b p 8 ∧ x.r_info.val = number b (p+8) 8 ∧ x.r_addend.bv.toNat = number b (p+16) 8

structure RelaOf (l : List Std.U8) (x : Rela) : Prop where
  offset : x.r_offset.val = Stub.unsigned (Stub.field l 0 8)
  info : x.r_info.val = Stub.unsigned (Stub.field l 8 8)
  addend : x.r_addend.bv.toNat = Stub.unsigned (Stub.field l 16 8)

/-- The fields of a section header that decide its relocations. -/
structure Head (x : Shdr) (s : Section) : Prop where
  kind : x.sh_type.val = s.kind
  flags : x.sh_flags.val = s.flags
  start : x.sh_offset.val = s.start
  size : x.sh_size.val = s.size
  info : x.sh_info.val = s.info

/-- What the proof assumes of the CREL decoders, which Aeneas translates apart from the parser. -/
structure Decoders (σ : Type) [Foreign σ] [Calls σ] (d : Slice Std.U8) : Prop where
  /-- `decode_into_ok` and `compact_ok` prove this of the two decoders that `retained` calls. -/
  explicit : ∀ {bytes crel x storage rows m}, bald_elf_crel.CrelTable.parse (σ := σ) bytes = ok (.Ok crel) →
    bald_elf_crel.CrelTable.explicit crel = ok (some x) → decoded.retained storage crel = ok (.Ok (rows,m)) →
    ∃ t, LinkCrel.decode (LinkBytes.bytes bytes.val) = .ok t ∧ t.hasAddends = true ∧ ∃ l, Listed rows l ∧ List.Forall₂ SameRecord l t.rows
  /-- Addends in the contents of a section that is not compressed. -/
  implicit : ∀ {bytes crel storage target xs rows m s}, bald_elf_crel.CrelTable.parse (σ := σ) bytes = ok (.Ok crel) →
    bald_elf_crel.CrelTable.explicit crel = ok none → bald_elf_crel.CrelTable.decode crel = ok (.Ok xs) →
    decoded.addends storage d target 62#u16 false xs = ok (.Ok (rows,m)) → Head target s → s.flags &&& 0x800 = 0 →
    ∃ t, LinkCrel.decode (LinkBytes.bytes bytes.val) = .ok t ∧ t.hasAddends = false ∧
      ∀ rs, t.rows.mapM (fun r => do return {r with addend := ← implicitWord (LinkBytes.bytes d.val) s r}) = .ok rs →
        ∃ l, Listed rows l ∧ List.Forall₂ SameRecord l rs

theorem number_halves (b : ByteArray) (p : Nat) : number b p 8 = number b (p+4) 4 * 2^32 + number b p 4 := by
  simp [number,Relr.Store.read,List.range_succ,Relr.value,Nat.add_assoc]
  omega

/-- A list with one such element. -/
theorem one_left {α : Type} {p : α → Bool} : ∀ {l : List α} {j : Nat} {x}, l[j]? = some x → p x = true →
    (∀ i y, l[i]? = some y → p y = true → i = j) → l.filter p = [x]
  | [],_,_,at_,_,_ => by simp at at_
  | a::l,0,x,at_,is,one => by
    cases at_
    rw [List.filter_cons_of_pos is]
    congr 1
    refine List.filter_eq_nil_iff.mpr fun y mem py => ?_
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    cases one (i+1) y at_ py
  | a::l,j+1,x,at_,is,one => by
    have no : ¬p a = true := fun pa => by cases one 0 a rfl pa
    rw [List.filter_cons_of_neg no]
    exact one_left at_ is fun i y h py => by have := one (i+1) y h py; omega

/-- The rows of a RELA table in the file. -/
theorem records_rows (layout : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {d : Slice Std.U8} {x : Shdr} {rows}
    (h : Records (σ := σ) d x rows) : ∃ l, Listed rows l ∧ l.length = x.sh_size.val / 24 ∧ x.sh_offset.val + x.sh_size.val ≤ d.val.length ∧
      ∀ (i : Nat) r, l[i]? = some r → SameRow (LinkBytes.bytes d.val) r (x.sh_offset.val + i*24) := by
  obtain ⟨bytes,v,cut,read,rfl⟩ := h
  obtain ⟨fits,whole⟩ := slice64_ok cut
  unfold rela_records at read
  peel read with r tried
  cases r with
  | Err e => cases same read
  | Ok v' =>
    cases same read
    obtain ⟨len,row⟩ := layout.tried _ _ tried
    have size : bytes.val.length = x.sh_size.val := by rw [whole]; simp [Stub.field]; omega
    refine ⟨_,rfl,by omega,fits,fun i r at_ => ?_⟩
    have here := row i r at_
    have lt : i < v.val.length := (List.getElem?_eq_some_iff.mp at_).1
    have inside : i*24 + 24 ≤ x.sh_size.val := by omega
    obtain ⟨a,b,c⟩ := here
    have cell (k : Nat) (le : k + 8 ≤ 24) :
        Stub.unsigned (Stub.field (Stub.field bytes.val (i*24) 24) k 8) = number (LinkBytes.bytes d.val) (x.sh_offset.val + i*24 + k) 8 := by
      rw [field_field _ _ _ _ _ le,whole,field_field _ _ _ _ _ (by omega),LinkFields.number_unsigned _ _ _ (by omega)]
      rw [Nat.add_assoc]
    exact ⟨a.trans (cell 0 (by omega)),b.trans (cell 8 (by omega)),c.trans (cell 16 (by omega))⟩

open LinkObjects in
theorem each_same {α β : Type} {f g : α → ResultOf β} (same_ : ∀ x y, f x = .ok y → g x = .ok y) :
    ∀ {xs : List α} {ys}, xs.mapM f = .ok ys → xs.mapM g = .ok ys
  | [],ys,h => by simpa using h
  | x::xs,ys,h => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨y,hy,rest⟩ := bind_read h
    obtain ⟨zs,tail,last⟩ := bind_read rest
    rw [same_ _ _ hy,each_same same_ tail]
    exact last

open LinkObjects in
/-- What the reference found out about a table that it expanded. -/
theorem records_read {b : ByteArray} {f : FileInfo} {t : Section} {rs} (h : records b f t = .ok rs) :
    ∃ s table, f.sections[t.info]? = some s ∧ t.flags &&& 2 = 0 ∧ decodeTable b t = .ok table ∧
      (table.hasAddends = true → rs = table.rows) ∧
      (table.hasAddends = false → s.flags &&& 0x800 = 0 →
        table.rows.mapM (fun r => do return {r with addend := ← implicitWord b s r}) = .ok rs) := by
  unfold records at h
  split at h
  case h_2 => cases h
  rename_i s target
  obtain ⟨_,check,h⟩ := bind_read h
  have valid := LinkObjects.checked check
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  obtain ⟨table,made,h⟩ := bind_read h
  obtain ⟨_,_,h⟩ := bind_read h
  refine ⟨s,table,target,valid.1.1.1.2,made,fun yes => ?_,fun no plain => ?_⟩
  · simp only [yes,Bool.true_or,ite_true,pure_bind] at h
    have := each_same (g := pure) (fun x y h => by obtain ⟨_,_,h⟩ := bind_read h; exact h) h
    rw [List.mapM_pure] at this
    exact (Except.ok.inj this).symm.trans (by simp)
  · have h : table.rows.mapM (fun r => do
        let _ ← Relr.Elf.need (decide (r.symbol < f.symbols.size)) "bad relocation symbol index"
        return {r with addend := ← implicitWord b s r}) = .ok rs := by
      simp only [no,Bool.false_or,Bool.false_eq_true,ite_false,opened,plain,beq_self_eq_true,ite_true] at h
      split at h <;> simpa [pure_bind] using h
    exact each_same (fun x y h => by obtain ⟨_,_,h⟩ := bind_read h; exact h) h

/-- A row of the table that the reference wrote. -/
theorem SameRecord.row {c : ByteArray} {p : Nat} {x r} (h : SameRecord x r) (at_ : LinkReference.StaticRelocations.row c p = r) : SameRow c x p := by
  subst at_
  refine ⟨h.offset,?_,h.addend⟩
  rw [h.info,number_halves]
  simp only [LinkReference.StaticRelocations.row,Nat.add_assoc,Nat.reduceAdd]

/-- The records that the reference wrote for a table. -/
theorem written_rows {c : ByteArray} {u : Section} {l rs} (kind : u.kind = 4) (size : u.size = rs.length*24)
    (rows : ∀ r i, (r,i) ∈ rs.zipIdx → LinkReference.StaticRelocations.row c (u.start+24*i) = r)
    (h : List.Forall₂ SameRecord l rs) : List.Forall₂ (SameRow c) l (LinkObjects.offsetsOf [u]) := by
  simp only [LinkObjects.offsetsOf,List.flatMap_cons,List.flatMap_nil,kind,beq_self_eq_true,ite_true,List.append_nil]
  rw [List.forall₂_iff_get] at h ⊢
  refine ⟨by simp [size,h.1],fun k l1 l2 => ?_⟩
  have lt : k < rs.length := h.1 ▸ l1
  have here := h.2 k l1 lt
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_range] at here ⊢
  rw [Nat.mul_comm k 24]
  exact here.row (rows _ k (List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem lt])))

/-- A loaded section of the new file is one of the old file. -/
theorem own_section {b c : ByteArray} {f g : FileInfo} {s : Section} (read : Relr.Elf.Objects.readInfoAs 8 1 b = .ok f)
    (expanded : StaticRelocations.expand b f = .ok (c,g)) (mem : s ∈ g.sections.toList) (loaded : s.flags &&& 2 ≠ 0) :
    f.sections[s.index]? = some s := by
  obtain ⟨_,again,size,_⟩ := expand_same read expanded
  obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at here
  have index : s.index = k := ((LinkObjects.tables again).2.2.1 _ _ here).2.1
  obtain ⟨o,there⟩ : ∃ o, f.sections[k]? = some o :=
    ⟨_,Array.getElem?_eq_getElem (size ▸ (Array.getElem?_eq_some_iff.mp here).1)⟩
  cases e : encoded o with
  | false => rw [index,there]; exact (expand_other read expanded there e).symm.trans here
  | true =>
    obtain ⟨rs,u,made,b,_,_,_,flags,_⟩ := expand_checked expanded o (Array.mem_toList_iff.mpr (Array.mem_of_getElem? there)) e
    rw [((LinkObjects.tables read).2.2.1 _ _ there).2.1,here] at b
    cases b
    obtain ⟨_,_,_,free,_⟩ := records_read made
    rw [flags] at loaded
    exact (loaded free).elim

theorem loaded_of {x : Shdr} {s : Section} (head : Head x s) (loaded : s.flags &&& 2 ≠ 0) : Loaded x := by
  intro zero
  have := congrArg UScalar.val zero
  simp [head.flags] at this
  exact loaded this

/-- **The rows of a loaded section.** The section may not be compressed, because the reference refuses that. -/
theorem relocations_match (layout : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {q : Inputs (σ := σ)} {relas rows}
    {f g : FileInfo} {c : ByteArray} {s : Section} {i : Std.Usize}
    (decoders : Decoders σ q.data) (wide : Wide q.data) (machine : q.machine = 62#u16)
    (tables_ : Tables q relas)
    (heads : ∀ (i : Nat) x, q.sections.val[i]? = some x → ∃ s, f.sections[i]? = some s ∧ s.index = i ∧ Head x s)
    (len : q.sections.val.length = f.sections.size)
    (read : Relr.Elf.Objects.readInfoAs 8 1 (LinkBytes.bytes q.data.val) = .ok f)
    (expanded : StaticRelocations.expand (LinkBytes.bytes q.data.val) f = .ok (c,g))
    (mem : s ∈ g.sections.toList) (loaded : s.flags &&& 2 ≠ 0) (plain : s.flags &&& 0x800 = 0) (at_ : i.val = s.index)
    (h : bald_input_relocations.RelaTables.get relas i = ok rows) :
    ∃ l, Listed rows l ∧ List.Forall₂ (SameRow c) l (LinkObjects.rowOffsets g s) := by
  obtain ⟨_,again,size,_⟩ := expand_same read expanded
  have raws := LinkObjects.tables read
  have news := LinkObjects.tables again
  -- Each section of the new file comes from one with the same number.
  have back : ∀ (k : Nat) u, g.sections[k]? = some u → ∃ x o, q.sections.val[k]? = some x ∧ f.sections[k]? = some o ∧ Head x o ∧
      ((encoded o = false ∧ u = o) ∨ (encoded o = true ∧ ∃ rs, records (LinkBytes.bytes q.data.val) f o = .ok rs ∧
        u.kind = 4 ∧ u.info = o.info ∧ u.flags = o.flags ∧ u.size = rs.length*24 ∧
        ∀ r i, (r,i) ∈ rs.zipIdx → LinkReference.StaticRelocations.row c (u.start+24*i) = r)) := by
    intro k u here
    have lt := (Array.getElem?_eq_some_iff.mp here).1
    have lt' : k < q.sections.val.length := by omega
    obtain ⟨o,there,index,head⟩ := heads k _ (List.getElem?_eq_getElem lt')
    refine ⟨_,o,List.getElem?_eq_getElem lt',there,head,?_⟩
    cases e : encoded o with
    | false => exact .inl ⟨rfl,Option.some.inj (here.symm.trans (expand_other read expanded there e))⟩
    | true =>
      obtain ⟨rs,u',a,b,k4,_,i4,f4,_,s4,_,r4⟩ := expand_checked expanded o (Array.mem_toList_iff.mpr (Array.mem_of_getElem? there)) e
      rw [index,here] at b
      cases b
      exact .inr ⟨rfl,rs,a,k4,i4,f4,s4,r4⟩
  obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at here
  have index : s.index = k := (news.2.2.1 _ _ here).2.1
  obtain ⟨x,o,hx,own,head,_⟩ := back k s here
  have own_ := own_section read expanded mem loaded
  rw [index,own] at own_
  cases own_
  have target : Loaded x := loaded_of head loaded
  have inside : i.val < q.sections.val.length := by
    rw [at_,index]; exact (List.getElem?_eq_some_iff.mp hx).1
  -- Both files have the same tables of relocations.
  have named : ∀ (k : Nat) u, g.sections[k]? = some u → u.relocations = true → u.info = s.index →
      ∃ x, q.sections.val[k]? = some x ∧ IsTable x ∧ x.sh_info.val = i.val := by
    intro k u here rel aims
    obtain ⟨x,o,hx,_,head,⟨_,rfl⟩ | ⟨e,_,_,_,info,_⟩⟩ := back k u here
    · refine ⟨x,hx,?_,by rw [head.info,aims,at_]⟩
      unfold IsTable
      rw [head.kind]
      simp only [Section.relocations,Bool.or_eq_true,beq_iff_eq,crelKind] at rel
      omega
    · refine ⟨x,hx,?_,by rw [head.info,← info,aims,at_]⟩
      unfold IsTable
      rw [head.kind]
      simp only [encoded,Bool.or_eq_true,beq_iff_eq,crelKind] at e
      omega
  unfold LinkObjects.rowOffsets LinkObjects.tablesFor
  rcases tables_ i inside rows h with ⟨rfl,none_⟩ | ⟨j,y,hy,is,dest,one,t,head_,target_,gives⟩
  · refine ⟨[],by simp [Listed,Std.Array.empty],?_⟩
    rw [List.filter_eq_nil_iff.mpr ?_]
    · exact .nil
    intro u mem yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at here
    obtain ⟨x,hx,is,dest⟩ := named k u here yes.2 yes.1
    exact none_ k x hx is dest
  · have lt : j < g.sections.size := by rw [size,← len]; exact (List.getElem?_eq_some_iff.mp hy).1
    have hu := Array.getElem?_eq_getElem lt
    generalize g.sections[j] = u at hu
    obtain ⟨y',o,hy',ho,heady,from_⟩ := back j u hu
    cases hy.symm.trans hy'
    have single : (g.sections.toList.filter fun t => t.info == s.index && t.relocations) = [u] := by
      refine one_left (j := j) (by rw [Array.getElem?_toList]; exact hu) ?_ fun k v hv yes => ?_
      · unfold IsTable at is
        rw [heady.kind] at is
        rw [heady.info] at dest
        simp only [Bool.and_eq_true,beq_iff_eq,Section.relocations,Bool.or_eq_true,crelKind]
        rcases from_ with ⟨_,rfl⟩ | ⟨_,_,_,kind,info,_⟩
        · exact ⟨by omega,by omega⟩
        · exact ⟨by omega,by omega⟩
      · simp only [Bool.and_eq_true,beq_iff_eq] at yes
        rw [Array.getElem?_toList] at hv
        obtain ⟨x,hx,is,dest⟩ := named k v hv yes.2 yes.1
        exact one k x hx is dest
    rw [single]
    cases (at_.trans index ▸ hx : q.sections.val[i.val]? = some x).symm.trans target_
    rcases gives target with ⟨kind,records_⟩ | ⟨no4,no9,scanned,f1,l1,r1,run⟩
    · rw [head_] at kind records_
      obtain ⟨l,listed,count,_,each⟩ := records_rows layout records_
      have kind : o.kind = 4 := heady.kind ▸ kind
      obtain ⟨_,rfl⟩ := from_.resolve_right fun ⟨e,_⟩ => by simp [encoded,kind,crelKind] at e
      refine ⟨l,listed,?_⟩
      simp only [LinkObjects.offsetsOf,List.flatMap_cons,List.flatMap_nil,kind,beq_self_eq_true,ite_true,List.append_nil]
      rw [List.forall₂_iff_get]
      refine ⟨by simp [count,heady.size],fun k l1 l2 => ?_⟩
      have row := each k _ (List.getElem?_eq_getElem l1)
      have room : k*24 + 24 ≤ u.size := by rw [count,heady.size] at l1; omega
      rw [heady.start] at row
      simp only [List.get_eq_getElem,List.getElem_map,List.getElem_range]
      have keep {p n : Nat} (low : u.start ≤ p) (high : p + n ≤ u.start + u.size) := expand_bytes read expanded ho ⟨by omega,by omega⟩ low high
      exact ⟨row.1.trans (keep (by omega) (by omega)).symm,row.2.1.trans (keep (by omega) (by omega)).symm,
        row.2.2.trans (keep (by omega) (by omega)).symm⟩
    · obtain ⟨bytes,crel,cut,parsed,forms⟩ := crel_table_gives wide scanned run
      rw [head_] at no4 no9 cut
      obtain ⟨_,whole⟩ := slice64_ok cut
      have kind : o.kind = crelKind := by
        rcases is with e | e | e
        · exact (no4 e).elim
        · exact heady.kind ▸ e
        · exact (no9 e).elim
      obtain ⟨_,rs,made,four,_,_,wide_,rows_⟩ := from_.resolve_left fun ⟨e,_⟩ => by simp [encoded,kind] at e
      obtain ⟨s',table,named_,_,decoded_,hold,find⟩ := records_read made
      rw [show o.info = k by rw [← heady.info,dest,at_,index],own] at named_
      cases named_
      have decoded_ : LinkCrel.decode (LinkBytes.bytes bytes.val) = .ok table := by
        rw [whole,← LinkFields.bytes_extract,heady.start,heady.size]
        unfold decodeTable at decoded_
        simp only [kind,beq_self_eq_true,ite_true] at decoded_
        obtain ⟨_,_,h⟩ := LinkObjects.bind_read decoded_
        exact h
      rcases forms with ⟨x,m,form,kept⟩ | ⟨form,xs,m,raw,kept⟩
      · obtain ⟨t,same_,yes,l,listed,each⟩ := decoders.explicit parsed form kept
        cases decoded_.symm.trans same_
        cases hold yes
        exact ⟨l,listed,written_rows four wide_ rows_ each⟩
      · rw [machine] at kept
        obtain ⟨t,same_,no,each⟩ := decoders.implicit parsed form raw kept head plain
        cases decoded_.symm.trans same_
        obtain ⟨l,listed,each⟩ := each rs (find no plain)
        exact ⟨l,listed,written_rows four wide_ rows_ each⟩

#print axioms relocations_match

end bald_input_parse
