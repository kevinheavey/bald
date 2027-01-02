import ReaderSlots
import CrelAddends
import ParseReference
import BaldStage
import LinkPreparedRows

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
    bald_elf_crel.CrelTable.parse bytes = ok (.Ok crel) ∧
    ((∃ x, bald_elf_crel.CrelTable.explicit crel = ok (some x) ∧
      ((∃ m, bald_input_relocation_rows.retained q.storage crel = ok (.Ok (rows,m))) ∨
       ∃ s ir buffer, bald_elf_crel.CrelTable.compact crel s = ok (.Ok (.Complete ir),buffer) ∧ rows = .Compact ir.rows)) ∨
      (bald_elf_crel.CrelTable.explicit crel = ok none ∧ ∃ lld xs m, bald_elf_crel.CrelTable.decode crel = ok (.Ok xs) ∧
        bald_input_relocation_rows.addends q.storage q.data t.target_header q.machine lld xs = ok (.Ok (rows,m))))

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

theorem crel_table_gives {lld} {q : Inputs (σ := σ)} {t : bald_input_relocations.Table} {f : Found} {l : Later (σ := σ)} {r rows}
    (wide : Wide q.data) (scanned : t.graph_source = true)
    (h : crel_table (σ := σ) lld q t f l = ok (.Ok rows,r)) : Decoded q t rows := by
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
    peel made with out decoded
    cases out with
    | Err e => cases same made
    | Ok pair =>
      obtain ⟨rs,m⟩ := pair
      simp only [core.result.Result.map,crel_table.closure_4.Insts.CoreOpsFunctionFnOnceTuplePairRelocationsU32TupleRelocationsU32OptionU64.call_once,uncurry_apply_pair,bind_tc_ok] at made
      cases same made
      unfold core.result.Result.and_then at decoded
      cases r4 with
      | Err e => cases same decoded
      | Ok xs => exact ⟨bytes,crel,there,parsed,.inr ⟨form,_,xs,_,raw,decoded⟩⟩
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
      obtain ⟨_,made⟩ := made
      peel made with out decoded
      cases out with
      | Err e => cases same made
      | Ok pair =>
        obtain ⟨rs,m,high⟩ := pair
        simp only [core.result.Result.map,crel_table.closure_5.Insts.CoreOpsFunctionFnOnceTupleTupleRelocationsU32U64TupleRelocationsU32OptionU64.call_once,uncurry_apply_pair,bind_tc_ok] at made
        cases same made
        exact ⟨bytes,crel,there,parsed,.inl ⟨x,form,.inl ⟨_,decoded⟩⟩⟩
    · decoded_ h with made
      replace made := (tested made).resolve_left fun ⟨no,_⟩ => by cases no
      obtain ⟨_,made⟩ := made
      replace made := (tested made).resolve_left fun ⟨no,_⟩ => by simp at no
      obtain ⟨_,made⟩ := made
      peel made with out decoded
      cases out with
      | Err e => cases same made
      | Ok pair =>
        obtain ⟨rs,m,high⟩ := pair
        simp only [core.result.Result.map,crel_table.closure_5.Insts.CoreOpsFunctionFnOnceTupleTupleRelocationsU32U64TupleRelocationsU32OptionU64.call_once,uncurry_apply_pair,bind_tc_ok] at made
        cases same made
        exact ⟨bytes,crel,there,parsed,.inl ⟨x,form,.inl ⟨_,decoded⟩⟩⟩

open Relr.Elf (number)
open Relr.Elf.Objects (Section FileInfo crelKind)
open LinkCrel (Record)
open bald_elf_crel (Same)
open LinkReference (StaticRelocations.encoded StaticRelocations.expand StaticRelocations.implicitWord)
open LinkReference.StaticRelocations

/-! ## Rows -/

/-- The rows that a table stands for. -/
def Listed (rows : Relocations) (l : List Rela) : Prop := match rows with
  | .Full s => l = s.val
  | .Compact s => List.Forall₂ (fun c x => CompactRela.decode c = ok x) s.val l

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
        table.rows.mapM (fun r => do return {r with addend := ← implicitWord b s r}) = .ok rs) ∧ (s.kind ≠ 8 ∨ table.rows = []) := by
  unfold records at h
  split at h
  case h_2 => cases h
  rename_i s target
  obtain ⟨_,check,h⟩ := bind_read h
  have valid := LinkObjects.checked check
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  obtain ⟨table,made,h⟩ := bind_read h
  obtain ⟨_,held,h⟩ := bind_read h
  refine ⟨s,table,target,valid.1.1.1.2,made,fun yes => ?_,fun no plain => ?_,by simpa [or_comm] using LinkObjects.checked held⟩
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

/-- The record as the reference decodes it. -/
def as_record (x : Rela) : Record := ⟨x.r_offset.val,x.r_info.val / 2^32,x.r_info.val % 2^32,x.r_addend.bv.toNat⟩

theorem as_record_row {b : ByteArray} {x : Rela} {p : Nat} (h : SameRow b x p) : as_record x = LinkReference.StaticRelocations.row b p := by
  obtain ⟨o,i,a⟩ := h
  have low := (Relr.Elf.Metadata.number_octets b (p+8) 4).1
  have two := number_halves b (p+8)
  have high : number b (p+8) 8 / 2^32 = number b (p+8+4) 4 := by omega
  have rest : number b (p+8) 8 % 2^32 = number b (p+8) 4 := by omega
  simp only [as_record,LinkReference.StaticRelocations.row,o,i,a,high,rest,Nat.add_assoc,Nat.reduceAdd]

theorem as_record_same {l : List Rela} {rs : List Record} (h : List.Forall₂ Same l rs) (small : ∀ r ∈ rs, r.code < 2^32) : l.map as_record = rs := by
  induction h with
  | nil => rfl
  | @cons x r l rs one _ ih =>
    rw [List.map_cons,ih fun r mem => small r (List.mem_cons_of_mem _ mem)]
    have := small r List.mem_cons_self
    have high : (r.symbol * 2^32 + r.code) / 2^32 = r.symbol := by omega
    have low : (r.symbol * 2^32 + r.code) % 2^32 = r.code := by omega
    simp only [as_record,one.offset,one.info,one.addend,high,low]

/-- An addend from the section changes no type. -/
private theorem codes {b : ByteArray} {s : Section} : ∀ {rs0 rs : List Record},
    rs0.mapM (fun r => do return {r with addend := ← implicitWord b s r}) = (.ok rs : LinkObjects.ResultOf (List Record)) → (∀ r ∈ rs0, r.code < 2^32) → ∀ r ∈ rs, r.code < 2^32
  | [],rs,h,_ => by cases h; simp
  | x::l,rs,h,small => by
    rw [List.mapM_cons] at h
    obtain ⟨y,one,h⟩ := LinkObjects.bind_read h
    obtain ⟨ys,rest,h⟩ := LinkObjects.bind_read h
    cases h
    obtain ⟨_,_,one⟩ := LinkObjects.bind_read one
    cases one
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact small x List.mem_cons_self
    · exact codes rest (fun r m => small r (List.mem_cons_of_mem _ m)) r mem

theorem loaded_of {x : Shdr} {s : Section} (head : Head x s) (loaded : s.flags &&& 2 ≠ 0) : Loaded x := by
  intro zero
  have := congrArg UScalar.val zero
  simp [head.flags] at this
  exact loaded this

/-- **The rows of a loaded section** are those of the file's own tables. The section may not be compressed, because the reference refuses that.
With LLD's rules, it may not have a REL table. No x86-64 compiler writes one, and GNU ld refuses it. -/
theorem relocations_match {lld} (layout : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {q : Inputs (σ := σ)} {relas rows}
    {f : FileInfo} {s : Section} {i : Std.Usize}
    (native : ∀ x, q.data.val[14]? = some x → x ≠ 2#u8) (wide : Wide q.data) (machine : q.machine = 62#u16)
    (tables_ : TablesBy lld q relas)
    (heads : ∀ (i : Nat) x, q.sections.val[i]? = some x → ∃ s, f.sections[i]? = some s ∧ s.index = i ∧ Head x s)
    (len : q.sections.val.length = f.sections.size)
    (read : Relr.Elf.Objects.readInfoAs 8 1 (LinkBytes.bytes q.data.val) = .ok f)
    (mem : s ∈ f.sections.toList) (loaded : s.flags &&& 2 ≠ 0) (plain : s.flags &&& 0x800 = 0) (at_ : i.val = s.index)
    (explicit : lld = true → ∀ t ∈ f.sections.toList, t.kind = 9 → t.info ≠ s.index)
    (h : bald_input_relocations.RelaTables.get relas i = ok rows) {rs} (is_ : LinkReference.Edited.rowsFor (LinkBytes.bytes q.data.val) f s = some rs) :
    ∃ l, Listed rows l ∧ l.map as_record = rs := by
  have raws := LinkObjects.tables read
  have back : ∀ (k : Nat) o, f.sections[k]? = some o → ∃ x, q.sections.val[k]? = some x ∧ Head x o := by
    intro k o here
    have lt : k < q.sections.val.length := by rw [len]; exact (Array.getElem?_eq_some_iff.mp here).1
    obtain ⟨o',there,_,head⟩ := heads k _ (List.getElem?_eq_getElem lt)
    cases here.symm.trans there
    exact ⟨_,List.getElem?_eq_getElem lt,head⟩
  obtain ⟨k,own⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at own
  have index : s.index = k := (raws.2.2.1 _ _ own).2.1
  obtain ⟨x,hx,head⟩ := back k s own
  have target : Loaded x := loaded_of head loaded
  have inside : i.val < q.sections.val.length := by
    rw [at_,index]; exact (List.getElem?_eq_some_iff.mp hx).1
  have named : ∀ (k : Nat) o, f.sections[k]? = some o → o.relocations = true → o.info = s.index →
      ∃ x, q.sections.val[k]? = some x ∧ IsTable x ∧ x.sh_info.val = i.val := by
    intro k o here rel aims
    obtain ⟨x,hx,head⟩ := back k o here
    refine ⟨x,hx,?_,by rw [head.info,aims,at_]⟩
    unfold IsTable
    rw [head.kind]
    simp only [Section.relocations,Bool.or_eq_true,beq_iff_eq,crelKind] at rel
    omega
  unfold LinkReference.Edited.rowsFor LinkObjects.tablesFor at is_
  rcases tables_ i inside rows h with ⟨rfl,none_⟩ | ⟨j,y,hy,is,dest,one,t,head_,target_,gives⟩
  · refine ⟨[],by simp [Listed,Std.Array.empty],?_⟩
    rw [List.filter_eq_nil_iff.mpr ?_] at is_
    · exact Option.some.inj is_
    intro u mem yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at here
    obtain ⟨x,hx,is,dest⟩ := named k u here yes.2 yes.1
    exact none_ k x hx is dest
  · have lt : j < f.sections.size := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hy).1
    have ho := Array.getElem?_eq_getElem lt
    generalize f.sections[j] = o at ho
    obtain ⟨y',hy',heady⟩ := back j o ho
    cases hy.symm.trans hy'
    have single : (f.sections.toList.filter fun t => t.info == s.index && t.relocations) = [o] := by
      refine one_left (j := j) (by rw [Array.getElem?_toList]; exact ho) ?_ fun k v hv yes => ?_
      · unfold IsTable at is
        rw [heady.kind] at is
        rw [heady.info] at dest
        simp only [Bool.and_eq_true,beq_iff_eq,Section.relocations,Bool.or_eq_true,crelKind]
        exact ⟨by omega,by omega⟩
      · simp only [Bool.and_eq_true,beq_iff_eq] at yes
        rw [Array.getElem?_toList] at hv
        obtain ⟨x,hx,is,dest⟩ := named k v hv yes.2 yes.1
        exact one k x hx is dest
    rw [single] at is_
    replace is_ : LinkReference.Edited.rowsIn (LinkBytes.bytes q.data.val) f o = some rs := by
      cases e : LinkReference.Edited.rowsIn (LinkBytes.bytes q.data.val) f o with
      | none => rw [List.mapM_cons,e] at is_; cases is_
      | some r => rw [List.mapM_cons,e] at is_; simpa using is_
    unfold LinkReference.Edited.rowsIn at is_
    cases (at_.trans index ▸ hx : q.sections.val[i.val]? = some x).symm.trans target_
    rcases gives target with ⟨kind,records_⟩ | ⟨no4,no9,scanned,from_⟩ | ⟨yes,nine⟩
    · rw [head_] at kind records_
      obtain ⟨l,listed,count,_,each⟩ := records_rows layout records_
      have kind : o.kind = 4 := heady.kind ▸ kind
      simp only [kind,beq_self_eq_true,ite_true] at is_
      split at is_
      case isFalse => cases is_
      cases is_
      refine ⟨l,listed,List.ext_getElem (by simp [count,heady.size]) fun k l1 l2 => ?_⟩
      have l1 : k < l.length := by simpa using l1
      have row := each k _ (List.getElem?_eq_getElem l1)
      rw [heady.start,Nat.mul_comm] at row
      simp only [List.getElem_map,List.getElem_range]
      exact as_record_row row
    · have decoded : Decoded q t rows := by
        rcases from_ with ⟨f1,l1,r1,run⟩ | ⟨b,c,x,s,ir,buffer,cut,parse,form,short,eq⟩
        · exact crel_table_gives wide scanned run
        · exact ⟨b,c,cut,parse,.inl ⟨x,form,.inr ⟨s,ir,buffer,short,eq⟩⟩⟩
      obtain ⟨bytes,crel,cut,parsed,forms⟩ := decoded
      rw [head_] at no4 no9 cut
      obtain ⟨_,whole⟩ := slice64_ok cut
      have kind : o.kind = crelKind := by
        rcases is with e | e | e
        · exact (no4 e).elim
        · exact heady.kind ▸ e
        · exact (no9 e).elim
      have made : records (LinkBytes.bytes q.data.val) f o = .ok rs := by
        rw [ite_eq_right (by simp [kind,crelKind])] at is_
        cases e : records (LinkBytes.bytes q.data.val) f o with
        | error e' => rw [e] at is_; cases is_
        | ok r => rw [e] at is_; cases is_; rfl
      obtain ⟨s',table,named_,_,decoded_,hold,find,nobits⟩ := records_read made
      rw [show o.info = k by rw [← heady.info,dest,at_,index],own] at named_
      cases named_
      have decoded_ : LinkCrel.decode (LinkBytes.bytes bytes.val) = .ok table := by
        rw [whole,← LinkFields.bytes_extract,heady.start,heady.size]
        unfold decodeTable at decoded_
        simp only [kind,beq_self_eq_true,ite_true] at decoded_
        obtain ⟨_,_,h⟩ := LinkObjects.bind_read decoded_
        exact h
      rcases forms with ⟨x,form,⟨m,kept⟩ | ⟨s,ir,buffer,short,rfl⟩⟩ | ⟨form,_,xs,m,raw,kept⟩
      · obtain ⟨t,same_,yes,-,l,listed,each⟩ := retained_ok parsed kept
        cases decoded_.symm.trans same_
        cases hold (yes.trans (explicit_of form))
        exact ⟨l,listed,as_record_same each fun r mem => (bare same_ r mem).2⟩
      · obtain ⟨t,same_,yes,-,l,listed,each⟩ := compact_listed parsed short
        cases decoded_.symm.trans same_
        cases hold (yes.trans (explicit_of form))
        exact ⟨l,listed,as_record_same each fun r mem => (bare same_ r mem).2⟩
      · rw [machine] at kept
        obtain ⟨t,same_,no,each⟩ := decode_ok parsed raw
        cases decoded_.symm.trans same_
        have no := no.trans (explicit_of form)
        have little : ∀ x, q.data.val[5]? = some x → x ≠ 2#u8 := by
          intro x here e
          have one := (header_of read).1.little
          obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
          rw [LinkFields.number_unsigned _ _ _ (by omega),Stub.single _ _ lt] at one
          rw [at_,e] at one
          simp [Stub.unsigned] at one
        obtain ⟨l,rfl,each⟩ := addends_ok head.kind head.flags head.start head.size plain nobits native little each (fun r mem => ⟨(bare same_ r mem).1 no,(bare same_ r mem).2⟩) kept rs (find no plain)
        exact ⟨l.val,rfl,as_record_same each (codes (find no plain) fun r mem => (bare same_ r mem).2)⟩
    · refine (explicit yes o (List.mem_iff_getElem?.mpr ⟨j,by rw [Array.getElem?_toList]; exact ho⟩) ?_ ?_).elim
      · rw [← heady.kind,← head_]; exact nine
      · rw [← heady.info,dest,at_]

#print axioms relocations_match

end bald_input_parse
