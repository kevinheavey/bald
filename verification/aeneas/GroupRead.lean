import GroupWords
import ParseIndexed

/-! One section group: the parser keeps the members, the flag and the hash of
the signature that the reference reads. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section Symbol)
open bald_elf_abi (Shdr Sym)
open bald_input_facts.member (GsymMeta)
open bald_input_parse_groups
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A word of a group, as the reference reads it. -/
theorem Words.word {d : Slice Std.U8} {x : Shdr} {w : Slice Std.U32} (h : Words d x w) {i : Nat} {v}
    (here : w.val[i]? = some v) : v.val = number (bytes d.val) (x.sh_offset.val + 4*i) 4 := by
  have lt := (List.getElem?_eq_some_iff.mp here).1
  have fits := h.2.fits
  rw [h.2.row i v here,← LinkFields.number_unsigned _ _ _ (by omega),Nat.mul_comm]

/-- The words after the first are the members. -/
theorem Words.members {d : Slice Std.U8} {x : Shdr} {w : Slice Std.U32} (h : Words d x w) :
    (w.val.drop 1).map (·.val) =
      (List.range (x.sh_size.val/4 - 1)).map fun j => number (bytes d.val) (x.sh_offset.val+4+j*4) 4 := by
  apply List.ext_getElem
  · simp [h.1]
  · intro i a b
    simp only [List.length_map,List.length_drop] at a
    simp only [List.getElem_map,List.getElem_drop,List.getElem_range]
    rw [h.word (List.getElem?_eq_getElem (by omega))]
    congr 1
    omega

/-- A cast from the words of a group to section numbers keeps them, since `SectionId` is a transparent `u32`. -/
def Ids (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ s t, bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U32.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket bald_input_types.SectionId.Insts.BytemuckPodPod) s = ok t → t.val.map (·.val) = s.val.map (·.val)

theorem hashed_ok {keys} {names : Slice Std.U8} {off m} (h : hashed keys names off = ok m) : Hashed keys names off m := by
  unfold hashed at h
  peel h with r hash
  obtain ⟨n,a,b⟩ := r
  peel h with i cast
  cases same h
  refine ⟨n,hash,?_⟩
  rw [← same cast,UScalar.cast_val_eq]
  rfl

omit [Calls σ] in
/-- A known hash comes from the relink cache, or it is that of the global with this number. -/
theorem known_ok {o : Object (σ := σ)} {n i start r} (h : known_signature o n i start = ok r) :
    ∀ m, r = some m → (∃ c, o.cached = some c ∧ c.val[n.val]? = some m) ∨
      (o.symbols.first_global.val ≤ i.val ∧ o.globals.val[i.val - o.symbols.first_global.val]? = some m) := by
  unfold known_signature at h
  peel h with c kept
  have kept : ∀ m, c = some m → ∃ rows, o.cached = some rows ∧ rows.val[n.val]? = some m := by
    rintro m rfl
    cases some_ : o.cached with
    | none =>
      rw [some_] at kept
      simp [core.option.Option.and_then] at kept
    | some rows =>
      rw [some_] at kept
      simp only [core.option.Option.and_then,
        known_signature.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceGsymMetaOptionGsymMeta.call_once] at kept
      peel kept with v get
      cases got get
      refine ⟨rows,rfl,?_⟩
      cases e : rows.val[n.val]? with
      | none => rw [e] at kept; simp [core.option.Option.copied] at kept
      | some x => rw [e] at kept; simpa [core.option.Option.copied] using kept
  cases c with
  | some row =>
    peel h with rest _r
    peel h with cf go
    rintro m rfl
    refine .inl ?_
    rcases tried.mp go with ⟨v,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · peel h with a _a
      simp only [core.bool.Bool.then_some] at h
      split at h
      · cases same h; exact kept _ rfl
      · cases same h
    · simp [core.option.FromResidual.from_residual] at h
  | none =>
    dsimp only at h
    rcases tested h with ⟨le,h⟩ | ⟨lt,h⟩
    · have le : o.symbols.first_global.val ≤ i.val := le
      peel h with k diff_
      have k_ : k.val = i.val - o.symbols.first_global.val := by diff diff_ using le
      peel h with m at_
      have at_ := at_ok at_
      rw [k_] at at_
      peel h with rest _r
      peel h with cf go
      rintro m' rfl
      refine .inr ⟨le,?_⟩
      rcases tried.mp go with ⟨v,rfl,rfl⟩ | ⟨rfl,rfl⟩
      · peel h with a _a
        simp only [core.bool.Bool.then_some] at h
        split at h
        · cases same h; exact at_
        · cases same h
      · simp [core.option.FromResidual.from_residual] at h
    · cases same h
      simp

/-- The section of a symbol that stands for its name. -/
def Named (o : Object (σ := σ)) (i : Nat) (x : Sym) (y : Shdr) : Prop :=
  x.st_info.val % 16 = 3 ∧ o.symbols.strtab.val[x.st_name.val]? = some 0#u8 ∧
    ∃ k : Nat, (if x.st_shndx.val = 0xffff then (o.symbols.shndx_ext.val[i]?.map (·.val)).getD 0xffff else x.st_shndx.val) = k ∧
      o.headers.sections.val[k]? = some y

omit [Calls σ] in
/-- The name that Bald hashes for a group, or the row that it takes from the relink cache. -/
theorem signature_from {o : Object (σ := σ)} {n i row} (h : signature o n i = ok (.Ok row)) :
    (∃ c m, o.cached = some c ∧ c.val[n.val]? = some m ∧ m.h = row.h ∧ m.c = row.c ∧ m.len = row.len) ∨
    ∃ x, o.symbols.symbols.val[i.val]? = some x ∧ x.st_name.val < o.symbols.strtab.val.length ∧
      ((o.symbols.first_global.val ≤ i.val ∧ ∃ m, o.globals.val[i.val - o.symbols.first_global.val]? = some m ∧
          m.h = row.h ∧ m.c = row.c ∧ m.len = row.len) ∨
        (∃ y, Named o i.val x y ∧ Hashed o.keys o.headers.shstrtab y.sh_name row) ∨
        ((¬∃ y, Named o i.val x y) ∧ Hashed o.keys o.symbols.strtab x.st_name row)) := by
  unfold signature at h
  dsimp only at h
  skip h with inside
  peel h with x at_
  have at_ := at_ok at_
  peel h with start cast
  obtain rfl := (same cast).symm
  skip h with within
  have within : ¬o.symbols.strtab.val.length ≤ (UScalar.cast .Usize x.st_name : Std.Usize).val := within
  rw [widened] at within
  peel h with r known
  have known := known_ok known
  cases r with
  | some m =>
    cases same h
    obtain ⟨c,some_,get⟩ | ⟨le,get⟩ := known m rfl
    · exact .inl ⟨c,m,some_,get,rfl,rfl,rfl⟩
    · exact .inr ⟨x,at_,by omega,.inl ⟨le,m,get,rfl,rfl,rfl⟩⟩
  | none =>
    refine .inr ⟨x,at_,by omega,.inr ?_⟩
    dsimp only at h
    peel h with t kind
    have kind : t.val = x.st_info.val % 16 := by
      unfold bald_elf_abi.Sym.sym_type at kind
      rw [← same kind,UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have three : bald_elf_types.STT_SECTION.val = 3 := by simp [bald_elf_types.STT_SECTION]
    rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
    · rw [yes,three] at kind
      peel h with b byte
      have byte := at_ok byte
      rw [widened] at byte
      rcases tested h with ⟨zero,h⟩ | ⟨some_,h⟩
      · subst zero
        peel h with ext extended
        peel h with raw wide
        peel h with k which
        have number_ : (if x.st_shndx.val = 0xffff then (o.symbols.shndx_ext.val[i.val]?.map (·.val)).getD 0xffff else x.st_shndx.val) = k.val := by
          have escape : bald_elf_types.SHN_XINDEX.val = 0xffff := by simp [bald_elf_types.SHN_XINDEX]
          have raw_ : raw.val = x.st_shndx.val := by
            rw [← same wide]
            show (UScalar.cast .Usize x.st_shndx : Std.Usize).val = _
            rw [UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          rcases tested extended with ⟨e,extended⟩ | ⟨e,extended⟩
          · have e : x.st_shndx.val = 0xffff := by rw [e,escape]
            rw [ite_eq_left e]
            rw [got extended] at which
            cases w : o.symbols.shndx_ext.val[i.val]? with
            | none =>
              rw [w] at which
              have : raw = k := by simpa [core.option.Option.map_or] using which
              rw [← this,raw_,e]; rfl
            | some v =>
              rw [w] at which
              have : UScalar.cast .Usize v = k := by
                simpa [core.option.Option.map_or,signature.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U32Usize.call_once] using which
              rw [← this,widened]; rfl
          · have e : x.st_shndx.val ≠ 0xffff := fun v => e (UScalar.eq_of_val_eq (v.trans escape.symm))
            cases same extended
            have : raw = k := by simpa [core.option.Option.map_or] using which
            rw [ite_eq_right e,← this,raw_]
        peel h with y get
        have get := got get
        cases y with
        | none =>
          peel h with m hash
          cases same h
          refine .inr ⟨fun ⟨y,_,_,k',e,there⟩ => ?_,hashed_ok hash⟩
          rw [number_] at e
          rw [← e,← get] at there
          cases there
        | some y =>
          peel h with m hash
          cases same h
          exact .inl ⟨y,⟨kind.symm,byte,k.val,number_,get.symm⟩,hashed_ok hash⟩
      · peel h with m hash
        cases same h
        refine .inr ⟨fun ⟨y,_,zero,_⟩ => ?_,hashed_ok hash⟩
        rw [byte] at zero
        exact some_ (Option.some.inj zero)
    · peel h with m hash
      cases same h
      refine .inr ⟨fun ⟨y,kind',_⟩ => ?_,hashed_ok hash⟩
      exact no (UScalar.eq_of_val_eq (by rw [kind,kind',three]))

/-- If the cache has a row for group `n`, it is the one that the parser computes without the cache for this symbol. -/
def Cached (o : Object (σ := σ)) (n i : Std.Usize) : Prop :=
  ∀ c m, o.cached = some c → c.val[n.val]? = some m →
    ∃ row, signature {o with cached := none} n i = ok (.Ok row) ∧ m.h = row.h ∧ m.c = row.c ∧ m.len = row.len

omit [Calls σ] in
/-- The name whose hash Bald has for a group. -/
theorem signature_ok {o : Object (σ := σ)} {n i row} (kept : Cached o n i) (h : signature o n i = ok (.Ok row)) :
    ∃ x, o.symbols.symbols.val[i.val]? = some x ∧ x.st_name.val < o.symbols.strtab.val.length ∧
      ((o.symbols.first_global.val ≤ i.val ∧ ∃ m, o.globals.val[i.val - o.symbols.first_global.val]? = some m ∧
          m.h = row.h ∧ m.c = row.c ∧ m.len = row.len) ∨
        (∃ y, Named o i.val x y ∧ Hashed o.keys o.headers.shstrtab y.sh_name row) ∨
        ((¬∃ y, Named o i.val x y) ∧ Hashed o.keys o.symbols.strtab x.st_name row)) := by
  obtain ⟨c,m,some_,get,h1,h2,h3⟩ | found := signature_from h
  · obtain ⟨row',run,e1,e2,e3⟩ := kept c m some_ get
    have h1 := e1.symm.trans h1
    have h2 := e2.symm.trans h2
    have h3 := e3.symm.trans h3
    obtain ⟨_,_,no,_⟩ | ⟨x,at_,inside,which⟩ := signature_from run
    · cases no
    refine ⟨x,at_,inside,?_⟩
    unfold Hashed at which ⊢
    rw [h1,h2,h3] at which
    exact which
  · exact found

/-- What Bald keeps of a group whose words are `w`. -/
structure Kept (o : Object (σ := σ)) (n : Std.Usize) (x : Shdr) (w : Slice Std.U32) (g : bald_input_types.ComdatGroup) (row : GsymMeta) : Prop where
  flag : ∃ v, w.val[0]? = some v ∧ g.comdat = (v.val % 2 == 1)
  members : g.members.val.map (·.val) = (w.val.drop 1).map (·.val)
  inside : ∀ v ∈ w.val.drop 1, 1 ≤ v.val ∧ v.val < o.headers.sections.val.length
  signature : signature o n (UScalar.cast .Usize x.sh_info) = ok (.Ok row)
  confirm : g.confirm = row.c
  length : g.sig_len = row.len
  shard : g.shard.val = row.h.val % 16

theorem split_ok {T : Type} {w m : Slice T} {v : T} (h : core.slice.Slice.split_first w = ok (some (v,m))) :
    w.val = v :: m.val := by
  unfold core.slice.Slice.split_first at h
  split at h
  · cases same h
  · rename_i x xs eq
    cases same h
    simpa using eq

private theorem shard_of {x : Std.U64} {m : Std.Usize} (fifteen : m.val = 15) :
    (UScalar.cast .U8 ((UScalar.cast .Usize x : Std.Usize) &&& m) : Std.U8).val = x.val % 16 := by
  have wide : (UScalar.cast .Usize x : Std.Usize).val % 16 = x.val % 16 := by
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  rw [UScalar.cast_val_eq,UScalar.val_and,fifteen,Nat.and_two_pow_sub_one_eq_mod _ 4]
  show (UScalar.cast .Usize x : Std.Usize).val % 16 % 2^8 = _
  rw [wide]
  omega

theorem read_group_ok (ids : Ids σ) {o : Object (σ := σ)} {n p kept g row}
    (few : o.headers.sections.val.length < 4294967296)
    (h : read_group o n p kept = ok (.Ok (g,row))) :
    ∃ i x w, bald_input_types.SectionId.index p.section = ok i ∧ o.headers.sections.val[i.val]? = some x ∧
      group_words o x p kept = ok (.Ok w) ∧ Kept o n x w g row := by
  unfold read_group at h
  peel h with i number_
  peel h with x at_
  have at_ := at_ok at_
  have some_ : 1 ≤ o.headers.sections.val.length := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  peel h with r words
  pass h with w e
  subst e
  refine ⟨i,x,w,number_,at_,words,?_⟩
  clear words
  peel h with b lld
  clear lld
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  case' inl =>
    peel h with a _a
    peel h with c _c
    peel h with r _r
    pass h with u _u
  all_goals
    peel h with f first
    cases f with
    | none => reject h
    | some p =>
      obtain ⟨v,m⟩ := p
      have cut := split_ok first
      peel h with b missing
      cases b with
      | true => reject h
      | false =>
        rw [ite_eq_right (by decide)] at h
        peel h with info cast
        cases same cast
        peel h with r named
        pass h with row' e
        subst e
        peel h with s kept_
        peel h with h' c1
        cases same c1
        peel h with m' less
        peel h with h' c2
        cases same c2
        peel h with h' c3
        cases same c3
        peel h with h' c4
        cases same c4
        cases same h
        have fifteen : m'.val = 15 := by
          have sixteen : bald_input_types.NAME_SHARDS.val = 16 := by simp [bald_input_types.NAME_SHARDS]
          have : m'.val = bald_input_types.NAME_SHARDS.val - (1#usize : Std.Usize).val := by diff less using (sixteen.symm ▸ Nat.succ_le_succ (Nat.zero_le 15))
          rw [this,sixteen]; rfl
        refine ⟨⟨v,by rw [cut]; rfl,?_⟩,?_,?_,named,rfl,rfl,shard_of fifteen⟩
        · have one : (v &&& bald_elf_types.GRP_COMDAT).val = v.val % 2 := by
            rw [UScalar.val_and,show bald_elf_types.GRP_COMDAT.val = 1 by simp [bald_elf_types.GRP_COMDAT]]
            exact Nat.and_two_pow_sub_one_eq_mod _ 1
          show ((v &&& bald_elf_types.GRP_COMDAT) != 0#u32) = _
          rw [← one]
          by_cases zero : (v &&& bald_elf_types.GRP_COMDAT).val = 0
          · have : v &&& bald_elf_types.GRP_COMDAT = 0#u32 := UScalar.eq_of_val_eq zero
            rw [this]; rfl
          · have : (v &&& bald_elf_types.GRP_COMDAT).val = 1 := by omega
            have ne : v &&& bald_elf_types.GRP_COMDAT ≠ 0#u32 := fun e => zero (by rw [e]; rfl)
            rw [this]
            simpa using ne
        · rw [cut]; exact ids _ _ kept_
        · rw [cut]; simpa using missing_ok (by simpa using some_) (by simpa using few) missing

/-- What a row says about the name that it was made from. -/
theorem spelled {look : BaldStage.Lookup} {keys} (law : Names look keys) {table : Slice Std.U8} {off m}
    (h : Hashed keys table off m) (small : table.val.length < 4294967296) :
    m.c.val = look.hash (BaldStage.text table off.val) ∧ m.len.val = (BaldStage.text table off.val).length ∧
      m.h.val % 16 = look.route (BaldStage.text table off.val) := by
  obtain ⟨n,run,length⟩ := h
  obtain ⟨len_,hash,route⟩ := law.hashed _ _ _ _ _ run
  refine ⟨hash,?_,route⟩
  rw [length,len_]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ?_ small)
  unfold BaldStage.text
  exact Nat.le_trans (List.takeWhile_prefix _).length_le (by simp)

/-- An empty name inside of a table is a zero byte. -/
theorem empty_text {table : Slice Std.U8} {off : Nat} (inside : off < table.val.length) :
    BaldStage.text table off = [] ↔ table.val[off]? = some 0#u8 := by
  unfold BaldStage.text
  rw [List.drop_eq_getElem_cons inside,List.map_cons,List.getElem?_eq_getElem inside]
  by_cases zero : table.val[off].val = 0
  · have : table.val[off] = 0#u8 := UScalar.eq_of_val_eq zero
    simp [this]
  · have : table.val[off] ≠ 0#u8 := fun e => zero (by rw [e]; rfl)
    simp [zero,this]

variable {τ : Type} [bald_output_apply_types.Foreign τ]

/-- A group in the crate that the stages use. -/
def groupRow (g : bald_input_types.ComdatGroup) : bald_output_apply_types.bald_input_types.ComdatGroup :=
  ⟨g.confirm,g.members,g.sig_len,g.shard,g.comdat⟩

/-- The parser and the group reader see the same tables. -/
structure Feeds (o : Object (σ := σ)) (d : Slice Std.U8) (a : bald_input_types.ObjectFile (σ := σ))
    (t : bald_input_parse_tables.SymbolTables) : Prop where
  data : o.headers.data = d
  sections : o.headers.sections = a.sections
  shstrtab : o.headers.shstrtab = a.shstrtab
  symbols : o.symbols = t
  globals : List.Forall₂ (fun x m => Hashed o.keys t.strtab (Sym.st_name x) m) (t.symbols.val.drop t.first_global.val) o.globals.val

/-- One group of the file as Bald keeps it is the group that the reference reads. -/
theorem group_same {look : BaldStage.Lookup} {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    {u : BaldStage.Parsed τ} {o : Object (σ := σ)} (ids : Ids σ) (law : Names look o.keys) (ob : ObjectOf d hs scan t a)
    (same_ : Carried a u.file) (reads : BaldStage.ReadsTables u (bytes d.val) f) (small : d.val.length < 4294967296) (feeds : Feeds o d a t)
    {n p kept g row i s} (run : read_group o n p kept = ok (.Ok (g,row))) (number_ : bald_input_types.SectionId.index p.section = ok i)
    (here : f.sections[i.val]? = some s)
    (cached : ∀ x, o.headers.sections.val[i.val]? = some x → Cached o n (UScalar.cast .Usize x.sh_info))
    (words : ∀ x w, o.headers.sections.val[i.val]? = some x → group_words o x p kept = ok (.Ok w) → Words d x w) :
    BaldStage.SameGroup look (bytes d.val) f (groupRow g) s := by
  have tables := LinkObjects.tables reads.read
  have many : f.sections.size < 4294967296 := by
    rw [← (rows_agree ob.headers tables).1]
    have := ob.headers.sections.fits
    omega
  have total : o.headers.sections.val.length = f.sections.size := by
    rw [feeds.sections,← ob.repaired.length_eq,(rows_agree ob.headers tables).1]
  obtain ⟨j,x,w,number',at_,read,keep⟩ := read_group_ok ids (by omega) run
  cases same (number_.symm.trans number')
  have words := words x w at_ read
  have cached := cached x at_
  rw [feeds.sections] at at_
  obtain ⟨x0,s',r,get,index,header⟩ := section_read ob tables at_
  cases here.symm.trans get
  obtain ⟨_,_,_,start,size,_,info,_⟩ := same_kind r
  have start : x.sh_offset.val = s.start := by rw [start]; exact header.start
  have size : x.sh_size.val = s.size := by rw [size]; exact header.size
  have info : x.sh_info.val = s.info := by rw [info]; exact header.info
  refine ⟨?_,?_,?_⟩
  · obtain ⟨v,first,flag⟩ := keep.flag
    show g.comdat = _
    rw [flag,words.word first,start]
    rfl
  · show g.members.val.map (·.val) = _
    rw [keep.members,words.members,start,size]
  · intro ordered sm nm named spelling
    show g.confirm.val = _ ∧ g.sig_len.val = _ ∧ g.shard.val = _
    rw [keep.confirm,keep.length,keep.shard]
    obtain ⟨y,aty,inside,which⟩ := signature_ok cached keep.signature
    rw [widened,info] at aty which
    rw [feeds.symbols] at aty inside which
    have there : u.file.symbols.val[s.info]? = some (sym y) := by
      rw [same_.symbols,ob.symbols,List.getElem?_map,aty]; rfl
    have both := reads.symbols.2 s.info (sym y) sm there named
    have name_ : BaldStage.text t.strtab y.st_name.val = sm.name := by
      have := both.spelling
      rwa [same_.strtab,ob.strtab] at this
    have short : t.strtab.val.length < 4294967296 := by
      cases e : scan.symtab with
      | none => rw [(ob.tables.none_ e).1] at aty; simp at aty
      | some k =>
        obtain ⟨_,_,_,_,_,strings,_⟩ := ob.tables.some_ k e
        exact table_small strings small
    unfold LinkObjects.groupName at spelling
    split at spelling
    · rename_i some_
      simp only [pure,Except.pure,Except.ok.injEq] at spelling
      subst spelling
      have full : sm.name ≠ [] := by simpa using some_
      rcases which with ⟨le,m,known,h1,h2,h3⟩ | ⟨z,⟨_,zero,_⟩,_⟩ | ⟨_,hash⟩
      · have at' : (t.symbols.val.drop t.first_global.val)[s.info - t.first_global.val]? = some y := by
          rw [List.getElem?_drop,← aty]; congr 1; omega
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at'
        obtain ⟨lt',eq'⟩ := List.getElem?_eq_some_iff.mp known
        have hash := (List.forall₂_iff_get.mp feeds.globals).2 _ lt lt'
        simp only [List.get_eq_getElem,eq,eq'] at hash
        have := spelled law hash short
        rwa [name_,h1,h2,h3] at this
      · rw [feeds.symbols] at zero
        exact (full (name_.symm.trans ((empty_text inside).mpr zero))).elim
      · have := spelled law hash short
        rwa [name_] at this
    · rename_i none_
      have blank : sm.name = [] := by simpa using none_
      obtain ⟨_,shape,spelling⟩ := LinkObjects.bind_read spelling
      have shape := LinkObjects.checked shape
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at shape
      obtain ⟨⟨⟨⟨kind,_⟩,_⟩,_⟩,_⟩ := shape
      split at spelling <;> try contradiction
      rename_i sec found
      split at spelling <;> try contradiction
      rename_i names strings
      obtain ⟨_,good,spelling⟩ := LinkObjects.bind_read spelling
      have good := LinkObjects.checked good
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
      have local_ : s.info < t.first_global.val := by
        have := (reads.globals ordered s.info sm named).mp (by simp [Relr.Elf.Objects.Symbol.binding,kind])
        rwa [same_.first_global,ob.first_global] at this
      have zero := (empty_text inside).mp (name_.trans blank)
      have lt : sm.sect < f.sections.size := (Array.getElem?_eq_some_iff.mp found).1
      -- The section of the symbol, as both number it.
      obtain ⟨k,v,kv,load,ix⟩ := both.sect
      rw [ite_eq_right (by unfold LinkIndex.inputLargeCommon; omega)] at ix
      unfold BaldStage.index at ix
      split at ix
      · omega
      unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx at load
      peel load with q got_
      have got_ := at_ok got_
      rw [kv,there] at got_
      cases got_
      have escape : bald_output_apply_types.bald_elf_types.SHN_XINDEX.val = 0xffff := by
        simp [bald_output_apply_types.bald_elf_types.SHN_XINDEX]
      have same_index : (if y.st_shndx.val = 0xffff then (o.symbols.shndx_ext.val[s.info]?.map (·.val)).getD 0xffff else y.st_shndx.val) = sm.sect := by
        rcases tested load with ⟨e,load⟩ | ⟨e,load⟩
        · have e : y.st_shndx.val = 0xffff := (congrArg UScalar.val e).trans escape
          have load := at_ok load
          rw [kv,same_.shndx_ext,ob.shndx_ext] at load
          rw [ite_eq_left e,feeds.symbols,load]
          exact ix
        · have e : y.st_shndx.val ≠ 0xffff := fun w => e (UScalar.eq_of_val_eq (w.trans escape.symm))
          rw [ite_eq_right e,← ix,← same load,UScalar.cast_val_eq]
          exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.st_shndx.hBounds (by decide))).symm
      have lt' : sm.sect < a.sections.val.length := by rw [← feeds.sections,total]; exact lt
      have at_z := List.getElem?_eq_getElem lt'
      generalize a.sections.val[sm.sect] = z at at_z
      have own : Named o s.info y z := by
        refine ⟨?_,by rw [feeds.symbols]; exact zero,_,same_index,by rw [feeds.sections]; exact at_z⟩
        have : y.st_info.val = sm.info := both.info
        rw [this,kind]
      rcases which with ⟨le,_⟩ | ⟨z',⟨_,_,k',e,get'⟩,hash⟩ | ⟨no,_⟩
      · omega
      · rw [same_index] at e
        rw [← e,feeds.sections,at_z] at get'
        cases get'
        have place : sec.index = sm.sect := (tables.2.2.1 _ _ found).2.1
        rw [place] at spelling
        have label := (reads.headers sm.sect (shdr z) (by rw [same_.sections,List.getElem?_map,at_z]; rfl)).2 names strings good.1 nm spelling
        rw [same_.shstrtab] at label
        have label : BaldStage.text a.shstrtab z.sh_name.val = nm := label
        rw [feeds.shstrtab] at hash
        have := spelled law hash (by
          rw [ob.shstrtab]
          have at_ := ob.headers.names
          unfold NamesAt at at_
          split at at_
          · rw [at_]; decide
          · obtain ⟨_,_,_,whole,_⟩ := at_
            rw [whole]
            simp only [field,List.length_take,List.length_drop]
            omega)
        rwa [label] at this
      · exact (no ⟨z,own⟩).elim

#print axioms group_same

end bald_input_parse
