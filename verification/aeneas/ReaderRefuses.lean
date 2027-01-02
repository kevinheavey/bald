import ReaderErrors
import GroupErrors

/-! An error of the relocation reader means that the object is in the list of malformed ones. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs FileInfo Section crelKind)
open LinkReference.Equivalence (Malformed unwritten)
open LinkReference (StaticRelocations.records StaticRelocations.decodeTable StaticRelocations.implicitWord StaticRelocations.opened)
open bald_elf_abi (Shdr Rela)
open bald_input_parse_tables bald_input_relocations bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Two records of the reference at one place with one symbol. -/
def Alike (a b : LinkCrel.Record) : Prop := a.offset = b.offset ∧ a.symbol = b.symbol

open LinkObjects in
theorem mapped_alike {g : LinkCrel.Record → ResultOf LinkCrel.Record} (keeps : ∀ x y, g x = .ok y → Alike x y) :
    ∀ {xs ys}, xs.mapM g = .ok ys → List.Forall₂ Alike xs ys
  | [],ys,h => by cases (Except.ok.inj h); exact .nil
  | x::xs,ys,h => by
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,rest⟩ := bind_read h
    obtain ⟨zs,tail,last⟩ := bind_read rest
    cases last
    exact .cons (keeps _ _ hy) (mapped_alike keeps tail)

open LinkObjects in
/-- The reference changes neither the places nor the symbols of a decoded table. -/
theorem records_alike {b : ByteArray} {f : FileInfo} {t : Section} {rs} (h : StaticRelocations.records b f t = .ok rs) :
    ∃ table, StaticRelocations.decodeTable b t = .ok table ∧ List.Forall₂ Alike table.rows rs := by
  unfold StaticRelocations.records at h
  split at h
  case h_2 => cases h
  obtain ⟨_,_,h⟩ := bind_read h
  obtain ⟨table,made,h⟩ := bind_read h
  obtain ⟨_,_,h⟩ := bind_read h
  refine ⟨table,made,?_⟩
  dsimp only at h
  split at h
  all_goals
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_read h
  refine mapped_alike (fun x y one => ?_) h
  obtain ⟨_,_,one⟩ := bind_read one
  split at one
  · cases one; exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,one⟩ := bind_read one
    cases one; exact ⟨rfl,rfl⟩

omit [Calls σ] in
theorem coded_contents {q : Inputs (σ := σ)} {t : bald_input_relocations.Table} {b} (h : Coded q t b) {r : Section} {f : FileInfo}
    (kind : r.kind = crelKind) (start : t.header.sh_offset.val = r.start) (size : t.header.sh_size.val = r.size) {rs}
    (made : StaticRelocations.records (bytes q.data.val) f r = .ok rs) :
    ∃ table, LinkCrel.decode (bytes b.val) = .ok table ∧ List.Forall₂ Alike table.rows rs := by
  obtain ⟨table,decoded_,alike⟩ := records_alike made
  refine ⟨table,?_,alike⟩
  obtain ⟨_,whole⟩ := slice64_ok h.2.2
  rw [whole,← LinkFields.bytes_extract,start,size]
  unfold StaticRelocations.decodeTable at decoded_
  simp only [kind,beq_self_eq_true,ite_true] at decoded_
  obtain ⟨_,_,h⟩ := LinkObjects.bind_read decoded_
  exact h

theorem listed_one {rows : Relocations} {l m} (a : Listed rows l) (b : Listed rows m) : l = m := by
  cases rows with
  | Full s => exact a.trans b.symm
  | Compact s =>
    simp only [Listed] at a b
    refine List.ext_getElem? fun i => ?_
    rw [List.forall₂_iff_get] at a b
    by_cases lt : i < s.val.length
    · have x := a.2 i lt (a.1 ▸ lt)
      have y := b.2 i lt (b.1 ▸ lt)
      simp only [List.get_eq_getElem] at x y
      rw [List.getElem?_eq_getElem (a.1 ▸ lt),List.getElem?_eq_getElem (b.1 ▸ lt),same (x.symm.trans y)]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem partner {α β : Type} {R : α → β → Prop} : ∀ {xs ys}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _,_,.cons h rest,x,mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,.head _,h⟩
    · obtain ⟨y,m,r⟩ := partner rest x mem
      exact ⟨y,.tail _ m,r⟩

open LinkObjects in
theorem mapped_each {α β : Type} {g : α → ResultOf β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = .ok ys → ∀ x ∈ xs, ∃ y, g x = .ok y
  | [],_,_,_,mem => by cases mem
  | x::xs,ys,h,x',mem => by
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,rest⟩ := bind_read h
    obtain ⟨zs,tail,_⟩ := bind_read rest
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y,hy⟩
    · exact mapped_each tail x' mem

theorem addends_unread [Quiet σ] {lld st d} {target : Shdr} {xs : alloc.vec.Vec Rela} {e}
    (run : bald_input_relocation_rows.addends (σ := σ) st d target 62#u16 lld xs = ok (.Err e)) : Unread d target st xs.val := by
  obtain ⟨r,again,done_⟩ := addends_yields (σ := σ) (lld := lld) (st := st) (d := d) (target := target) (xs := xs)
    (fun _ => owner_returns) Quiet.stream
  cases same (again.symm.trans run)
  exact done_

open LinkReference.Equivalence (label Restored packed) in
/-- What the parser did with a compressed section that is not damaged. -/
theorem unpacked {lld st} {d : Slice Std.U8} {target : Shdr} {f : FileInfo} {i : Nat} {s : Section} (aim : f.sections[i]? = some s) (kind : target.sh_type.val = s.kind)
    (flags : target.sh_flags.val = s.flags) (start : target.sh_offset.val = s.start) (size : target.sh_size.val = s.size) (some_ : s.kind ≠ 0)
    (flag : s.flags &&& 0x800 ≠ 0) {raw r} (cut : bald_binary_read.slice_u64 d target.sh_offset target.sh_size = ok (some raw)) (fine : ¬Malformed (bytes d.val) f)
    (run : bald_input_decompress.decompress_section (σ := σ) st raw target false false lld = ok r) :
    Restored (LinkReference.Equivalence.filled (bytes d.val) s (label (bytes d.val) f s)) ∧ ∃ w a o, Sound w ∧ w.size.val = number (bytes raw.val) 8 8 ∧
      bald_input_decompress.Stream.decode (σ := σ) w = ok o ∧ r = match o with | .Ok v => .Ok (v.deref,a) | .Err e => .Err e := by
  have in_ : s ∈ f.sections := Array.mem_of_getElem? aim
  have good : Restored (LinkReference.Equivalence.filled (bytes d.val) s (label (bytes d.val) f s)) :=
    by_contra fun no => fine (.contents in_ (by simp [packed,LinkReference.Equivalence.filled,flag]) no)
  have not8 := flagged_holds flag good
  obtain ⟨_,whole⟩ := slice64_ok cut
  have data : bytes raw.val = _ := congrArg bytes whole
  have streamed := flagged_streamed (legacy := false) (lld := lld) kind flags flag
    (by rw [data,start,size,← LinkFields.bytes_extract]; simp [LinkReference.Equivalence.filled,not8,some_]) good
  refine ⟨good,?_⟩
  unfold bald_input_decompress.decompress_section at run
  peel run with r0 opened_
  obtain ⟨w,a,rfl,sound,long⟩ := streamed _ opened_
  peel run with cf go
  cases same go
  dsimp only at run
  peel run with so _so
  peel run with o decoded_
  refine ⟨w,a,o,sound,long,decoded_,?_⟩
  peel run with cf go
  cases o with
  | Ok v =>
    cases same go
    peel run with v1 kept
    cases same kept
    exact (same run).symm
  | Err e =>
    cases same go
    exact (same (bald_elf_crel.passed_on.symm.trans run)).symm

open LinkObjects in
/-- If the reference reads the records, the parser finds their addends too, unless the section is damaged. -/
theorem unread_malformed {st} {d : Slice Std.U8} {target : Shdr} {xs : alloc.vec.Vec Rela} (h : Unread d target st xs.val) (blames : Blames σ)
    {f : FileInfo} {r s : Section} (kind : target.sh_type.val = s.kind) (flags : target.sh_flags.val = s.flags) (start : target.sh_offset.val = s.start)
    (size : target.sh_size.val = s.size) (aim : f.sections[r.info]? = some s) (some_ : s.kind ≠ 0) (inside : s.kind = 0 ∨ s.kind = 8 ∨ s.start + s.size ≤ (bytes d.val).size)
    (crel : r.kind = crelKind) {b : Slice Std.U8} {c} (cut : b.val = Stub.field d.val r.start r.size) (parsed : bald_elf_crel.CrelTable.parse b = ok (.Ok c))
    (shape : bald_elf_crel.CrelTable.explicit c = ok none) (raw : bald_elf_crel.CrelTable.decode c = ok (.Ok xs)) {rs}
    (made : StaticRelocations.records (bytes d.val) f r = .ok rs) : Malformed (bytes d.val) f := by
  obtain ⟨t,is,explicit_,same_⟩ := decode_ok parsed raw
  have plain : t.hasAddends = false := by rw [explicit_,explicit_of shape]; rfl
  have places := rows_placed same_ fun r mem => (bare is r mem).2
  unfold StaticRelocations.records at made
  rw [aim] at made
  dsimp only at made
  obtain ⟨_,_,made⟩ := bind_read made
  obtain ⟨t',dec,made⟩ := bind_read made
  have : t' = t := by
    unfold StaticRelocations.decodeTable at dec
    rw [ite_eq_left (by simpa using crel)] at dec
    obtain ⟨_,_,dec⟩ := bind_read dec
    rw [LinkFields.bytes_extract,← cut] at dec
    cases is.symm.trans dec
    rfl
  subst this
  obtain ⟨_,full,made⟩ := bind_read made
  have rows_ (ne : xs.val ≠ []) : t'.rows ≠ [] := by
    intro none_
    rw [none_] at places
    exact ne (List.forall₂_nil_right_iff.mp places)
  have held (ne : xs.val ≠ []) : s.kind ≠ 8 := by
    intro no
    have := rows_ ne
    simp [Relr.Elf.need,no,this] at full
  have words {held_ : ByteArray} {s' : Section} (each : t'.rows.mapM (fun r => do
      Relr.Elf.need (r.symbol < f.symbols.size) "bad relocation symbol index"
      if t'.hasAddends then return r
      return {r with addend := ← StaticRelocations.implicitWord held_ s' r}) = .ok rs) {x} (mem : x ∈ xs.val) (out : Outside s'.size x) : False := by
    obtain ⟨r',in_,one⟩ := partner same_ x mem
    obtain ⟨_,made⟩ := mapped_each each r' in_
    obtain ⟨_,_,made⟩ := bind_read made
    rw [plain] at made
    obtain ⟨_,word,_⟩ := bind_read made
    unfold StaticRelocations.implicitWord at word
    obtain ⟨n,wide,word⟩ := bind_read word
    obtain ⟨_,fits,_⟩ := bind_read word
    have small := (bare is r' in_).2
    refine out n (by rw [one.info,show (r'.symbol*2^32 + r'.code) % 2^32 = r'.code by omega]; exact wide) ?_
    rw [one.offset]
    by_contra no
    simp [Relr.Elf.need,no] at fits
  have there {o} (cut' : bald_binary_read.slice_u64 d target.sh_offset target.sh_size = ok o) (ne : xs.val ≠ []) : o ≠ none := by
    intro none_
    subst none_
    have := slice64_none cut'
    have := (inside.resolve_left some_).resolve_left (held ne)
    rw [bytes_size] at this
    omega
  rcases h with ⟨cut',_,ne⟩ | ⟨flag,mem,out⟩ | ⟨flag,cut',run⟩ | ⟨flag,cut',run,mem,out⟩
  · exact (there cut' ne rfl).elim
  · exfalso
    have ne := rows_ (List.ne_nil_of_mem mem)
    rw [flags] at flag
    rw [plain] at made
    have opened_ : StaticRelocations.opened (bytes d.val) s = .ok (bytes d.val,s) := by
      unfold StaticRelocations.opened
      rw [ite_eq_left (by simpa using flag)]; rfl
    split at made
    · rename_i no; simp at no; exact ne no
    rw [opened_] at made
    rw [size] at out
    exact words (by rw [plain]; exact made) mem out
  · refine by_contra fun fine => ?_
    rw [flags] at flag
    obtain ⟨good,w,a,o,sound,_,decoded_,back⟩ := unpacked aim kind flags start size some_ flag cut' fine run
    cases o with
    | Err e => exact blames.stream decoded_ sound
    | Ok v => cases back
  · refine by_contra fun fine => ?_
    have ne := rows_ (List.ne_nil_of_mem mem)
    rw [flags] at flag
    obtain ⟨good,w,a,o,sound,long,decoded_,back⟩ := unpacked aim kind flags start size some_ flag cut' fine run
    cases o with
    | Err e => cases back
    | Ok v' =>
    cases back
    have whole := blames.expanded decoded_
    rw [plain] at made
    split at made
    · rename_i no; simp at no; exact ne no
    obtain ⟨⟨held_,s'⟩,opened_,made⟩ := bind_read made
    refine words (s' := s') (by rw [plain]; exact made) mem ?_
    unfold StaticRelocations.opened at opened_
    rw [ite_eq_right (by simpa using flag)] at opened_
    obtain ⟨_,_,opened_⟩ := bind_read opened_
    obtain ⟨out_,expands,opened_⟩ := bind_read opened_
    cases opened_
    have long_ := LinkZlib.inflate_size expands
    dsimp only
    obtain ⟨_,raw_⟩ := slice64_ok cut'
    rw [long_]
    have : number ((bytes d.val).extract s.start (s.start+s.size)) 8 8 = w.size.val := by
      rw [long,raw_,start,size,LinkFields.bytes_extract]
    rw [this,← whole]
    simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val] using out

/-- Bald's reason is one of the list. -/
theorem spoiled_malformed [Quiet σ] (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {q : Inputs (σ := σ)} (blames : Blames σ) {f : FileInfo}
    (ok_ : readInfoAs 8 1 (bytes q.data.val) = .ok f) (agree : Agree q.sections.val f) (machine : q.machine = 62#u16)
    (many : q.symbols.val = f.symbols.size) (own : ∀ r : Section, r ∈ f.sections → r.relocations = true → ∃ i, q.symbol_table = some i ∧ i.val = f.table)
    (h : Spoiled q) : Malformed (bytes q.data.val) f := by
  have tables := LinkObjects.tables ok_
  obtain ⟨_,_,inside⟩ := header_of ok_
  have row {j : Nat} {x} (here : q.sections.val[j]? = some x) := agree.rows j x here
  have rel {x : Shdr} {s : Section} (is : IsTable x) (kind : x.sh_type.val = s.kind) : s.relocations = true := by
    unfold IsTable at is
    simp only [Section.relocations,Bool.or_eq_true,beq_iff_eq,crelKind]
    omega
  have mem {j : Nat} {s} (there : f.sections[j]? = some s) : s ∈ f.sections := Array.mem_of_getElem? there
  rcases h with @⟨j,x,here,is,why⟩ | ⟨here,here',lt,is,is',dest⟩ | ⟨here,is,why⟩ | @⟨j,t,here,is,target,why⟩
  · obtain ⟨r,there,_,kind,_,_,_,info,_⟩ := row here
    refine .target (mem there) (rel is kind) ?_
    rw [← info]
    cases aim : f.sections[(_ : Nat)]? with
    | none => exact .inr rfl
    | some s =>
      have inside_ := (Array.getElem?_eq_some_iff.mp aim).1
      rw [← agree.count] at inside_
      have at_ := List.getElem?_eq_getElem inside_
      obtain ⟨s',there',_,kind',_⟩ := row at_
      cases aim.symm.trans there'
      refine (why _ at_).imp_right fun yes => ?_
      have wrote : unwritten s = true := by
        unfold is_table at yes
        peel yes with b relocs
        simp only [unwritten,Bool.or_eq_true]
        obtain ⟨yes_,_⟩ | ⟨_,yes⟩ := tested yes
        · exact .inl (rel ((is_table_ok relocs).mp yes_) kind')
        · refine .inr ?_
          rw [← kind']
          split at yes
          all_goals first
            | (rename_i e; rw [e]; decide)
            | cases same yes
      simpa using wrote
  · obtain ⟨r,there,index,kind,_,_,_,info,_⟩ := row here
    obtain ⟨r',there',index',kind',_,_,_,info',_⟩ := row here'
    exact .shared (mem there) (mem there') (by omega) (rel is kind) (rel is' kind') (by omega)
  · obtain ⟨r,there,_,kind,_,_,link,_,_⟩ := row here
    obtain ⟨i,own_,at_⟩ := own r (mem there) (rel is kind)
    exact .unlinked (mem there) (rel is kind) fun e => why i own_ (by omega)
  · obtain ⟨r,there,index,kind,start,size_,link,info,stride_,_⟩ := row here
    obtain ⟨s,aim,_,kind',start',extent,_,info',_,flags⟩ := row target
    rw [info] at aim
    have crel (a : t.header.sh_type.val ≠ 4) (b : t.header.sh_type.val ≠ 9) : r.kind = crelKind := by
      unfold IsTable at is
      simp only [crelKind]; omega
    have alloc (l : Loaded t.target_header) : s.flags &&& 2 ≠ 0 := by
      intro zero
      refine l (UScalar.eq_of_val_eq ?_)
      rw [← flags] at zero
      simpa using zero
    -- A place or a symbol that the reference finds too.
    have astray {b : Slice Std.U8} {x : LinkCrel.Table} {r' : LinkCrel.Record} (coded : Coded q t b) (dec : LinkCrel.decode (bytes b.val) = .ok x)
        (loaded : Loaded t.target_header) (mem_ : r' ∈ x.rows) (bad : f.symbols.size ≤ r'.symbol ∨ s.size < r'.offset) :
        Malformed (bytes q.data.val) f := by
      by_cases good : ∃ rs, StaticRelocations.records (bytes q.data.val) f r = .ok rs
      · obtain ⟨rs,made⟩ := good
        obtain ⟨x',dec',alike⟩ := coded_contents coded (crel coded.1 coded.2.1) start size_ made
        cases dec.symm.trans dec'
        obtain ⟨y,in_,off,sym⟩ := partner alike _ mem_
        exact .outside (mem there) aim (alloc loaded) (.inr made) in_ (by rw [← off,← sym]; exact bad)
      · exact .compact (mem there) (crel coded.1 coded.2.1) fun rs made => good ⟨rs,made⟩
    rcases why with four | ⟨four,why⟩ | cut | ⟨four,loaded,rec,stray⟩ | ⟨coded,no⟩ | ⟨coded,parsed,shape,raw,failed⟩ |
      ⟨coded,dec,loaded,mem_,big⟩ | ⟨coded,dec,loaded,listed,places,stray⟩
    · exact .implicit (mem there) (by omega)
    · exact .stride (mem there) (by omega) (by omega)
    · exfalso
      have := slice64_none cut
      have := (inside r (Array.mem_toList_iff.mpr (mem there))).2
      rw [bytes_size] at this
      unfold IsTable at is
      omega
    · obtain ⟨l,listed,count,fits,each⟩ := records_rows relas_ rec
      obtain ⟨l',listed',x,mem_,bad⟩ := stray
      cases listed_one listed listed'
      obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem_
      obtain ⟨off,word,_⟩ := each i x at_
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      refine .outside (mem there) aim (alloc loaded) (.inl ⟨by omega,rfl⟩)
        (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩) ?_
      simp only [LinkReference.StaticRelocations.row]
      rw [number_halves] at word
      have low := number_small (bytes q.data.val) (t.header.sh_offset.val + i*24 + 8)
      rw [start] at off word low
      rw [Nat.mul_comm 24 i,← many,← extent,show r.start + i*24 + 12 = r.start + i*24 + 8 + 4 by omega]
      rcases bad with ⟨_,bad⟩ | bad
      · left; rw [word] at bad; omega
      · right; omega
    · exact .compact (mem there) (crel coded.1 coded.2.1) fun rs made => by
        obtain ⟨x,dec,_⟩ := coded_contents coded (crel coded.1 coded.2.1) start size_ made
        exact no x dec
    · rw [machine] at failed
      by_cases null : s.kind = 0
      · exact .target (mem there) (rel is kind) (.inr (by rw [aim]; simp [unwritten,null]))
      refine by_contra fun fine => ?_
      obtain ⟨rs,made⟩ : ∃ rs, StaticRelocations.records (bytes q.data.val) f r = .ok rs := by
        by_contra none_
        exact fine (.compact (mem there) (crel coded.1 coded.2.1) fun rs made => none_ ⟨rs,made⟩)
      exact fine (unread_malformed (addends_unread failed) blames kind' flags start' extent aim null (inside s (Array.mem_toList_iff.mpr (mem aim))).2
        (crel coded.1 coded.2.1) (by rw [(slice64_ok coded.2.2).2,start,size_]) parsed shape raw made)
    · exact astray coded dec loaded mem_ (.inl (many ▸ big))
    · obtain ⟨l',listed',x,mem_,bad⟩ := stray
      cases listed_one listed listed'
      obtain ⟨y,in_,off,sym⟩ := partner places x mem_
      rcases bad with ⟨no,_⟩ | bad
      · cases no
      · exact astray coded dec loaded in_ (.inr (by rw [← off,← extent]; exact bad))

/-- The symbol table that the scan found is the reference's, if a section has relocations. -/
theorem table_chosen {b : ByteArray} {f : FileInfo} {l : List Shdr} {scan : SectionScan} (ok_ : readInfoAs 8 1 b = .ok f) (agree : Agree l f)
    (seen : Seen l l.length scan) {r : Section} (mem : r ∈ f.sections) (rel : r.relocations = true) : ∃ i, scan.symtab = some i ∧ i.val = f.table := by
  obtain ⟨_,⟨st,only_,index,_⟩ | ⟨free,_⟩,_⟩ := header_of ok_
  case inr =>
    have := List.all_eq_true.mp free r (Array.mem_toList_iff.mpr mem)
    simp [Relr.Elf.Objects.symbolIndependent,rel] at this
  cases table : scan.symtab with
  | none =>
    exfalso
    have mem : st ∈ f.sections.toList.filter (fun s => s.kind == 2) := by rw [only_]; exact .head _
    obtain ⟨mem,kind⟩ := List.mem_filter.mp mem
    obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
    have slot : f.sections[j]? = some st := by rwa [Array.getElem?_toList] at slot
    have lt : j < l.length := by rw [agree.count]; exact (Array.getElem?_eq_some_iff.mp slot).1
    have here := List.getElem?_eq_getElem lt
    obtain ⟨s,get,_,k,_⟩ := agree.rows _ _ here
    cases slot.symm.trans get
    exact seen.noTable table _ _ lt here (k.trans (by simpa using kind))
  | some i =>
    obtain ⟨_,x,here,kind⟩ := seen.table i table
    obtain ⟨s,slot,at_,kind_,_⟩ := agree.rows _ _ here
    have mem : s ∈ f.sections.toList.filter (fun s => s.kind == 2) :=
      List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot),by simp [← kind_,kind]⟩
    rw [only_] at mem
    obtain rfl : s = st := by simpa using mem
    exact ⟨i,rfl,by omega⟩

/-- **An error of the relocation reader means that the object is malformed.** -/
theorem relocations_refuse [Quiet σ] {lld : Bool} (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {d : Slice Std.U8} (blames : Blames σ)
    {par storage nm} {f : FileInfo} {sections : Slice Shdr} {scan : SectionScan} {t : SymbolTables} {e}
    (gnu : lld = false → bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (agree : Agree sections.val f) (seen : Seen sections.val sections.val.length scan)
    (syms : SymbolsOf d sections.val scan t) (short : d.val.length < 2^32) (small : sections.val.length < 2^32)
    (h : parse_with_mode (σ := σ) par storage nm d sections (t.symbols.len,scan.symtab) scan.relocation_tables lld = ok (.Err e)) :
    Malformed (bytes d.val) f := by
  by_cases marks : Relr.Elf.bytes (bytes d.val) 14 = 2 ∨ Relr.Elf.bytes (bytes d.val) 15 = 1
  · exact .marked marks
  have byte {i : Nat} {x} (here : d.val[i]? = some x) : Relr.Elf.bytes (bytes d.val) i = x.val := by
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp here
    have one : number (bytes d.val) i 1 = Relr.Elf.bytes (bytes d.val) i := by simp [number,Relr.Store.read,Relr.value]
    rw [← one,LinkFields.number_unsigned _ _ _ (by omega),Stub.single _ _ lt]
    simp [Stub.unsigned]
  have wide : Wide d := fun x here is => marks (.inr (by rw [byte here,is]; rfl))
  have plain : ∀ x, d.val[14]? = some x → x ≠ 2#u8 := fun x here is => marks (.inl (by rw [byte here,is]; rfl))
  have formal := formal_of ok_
  have room := formal.room
  rw [bytes_size] at room
  have some_ := (header_of ok_).1.count
  unfold parse_with_mode at h
  replace h : parse_impl (σ := σ) lld par storage nm d sections (t.symbols.len,scan.symtab) scan.relocation_tables = ok (.Err e) := by
    obtain ⟨on,h⟩ | ⟨off,h⟩ := tested h
    · rw [on]; exact h
    · rw [show lld = false by simpa using off]; exact h
  unfold parse_impl at h
  dsimp only at h
  peel h with slots made
  peel h with o cut
  peel h with machine word
  cases machine_ok ⟨o,cut,word⟩ (by omega) (header_of ok_).1.machine
  peel h with ordered ord
  have ord : ordered = false := (same ord).symm
  subst ord
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · peel h with sc compact
    peel h with s empty
    peel h with s1 empty1
    cases same h
  peel h with tables made1
  peel h with nsyms count
  peel h with own kept
  peel h with kind marked
  peel h with image form
  peel h with b _b
  peel h with b1 _b1
  peel h with lim upper
  peel h with sr _made
  peel h with r run
  have own_ : own = scan.symtab := by
    cases table : scan.symtab with
    | none => rw [table] at kept; exact (same kept).symm
    | some i =>
      obtain ⟨_,x,here,is⟩ := seen.table i table
      rw [table] at kept
      dsimp only [core.option.Option.filter] at kept
      peel kept with keep test
      unfold parse_impl.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once at test
      peel test with y at_
      cases (got at_).trans here
      have keep_ : ok (decide (x.sh_type = bald_elf_types.SHT_SYMTAB)) = ok keep := test
      have two : x.sh_type = bald_elf_types.SHT_SYMTAB := UScalar.eq_of_val_eq (by rw [is]; simp [bald_elf_types.SHT_SYMTAB])
      rw [← same keep_,two] at kept
      simpa using (same kept).symm
  have image_ : image = none := by
    unfold bald_reloc_wire.image_kind at marked
    peel marked with o1 at1
    peel marked with a test1
    peel marked with o2 at2
    peel marked with c test2
    cases same marked
    cases not_wide wide at1 test1
    have no : c = false := by
      have here := got at2
      have fourteen : bald_elf_types.EI_TRANSCODED_MSB.val = 14 := by simp [bald_elf_types.EI_TRANSCODED_MSB]
      rw [fourteen] at here
      cases o2 with
      | none => simpa [core.option.PartialEqOption.eq] using (same test2).symm
      | some x =>
        have other := plain x here.symm
        have := same test2
        rw [← same test2]
        simpa [core.cmp.impls.PartialEqU8.eq,bald_elf_types.ELFDATA2MSB] using other
    subst no
    simp only [core.option.Option.filter] at form
    peel form with x tests
    have tests : ok false = ok x := tests
    cases same tests
    exact (same form).symm
  subst own_ image_
  have blank : ∀ v ∈ slots.val, v.val = 0 := by
    unfold bald_input_storage.LinkStorage.relocation_slots at made
    rw [← same made]
    intro v mem
    have zero : ¬sections.val = [] ∧ v = 0#u32 := by simpa using mem
    rw [zero.2]; rfl
  have limit : lim.val = 2^24 := by
    rw [← same (ShortTables.first_range.1.symm.trans upper)]
    exact ShortTables.first_range.2
  have stride := relas_.size
  have told := headers_tell (q := ⟨storage,nm,d,sections,nsyms,scan.symtab,62#u16,none,b,b1⟩) blames rfl wide rfl rfl stride gnu small rfl blank
    (by simp) (by simp) (by simp [UScalar.lt_equiv,limit]) _ run
  have finish := spoiled_malformed relas_ (q := ⟨storage,nm,d,sections,nsyms,scan.symtab,62#u16,none,b,b1⟩) blames ok_ agree rfl
    (by
      have many := (names_inside ok_ agree seen syms).1
      have few : t.symbols.val.length < 2^32 := by
        cases table : scan.symtab with
        | none => rw [(syms.none_ table).1]; simp
        | some i =>
          obtain ⟨x,_,_,⟨raw,_,rows,moved⟩,_⟩ := syms.some_ i table
          have := rows.fits
          rw [moved,List.length_map]
          omega
      dsimp only
      rw [← many,← same count,UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simpa using few)) (fun r mem rel => table_chosen ok_ agree seen mem rel)
  obtain ⟨pass,tables1,later,slots1,found⟩ := r
  dsimp only [Std.uncurry] at h told
  peel h with r checked
  peel h with cf go
  obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    obtain ⟨_,again,tells⟩ := deferred_yields (σ := σ) (par := par) (nm := nm) (n := nsyms) (l := later.deferred.deref)
    cases same (again.symm.trans checked)
    obtain ⟨z,mem,stray⟩ := tells _ rfl
    obtain ⟨j,x,here,is,t',rfl,target,waits⟩ := told.2 z (by simpa [alloc.vec.Vec.deref] using mem)
    exact finish (.table here is target (waits.fault stray))
  peel h with cf1 go1
  obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
  case inr => exact finish (told.1 e rfl)
  peel h with lazy_ kept_
  peel h with w first
  peel h with t2 read
  peel h with sc _short
  cases same h

#print axioms relocations_refuse

end bald_input_parse
