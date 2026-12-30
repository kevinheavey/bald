import DsoIntact
import DsoNamed
import DsoHashTable

/-! What Bald knows about a library after it read it, and that this is what the reference reads. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames
open ParseRun (same)
namespace bald_dynamic
open bald_dso_gnu_hash (Lookup)
open bald_dso_definitions bald_dso_tables
open bald_elf_abi (Ehdr Shdr Sym)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Machine SharedFile SharedSymbol given)
open SystemLink.Stages (LibrarySymbol intact answers firsts pathParts)
variable {σ : Type} [Foreign σ] [Calls σ]

/-! ## Names without zero bytes -/

theorem spelled_clean (t : List Std.U8) (at_ : Nat) : 0#u8 ∉ spelled t at_ := by
  unfold spelled
  induction t.drop at_ with
  | nil => simp
  | cons b t ih =>
    rw [List.takeWhile_cons]
    by_cases h : b = 0#u8
    · simp [h]
    · rw [ite_eq_left (by simpa using h),List.mem_cons,not_or]
      exact ⟨fun e => h e.symm,ih⟩

theorem lookup_mem {α : Type} {n : Nat} {t : α} : ∀ {rows : List (Nat × α)}, rows.lookup n = some t → (n,t) ∈ rows
  | [], h => by cases h
  | (k,x) :: rows, h => by
    rw [List.lookup_cons] at h
    cases e : n == k with
    | true => rw [e] at h; cases h; rw [beq_iff_eq.mp e]; exact List.mem_cons_self
    | false => rw [e] at h; exact List.mem_cons_of_mem _ (lookup_mem h)

theorem walk_clean {b strings stop p rows o} (w : Walk b strings stop p rows o) : ∀ r ∈ rows, 0#u8 ∉ r.2 := by
  induction w with
  | start => intro _ h; cases h
  | step _ one ih =>
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ih r mem
    · obtain rfl := List.mem_singleton.mp mem
      show 0#u8 ∉ _
      rw [one.named]; exact spelled_clean _ _

/-- The versions that the parser reads have no zero byte in their names. -/
theorem called_clean (host : Host σ) (defined_ : DefinedLayouts σ) {nm d hs} {names : alloc.vec.Vec (Option (Slice Std.U8))} (parsed : parse_verdef (σ := σ) nm d hs = ok (.Ok names))
    {l : Lookup} (are : l.versions.val = names.val) {n : Nat} {t} (is : called l n = some t) : 0#u8 ∉ t := by
  have read := parse_verdef_ok host defined_ parsed
  rw [called,are] at is
  change (held names.val n).map (·.val) = some t at is
  cases found : hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERDEF) with
  | none =>
    rw [found] at read
    rw [show names.val = [] from read] at is
    simp [held] at is
  | some x =>
    rw [found] at read
    obtain ⟨_,_,rows,_,_,_,_,_,tabled,walk⟩ := read
    rw [tabled n] at is
    have mem := List.mem_reverse.mp (lookup_mem is)
    rcases walk with walk | ⟨none_,_⟩
    · exact walk_clean walk _ mem
    · rw [none_] at mem; cases mem

/-- The names of a symbol have no zero byte. -/
theorem names_clean {l : Lookup} (versions : ∀ n t, called l n = some t → 0#u8 ∉ t) {i : Nat} {r} (mem : r ∈ plainAt l i ++ versionedAt l i) :
    0#u8 ∉ r.1 := by
  cases h : l.syms.val[i]? with
  | none => simp [plainAt,versionedAt,h] at mem
  | some y =>
    simp only [plainAt,versionedAt,h,Option.elim] at mem
    rcases List.mem_append.mp mem with mem | mem
    · unfold plainOf at mem
      split at mem
      · rw [List.mem_singleton.mp mem]; exact spelled_clean _ _
      · cases mem
    · unfold versionedOf at mem
      split at mem
      · obtain ⟨v,at_,rfl⟩ := List.mem_map.mp mem
        have := versions _ _ (Option.mem_toList.mp at_)
        simp only [List.mem_append,List.mem_cons,not_or]
        exact ⟨spelled_clean _ _,by decide,this⟩
      · cases mem

/-! ## Which names lead to a definition -/

theorem owner_shown {l : Lookup} {i : Nat} {text : List Std.U8} (own : text ∈ (plainAt l i ++ versionedAt l i).map (·.1)) :
    ∃ y, l.syms.val[i]? = some y ∧ Shown l i y := by
  obtain ⟨r,mem,_⟩ := List.mem_map.mp own
  cases h : l.syms.val[i]? with
  | none => simp [plainAt,versionedAt,h] at mem
  | some y =>
    simp only [plainAt,versionedAt,h,Option.elim,plainOf,versionedOf] at mem
    refine ⟨y,rfl,?_⟩
    rcases List.mem_append.mp mem with mem | mem <;> split at mem
    · rename_i h; exact h.1
    · cases mem
    · rename_i h; exact h.1
    · cases mem

theorem named_own {l : Lookup} (plain : Plain l) {text : List Std.U8} (clean : 0#u8 ∉ text) {i : Nat} (found : named l text = some i) :
    0 < i ∧ i < l.syms.val.length ∧ text ∈ (plainAt l i ++ versionedAt l i).map (·.1) := by
  have own : HashedNames.default l text i = true ∨ asked l text i = true := by
    unfold named choice at found
    rcases Option.or_eq_some_iff.mp found with found | ⟨_,found⟩
    · rcases Option.or_eq_some_iff.mp found with found | ⟨_,found⟩
      · exact .inl (List.mem_filter.mp (List.mem_of_find?_eq_some found)).2
      · exact .inl (List.mem_filter.mp (List.mem_of_head? found)).2
    · exact .inr (List.find?_some found)
  have own := (owns_iff plain clean i).mpr own
  refine ⟨?_,named_inside found,own⟩
  rcases Nat.eq_zero_or_pos i with rfl | h
  · obtain ⟨y,at_,shown⟩ := owner_shown own
    exact absurd shown (plain.first y at_)
  · exact h

theorem own_named {l : Lookup} (plain : Plain l) {text : List Std.U8} (clean : 0#u8 ∉ text) {i : Nat} (own : text ∈ (plainAt l i ++ versionedAt l i).map (·.1)) :
    ∃ j, named l text = some j := by
  obtain ⟨y,at_,_⟩ := owner_shown own
  have inside : i ∈ List.range l.syms.val.length := List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1
  cases found : named l text with
  | some j => exact ⟨j,rfl⟩
  | none =>
    unfold named choice at found
    rw [Option.or_eq_none_iff,Option.or_eq_none_iff] at found
    obtain ⟨⟨_,first⟩,second⟩ := found
    rcases (owns_iff plain clean i).mp own with own | own
    · have := List.head?_eq_none_iff.mp first
      have : i ∈ ([] : List Nat) := this ▸ List.mem_filter.mpr ⟨inside,own⟩
      cases this
    · exact absurd own (List.find?_eq_none.mp second i inside)

/-! ## The library that Bald knows -/

open Classical in
/-- What a call returns, if it does. -/
noncomputable def returned {α : Type} (r : Result α) : Option α := if h : ∃ v, r = ok v then some h.choose else none

theorem returned_ok {α : Type} (v : α) : returned (ok v) = some v := by
  have some_ : ∃ w, (ok v : Result α) = ok w := ⟨v,rfl⟩
  rw [returned,dite_eq_left some_]
  exact congrArg some (same some_.choose_spec).symm

/-- What Bald answers about the definition with this name. -/
noncomputable def about (u : SharedObject (σ := σ)) (key : Slice Std.U8) : Option LibrarySymbol := do
  let d ← (returned (u.definition key)).join
  let grows ← returned (u.enlarges_common d)
  let replaces ← returned (u.displaces_common d)
  let align ← returned (u.copy_alignment d)
  return recorded d grows replaces align

/-- The names that the parser lists. -/
def listedKeys (u : SharedObject (σ := σ)) : List (Slice Std.U8) := (u.defs.source : Option (Source (σ := σ))).elim [] fun s => s.list.keys.val

open Classical in
/-- What the parser returned, as the claim takes it: each listed name once, with the answers of `definition`, `enlarges_common`,
`displaces_common` and `copy_alignment`. -/
noncomputable def known (u : SharedObject (σ := σ)) : SystemLink.Stages.Library where
  soname := letters u.soname.val
  needed := u.needed.val.map fun n => letters n.val
  folders := u.runpath.val.map fun n => letters n.val
  definitions := (listedKeys u).dedup.filterMap fun k => (about u k).map fun r => (letters k.val,r)
  requests := ((named_refs u.refs).filter bySymbol).map requested

theorem about_ok {u : SharedObject (σ := σ)} {key : Slice Std.U8} {d : DsoSym} (is : u.definition key = ok (some d)) {grows replaces align}
    (g : u.enlarges_common d = ok grows) (r : u.displaces_common d = ok replaces) (a : u.copy_alignment d = ok align) :
    about u key = some (recorded d grows replaces align) := by
  unfold about
  rw [is,returned_ok]
  simp only [Option.join_some,Option.bind_eq_bind,Option.bind_some,g,r,a,returned_ok]
  rfl

omit [Calls σ] in
/-- The two questions about tentative storage always have an answer. -/
theorem common_some (u : SharedObject (σ := σ)) (d : DsoSym) : (∃ g, u.enlarges_common d = ok g) ∧ ∃ r, u.displaces_common d = ok r := by
  have grows : ∃ g, u.enlarges_common d = ok g := by
    unfold SharedObject.enlarges_common
    split
    · exact ⟨_,rfl⟩
    · split <;> exact ⟨_,Straight.pass rfl _⟩
  refine ⟨grows,?_⟩
  obtain ⟨g,grows⟩ := grows
  unfold SharedObject.displaces_common
  cases g with
  | false => exact ⟨_,Straight.pass grows _⟩
  | true =>
    have inner : ∃ r, (do
        let b1 ← DsoSym.is_common d
        if b1 then ok false else do
          let (i,_) ← DsoSym.location d
          let i1 ← lift (core.convert.num.FromUsizeU16.from i)
          let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Shdr) u.sections.headers i1
          core.option.Option.is_none_or SharedObject.displaces_common.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool o d) = ok r := by
      by_cases c : d.shndx = bald_elf_types.SHN_COMMON
      · exact ⟨false,(Straight.pass (show DsoSym.is_common d = ok true by unfold DsoSym.is_common; rw [decide_eq_true c]) _).trans rfl⟩
      · obtain ⟨r,last⟩ : ∃ r, core.option.Option.is_none_or SharedObject.displaces_common.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool
            u.sections.headers.val[(core.convert.num.FromUsizeU16.from d.shndx).val]? d = ok r := by
          cases u.sections.headers.val[(core.convert.num.FromUsizeU16.from d.shndx).val]? with
          | none => exact ⟨_,rfl⟩
          | some h =>
            show ∃ r, SharedObject.displaces_common.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool.call_once d h = ok r
            unfold SharedObject.displaces_common.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool.call_once
            split <;> exact ⟨_,rfl⟩
        refine ⟨r,(Straight.pass (show DsoSym.is_common d = ok false by unfold DsoSym.is_common; rw [decide_eq_false c]) _).trans ?_⟩
        refine (Straight.pass (show DsoSym.location d = ok (d.shndx,d.value) from rfl) _).trans ?_
        exact (Straight.pass rfl _).trans ((Straight.pass (get_index _ _) _).trans last)
    obtain ⟨r,inner⟩ := inner
    exact ⟨r,(Straight.pass grows _).trans inner⟩

/-- The hash table that the parser found leads to each visible definition, as the loader relies on it, too. -/
def Covers (σ : Type) [Foreign σ] [Calls σ] (l : Lookup) : Prop := ∀ g, l.hash = some g → ∃ hash : List Std.U8 → Std.U32,
  (∀ t, bald_elf_hash.gnu_hash (σ := σ) t = ok (hash t.val)) ∧ ∀ text i, entry l text i ≠ none → i ∈ found g (hash text)

/-- What the proofs assume of the computer, of rustc and of `bytemuck`, beside `Layouts`. -/
structure Assumed (σ : Type) [Foreign σ] [Calls σ] (d : List Std.U8) (content : cell.MapCell (σ := σ) → Option Map) : Prop where
  host : Host σ
  defined_ : DefinedLayouts σ
  needed : NeededLayouts σ d
  half : Casts σ U16.Insts.BytemuckPodPod 2 fun l x => x.val = Stub.unsigned l
  words : Casts σ U32.Insts.BytemuckPodPod 4 fun l x => x.val = Stub.unsigned l
  wides : Casts σ U64.Insts.BytemuckPodPod 8 fun l x => x.val = Stub.unsigned l
  cells : Cells σ content

/-- The alignment of a section, as the claim reads it. -/
theorem align_number {d : List Std.U8} {e : Ehdr} {hs : List Shdr} (headers : Headers d e hs) {j : Nat} {h : Shdr} (at_ : hs[j]? = some h) :
    number (bytes d) (number (bytes d) 40 8+64*j+48) 8 = h.sh_addralign.val := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have room : e.e_shoff.val + j*64 + 64 ≤ d.length := by have := headers.sections.fits; omega
  have start : number (bytes d) 40 8 = e.e_shoff.val := by
    have := number_field d (p := 0) (N := 64) (by have := headers.fits; omega) 40 8 (by decide)
    rw [Nat.zero_add] at this
    rw [this,headers.file.shoff]
  rw [start,show e.e_shoff.val+64*j+48 = e.e_shoff.val+j*64+48 by omega,number_field d room 48 8 (by decide)]
  exact (headers.sections.row _ _ at_).align.symm

theorem unlabelled {α : Type} {path : String} {r : CoreLink.Result α} {a : α} (h : CoreLink.label path r = .ok a) : r = .ok a := by
  cases r <;> simp_all [CoreLink.label,Except.mapError]

/-- What a lookup in Bald's library says about the library that the reference reads, for any name without `@@`: there is a definition if the reference has one, and it is
the reference's first symbol with the name. The one exception is the definition of a version of the file, which the
reference leaves out. -/
def Looks (u : SharedObject (σ := σ)) (file : SharedFile) : Prop := ∀ k : Slice Std.U8, 0#u8 ∉ k.val → doubled k.val = none →
  (u.definition k = ok none ∧ (firsts file)[letters k.val]? = none) ∨
  ∃ d grows replaces align, u.definition k = ok (some d) ∧ u.enlarges_common d = ok grows ∧ u.displaces_common d = ok replaces ∧ u.copy_alignment d = ok align ∧
    ((recorded d grows replaces align).marker (letters k.val) = true ∧ (∃ v ∈ file.versions, letters k.val = v ∨ letters k.val = v ++ "@" ++ v) ∨
      ∃ y, (firsts file)[letters k.val]? = some y ∧ (recorded d grows replaces align).is file y = true)

/-- What the parser returned is what the reference reads from the same file. -/
theorem known_reads {content : cell.MapCell (σ := σ) → Option Map} {d fallback : Slice Std.U8} (assumed : Assumed σ d.val content)
    {u : SharedObject (σ := σ)} {e : Ehdr} {hs : Slice Shdr} {names index lld} (comes : Comes lld content d fallback u e hs names index)
    (small : d.val.length < 24 * 2^32) (tables : ∀ s : Source (σ := σ), u.defs.source = some s → Covers σ s.lookup)
    {path : String} {file : SharedFile} (run : SharedFile.read path (letters fallback.val) (bytes d.val) = .ok file) (x86 : file.machine = .x86)
    (ok_ : intact (bytes d.val) file = true) (strict : lld = true → SystemLink.Stages.wellNamed (bytes d.val) = true) : (known u).Reads file ∧ Looks u file := by
  unfold SharedFile.read at run
  have run := unlabelled run
  cases machine : Machine.ofFile (bytes d.val) with
  | none => rw [machine] at run; cases run
  | some m =>
  rw [machine] at run
  obtain ⟨f,info,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨soname,needed,runpath⟩,identity,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨symbols,defs'⟩,contents,run⟩ := CoreLink.bind_ok.mp run
  cases run
  obtain rfl : m = .x86 := x86
  have intact_ := intact_ok info ok_
  obtain ⟨⟨dyn,only_,few⟩,usual,needs_,once,aligned,access⟩ := intact_
  -- The tables of both sides.
  obtain ⟨st,strings,theirs⟩ := SystemLink.tabulated (machine := 62) info
  have secs := sections_same comes.headers theirs
  obtain ⟨h,oneH,rows⟩ := symbols_same (σ := σ) comes.headers theirs
  have only' := only_
  rw [secs] at only'
  obtain ⟨n,g,atG,isDyn,oneG⟩ := mapped_single only'
  subst isDyn
  obtain ⟨l,t,s,x,isData,isSections,isEhdr,isVersym,isVersions,isLld,programs,read,asked_,dynamic,own1,own2,own3⟩ := comes.tables g h oneH oneG
  obtain ⟨defs,needs,dyn',table,isDyn',linked,isNeeds,same_,each,all_,are⟩ :=
    beside_ok assumed.host assumed.defined_ assumed.half comes info usual contents ⟨isData,isSections,isEhdr,isVersym,isVersions⟩ oneH read
  have found6 : f.sections.toList.find? (·.kind == 6) = some (section_ n g) := by
    rw [← List.head?_filter,only_]; rfl
  obtain rfl : dyn' = section_ n g := Option.some.inj (isDyn'.symm.trans found6)
  obtain ⟨xs,strs,t6,a1,a2,a3,a4,a5,a6,_,a8⟩ := dynamic
  rw [isSections] at a4
  rw [isData] at a3 a5 a6
  have isTable : table = section_ g.sh_link.val t6 := by
    rw [show (section_ n g).link = g.sh_link.val from rfl,← Array.getElem?_toList,secs,List.getElem?_mapIdx,a4] at linked
    exact (Option.some.inj linked).symm
  subst isTable
  -- The library itself.
  have identity_ := identity_ok (fallback := fallback.val) isDyn' linked a2 a3 a6 (few) identity
  have bare : ∀ (y : Says), y.bare.soname = y.soname ∧ y.bare.needed = y.needed ∧ y.bare.runpath = y.runpath ∧ y.bare.rpath = y.rpath := fun _ => ⟨rfl,rfl,rfl,rfl⟩
  rw [isLld] at a8
  have a8 : x = (Says.nothing.all false strs xs).bare := by
    cases lld with
    | false => exact a8
    | true => rwa [Says.all_same ((wellNamed_ok info (strict rfl)).spelt isDyn' linked a2 a3 a5 a6)] at a8
  obtain ⟨b1,b2,b3,b4⟩ := bare (Says.nothing.all false strs xs)
  rw [← a8] at b1 b2 b3 b4
  dsimp only at identity_
  rw [← b1,← b2,← b3,← b4,← own1,← own2,← own3] at identity_
  obtain ⟨id1,id2,id3⟩ := identity_
  -- What it asks others for.
  have requests := requests_ok assumed.host assumed.needed secs ⟨needs_,fun y t hy ht => by
    obtain rfl : y = section_ n g := Option.some.inj (hy.symm.trans isDyn')
    obtain rfl : t = section_ g.sh_link.val t6 := Option.some.inj (ht.symm.trans linked)
    rw [bytes_size]; exact a5⟩ isData isSections isDyn' linked isNeeds same_ each are (by rw [read.syms]; exact asked_)
    (fun yes _ h => (wellNamed_ok info (strict yes)).listed same_ isNeeds h)
  have syms : s.lookup.syms.val.length = f.symbols.size := same_.count.symm
  have rest : (List.range f.symbols.size).tail = List.range' 1 (t.syms.val.length - 1) := by
    rw [same_.count,read.syms,List.range_eq_range']
    cases t.syms.val.length with
    | zero => rfl
    | succ n => rw [List.range'_succ]; rfl
  -- The first symbol is no definition.
  have first (y : Sym) (at_ : s.lookup.syms.val[0]? = some y) : ¬ Shown s.lookup 0 y := by
    intro shown
    obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp at_
    have row := same_.rows 0 inside
    have zero := usual.first (by omega)
    unfold Relr.Elf.Objects.Symbol.binding at zero
    rw [row.info,is] at zero
    exact shown.1.2.2.1 zero
  obtain ⟨_,_,_,_,_,ended⟩ := read.found.names
  have plain : Plain s.lookup := ⟨by rw [read.strtab]; exact ended,first⟩
  have count : (Slice.len t.syms).val = t.syms.val.length := by simp
  have few' : t.syms.val.length < 2^32 := by have := read.found.rows.fits; rw [isData] at this; omega
  have big : 2^63 ≤ Std.Usize.max := by
    have : Std.Usize.numBits = 64 := by
      rw [Std.Usize.numBits_def]; exact assumed.host.wide
    rw [Std.Usize.max,this]; decide
  have parsed : Parsed content u.defs s := by
    refine ⟨read.source,read.made,read.listed (by rw [← read.syms]; exact first),by rw [read.syms]; omega,fun m is => ?_,plain.ended,fun g is => ?_⟩
    · rw [read.empty] at is; cases is
    · obtain ⟨no,from_⟩ := read.hash g is
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,reads⟩ := read.found.hash g from_
      exact ⟨(table_ok assumed.words assumed.wides (by rw [count]; omega) big reads).1,no,tables s read.source g is⟩
  obtain ⟨record,tells,gets⟩ := definition_ok assumed.cells u s parsed
  obtain ⟨_,defines⟩ := comes.defines
  have versions (n : Nat) (t) (is : called s.lookup n = some t) : 0#u8 ∉ t :=
    called_clean assumed.host assumed.defined_ defines (by rw [read.versions]; exact isVersions) is
  have notPower : e.e_machine ≠ bald_elf_types.EM_PPC := by
    intro is
    have k := (Relr.Elf.Format.readInfo_kind info).2
    have num : Relr.Elf.Format.number (Machine.format .x86) (bytes d.val) 18 2 = number (bytes d.val) 18 2 := Relr.Elf.Format.number_little {} (bytes d.val) 18 2 rfl
    rw [num] at k
    have m := number_field d.val (p := 0) (N := 64) (by have := comes.headers.fits; omega) 18 2 (by decide)
    rw [Nat.zero_add,k,← comes.headers.file.machine,is,bald_elf_types.EM_PPC] at m
    exact absurd m (by decide)
  have kept := comes.kept notPower
  let file : SharedFile := ⟨path,.x86,soname,needed,symbols,defs',SharedFile.protected_ .x86 (bytes d.val),runpath,0,false,[]⟩
  -- Each name that leads to a definition has a record, which is about the first symbol with the name or about the definition of a version.
  have leads (k : Slice Std.U8) (clean : 0#u8 ∉ k.val) (i : Nat) (found : named s.lookup k.val = some i) :
      ∃ d grows replaces align, u.definition k = ok (some d) ∧ u.enlarges_common d = ok grows ∧ u.displaces_common d = ok replaces ∧ u.copy_alignment d = ok align ∧
        ((recorded d grows replaces align).marker (letters k.val) = true ∧ (∃ v ∈ file.versions, letters k.val = v ∨ letters k.val = v ++ "@" ++ v) ∨
          ∃ y, (firsts file)[letters k.val]? = some y ∧ (recorded d grows replaces align).is file y = true) := by
    obtain ⟨some_,inside,own⟩ := named_own plain clean found
    have tell := tells i inside
    have get : u.definition k = ok (some (record i)) := by rw [gets k clean]; unfold answer; rw [found]; rfl
    have at_ : i ∈ (List.range f.symbols.size).tail := by rw [rest,List.mem_range'_1,← read.syms]; omega
    obtain ⟨z,row⟩ := each i at_
    have firstOf := first_ok same_ plain each are once clean
    rw [found] at firstOf
    dsimp only at firstOf
    rw [row] at firstOf
    rcases names_ok same_ inside row with ⟨shown,rfl,abs,func,empty,vers,called_⟩ | ⟨shown,r,rfl,defined_,_⟩ | ⟨not,_⟩
    · obtain ⟨⟨g,hg⟩,⟨r,hr⟩⟩ := common_some u (record i)
      obtain ⟨a,ha⟩ := align_some u (record i)
      refine ⟨_,_,_,_,get,hg,hr,ha,.inl (And.symm ?_)⟩
      -- The name is the version, or both joined.
      have text_ : letters k.val = letters (spelled s.lookup.strtab.val s.lookup.syms.val[i].st_name.val) ∨
          letters k.val = letters (spelled s.lookup.strtab.val s.lookup.syms.val[i].st_name.val) ++ "@" ++
            letters (spelled s.lookup.strtab.val s.lookup.syms.val[i].st_name.val) := by
        obtain ⟨p,mem,is⟩ := List.mem_map.mp own
        rw [← is]
        simp only [plainAt,versionedAt,List.getElem?_eq_getElem inside,Option.elim] at mem
        rcases List.mem_append.mp mem with mem | mem
        · unfold plainOf at mem
          split at mem
          · rw [List.mem_singleton.mp mem]; exact .inl rfl
          · cases mem
        · unfold versionedOf at mem
          split at mem
          · obtain ⟨v,at_v,rfl⟩ := List.mem_map.mp mem
            rw [Option.mem_toList.mp at_v] at called_
            have called_ : letters v = _ := Option.some.inj called_
            refine .inr ?_
            show letters (_ ++ 64#u8 :: v) = _
            rw [letters_append,called_]
          · cases mem
      have ver : (record i).version.map (fun v => letters v.val) = some (letters (spelled s.lookup.strtab.val s.lookup.syms.val[i].st_name.val)) := by
        have : (record i).version.map (fun v => letters v.val) = ((record i).version.map (·.val)).map letters := by cases (record i).version <;> rfl
        rw [this,tell.version,ite_eq_left vers]; exact called_
      refine ⟨⟨_,?_,text_⟩,?_⟩
      · show _ ∈ defs'
        have found_ := (same_.names _ vers).trans called_
        obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp found_
        rw [all_,eq]; simp
      unfold LibrarySymbol.marker recorded
      dsimp only
      rw [ver,tell.sect,tell.kind,tell.size,abs,func,empty]
      rcases text_ with text_ | text_ <;> rw [text_] <;> simp
    · have placed : Placed_ d.val hs.val s.lookup.syms.val[i] := by
        have r_ := same_.rows i inside
        have own_ : f.symbols[i]!.binding ≠ 0 := by
          unfold Relr.Elf.Objects.Symbol.binding; rw [r_.info]; exact shown.1.2.2.1
        have there : f.symbols[i]!.sect ≠ 0 := by
          rw [r_.sect]; exact fun z => shown.1.2.2.2.2.2 (UScalar.eq_of_val_eq z)
        have acc := access i some_ (by omega) own_ there (by
          rw [r_.sect,r_.other]; exact fun h => ((shown_iff same_ inside).mp shown).2.2.2 h.2)
        have six : f.symbols[i]!.kind = s.lookup.syms.val[i].st_info.val % 16 := by unfold Relr.Elf.Objects.Symbol.kind; rw [r_.info]
        rw [r_.sect,six,r_.value] at acc
        rcases acc with abs | ⟨h',here,acc⟩
        · exact .inl abs
        · rw [← Array.getElem?_toList,secs,List.getElem?_mapIdx] at here
          cases there_ : hs.val[s.lookup.syms.val[i].st_shndx.val]? with
          | none => rw [there_] at here; cases here
          | some h'' =>
            rw [there_] at here
            obtain rfl := (Option.some.inj here).symm
            refine .inr ⟨h'',there_,?_,acc⟩
            have size_ : f.sections.size = hs.val.length := by rw [← Array.length_toList,secs,List.length_mapIdx]
            have := aligned _ (by rw [size_]; exact (List.getElem?_eq_some_iff.mp there_).1)
            rwa [align_number comes.headers there_] at this
      obtain ⟨g,rep,a,hg,hr,ha,is⟩ := is_ok comes.headers programs secs kept (read.sections.trans isSections) (by rw [read.relro]) same_ inside row defined_
        placed tell (file := file) rfl
      refine ⟨_,_,_,_,get,hg,hr,ha,.inr ⟨r,?_,is⟩⟩
      rw [SystemLink.Stages.firsts_get]
      rcases firstOf with no | ⟨r',is_,firstOf⟩
      · cases no
      · cases is_; exact firstOf
    · obtain ⟨y,at_,shown⟩ := owner_shown own
      rw [List.getElem?_eq_getElem inside] at at_
      cases at_
      exact absurd shown not
  have looks : Looks u file := by
    intro k clean single
    cases found : named s.lookup k.val with
    | some i => exact .inr (leads k clean i found)
    | none =>
      have firstOf := first_ok same_ plain each are once clean
      rw [found] at firstOf
      refine .inl ⟨by rw [gets k clean]; unfold answer; rw [found,single]; rfl,?_⟩
      rw [SystemLink.Stages.firsts_get]; exact firstOf
  -- The listed names are those of all symbols.
  have keys_ : listedKeys u = s.list.keys.val := by unfold listedKeys; rw [read.source]; rfl
  have texts_ : s.list.keys.val.map (·.val) = (List.range' 1 (t.syms.val.length - 1)).flatMap (fun i => (plainAt s.lookup i).map (·.1)) ++
      (List.range' 1 (t.syms.val.length - 1)).flatMap (fun i => (versionedAt s.lookup i).map (·.1)) := by
    have := congrArg (List.map (·.1)) read.rows
    rw [List.map_append,List.map_flatMap,List.map_flatMap,List.map_map] at this
    rw [← this]
    have paired : s.list.keys.val.length = s.list.symbols.val.length := parsed.listed.paired.symm
    conv_lhs => rw [← List.map_fst_zip (l₂ := s.list.symbols.val) (Nat.le_of_eq paired)]
    rw [List.map_map]; rfl
  have listed_iff (text : List Std.U8) : (∃ k ∈ s.list.keys.val, k.val = text) ↔
      ∃ i ∈ List.range' 1 (t.syms.val.length - 1), text ∈ (plainAt s.lookup i ++ versionedAt s.lookup i).map (·.1) := by
    have : (∃ k ∈ s.list.keys.val, k.val = text) ↔ text ∈ s.list.keys.val.map (·.val) := List.mem_map.symm
    rw [this,texts_,List.mem_append,List.mem_flatMap,List.mem_flatMap]
    constructor
    · rintro (⟨i,a,b⟩ | ⟨i,a,b⟩)
      · exact ⟨i,a,by rw [List.map_append]; exact List.mem_append_left _ b⟩
      · exact ⟨i,a,by rw [List.map_append]; exact List.mem_append_right _ b⟩
    · rintro ⟨i,a,b⟩
      rw [List.map_append] at b
      rcases List.mem_append.mp b with b | b
      · exact .inl ⟨i,a,b⟩
      · exact .inr ⟨i,a,b⟩
  -- So each listed name leads to a definition.
  have every (k : Slice Std.U8) (mem : k ∈ s.list.keys.val) : ∃ r, about u k = some r ∧
      (r.marker (letters k.val) = true ∨ ∃ y, (firsts file)[letters k.val]? = some y ∧ r.is file y = true) := by
    obtain ⟨i,_,own⟩ := (listed_iff k.val).mp ⟨k,mem,rfl⟩
    have clean : 0#u8 ∉ k.val := by
      obtain ⟨p,at_,is⟩ := List.mem_map.mp own
      rw [← is]; exact names_clean versions at_
    obtain ⟨j,found⟩ := own_named plain clean own
    obtain ⟨_,_,_,_,get,hg,hr,ha,is⟩ := leads k clean j found
    exact ⟨_,about_ok get hg hr ha,is.imp And.left id⟩
  classical
  have fst : (known u).definitions.map (·.1) = (listedKeys u).dedup.map fun k => letters k.val := by
    unfold known
    dsimp only
    have : ∀ ks : List (Slice Std.U8), (∀ k ∈ ks, k ∈ s.list.keys.val) →
        (ks.filterMap fun k => (about u k).map fun r => (letters k.val,r)).map (·.1) = ks.map fun k => letters k.val := by
      intro ks
      induction ks with
      | nil => intro _; rfl
      | cons k ks ih =>
        intro all
        obtain ⟨r,is,_⟩ := every k (all k List.mem_cons_self)
        rw [List.filterMap_cons,is]
        exact congrArg _ (ih fun k h => all k (List.mem_cons_of_mem _ h))
    exact this _ fun k h => by rw [← keys_]; exact List.mem_dedup.mp h
  have inj : Function.Injective fun k : Slice Std.U8 => letters k.val := fun a b h => Slice.ext a b (letters_inj h)
  have nodup : ((known u).definitions.map (·.1)).Nodup := by
    rw [fst]; exact (List.nodup_dedup _).map inj
  refine ⟨?_,looks⟩
  intro c mem
  unfold SystemLink.Stages.Library.parts at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact beq_iff_eq.mpr id1
  · refine beq_iff_eq.mpr ?_
    rw [← id2,List.map_map]; rfl
  · refine beq_iff_eq.mpr ?_
    show u.runpath.val.map _ = _
    refine Eq.trans ?_ id3
    rw [List.map_map]; rfl
  · refine List.all_eq_true.mpr fun ⟨n,r⟩ mem => ?_
    obtain ⟨k,at_,is⟩ := List.mem_filterMap.mp mem
    obtain ⟨r',a,b⟩ := every k (by rw [← keys_]; exact List.mem_dedup.mp at_)
    rw [a] at is
    cases is
    dsimp only
    rw [Bool.or_eq_true]
    rcases b with b | ⟨y,own,b⟩
    · exact .inl b
    · refine .inr ?_
      rw [own]; exact b
  · refine List.all_eq_true.mpr fun ⟨n,y⟩ mem => ?_
    have own := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
    rw [SystemLink.Stages.firsts_get] at own
    have at_ : y ∈ symbols.toList := List.mem_of_find?_eq_some own
    have ans : n ∈ answers y := by simpa using List.find?_some own
    rw [are] at at_
    obtain ⟨i,tail_,given_⟩ := List.mem_filterMap.mp at_
    obtain ⟨z,row⟩ := each i tail_
    rw [row] at given_
    change z = some y at given_
    subst given_
    have inside : i < s.lookup.syms.val.length := by rw [syms]; exact List.mem_range.mp (List.mem_of_mem_tail tail_)
    have names' : n ∈ (plainAt s.lookup i ++ versionedAt s.lookup i).map fun p => letters p.1 := by
      rcases names_ok same_ inside row with ⟨_,no,_⟩ | ⟨_,y',is,_,all⟩ | ⟨_,undef⟩
      · cases no
      · cases is; rw [← all]; exact ans
      · unfold answers at ans
        rw [undef y rfl] at ans; simp at ans
    obtain ⟨p,at_p,rfl⟩ := List.mem_map.mp names'
    obtain ⟨k,at_k,isK⟩ := (listed_iff p.1).mpr ⟨i,by rw [← rest]; exact tail_,List.mem_map.mpr ⟨p,at_p,rfl⟩⟩
    show (Std.HashMap.ofList (known u).definitions).contains (letters p.1) = true
    rw [Std.HashMap.contains_ofList,fst,List.contains_iff_mem]
    exact List.mem_map.mpr ⟨k,List.mem_dedup.mpr (by rw [keys_]; exact at_k),by rw [isK]⟩
  · refine beq_iff_eq.mpr (Std.HashMap.size_ofList ?_)
    exact (List.pairwise_map.mp nodup).imp fun h => by simpa using h
  · have eq : (known u).requests = (symbols.toList.filter (!·.defined)).map fun s => (s.wanted,s.binding == 2) := requests
    rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
    refine ⟨fun a mem => ?_,fun a mem => ?_⟩
    · rw [eq] at mem; exact List.contains_iff_mem.mpr mem
    · rw [eq]; exact List.contains_iff_mem.mpr mem

/-- If Bald accepts a library and the reference reads the same file, both read the same from it. The library has to be as
linkers write it, and its hash table has to lead to its definitions. In LLD mode, its names also have to be `wellNamed`. -/
theorem sound_any {content : cell.MapCell (σ := σ) → Option Map} {par storage nm} {fallback d : Slice Std.U8} {as_needed lld : Bool}
    (assumed : Assumed σ d.val content) (joins : Joins σ) (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (small : d.val.length < 24 * 2^32) {u : SharedObject (σ := σ)}
    (parsed : SharedObject.parse_with_policy (σ := σ) par storage nm fallback d as_needed lld = ok (.Ok u))
    (tables : ∀ s : Source (σ := σ), u.defs.source = some s → Covers σ s.lookup) {path : String} {file : SharedFile}
    (reference : SharedFile.read path (letters fallback.val) (bytes d.val) = .ok file) (x86 : file.machine = .x86)
    (tidy_ : intact (bytes d.val) file = true)
    (strict : lld = true → SystemLink.Stages.wellNamed (bytes d.val) = true) : (known u).Reads file := by
  obtain ⟨_,_,_,_,comes⟩ := parse_ok assumed.host joins arena layouts allocates held small parsed
  exact (known_reads assumed comes small tables reference x86 tidy_ strict).1

/-- Under the same conditions, each lookup in the library gives what the reference has. -/
theorem looked_any {content : cell.MapCell (σ := σ) → Option Map} {par storage nm} {fallback d : Slice Std.U8} {as_needed lld : Bool}
    (assumed : Assumed σ d.val content) (joins : Joins σ) (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (small : d.val.length < 24 * 2^32) {u : SharedObject (σ := σ)}
    (parsed : SharedObject.parse_with_policy (σ := σ) par storage nm fallback d as_needed lld = ok (.Ok u))
    (tables : ∀ s : Source (σ := σ), u.defs.source = some s → Covers σ s.lookup) {path : String} {file : SharedFile}
    (reference : SharedFile.read path (letters fallback.val) (bytes d.val) = .ok file) (x86 : file.machine = .x86)
    (tidy_ : intact (bytes d.val) file = true)
    (strict : lld = true → SystemLink.Stages.wellNamed (bytes d.val) = true) : Looks u file := by
  obtain ⟨_,_,_,_,comes⟩ := parse_ok assumed.host joins arena layouts allocates held small parsed
  exact (known_reads assumed comes small tables reference x86 tidy_ strict).2

/-- If Bald accepts a library in GNU mode and the reference reads the same file, both read the same from it. The library has to be as
linkers write it, and its hash table has to lead to its definitions. -/
theorem sound {content : cell.MapCell (σ := σ) → Option Map} {par storage nm} {fallback d : Slice Std.U8} {as_needed : Bool}
    (assumed : Assumed σ d.val content) (joins : Joins σ) (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (small : d.val.length < 24 * 2^32) {u : SharedObject (σ := σ)}
    (parsed : SharedObject.parse_with_policy (σ := σ) par storage nm fallback d as_needed false = ok (.Ok u))
    (tables : ∀ s : Source (σ := σ), u.defs.source = some s → Covers σ s.lookup) {path : String} {file : SharedFile}
    (reference : SharedFile.read path (letters fallback.val) (bytes d.val) = .ok file) (x86 : file.machine = .x86)
    (tidy_ : intact (bytes d.val) file = true) : (known u).Reads file :=
  sound_any assumed joins arena layouts allocates held small parsed tables reference x86 tidy_ nofun

/-- Under the same conditions, each lookup in the library gives what the reference has. -/
theorem looked {content : cell.MapCell (σ := σ) → Option Map} {par storage nm} {fallback d : Slice Std.U8} {as_needed : Bool}
    (assumed : Assumed σ d.val content) (joins : Joins σ) (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (small : d.val.length < 24 * 2^32) {u : SharedObject (σ := σ)}
    (parsed : SharedObject.parse_with_policy (σ := σ) par storage nm fallback d as_needed false = ok (.Ok u))
    (tables : ∀ s : Source (σ := σ), u.defs.source = some s → Covers σ s.lookup) {path : String} {file : SharedFile}
    (reference : SharedFile.read path (letters fallback.val) (bytes d.val) = .ok file) (x86 : file.machine = .x86)
    (tidy_ : intact (bytes d.val) file = true) : Looks u file :=
  looked_any assumed joins arena layouts allocates held small parsed tables reference x86 tidy_ nofun

#print axioms sound_any
#print axioms looked_any
#print axioms sound
#print axioms looked
#print axioms about_ok
#print axioms known_reads
#print axioms common_some

end bald_dynamic
