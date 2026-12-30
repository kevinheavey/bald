import DsoVersionNames
import DsoParse

/-! What the parser returns stands beside what the reference reads from the same file, if the library is as linkers write it. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_gnu_hash (Lookup)
open bald_dso_definitions bald_dso_tables
open bald_elf_abi (Ehdr Shdr Sym)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Machine SharedFile versionDefs versionNeeds Tabulated)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What linkers write into every library, and Bald and the reference rely on in different ways. -/
structure Usual (b : ByteArray) (f : FileInfo) : Prop where
  strings : ∀ x y, f.sections.toList.find? (·.kind == 0x6ffffffd) = some x → f.sections.toList.find? (·.kind == 6) = some y → x.link = y.link
  chain : ∀ x, f.sections.toList.find? (·.kind == 0x6ffffffd) = some x → Chained b x.info x.start
  locals : ∀ h ∈ f.sections.toList, h.kind = 11 → ∀ i < f.symbols.size, i < h.info → f.symbols[i]!.binding = 0
  first : 0 < f.symbols.size → f.symbols[0]!.binding = 0
  others : ∀ i < f.symbols.size, f.symbols[i]!.binding ≠ 0 → ¬ Hides f.symbols[i]!.sect f.symbols[i]!.other →
    f.symbols[i]!.name ≠ [] ∧ f.symbols[i]!.other % 4 ≠ 1 ∧ f.symbols[i]!.other % 4 ≠ 2 ∧
    (f.symbols[i]!.sect ≠ 0 → ∀ v, f.sections.toList.find? (·.kind == 0x6fffffff) = some v → number b (v.start+2*i) 2 % 32768 ≠ 0)

/-- The first header of a kind. -/
theorem find_same (hs : List Shdr) (k : Std.U32) :
    match hs.find? (·.sh_type = k) with
    | none => (hs.mapIdx section_).find? (·.kind == k.val) = none
    | some h => ∃ i, hs[i]? = some h ∧ (hs.mapIdx section_).find? (·.kind == k.val) = some (section_ i h) := by
  suffices all : ∀ (hs : List Shdr) (g : Nat → Shdr → Section), (∀ i h, (g i h).kind = h.sh_type.val) →
      match hs.find? (·.sh_type = k) with
      | none => (hs.mapIdx g).find? (·.kind == k.val) = none
      | some h => ∃ i, hs[i]? = some h ∧ (hs.mapIdx g).find? (·.kind == k.val) = some (g i h) from all hs section_ fun _ _ => rfl
  intro hs
  induction hs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro g kinds
    rw [List.mapIdx_cons,List.find?_cons,List.find?_cons,kinds]
    by_cases h : x.sh_type = k
    · simp only [h,decide_true,beq_self_eq_true]
      exact ⟨0,rfl,rfl⟩
    · have h' : (x.sh_type.val == k.val) = false := by simpa using fun e => h (UScalar.eq_of_val_eq e)
      simp only [h,decide_false,h']
      have := ih (fun i => g (i+1)) fun i h => kinds (i+1) h
      split at this <;> rename_i eq
      · rw [eq]; exact this
      · rw [eq]; obtain ⟨i,a,b⟩ := this; exact ⟨i+1,a,b⟩

theorem beside_ok (host : Host σ) (defined_ : DefinedLayouts σ) (half : Casts σ U16.Insts.BytemuckPodPod 2 fun l x => x.val = unsigned l)
    {content : cell.MapCell (σ := σ) → Option Map} {d fallback : Slice Std.U8} {u : SharedObject (σ := σ)} {e : Ehdr} {hs : Slice Shdr} {names index}
    {lld} (comes : Comes lld content d fallback u e hs names index) {f : FileInfo} (info : (Machine.format .x86).readInfo 3 62 (bytes d.val) 11 = .ok f)
    (usual : Usual (bytes d.val) f) {symbols defs'}
    (contents : SharedFile.contents .x86 (bytes d.val) f = .ok (symbols,defs')) {l : Library (σ := σ)} {h : Shdr} {t : Tables} {s : Source (σ := σ)}
    (isL : l.data = d ∧ l.sections = hs ∧ l.ehdr = e ∧ l.versym = index ∧ l.versions.val = names.val)
    (one : hs.val.filter (fun s => s.sh_type.val = 11) = [h]) (read : Read content l h t u.defs s) :
    ∃ defs needs dyn table, f.sections.toList.find? (·.kind == 6) = some dyn ∧ f.sections[dyn.link]? = some table ∧
      (f.sections.toList.find? (·.kind == 0x6ffffffe)).elim (pure []) (versionNeeds number (bytes d.val) table) = .ok needs ∧
      Beside s.lookup .x86 (bytes d.val) f defs (f.sections.toList.find? (·.kind == 0x6fffffff)) ∧
      (∀ i ∈ (List.range f.symbols.size).tail, ∃ z,
        SharedFile.symbolAt .x86 (bytes d.val) f defs needs (f.sections.toList.find? (·.kind == 0x6fffffff)) i = .ok z) ∧
      defs' = defs.map (·.2) ∧ symbols.toList = (List.range f.symbols.size).tail.filterMap fun i => SystemLink.given
        (SharedFile.symbolAt .x86 (bytes d.val) f defs needs (f.sections.toList.find? (·.kind == 0x6fffffff)) i) := by
  obtain ⟨rfl,rfl,rfl,rfl,isNames⟩ := isL
  obtain ⟨st,strings,theirs⟩ := SystemLink.tabulated (machine := 62) info
  have secs := sections_same comes.headers theirs
  obtain ⟨h',one',rows⟩ := symbols_same comes.headers theirs
  obtain rfl : h' = h := by rw [one] at one'; exact (List.cons.inj one').1.symm
  obtain ⟨size,rows⟩ := rows _ _ _ read.found
  obtain ⟨dyn,table,defs,needs,isDyn,linked,isDefs,isNeeds,marks,each,are,all_⟩ := SharedFile.contents_ok contents
  have num (b : ByteArray) (p n : Nat) : Machine.read .x86 b p n = number b p n := Relr.Elf.Format.number_little {} b p n rfl
  have reader : Machine.read .x86 = number := funext fun b => funext fun p => funext fun n => num b p n
  refine ⟨defs,needs,dyn,table,isDyn,linked,by rw [← reader]; exact isNeeds,?_,each,all_,are⟩
  have bind_ (i : Nat) (inside : i < t.syms.val.length) : f.symbols[i]!.binding = t.syms.val[i].st_info.val / 16 := by
    unfold Relr.Elf.Objects.Symbol.binding; rw [(rows i inside).info]
  refine ⟨by rw [read.syms]; exact size,?_,?_,?_,?_,?_,?_⟩
  · intro i inside
    simp only [read.syms,read.strtab] at inside ⊢
    exact rows i inside
  · have : l.ehdr.e_machine.val = 62 := by
      have k := (Relr.Elf.Format.readInfo_kind info).2
      rw [show Relr.Elf.Format.number (Machine.format .x86) (bytes l.data.val) 18 2 = number (bytes l.data.val) 18 2 from num _ 18 2] at k
      rw [comes.headers.file.machine,← k]
      exact (number_field l.data.val (p := 0) (N := 64) (by have := comes.headers.fits; omega) 18 2 (by decide)).symm.trans (by rw [Nat.zero_add])
    cases is : s.lookup.sparc with
    | false => rfl
    | true =>
      have m := congrArg UScalar.val (read.sparc.mp is)
      rw [this,bald_elf_types.EM_SPARCV9] at m
      exact absurd m (by decide)
  · intro i inside
    simp only [read.syms] at inside ⊢
    obtain ⟨nm,parsed⟩ := comes.marks
    have table_ := parse_versym_ok host half parsed
    have same_ := find_same l.sections.val bald_elf_types.SHT_GNU_VERSYM
    rw [← secs,show bald_elf_types.SHT_GNU_VERSYM.val = 0x6fffffff by rw [bald_elf_types.SHT_GNU_VERSYM]; rfl] at same_
    cases found : l.sections.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERSYM) with
    | none =>
      rw [found] at table_ same_
      rw [same_]
      dsimp only
      rw [read.versym]; exact table_
    | some x =>
      rw [found] at table_ same_
      obtain ⟨n,_,same_⟩ := same_
      obtain ⟨v,isV,len,_,cells⟩ := table_
      dsimp only at marks
      rw [same_] at marks ⊢
      dsimp only
      simp only [Option.all_some,Bool.and_eq_true,beq_iff_eq] at marks
      have long : i < v.val.length := by
        have : x.sh_size.val = 2*f.symbols.size := marks.1
        omega
      have ver : version s.lookup i = v.val[i] := by
        unfold version
        rw [read.versym,isV]
        simp [List.getElem?_eq_getElem long]
      have number_ := cells i v.val[i] (List.getElem?_eq_getElem long)
      refine ⟨by rw [ver,num]; exact number_.symm,fun own => ?_⟩
      rw [List.getElem?_eq_getElem inside] at own
      simp only [Option.any_some,decide_eq_true_eq] at own
      obtain ⟨_,_,_,used⟩ := usual.others i (by rw [size]; exact inside) (by rw [bind_ i inside]; exact own.1)
        (by rw [(rows i inside).sect,(rows i inside).other]; exact fun h => own.2.2 h.2)
      have used := used (by rw [(rows i inside).sect]; exact own.2.1) _ same_
      unfold versionOf
      rw [ver,number_]; exact used
  · intro n _
    rw [HashedNames.called,read.versions,isNames]
    show _ = ((held names.val n).map (·.val)).map letters
    obtain ⟨nm,parsed⟩ := comes.defines
    have table_ := parse_verdef_ok host defined_ parsed
    have same_ := find_same l.sections.val bald_elf_types.SHT_GNU_VERDEF
    rw [← secs,show bald_elf_types.SHT_GNU_VERDEF.val = 0x6ffffffd by rw [bald_elf_types.SHT_GNU_VERDEF]; rfl] at same_
    dsimp only at isDefs isDyn
    cases found : l.sections.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERDEF) with
    | none =>
      rw [found] at table_ same_
      rw [same_] at isDefs
      cases isDefs
      rw [show names.val = [] from table_]
      simp [held]
    | some x =>
      rw [found] at table_ same_
      obtain ⟨j,_,same_⟩ := same_
      obtain ⟨link,text,records,at_,_,_,isText,_,tabled,walk⟩ := table_
      have link_ := usual.strings _ _ same_ isDyn
      have chain := usual.chain _ same_
      have isTable : table = section_ x.sh_link.val link := by
        rw [← link_,show (section_ j x).link = x.sh_link.val from rfl,← Array.getElem?_toList,secs,List.getElem?_mapIdx,at_] at linked
        exact (Option.some.inj linked).symm
      subst isTable
      rw [same_] at isDefs
      have isDefs : versionDefs number (bytes l.data.val) (section_ x.sh_link.val link) (section_ j x) = .ok defs := by
        rw [← reader]; exact isDefs
      obtain ⟨full,room⟩ := defs_some isDefs chain
      refine defined_same (strings := text.val) ?_ ?_ tabled chain isDefs n
      · rcases isText with isText | ⟨none_,_⟩
        · exact isText
        · exact absurd none_ (Nat.ne_of_gt full)
      · rcases walk with walk | ⟨_,none_⟩
        · exact walk
        · exact absurd none_ (Nat.ne_of_gt room)
  · intro i inside low
    simp only [read.syms,read.first] at inside low ⊢
    rw [← bind_ i inside]
    have mem : h' ∈ l.sections.val.filter (fun s => s.sh_type.val = 11) := by rw [one]; exact List.mem_singleton_self _
    obtain ⟨mem,kind⟩ := List.mem_filter.mp mem
    obtain ⟨n,inside',is⟩ := List.getElem_of_mem mem
    refine usual.locals (section_ n h') ?_ (by simpa [section_] using kind) i (by rw [size]; exact inside) low
    rw [secs]; exact List.mem_mapIdx.mpr ⟨n,inside',by rw [is]⟩
  · intro i inside own open_
    simp only [read.syms,read.strtab] at inside own open_ ⊢
    have row := rows i inside
    obtain ⟨a,b,c,_⟩ := usual.others i (by rw [size]; exact inside) (by rw [bind_ i inside]; exact own)
      (by rw [row.sect,row.other]; exact open_)
    rw [row.other] at b c
    refine ⟨fun none_ => a ?_,b,c⟩
    rw [row.spelt,none_]; rfl

#print axioms beside_ok

end bald_dynamic
