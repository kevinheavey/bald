import DsoTidy
import DsoClaim

set_option linter.unusedSimpArgs false

/-! Bald accepts a library that is tidy if the reference reads it. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_definitions (Joins Source)
open bald_dso_tables
open bald_dso_gnu_hash (TableCalls)
open bald_elf_abi (Shdr Ehdr)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Machine SharedFile versionAsksFrom versionNeedsFrom versionNeeds versionDefs Tabulated)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A byte of the file that is there. -/
theorem byte_zero {d : List Std.U8} {p : Nat} (inside : p < d.length) (zero : Relr.Elf.bytes (bytes d) p = 0) : d[p]? = some 0#u8 := by
  have one := LinkFields.number_unsigned d p 1 (by omega)
  have : number (bytes d) p 1 = Relr.Elf.bytes (bytes d) p := by simp [number,Relr.Store.read,Relr.value]
  rw [this,zero] at one
  have cut : field d p 1 = [d[p]] := by
    simp only [field]; rw [List.drop_eq_getElem_cons inside,List.take_succ_cons,List.take_zero]
  rw [cut] at one
  simp only [unsigned] at one
  rw [List.getElem?_eq_getElem inside]
  exact congrArg some (UScalar.eq_of_val_eq (by show d[p].val = 0; omega))

/-- The section headers as the two sides have them. -/
structure Aligned (d : List Std.U8) (e : Ehdr) (hs : List Shdr) (f : FileInfo) : Prop where
  headers : Headers d e hs
  same : f.sections.toList = hs.mapIdx section_

variable {d : List Std.U8} {e : Ehdr} {hs : List Shdr} {f : FileInfo}

theorem Aligned.get (a : Aligned d e hs f) (k : Nat) : f.sections[k]? = (hs[k]?).map (section_ k) := by
  rw [← Array.getElem?_toList,a.same,List.getElem?_mapIdx]

theorem Aligned.mem (a : Aligned d e hs f) {x : Shdr} (h : x ∈ hs) : ∃ i, section_ i x ∈ f.sections.toList := by
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,by rw [a.same]; exact List.mem_mapIdx.mpr ⟨i,lt,rfl⟩⟩

/-- The string table that a section names. -/
theorem Aligned.text (a : Aligned d e hs f) {k : Nat} (h : ∃ t, f.sections[k]? = some t ∧ Text (bytes d) t) :
    ∃ t, hs[k]? = some t ∧ Strings d t ∧ f.sections[k]? = some (section_ k t) := by
  obtain ⟨t,at_,text⟩ := h
  rw [a.get] at at_
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp at_
  have fits : x.sh_offset.val + x.sh_size.val ≤ d.length := by have := text.fits; rwa [bytes_size] at this
  refine ⟨x,hx,⟨text.kind,fits,?_⟩,by rw [a.get,hx]; rfl⟩
  by_cases none_ : x.sh_size.val = 0
  · exact .inl none_
  · obtain ⟨p,q⟩ := text.ends.resolve_left none_
    exact .inr ⟨byte_zero (by omega) p,byte_zero (by show x.sh_offset.val + x.sh_size.val - 1 < _; omega) q⟩

private theorem checked {test : Bool} {reason : String} {u : Unit}
    (h : (if test then Except.ok () else Except.error reason : Except String Unit) = .ok u) : test = true := by
  cases test
  · cases h
  · rfl

theorem headed_ok {f : FileInfo} (info : (Machine.format .x86).readInfo 3 62 (bytes d) 11 = .ok f) (even : number (bytes d) 40 8 % 8 = 0) : Headed d := by
  have usual := fun p n => Relr.Elf.Format.number_little {} (bytes d) p n rfl
  have run : Relr.Elf.Format.readInfo {} 3 62 (bytes d) 11 = .ok f := info
  unfold Relr.Elf.Format.readInfo at run
  dsimp only at run
  obtain ⟨_,c1,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,c2,_⟩ := CoreLink.bind_ok.mp run
  have c1 := checked c1
  have c2 := checked c2
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c1 c2
  obtain ⟨⟨⟨⟨⟨⟨size,ident⟩,h1⟩,h2⟩,_⟩,_⟩,h3⟩ := c1
  obtain ⟨⟨⟨some_,_⟩,far⟩,table⟩ := c2
  have size : 64 ≤ d.length := by rw [bytes_size] at size; exact size
  have shoff : Relr.Elf.Format.sections {} (bytes d) = number (bytes d) 40 8 := usual 40 8
  rw [shoff] at far table
  have far : 64 ≤ number (bytes d) 40 8 := far
  have table : number (bytes d) 40 8 + 64 * Relr.Elf.Format.sectionCount {} (bytes d) ≤ d.length := by rw [bytes_size] at table; exact table
  have at_ (k n : Nat) (h : k+n ≤ d.length) : number (bytes d) k n = unsigned (field d k n) := LinkFields.number_unsigned d k n h
  rw [usual,at_ _ _ (by omega)] at h1 h2
  have h3 : unsigned (field d 58 2) = 64 := by rw [← at_ _ _ (by omega),← usual]; exact h3
  rw [SystemLink.counted] at table some_
  have start := at_ 40 8 (by omega)
  have nums := at_ 60 2 (by omega)
  refine ⟨size,?_,h1,h2,h3,by rw [← start]; exact even,by rw [← start]; omega,?_,?_⟩
  · have byte (i : Nat) (h : i < 7) : (d[i]'(by omega)).val = ((Relr.Elf.Format.ident {})[i]?.getD 0).toNat := by
      have := List.all_eq_true.mp ident i (List.mem_range.mpr h)
      rw [← beq_iff_eq.mp this]
      have one := at_ i 1 (by omega)
      have b : number (bytes d) i 1 = Relr.Elf.bytes (bytes d) i := by simp [number,Relr.Store.read,Relr.value]
      rw [← b,one,show field d i 1 = [d[i]'(by omega)] by
        simp only [field]; rw [List.drop_eq_getElem_cons (by omega),List.take_succ_cons,List.take_zero]]
      simp [unsigned]
    refine List.ext_getElem (by simp; omega) fun i a b => ?_
    have h : i < 7 := by simpa using b
    rw [List.getElem_take]
    apply UScalar.eq_of_val_eq
    rw [byte i h]
    interval_cases i <;> rfl
  · rw [← start,← nums]
    by_cases none_ : number (bytes d) 60 2 = 0
    · rw [ite_eq_left ⟨none_,by omega⟩] at table some_
      rw [ite_eq_left none_,← at_ _ _ (by omega)]; exact table
    · rw [ite_eq_right fun h => none_ h.1] at table
      rw [ite_eq_right none_]; exact table
  · rw [← start]; split at some_ <;> split at table <;> omega

theorem loaded_ok (a : Aligned d e hs f) (t : Tidy (bytes d) f) : Loaded d e := by
  have fits := a.headers.fits
  have at_ (k n : Nat) (h : k+n ≤ 64) : unsigned (field (field d 0 64) k n) = number (bytes d) k n := by
    have := number_field d (p := 0) (N := 64) (by omega) k n h
    rw [Nat.zero_add] at this; exact this.symm
  unfold Loaded
  rw [a.headers.file.phnum,a.headers.file.phentsize,a.headers.file.phoff,at_ _ _ (by decide),at_ _ _ (by decide),at_ _ _ (by decide)]
  refine t.loaded.imp id fun h => ⟨h.1,h.2.1,?_⟩
  have := h.2.2
  rw [bytes_size] at this; omega

theorem versioned_ok (a : Aligned d e hs f) (t : Tidy (bytes d) f) : Versioned d hs := by
  refine ⟨fun x mem kind => ?_,fun x mem kind => ?_⟩
  · obtain ⟨i,m⟩ := a.mem mem
    obtain ⟨h1,h2,h3,_⟩ := t.index _ m kind
    have room := t.inside _ m (by show x.sh_type.val ≠ 8; omega)
    rw [bytes_size] at room
    exact ⟨h1,h2,h3,room⟩
  · obtain ⟨i,m⟩ := a.mem mem
    obtain ⟨h1,s,at_,text,chain⟩ := t.defined _ m kind
    have room := t.inside _ m (by show x.sh_type.val ≠ 8; omega)
    rw [bytes_size] at room
    obtain ⟨u,hu,strings,same_⟩ := a.text ⟨s,at_,text⟩
    rw [at_] at same_
    cases same_
    exact ⟨h1,room,u,hu,strings,_,chain⟩

theorem dynamic_ok (a : Aligned d e hs f) (t : Tidy (bytes d) f) {x : Shdr} (mem : x ∈ hs) (kind : x.sh_type.val = 6) : Dynamic_ d hs x := by
  obtain ⟨i,m⟩ := a.mem mem
  obtain ⟨h1,h2,h3,s,at_,text,tags⟩ := t.dynamic _ m kind
  have room := t.inside _ m (by show x.sh_type.val ≠ 8; omega)
  rw [bytes_size] at room
  obtain ⟨u,hu,strings,same_⟩ := a.text ⟨s,at_,text⟩
  rw [at_] at same_
  cases same_
  refine ⟨h1,h2,h3,room,u,hu,strings,fun xs rows count y my tag_ => ?_⟩
  have same_ := tags_same (n := i) count rows
  rw [same_] at tags
  have one := tags _ (List.mem_map_of_mem my)
  refine one ?_
  have iff := fun n h => tag_iff y n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tag_ ⊢
  rcases tag_ with h | h | h | h | h
  · exact .inl ((iff 1 (by decide)).mp h)
  · exact .inr (.inl ((iff 14 (by decide)).mp h))
  · exact .inr (.inr (.inl ((iff 15 (by decide)).mp h)))
  · exact .inr (.inr (.inr (.inl ((iff 29 (by decide)).mp h))))
  · exact .inr (.inr (.inr (.inr ((iff 0x6ffffefc (by decide)).mp h))))

/-! # The needed versions -/

/-- Bald can read the needed versions, and has a name for each index in them. -/
theorem needs_read (host : Host σ) {d : Slice Std.U8} {hs : Slice Shdr} (layouts : NeededLayouts σ d.val) (at_ : NeededAt σ d.val)
    (a : Aligned d.val e hs.val f) (t : Tidy (bytes d.val) f) {dyn table : Section} (isDyn : f.sections.toList.find? (·.kind == 6) = some dyn)
    (linked : f.sections[dyn.link]? = some table) {needs : List (Nat × String)}
    (isNeeds : (f.sections.toList.find? (·.kind == 0x6ffffffe)).elim (pure []) (versionNeeds number (bytes d.val) table) = .ok needs) :
    ∃ names, parse_verneed (σ := σ) d hs = ok names ∧ ∀ n, f.sections.toList.find? (·.kind == 0x6ffffffe) = some n →
      ∀ k ∈ SystemLink.Stages.asked (bytes d.val) (n.start+n.size) n.info n.start, ∃ v, held names.val k = some v ∧ v.«name».val.length < 2^32 := by
  have small := t.small
  rw [bytes_size] at small
  have test : (fun s : Shdr => decide (s.sh_type.val = 0x6ffffffe)) = fun s => decide (s.sh_type = bald_elf_types.SHT_GNU_VERNEED) := by
    funext s
    refine decide_eq_decide.mpr ⟨fun h => UScalar.eq_of_val_eq (by rw [h,bald_elf_types.SHT_GNU_VERNEED]; rfl),fun h => by rw [h,bald_elf_types.SHT_GNU_VERNEED]; rfl⟩
  have same_ := find_same hs.val bald_elf_types.SHT_GNU_VERNEED
  rw [← a.same,show bald_elf_types.SHT_GNU_VERNEED.val = 0x6ffffffe by rw [bald_elf_types.SHT_GNU_VERNEED]; rfl] at same_
  cases found : hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERNEED) with
  | none =>
    rw [found] at same_
    obtain ⟨names,run⟩ := parse_verneed_gives host layouts at_ (hs := hs) fun x h => by rw [test,found] at h; cases h
    exact ⟨names,run,fun n h => by rw [same_] at h; cases h⟩
  | some x =>
    rw [found] at same_
    obtain ⟨j,_,same_⟩ := same_
    have mem := List.mem_of_find?_eq_some same_
    obtain ⟨text,aligned⟩ := t.needed _ mem (by have := List.find?_some same_; simpa using this)
    have link := t.links _ dyn mem (.inr (by have := List.find?_some same_; simpa using this)) isDyn
    have ends := t.inside _ mem (by have := List.find?_some same_; have : (section_ j x).kind = 0x6ffffffe := by simpa using this
                                    omega)
    obtain ⟨u,hu,strings,isU⟩ := a.text text
    obtain rfl : table = section_ x.sh_link.val u := by
      rw [← link] at linked
      exact Option.some.inj (linked.symm.trans isU)
    rw [same_] at isNeeds
    rw [bytes_size] at ends
    have room := strings.fits
    obtain ⟨names,run⟩ := parse_verneed_gives host layouts at_ (hs := hs) fun y h => by
      rw [test,found] at h
      cases h
      exact ⟨u,section_ x.sh_link.val u,needs,hu,room,ends,aligned,isNeeds⟩
    refine ⟨names,run,fun n h k asks => ?_⟩
    rw [same_] at h
    cases h
    have agree := parse_verneed_ok host layouts (by rw [test]; exact found) hu (header := section_ j x) (strings := section_ x.sh_link.val u)
      rfl rfl rfl rfl rfl room ends aligned isNeeds run k
    obtain ⟨c1,_,c3⟩ := needs_are (strtab := field d.val u.sh_offset.val u.sh_size.val) (s := section_ x.sh_link.val u) rfl _ _ isNeeds
    obtain ⟨m,m1,m2⟩ := mem_lookup (c3 k asks).choose_spec
    rw [m1] at agree
    obtain ⟨v,isV,name_⟩ := Option.map_eq_some_iff.mp agree
    refine ⟨v,isV,?_⟩
    obtain ⟨p,spelt⟩ := (c1 _ m2).resolve_left (by simp)
    rw [letters_inj (name_.trans spelt)]
    have : (spelled (field d.val u.sh_offset.val u.sh_size.val) p).length ≤ (field d.val u.sh_offset.val u.sh_size.val).length := by
      unfold spelled; exact Nat.le_trans (List.takeWhile_prefix _).length_le (by simp)
    simp only [field,List.length_take,List.length_drop] at this ⊢
    omega

/-! # The versions that the library defines -/

theorem walk_short {b : ByteArray} {strings : List Std.U8} {stop p : Nat} {rows o} (w : Walk b strings stop p rows o) : ∀ r ∈ rows, r.2.length ≤ strings.length := by
  induction w with
  | start => simp
  | step _ one ih =>
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ih r mem
    · rw [List.mem_singleton.mp mem]
      show List.length _ ≤ _
      rw [one.named]; unfold spelled; exact Nat.le_trans (List.takeWhile_prefix _).length_le (by simp)

/-- The parser and the reference have the same names for the versions, and Bald's are no longer than the file. -/
theorem defs_read (host : Host σ) (defined_ : DefinedLayouts σ) {d : Slice Std.U8} {hs : Slice Shdr} (a : Aligned d.val e hs.val f) (t : Tidy (bytes d.val) f)
    {nm names} (parsed : parse_verdef (σ := σ) nm d hs = ok (.Ok names)) {dyn table : Section} (isDyn : f.sections.toList.find? (·.kind == 6) = some dyn)
    (linked : f.sections[dyn.link]? = some table) {defs : List (Nat × String)}
    (isDefs : (f.sections.toList.find? (·.kind == 0x6ffffffd)).elim (pure []) (versionDefs number (bytes d.val) table) = .ok defs) (n : Nat) :
    defs.lookup n = ((held names.val n).map (·.val)).map letters ∧ ∀ v, held names.val n = some v → v.val.length < 2^32 := by
  have small := t.small
  rw [bytes_size] at small
  have table_ := parse_verdef_ok host defined_ parsed
  have same_ := find_same hs.val bald_elf_types.SHT_GNU_VERDEF
  rw [← a.same,show bald_elf_types.SHT_GNU_VERDEF.val = 0x6ffffffd by rw [bald_elf_types.SHT_GNU_VERDEF]; rfl] at same_
  cases found : hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERDEF) with
  | none =>
    rw [found] at table_ same_
    rw [same_] at isDefs
    cases isDefs
    rw [show names.val = [] from table_]
    simp [held]
  | some x =>
    rw [found] at table_ same_
    obtain ⟨j,_,same_⟩ := same_
    obtain ⟨link,text,records,at_,_,room,isText,_,tabled,walk⟩ := table_
    have mem := List.mem_of_find?_eq_some same_
    have kind : (section_ j x).kind = 0x6ffffffd := by have := List.find?_some same_; simpa using this
    have link_ := t.links _ dyn mem (.inl kind) isDyn
    obtain ⟨_,u,hu,_,chain⟩ := t.defined _ mem kind
    have chain := chained_ok chain
    have isTable : table = section_ x.sh_link.val link := by
      rw [← link_,show (section_ j x).link = x.sh_link.val from rfl,a.get,at_] at linked
      exact (Option.some.inj linked).symm
    subst isTable
    rw [same_] at isDefs
    have isDefs : versionDefs number (bytes d.val) (section_ x.sh_link.val link) (section_ j x) = .ok defs := isDefs
    obtain ⟨full,some_⟩ := defs_some isDefs chain
    have isText : text.val = field d.val link.sh_offset.val link.sh_size.val := by
      rcases isText with isText | ⟨none_,_⟩
      · exact isText
      · exact absurd none_ (Nat.ne_of_gt full)
    have walk := walk.resolve_right fun h => absurd h.2 (Nat.ne_of_gt some_)
    refine ⟨defined_same (strings := text.val) isText walk tabled chain isDefs n,fun v isV => ?_⟩
    have := tabled n
    rw [isV] at this
    have := walk_short walk _ (List.mem_reverse.mp (lookup_mem this.symm))
    rw [isText] at this
    simp only [field,List.length_take,List.length_drop] at this
    omega

/-- The reference reads a definition only if its version has a name. -/
theorem version_known {b : ByteArray} {defs needs : List (Nat × String)} {versions : Option Section} {i : Nat} {z}
    (run : SharedFile.symbolAt .x86 b f defs needs versions i = .ok z) (own : f.symbols[i]!.binding ≠ 0) (there : f.symbols[i]!.sect ≠ 0)
    (open_ : ¬ (f.symbols[i]!.other % 4 = 1 ∨ f.symbols[i]!.other % 4 = 2)) {raw : Nat}
    (is : (versions.map fun v => Machine.read .x86 b (v.start+2*i) 2).getD 1 = raw) (big : 1 < raw % 0x8000) : (defs.lookup (raw % 0x8000)).isSome = true := by
  unfold SharedFile.symbolAt at run
  dsimp only at run
  rw [is,ite_eq_right (by simp [own]),ite_eq_right (by simpa using fun _ => not_or.mp open_)] at run
  rw [ite_eq_right (by simp; intro _; omega)] at run
  obtain ⟨_,known,_⟩ := CoreLink.bind_ok.mp run
  have known := CoreLink.require_ok.mp known
  rw [ite_eq_right (by omega),ite_eq_left (by simpa using there)] at known
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at known
  rcases known with (h | h) | h
  · omega
  · exact h
  · simp [there] at h

/-! # All tables -/

theorem same_kinds (k : Nat) (g : Nat → Shdr → Section) (kinds : ∀ i h, (g i h).kind = h.sh_type.val) (hs : List Shdr) :
    ((hs.mapIdx g).filter (·.kind == k)).length = (hs.filter fun h => h.sh_type.val = k).length := by
  induction hs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapIdx_cons,List.filter_cons,List.filter_cons,kinds]
    have := ih (fun i => g (i+1)) fun i h => kinds (i+1) h
    by_cases e : x.sh_type.val = k <;> simp [e] at this ⊢ <;> exact this

/-- LLD's check of the version tables accepts them. -/
theorem checked_ok (a : Aligned d e hs f) (t : Tidy (bytes d) f) (s : Strict (bytes d) f) : Checked d hs := by
  refine ⟨fun x mem kind => ?_,fun x mem kind => ?_⟩
  · obtain ⟨i,m⟩ := a.mem mem
    obtain ⟨⟨u,at_,eleven⟩,_⟩ := s.index _ m kind
    rw [a.get] at at_
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp at_
    exact ⟨y,hy,eleven⟩
  · obtain ⟨i,m⟩ := a.mem mem
    have room := t.inside _ m (by show x.sh_type.val ≠ 8; omega)
    rw [bytes_size] at room
    obtain ⟨u,hu,strings,same_⟩ := a.text (t.needed _ m kind).1
    have whole := s.needed _ m kind
    rw [same_] at whole
    exact ⟨room,u,hu,strings,whole⟩

/-- Bald can read each table of a library that is tidy and that the reference reads. LLD mode asks for a bit more. -/
theorem good_ok (host : Host σ) (defined_ : DefinedLayouts σ) (half : Casts σ U16.Insts.BytemuckPodPod 2 fun l x => x.val = unsigned l) {d : Slice Std.U8} {hs : Slice Shdr}
    (layouts : NeededLayouts σ d.val) (at_ : NeededAt σ d.val) (a : Aligned d.val e hs.val f) (t : Tidy (bytes d.val) f)
    (info : (Machine.format .x86).readInfo 3 62 (bytes d.val) 11 = .ok f) {symbols versions}
    (contents : SharedFile.contents .x86 (bytes d.val) f = .ok (symbols,versions)) {l : Library (σ := σ)} {names} (data : l.data = d) (sections : l.sections = hs)
    (strict : l.lld = true → Strict (bytes d.val) f)
    (defs_ : parse_verdef (σ := σ) l.name d hs = ok (.Ok names)) (isNames : l.versions.val = names.val) (marks_ : parse_versym (σ := σ) l.name d hs = ok (.Ok l.versym)) :
    Good l := by
  have small := t.small
  rw [bytes_size] at small
  obtain ⟨st,strings,theirs⟩ := SystemLink.tabulated (machine := 62) info
  obtain ⟨h,one,rows⟩ := symbols_same (σ := σ) a.headers theirs
  obtain ⟨dyn,table,defs,needs,isDyn,linked,isDefs,isNeeds,marks,each,_,_⟩ := SharedFile.contents_ok contents
  have reader : Machine.read .x86 = number := funext fun b => funext fun p => funext fun n => Relr.Elf.Format.number_little {} b p n rfl
  rw [reader] at isDefs isNeeds
  obtain ⟨needed,parsed,asks⟩ := needs_read (σ := σ) host layouts at_ a t isDyn linked isNeeds
  have defs_same := defs_read host defined_ a t defs_ isDyn linked isDefs
  -- The version entries of both.
  have table_ := parse_versym_ok host half marks_
  have same_ := find_same hs.val bald_elf_types.SHT_GNU_VERSYM
  rw [← a.same,show bald_elf_types.SHT_GNU_VERSYM.val = 0x6fffffff by rw [bald_elf_types.SHT_GNU_VERSYM]; rfl] at same_
  have index (i : Nat) (n : Std.U16) (hn : l.versym.bind (·.val[i]?) = some n) :
      ∃ v, f.sections.toList.find? (·.kind == 0x6fffffff) = some v ∧ n.val = number (bytes d.val) (v.start+2*i) 2 := by
    cases found : hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERSYM) with
    | none => rw [found] at table_; rw [show l.versym = none from table_] at hn; cases hn
    | some x =>
      rw [found] at table_ same_
      obtain ⟨v,isV,_,_,cells⟩ := table_
      obtain ⟨j,_,same_⟩ := same_
      rw [isV,Option.bind_some] at hn
      exact ⟨_,same_,cells i n hn⟩
  have count (v : Std.Usize) (hv : l.versym.map Slice.len = some v) : v.val = f.symbols.size := by
    cases found : hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERSYM) with
    | none => rw [found] at table_; rw [show l.versym = none from table_] at hv; cases hv
    | some x =>
      rw [found] at table_ same_
      obtain ⟨w,isV,len,_,_⟩ := table_
      obtain ⟨j,_,same_⟩ := same_
      dsimp only at marks
      rw [same_] at marks
      simp only [Option.all_some,Bool.and_eq_true,beq_iff_eq] at marks
      have size : x.sh_size.val = 2*f.symbols.size := marks.1
      rw [isV,Option.map_some] at hv
      cases hv
      have : (Slice.len w).val = w.val.length := by simp
      omega
  subst data
  subst sections
  have only_ {x : Shdr} (mem : x ∈ l.sections.val) (kind : x.sh_type.val = 11) : x = h := by
    have : x ∈ l.sections.val.filter (fun h => h.sh_type.val = 11) := List.mem_filter.mpr ⟨mem,by simpa using kind⟩
    rw [one] at this; exact List.mem_singleton.mp this
  refine ⟨fun x mem kind => ?_,fun x mem kind yes => ((strict yes).symbols _ (a.mem mem).choose_spec kind).1,fun x mem kind => dynamic_ok a t mem kind,fun x mem kind => ?_,⟨needed,parsed⟩,by rw [one]; exact Nat.le_refl 1,?_⟩
  · obtain rfl := only_ mem kind
    obtain ⟨i,m⟩ := a.mem mem
    obtain ⟨h1,h2,h3,h4,text⟩ := t.symbols _ m kind
    have room := t.inside _ m (by show x.sh_type.val ≠ 8; omega)
    rw [bytes_size] at room
    obtain ⟨u,hu,strings',isU⟩ := a.text text
    have room : x.sh_offset.val + x.sh_size.val ≤ l.data.val.length := room
    have hu : l.sections.val[x.sh_link.val]? = some u := hu
    have isU : f.sections[x.sh_link.val]? = some (section_ x.sh_link.val u) := isU
    have total : f.symbols.size = x.sh_size.val / 24 := by
      have k := theirs.count
      have mem_ : st ∈ f.sections.toList.filter (·.kind == 11) := by rw [theirs.one]; exact List.mem_singleton_self _
      have mem' : section_ i x ∈ f.sections.toList.filter (·.kind == 11) := List.mem_filter.mpr ⟨m,by simpa [section_] using kind⟩
      rw [theirs.one] at mem'
      rw [k,← List.mem_singleton.mp mem']; rfl
    refine ⟨⟨h1,h2,h3,room,h4,fun n hn => (count n hn).trans total,u,hu,strings'⟩,fun tb found => ?_⟩
    obtain ⟨size,rows⟩ := rows _ _ _ found
    intro j inside some_
    have row := rows j inside
    have at_j : j ∈ (List.range f.symbols.size).tail := by
      rw [size,List.range_eq_range']
      cases n : tb.syms.val.length with
      | zero => omega
      | succ n => rw [List.range'_succ,List.tail_cons,List.mem_range'_1]; omega
    obtain ⟨z,run⟩ := each j at_j
    have binding : f.symbols[j]!.binding = tb.syms.val[j].st_info.val / 16 := by unfold Relr.Elf.Objects.Symbol.binding; rw [row.info]
    refine ⟨?_,fun n hn own there open_ big => ?_,fun n hn own none_ big => ?_,fun yes low => ⟨?_,fun there open_ marked => ?_⟩⟩
    · obtain ⟨name_,named_,_⟩ := theirs.rows j (by rw [← theirs.count,size]; exact inside)
      have cell_ := found.rows.row j tb.syms.val[j] (List.getElem?_eq_getElem inside)
      have fits := found.rows.fits
      have place : st = section_ i x := by
        have mem' : section_ i x ∈ f.sections.toList.filter (·.kind == 11) := List.mem_filter.mpr ⟨m,by simpa [section_] using kind⟩
        rw [theirs.one] at mem'; exact (List.mem_singleton.mp mem').symm
      rw [place,show (section_ i x).start+24*j = x.sh_offset.val+j*24 by show x.sh_offset.val+24*j = _; omega] at named_
      have label : number (bytes l.data.val) (x.sh_offset.val+j*24) 4 = tb.syms.val[j].st_name.val := by
        rw [cell_.label,← number_field l.data.val (N := 24) (by omega) 0 4 (by decide)]; rfl
      have linked' := theirs.linked
      rw [place,show (section_ i x).link = x.sh_link.val from rfl,isU] at linked'
      obtain rfl := Option.some.inj linked'
      rw [label] at named_
      obtain ⟨s,hs_,_,_,text_,_⟩ := found.names
      rw [hu] at hs_; cases hs_
      have far := (spelt_ok (s := section_ x.sh_link.val u) rfl named_).1
      rcases text_ with text_ | none_
      · show tb.syms.val[j].st_name.val < tb.strtab.val.length
        rw [text_]; exact far
      · have : (field l.data.val u.sh_offset.val u.sh_size.val).length ≤ 0 := by rw [none_]; simp [field]
        exact absurd far (by show ¬ _ < (field l.data.val u.sh_offset.val u.sh_size.val).length; omega)
    · obtain ⟨v,isV,n_⟩ := index j n hn
      have := version_known run (by rw [binding]; exact own) (by rw [row.sect]; exact fun h => there (UScalar.eq_of_val_eq h)) (by rw [row.other]; exact open_) (raw := n.val)
        (by rw [reader]; dsimp only; rw [isV]; exact n_.symm) big
      obtain ⟨s1,s2⟩ := defs_same (n.val % 32768)
      rw [s1] at this
      cases held_ : held names.val (n.val % 32768) with
      | none => rw [held_] at this; cases this
      | some w => exact ⟨w,by show held l.versions.val _ = _; rw [isNames]; exact held_,s2 w held_⟩
    · obtain ⟨v,isV,n_⟩ := index j n hn
      have mv := List.mem_of_find?_eq_some isV
      obtain ⟨_,_,_,known⟩ := t.index v mv (by have := List.find?_some isV; simpa using this)
      obtain ⟨q,hq,asks_⟩ := known j (by rw [size]; exact inside) (by rw [row.sect,none_]; rfl) (by rw [← n_]; exact big)
      rw [← n_] at asks_
      obtain ⟨w,hw,short⟩ := asks q hq _ asks_
      exact ⟨w,by show held (needsOf l).val _ = _; rw [← needsOf_ok parsed]; exact hw,short⟩
    · rw [← binding]
      have low : (UScalar.cast .Usize x.sh_info : Std.Usize).val ≤ j := low
      rw [ParseRun.widened] at low
      exact ((strict yes).symbols _ m kind).2 j (by rw [size]; exact inside) low
    · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp marked
      have hv : l.versym = some v := hv
      have long := count (Slice.len v) (by rw [hv]; rfl)
      have here : j < v.val.length := by have : (Slice.len v).val = v.val.length := by simp
                                         omega
      have hn : l.versym.bind (·.val[j]?) = some v.val[j] := by rw [hv]; exact List.getElem?_eq_getElem here
      obtain ⟨w,isW,n_⟩ := index j _ hn
      refine ⟨_,hn,?_⟩
      rw [n_]
      have low : (UScalar.cast .Usize x.sh_info : Std.Usize).val ≤ j := low
      rw [ParseRun.widened] at low
      exact ((strict yes).index w (List.mem_of_find?_eq_some isW) (by simpa using List.find?_some isW)).2 j (by rw [size]; exact inside)
        (((strict yes).symbols _ m kind).2 j (by rw [size]; exact inside) low) (by rw [row.sect]; exact fun h => there (UScalar.eq_of_val_eq h)) (by rw [row.other]; exact open_)
  · obtain ⟨i,m⟩ := a.mem mem
    have room := t.inside _ m kind
    rw [bytes_size] at room; exact room
  · have := t.alone
    rwa [a.same,same_kinds 6 section_ fun _ _ => rfl] at this

/-- What the proof that Bald accepts a library assumes of the calls outside of the translation, for the file `d`. All are about calls that
return something, or casts that succeed. -/
structure Returning (σ : Type) [Foreign σ] [Calls σ] (d : List Std.U8) : Prop where
  calls : FileCalls σ
  tables : TableCalls σ
  file : FileAt σ d
  defined_ : DefinedAt σ d
  needed : NeededAt σ d
  raw : Casts σ U8.Insts.BytemuckPodPod 1 fun _ _ => True

/-- Bald accepts a library if the reference reads it and its tables are as the ELF specification says. In LLD mode, they also have to be `strict`. -/
theorem complete_any {content : bald_dso_definitions.cell.MapCell (σ := σ) → Option bald_dso_definitions.Map} {d : Slice Std.U8} (assumed : Assumed σ d.val content)
    (joins : Joins σ) (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content) (returning : Returning σ d.val)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    {path own : String} {file : SharedFile} (reference : SharedFile.read path own (bytes d.val) = .ok file) (x86 : file.machine = .x86)
    (tidy_ : SystemLink.Stages.tidy (bytes d.val) = true) {lld : Bool} (more : lld = true → SystemLink.Stages.strict (bytes d.val) = true) (par storage) {nm : String} (named : nm.toByteArray.size ≤ Std.Usize.max) (fallback as_needed) :
    ∃ u, SharedObject.parse_with_policy (σ := σ) par storage nm fallback d as_needed lld = ok (.Ok u) := by
  unfold SharedFile.read at reference
  have run := unlabelled reference
  cases machine : Machine.ofFile (bytes d.val) with
  | none => rw [machine] at run; cases run
  | some m =>
  rw [machine] at run
  obtain ⟨f,info,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨soname,needed,runpath⟩,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨symbols,defs'⟩,contents,run⟩ := CoreLink.bind_ok.mp run
  cases run
  obtain rfl : m = .x86 := x86
  have t := tidy_ok info tidy_
  obtain ⟨st,strings,theirs⟩ := SystemLink.tabulated (machine := 62) info
  refine parse_accepts assumed.host joins returning.calls assumed.cells allocates arena returning.tables layouts assumed.defined_ assumed.half
    returning.raw returning.file returning.defined_ (by have := t.small; rwa [bytes_size] at this) (headed_ok info t.even) (fun e hs headers_ => ?_) held par storage
    named fallback as_needed
  have a : Aligned d.val e hs.val f := ⟨headers_,sections_same headers_ theirs⟩
  have room := t.small
  rw [bytes_size] at room
  have wide : 2^63 ≤ Std.Usize.max := by
    simp only [Usize.max,Usize.numBits_def,UScalarTy.numBits,assumed.host.wide]; decide
  exact ⟨loaded_ok a t,versioned_ok a t,fun yes nm => check_accepts assumed.host room wide (checked_ok a t (strict_ok info (more yes))) nm,fun l names data sections isLld defs_ isNames marks =>
    good_ok assumed.host assumed.defined_ assumed.half assumed.needed returning.needed a t info contents data sections (fun yes => strict_ok info (more (isLld.symm.trans yes))) defs_ isNames marks⟩

/-- Bald accepts a library in GNU mode if the reference reads it and its tables are as the ELF specification says. -/
theorem complete {content : bald_dso_definitions.cell.MapCell (σ := σ) → Option bald_dso_definitions.Map} {d : Slice Std.U8} (assumed : Assumed σ d.val content)
    (joins : Joins σ) (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content) (returning : Returning σ d.val)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    {path own : String} {file : SharedFile} (reference : SharedFile.read path own (bytes d.val) = .ok file) (x86 : file.machine = .x86)
    (tidy_ : SystemLink.Stages.tidy (bytes d.val) = true) (par storage) {nm : String} (named : nm.toByteArray.size ≤ Std.Usize.max) (fallback as_needed) :
    ∃ u, SharedObject.parse_with_policy (σ := σ) par storage nm fallback d as_needed false = ok (.Ok u) :=
  complete_any (lld := false) assumed joins arena layouts allocates returning held reference x86 tidy_ (fun h => Bool.noConfusion h) par storage named fallback as_needed

/-! # The claim -/

/-- A list of numbers below 256 is one of bytes. -/
theorem lettered {s : String} (spelt : SystemLink.Stages.Spelt s) : ∃ l : Slice Std.U8, letters l.val = s := by
  have room : (s.toList.map fun c => (⟨BitVec.ofNat 8 c.toNat⟩ : Std.U8)).length ≤ Std.Usize.max := by
    have := spelt.1
    rw [List.length_map,String.length_toList]
    scalar_tac
  refine ⟨.from _ room,?_⟩
  rw [Slice.from_val]
  unfold letters CoreLink.ofLetters
  rw [List.map_map,List.map_map]
  refine (congrArg String.ofList (Eq.trans (List.map_congr_left fun c mem => ?_) (List.map_id _))).trans (String.ofList_toList)
  have small := spelt.2 c mem
  show Char.ofNat (BitVec.ofNat 8 c.toNat).toNat = c
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  exact Char.ofNat_toNat c

/-- A letter takes at most four bytes in UTF-8. -/
theorem text_size (s : String) : s.toByteArray.size ≤ 4 * s.length := by
  rw [← String.utf8Encode_toList,← String.length_toList]
  generalize s.toList = l
  have size : l.utf8Encode.size = (l.flatMap String.utf8EncodeChar).length := by simp [List.utf8Encode]
  rw [size]
  clear size
  induction l with
  | nil => exact Nat.le_refl 0
  | cons c l ih =>
    have := Char.utf8Size_le_four c
    rw [List.flatMap_cons,List.length_append,List.length_cons,String.length_utf8EncodeChar]
    omega

theorem filed (b : ByteArray) (small : b.size < 2^32) : ∃ d : Slice Std.U8, bytes d.val = b := by
  have room : (b.data.toList.map fun x => (⟨x.toBitVec⟩ : Std.U8)).length ≤ Std.Usize.max := by
    have : b.data.size < 2^32 := small
    rw [List.length_map,Array.length_toList]
    scalar_tac
  refine ⟨.from _ room,?_⟩
  rw [Slice.from_val]
  apply ByteArray.ext
  unfold bytes
  rw [List.map_map]
  simp only [List.data_toByteArray]
  refine Array.toList_inj.mp ?_
  exact (List.map_congr_left fun x _ => rfl).trans (List.map_id _)

open Classical in
/-- What Bald knows about a library after its parser read this file. It returns nothing if the parser refuses the file. -/
noncomputable def libraryIn (lld : Bool) (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ)) (path own : String) (b : ByteArray) :
    Option SystemLink.Stages.Library :=
  if h : ∃ (u : SharedObject (σ := σ)) (fallback d : Slice Std.U8), letters fallback.val = own ∧ bytes d.val = b ∧
    SharedObject.parse_with_policy (σ := σ) par storage path fallback d false lld = ok (.Ok u) then some (known h.choose) else none

/-- The hash table that Bald finds in this file leads to each visible definition. -/
def TablesIn (lld : Bool) (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ)) (b : ByteArray) : Prop :=
  ∀ (path : String) (u : SharedObject (σ := σ)) (fallback d : Slice Std.U8), bytes d.val = b →
    SharedObject.parse_with_policy (σ := σ) par storage path fallback d false lld = ok (.Ok u) →
    ∀ s : Source (σ := σ), u.defs.source = some s → Covers σ s.lookup

/-- The same in GNU mode. -/
noncomputable def libraryOf (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ)) : String → String → ByteArray → Option SystemLink.Stages.Library :=
  libraryIn false par storage

def Tables (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ)) : ByteArray → Prop := TablesIn false par storage

/-- Bald's parser reads shared libraries as the claim about whole links says, in both modes. -/
theorem claim_any {content : bald_dso_definitions.cell.MapCell (σ := σ) → Option bald_dso_definitions.Map}
    (assumed : ∀ d : Slice Std.U8, Assumed σ d.val content) (returning : ∀ d : Slice Std.U8, Returning σ d.val)
    (joins : Joins σ) (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (lld par storage) : SystemLink.Stages.LibraryClaimIn lld (libraryIn (σ := σ) lld par storage) (TablesIn (σ := σ) lld par storage) where
  sound path own b f l reference x86 intact_ named tables run := by
    unfold libraryIn at run
    split at run
    · rename_i h
      cases run
      obtain ⟨fallback,d,rfl,rfl,parsed⟩ := h.choose_spec
      have small := intact_small intact_
      rw [bytes_size] at small
      exact sound_any (assumed d) joins arena layouts allocates held (by omega) parsed (tables _ _ _ _ rfl parsed) reference x86 intact_ named
    · cases run
  complete path own b f p o reference x86 tidy_ more := by
    obtain ⟨fallback,rfl⟩ := lettered o
    have small : b.size < 2^32 := by
      unfold SystemLink.Stages.tidy at tidy_
      split at tidy_
      · cases tidy_
      · dsimp only at tidy_
        simp only [Bool.and_eq_true] at tidy_
        simpa using tidy_.1.1.1.1.1
    obtain ⟨d,rfl⟩ := filed b small
    have named : path.toByteArray.size ≤ Std.Usize.max := by
      have := p.1
      have most := text_size path
      have wide := (assumed d).host.wide
      simp only [Usize.max,Usize.numBits_def,UScalarTy.numBits,wide]
      omega
    obtain ⟨u,run⟩ := complete_any (assumed d) joins arena layouts allocates (returning d) held reference x86 tidy_ more par storage named fallback false
    unfold libraryIn
    rw [dite_eq_left ⟨u,fallback,d,rfl,rfl,run⟩]; rfl

/-- Bald's parser reads shared libraries as the claim about whole links says. -/
theorem claim {content : bald_dso_definitions.cell.MapCell (σ := σ) → Option bald_dso_definitions.Map}
    (assumed : ∀ d : Slice Std.U8, Assumed σ d.val content) (returning : ∀ d : Slice Std.U8, Returning σ d.val)
    (joins : Joins σ) (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (par storage) : SystemLink.Stages.LibraryClaim (libraryOf (σ := σ) par storage) (Tables (σ := σ) par storage) :=
  SystemLink.Stages.libraryClaim_gnu.mp (claim_any assumed returning joins arena layouts allocates held false par storage)

#print axioms claim_any
#print axioms complete_any
#print axioms checked_ok
#print axioms claim
#print axioms complete
#print axioms defs_read
#print axioms version_known
#print axioms good_ok
#print axioms headed_ok
#print axioms needs_read
#print axioms versioned_ok
#print axioms dynamic_ok
end bald_dynamic
