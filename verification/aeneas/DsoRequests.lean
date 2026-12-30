import DsoBeside
import DsoVerneed

/-! The names that a library asks others for, as the reference and as Bald read them. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames ParseRun
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_gnu_hash (Lookup)
open bald_dso_definitions bald_dso_tables
open bald_elf_abi (Ehdr Shdr Sym)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Machine SharedFile SharedSymbol given versionDefs versionNeeds Tabulated)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Without a section for them, there are no needed versions. -/
theorem parse_verneed_none {d : Slice Std.U8} {hs : Slice Shdr} {names} (none_ : hs.val.find? (fun s => s.sh_type.val = 0x6ffffffe) = none)
    (run : parse_verneed (σ := σ) d hs = ok names) : names.val = [] := by
  unfold parse_verneed at run
  peel run with i iter
  peel run with p look
  obtain ⟨o,it⟩ := p
  have o_ := kind_found (kind := bald_elf_types.SHT_GNU_VERNEED) (fun a => rfl) iter look
  have same_ : hs.val.find? (fun s => decide (s.sh_type = bald_elf_types.SHT_GNU_VERNEED)) = none := by
    rw [← none_]
    congr 1; funext s
    refine decide_eq_decide.mpr ⟨fun h => by rw [h,bald_elf_types.SHT_GNU_VERNEED]; rfl,fun h => UScalar.eq_of_val_eq (by rw [h,bald_elf_types.SHT_GNU_VERNEED]; rfl)⟩
  rw [same_] at o_
  subst o_
  cases same run
  rfl

/-- A request of the reference: the name with its version, and whether the library can do without. -/
def request (s : SharedSymbol) : String × Bool := (s.wanted,s.binding == 2)

/-- The same from Bald's list. -/
def requested (r : List Std.U8 × DsoRefKind) : String × Bool := (letters r.1,match r.2 with | .Weak => true | _ => false)

variable {l : Lookup} {m : Machine} {b : ByteArray} {f : FileInfo} {defs needs : List (Nat × String)} {versions : Option Section}

/-- The reference reads the same request from a symbol, or none. -/
theorem ask_ok {lld : Bool} (same : Beside l m b f defs versions) {names : List (Option NeededVersion)} {i : Nat} (h : i < l.syms.val.length)
    (known : Wants l i l.syms.val[i] → 1 < versionOf l i → ∃ v, held names (versionOf l i) = some v ∧
      needs.lookup (versionOf l i) = some (letters v.«name».val))
    {z} (run : SharedFile.symbolAt m b f defs needs versions i = .ok z) :
    (asksAt lld l names i).map requested = (z.toList.filter (!·.defined)).map request := by
  have row := same.rows i h
  unfold SharedFile.symbolAt at run
  dsimp only at run
  obtain ⟨raw,isRaw,named_,plain_,hides,used⟩ := raw_ok same h
  rw [isRaw,row.sect,row.size] at run
  have spelt : CoreLink.ofLetters f.symbols[i]!.name = letters (spelled l.strtab.val l.syms.val[i].st_name.val) := by rw [row.spelt]; rfl
  have binding : f.symbols[i]!.binding = l.syms.val[i].st_info.val / 16 := by unfold Relr.Elf.Objects.Symbol.binding; rw [row.info]
  have kind : f.symbols[i]!.kind = l.syms.val[i].st_info.val % 16 := by unfold Relr.Elf.Objects.Symbol.kind; rw [row.info]
  rw [spelt,binding,kind] at run
  have asks_ : asksAt lld l names i = asksOf lld l names i l.syms.val[i] := by simp [asksAt,List.getElem?_eq_getElem h]
  have zero : l.syms.val[i].st_shndx = 0#u16 ↔ l.syms.val[i].st_shndx.val = 0 := ⟨fun a => by rw [a]; rfl,fun a => UScalar.eq_of_val_eq a⟩
  have wants : Wants l i l.syms.val[i] ↔ l.syms.val[i].st_info.val / 16 ≠ 0 ∧ ¬ (m = .sparc ∧ l.syms.val[i].st_info.val % 16 = 13) ∧
      l.syms.val[i].st_shndx.val = 0 := by
    unfold Wants
    rw [zero,low_four,same.sparc,ne_eq (_ &&& _),ne_eq (_ &&& _),low_two _ 1 _ rfl,low_two _ 2 _ rfl,beq_iff_eq]
    constructor
    · rintro ⟨_,a,b,_,_,c,_⟩; exact ⟨b,a,c⟩
    · rintro ⟨a,b,c⟩
      obtain ⟨p,q,r⟩ := same.others i h a fun h => h.1 c
      refine ⟨?_,b,a,q,r,c,p⟩
      by_contra low; exact a (same.locals i h (by omega))
  rw [asks_]
  split at run
  · rename_i skip
    cases run
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at skip
    have no : ¬ Wants l i l.syms.val[i] := by rw [wants]; rintro ⟨x,y,_⟩; exact skip.elim x y
    simp [asksOf,no]
  rename_i kept
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,not_or] at kept
  by_cases undef : l.syms.val[i].st_shndx.val = 0
  · have isWants : Wants l i l.syms.val[i] := wants.mpr ⟨kept.1,kept.2,undef⟩
    rw [undef] at run
    rw [ite_eq_right (by simp),ite_eq_right (by simp)] at run
    obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
    rw [ite_eq_right (by simp)] at run
    cases run
    rw [asksOf,ite_eq_left isWants]
    have version_ : (if raw % 32768 ≤ 1 then none else needs.lookup (raw % 32768)) =
        if 1 < versionOf l i then (held names (versionOf l i)).map (fun v => letters v.«name».val) else none := by
      by_cases big : 1 < raw % 32768
      · have big' : 1 < versionOf l i := by rw [← named_ big]; exact big
        obtain ⟨v,isV,other⟩ := known isWants big'
        rw [ite_eq_right (by omega),ite_eq_left big',named_ big,other,isV]; rfl
      · rw [ite_eq_left (by omega),ite_eq_right (plain_ (by omega))]
    simp only [Option.toList_some,List.map_cons,List.map_nil]
    show [_] = [request {version := if raw % 32768 ≤ 1 then none else needs.lookup (raw % 32768), zeros := _, align := _, ..}]
    rw [version_]
    refine congrArg (fun x => [x]) (Prod.ext ?_ ?_)
    · unfold requested request SharedSymbol.wanted
      dsimp only
      by_cases big : 1 < versionOf l i
      · obtain ⟨v,isV,_⟩ := known isWants big
        rw [ite_eq_left big,ite_eq_left big,meant_held isV,isV]
        exact letters_append _ _
      · rw [ite_eq_right big,ite_eq_right big,List.append_nil]
    · unfold requested request
      dsimp only
      by_cases weak : l.syms.val[i].st_info.val / 16 = 2 <;> simp [weak]
  · have no : ¬ Wants l i l.syms.val[i] := by rw [wants]; rintro ⟨_,_,x⟩; exact undef x
    have defined_ : ∀ r, z = some r → r.defined = true := by
      intro r is
      generalize (if raw % 32768 ≤ 1 then none else List.lookup (raw % 32768) _) = ver at run
      split at run
      · cases run; cases is
      split at run
      · cases run; cases is
      obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
      split at run
      · cases run; cases is
      · cases run; cases is; simpa using undef
    rw [asksOf,ite_eq_right no]
    cases z with
    | none => rfl
    | some r => simp [defined_ r rfl]

theorem lists_ok {α β γ δ : Type} {g : α → List β} {q : α → Option γ} {p : γ → Bool} {r : β → δ} {r' : γ → δ} : ∀ (is : List α),
    (∀ i ∈ is, (g i).map r = ((q i).toList.filter p).map r') → (is.flatMap g).map r = ((is.filterMap q).filter p).map r'
  | [], _ => rfl
  | i :: is, each => by
    rw [List.flatMap_cons,List.map_append,each i List.mem_cons_self,lists_ok is fun j mem => each j (List.mem_cons_of_mem _ mem),List.filterMap_cons]
    cases q i with
    | none => rfl
    | some x => by_cases h : p x = true <;> simp [h]

/-- The table of needed versions, as linkers write it. -/
structure UsualNeeds (b : ByteArray) (f : FileInfo) : Prop where
  needed : ∀ x y, f.sections.toList.find? (·.kind == 0x6ffffffe) = some x → f.sections.toList.find? (·.kind == 6) = some y →
    x.link = y.link ∧ x.start+x.size ≤ b.size ∧ aligned_needs b x.info x.start
  inside : ∀ y t, f.sections.toList.find? (·.kind == 6) = some y → f.sections[y.link]? = some t → t.start+t.size ≤ b.size

/-- The names that the parser returns for symbols without a definition are those of the reference, in the same order. -/
theorem requests_ok (host : Host σ) {d : Slice Std.U8} (layouts : NeededLayouts σ d.val) {hs : Slice Shdr} {f : FileInfo}
    (secs : f.sections.toList = hs.val.mapIdx section_) (usual : UsualNeeds (bytes d.val) f) {lib : Library (σ := σ)} (data : lib.data = d)
    (sections : lib.sections = hs) {dyn table : Section} (isDyn : f.sections.toList.find? (·.kind == 6) = some dyn)
    (linked : f.sections[dyn.link]? = some table)
    (isNeeds : (f.sections.toList.find? (·.kind == 0x6ffffffe)).elim (pure []) (versionNeeds number (bytes d.val) table) = .ok needs)
    (same : Beside l m (bytes d.val) f defs versions)
    (each : ∀ i ∈ (List.range f.symbols.size).tail, ∃ z, SharedFile.symbolAt m (bytes d.val) f defs needs versions i = .ok z)
    {symbols : List SharedSymbol}
    (are : symbols = (List.range f.symbols.size).tail.filterMap fun i => given (SharedFile.symbolAt m (bytes d.val) f defs needs versions i))
    {lld asks} (asked_ : Asked lld l (needsOf lib).val (List.range' 1 (l.syms.val.length - 1)) asks)
    (listed : lld = true → ∀ i, (h : i < l.syms.val.length) → l.syms.val[i].st_shndx.val = 0 → 1 < versionOf l i → ∃ t, needs.lookup (versionOf l i) = some t) :
    asks.map requested = (symbols.filter (!·.defined)).map request := by
  have rest : (List.range f.symbols.size).tail = List.range' 1 (l.syms.val.length - 1) := by
    rw [same.count,List.range_eq_range']
    cases l.syms.val.length with
    | zero => rfl
    | succ n => rw [List.range'_succ]; rfl
  rw [asked_.refs,are,rest]
  refine lists_ok _ fun i mem => ?_
  obtain ⟨z,run⟩ := each i (by rw [rest]; exact mem)
  have h : i < l.syms.val.length := by have := List.mem_range'_1.mp mem; omega
  rw [run]
  refine ask_ok same h (fun wants big => ?_) run
  have some_ := asked_.known i mem _ (List.getElem?_eq_getElem h) wants big
  -- If the versions can be read, both sides have the same names for them.
  have agree : (needsOf lib).val = [] ∨ (held (needsOf lib).val (versionOf l i)).map (fun v => letters v.«name».val) = needs.lookup (versionOf l i) := by
    by_cases reads : ∃ v, parse_verneed (σ := σ) lib.data lib.sections = ok v
    · obtain ⟨names,parsed⟩ := reads
      obtain rfl := needsOf_ok parsed
      rw [data,sections] at parsed
      have same_ := find_same hs.val bald_elf_types.SHT_GNU_VERNEED
      rw [← secs,show bald_elf_types.SHT_GNU_VERNEED.val = 0x6ffffffe by rw [bald_elf_types.SHT_GNU_VERNEED]; rfl] at same_
      have test : (fun s : Shdr => decide (s.sh_type.val = 0x6ffffffe)) = fun s => decide (s.sh_type = bald_elf_types.SHT_GNU_VERNEED) := by
        funext s
        refine decide_eq_decide.mpr ⟨fun h => UScalar.eq_of_val_eq (by rw [h,bald_elf_types.SHT_GNU_VERNEED]; rfl),fun h => by rw [h,bald_elf_types.SHT_GNU_VERNEED]; rfl⟩
      cases found : hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERNEED) with
      | none =>
        have := parse_verneed_none (by rw [test]; exact found) parsed
        exact .inl this
      | some x =>
        rw [found] at same_
        obtain ⟨j,_,same_⟩ := same_
        obtain ⟨link,ends,aligned⟩ := usual.needed _ _ same_ isDyn
        have inside := usual.inside _ _ isDyn linked
        rw [← link,show (section_ j x).link = x.sh_link.val from rfl,← Array.getElem?_toList,secs,List.getElem?_mapIdx] at linked
        cases at_ : hs.val[x.sh_link.val]? with
        | none => rw [at_] at linked; cases linked
        | some t =>
          rw [at_] at linked
          obtain rfl := Option.some.inj linked
          rw [same_] at isNeeds
          rw [bytes_size] at inside ends
          have agree := parse_verneed_ok host layouts (by rw [test]; exact found) at_ (header := section_ j x) (strings := section_ x.sh_link.val t)
            rfl rfl rfl rfl rfl inside ends aligned isNeeds parsed (versionOf l i)
          exact .inr agree
    · rw [needsOf,dite_eq_right reads]
      exact .inl rfl
  rcases agree with none_ | agree
  · rw [none_] at some_
    exact absurd (by simp [meant,held]) some_
  cases isV : held (needsOf lib).val (versionOf l i) with
  | some v => exact ⟨v,rfl,by rw [← agree,isV]; rfl⟩
  | none =>
    cases lld with
    | false => rw [meant_gnu,isV] at some_; exact absurd rfl some_
    | true =>
      obtain ⟨t,is⟩ := listed rfl i h (by rw [wants.2.2.2.2.2.1]; rfl) big
      rw [isV,is] at agree; cases agree

#print axioms ask_ok
#print axioms requests_ok

end bald_dynamic
