import ShardWinner
import LinkReferenceNameRows

/-! From the symbols that Bald walks over to the definitions that the reference reads. Bald takes its files in the order of
the command, the reference in the order of loading. File by file, both have the same definitions of a name. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open LinkResolve (Defn unmasked ordinaryDefs requests)
open LinkResolve.Visit (winnerOf)
open LinkReference.Selector (rows)
variable {σ : Type} [Foreign σ]

/-- What both linkers know about one name. `visits` has the symbols of each file that Bald walks over, by the number that
the reference gives to the file, and `defs` what the reference reads there. `files` is the order of loading. -/
structure FileByFile (os : List (Visit σ)) (ds : List Defn) (k : Nat) (row : Visit σ → Defn) (slots files : List Nat)
    (visits : Nat → List (Visit σ)) (defs : Nat → List Defn) : Prop where
  bald : os = slots.flatMap visits
  reference : (ds.filter fun d => d.key == k) = files.flatMap defs
  /-- Bald does not have the object with the note for a build ID, which defines nothing. -/
  all : ∃ rest, files.Perm (slots ++ rest) ∧ ∀ n ∈ rest, visits n = []
  once : files.Nodup
  same : ∀ n ∈ files, defs n = ((visits n).filter fun o => o.live).map row
  /-- The reference marks COMMON symbols, and copies the fields of each symbol. -/
  common : ∀ o ∈ os, (row o).common.isSome = (o.sym.st_shndx.val == 0xfff2)
  size : ∀ o ∈ os, (row o).size = o.sym.st_size.val
  value : ∀ o ∈ os, (row o).value = o.sym.st_value.val
  binding : ∀ o ∈ os, (row o).weak = (o.sym.st_info.val / 16 == 2)

private theorem kind (o : Visit σ) : (o.weak || o.strong) = (o.live && !(o.sym.st_shndx.val == 0xfff2)) := by
  simp only [Visit.weak,Visit.strong,bne]
  cases o.live <;> cases (o.sym.st_shndx.val == 0xfff2) <;> cases (o.sym.st_info.val / 16 == 2) <;> rfl

variable {os : List (Visit σ)} {ds : List Defn} {k : Nat} {row : Visit σ → Defn} {slots files : List Nat}
  {visits : Nat → List (Visit σ)} {defs : Nat → List Defn}

private theorem known (h : FileByFile os ds k row slots files visits defs) {n o} (at_ : n ∈ files) (mem : o ∈ visits n) : o ∈ os := by
  obtain ⟨rest,perm,empty⟩ := h.all
  rcases List.mem_append.mp (perm.mem_iff.mp at_) with m | m
  · rw [h.bald]; exact List.mem_flatMap.mpr ⟨n,m,mem⟩
  · rw [empty n m] at mem; cases mem

/-- The symbols of a kind, in the order of loading. -/
private theorem sorted (h : FileByFile os ds k row slots files visits defs) (p : Visit σ → Bool) :
    ((files.flatMap visits).filter p).Perm (os.filter p) := by
  obtain ⟨rest,perm,empty⟩ := h.all
  refine List.Perm.filter _ ((perm.flatMap_right _).trans ?_)
  rw [List.flatMap_append,h.bald,List.flatMap_eq_nil_iff.mpr empty,List.append_nil]

private theorem kept (h : FileByFile os ds k row slots files visits defs) (q : Defn → Bool) (p : Visit σ → Bool)
    (alike : ∀ o ∈ os, (o.live && q (row o)) = p o) :
    (ds.filter fun d => d.key == k).filter q = ((files.flatMap visits).filter p).map row := by
  rw [h.reference,List.filter_flatMap,List.filter_flatMap,List.map_flatMap]
  refine List.flatMap_congr fun n m => ?_
  rw [h.same n m,List.filter_map,List.filter_filter]
  congr 1
  refine List.filter_congr fun o here => ?_
  rw [← alike o (known h m here),Bool.and_comm]; rfl

/-- So the lists agree as `winner_exact` needs it, if `turn` follows the order of loading. -/
theorem FileByFile.lists (h : FileByFile os ds k row slots files visits defs) {turn : Visit σ → Nat}
    (turns : (files.flatMap visits).Pairwise fun a b => turn a < turn b) : Lists turn row os ds k := by
  have commons : (requests ds k) = ((files.flatMap visits).filter (·.tentative)).map row := by
    rw [← kept h (fun d => d.common.isSome) _ fun o m => by rw [h.common o m]; rfl,requests,List.filter_filter]
  refine ⟨⟨(files.flatMap visits).filter fun o => o.weak || o.strong,sorted h _,turns.filter _,?_⟩,?_,?_,h.binding⟩
  · rw [← kept h (fun d => d.common.isNone) _ fun o m => by
      rw [kind,← h.common o m]; cases (row o).common <;> rfl]
    simp only [rows,ordinaryDefs,List.filter_filter,Bool.and_comm]
  · rw [commons,List.map_map]
    refine ((sorted h _).map _).trans (List.Perm.of_eq (List.map_congr_left fun o m => ?_))
    exact h.size o (List.mem_filter.mp m).1
  · rw [commons,List.map_map]
    refine ((sorted h _).map _).trans (List.Perm.of_eq (List.map_congr_left fun o m => ?_))
    exact h.value o (List.mem_filter.mp m).1

#print axioms FileByFile.lists

/-! ## One file -/

open LinkReference.Targets (KeepsNames Defines named moved_rows)
open Relr.Elf.Objects (FileInfo)

/-- The global symbols with this name. -/
def called (f : FileInfo) (k : Nat) : List (Nat × Relr.Elf.Objects.Symbol) :=
  f.symbols.toList.indexed.filter fun x => x.2.binding != 0 && LinkObjects.key x.2.name == k

/-- Bald visits the symbols of a name in the old file `f`, and `visit` says what it sees there. `new` gives the symbols of the
edited file `g`, which has number `idx` in the reference. -/
structure SameFile (f g : FileInfo) (symbol : Nat → Nat) (new : Nat → Relr.Elf.Objects.Symbol) (idx k : Nat) (lost : List Nat)
    (row : Visit σ → Defn) (visit : Nat → Visit σ) : Prop where
  keeps : KeepsNames f g symbol
  moved : ∀ i s, f.symbols[i]? = some s → s.binding ≠ 0 → g.symbols[symbol i]? = some (new i) ∧ (new i).binding = s.binding
  defined : ∀ i s, f.symbols[i]? = some s → s.binding ≠ 0 → (s.sect = 0 ↔ (new i).sect = 0)
  shndx : ∀ i s, (i,s) ∈ called f k → ((visit i).sym.st_shndx.val = 0 ↔ s.sect = 0)
  row : ∀ i s, (i,s) ∈ called f k → s.sect ≠ 0 → row (visit i) = LinkObjects.fromSymbol idx (symbol i) (new i)
  /-- Both linkers dropped the same groups. -/
  gone : ∀ i s, (i,s) ∈ called f k → s.sect ≠ 0 → (visit i).gone = lost.contains (LinkObjects.fromSymbol idx (symbol i) (new i)).sectionId

theorem SameFile.rows {f g : FileInfo} {symbol new idx k lost} {row : Visit σ → Defn} {visit : Nat → Visit σ}
    (h : SameFile f g symbol new idx k lost row visit) :
    (named idx g k).filter (fun d => !lost.contains d.sectionId) =
      ((((called f k).map fun x => visit x.1).filter fun o => o.live).map row) := by
  have split : (f.symbols.toList.indexed.filter fun x => Defines x.2 && LinkObjects.key x.2.name == k) =
      (called f k).filter fun x => x.2.sect != 0 := by
    rw [called,List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    simp only [Defines]
    cases (x.2.binding != 0) <;> cases (x.2.sect != 0) <;> simp
  rw [moved_rows h.keeps h.moved h.defined,split,List.filter_map,List.filter_filter,List.filter_map,List.map_map]
  have same : (called f k).filter (fun x => ((fun d : Defn => !lost.contains d.sectionId) ∘
      fun x : Nat × Relr.Elf.Objects.Symbol => LinkObjects.fromSymbol idx (symbol x.1) (new x.1)) x && x.2.sect != 0) =
        (called f k).filter ((fun o => o.live) ∘ fun x => visit x.1) := by
    refine List.filter_congr fun x m => ?_
    have sect := h.shndx x.1 x.2 m
    simp only [Function.comp,Visit.live]
    by_cases empty : x.2.sect = 0
    · simp [empty,sect.mpr empty]
    · have : (visit x.1).sym.st_shndx.val ≠ 0 := fun e => empty (sect.mp e)
      simp only [h.gone x.1 x.2 m empty,bne_iff_ne.mpr this,bne_iff_ne.mpr empty,Bool.and_true,Bool.true_and]
  rw [same]
  refine List.map_congr_left fun x m => ?_
  obtain ⟨m,live⟩ := List.mem_filter.mp m
  simp only [Function.comp,Visit.live,Bool.and_eq_true,bne_iff_ne] at live
  exact (h.row x.1 x.2 m fun e => live.1 ((h.shndx x.1 x.2 m).mpr e)).symm

#print axioms SameFile.rows

/-! ## All files of a link -/

open Relr.Elf.Objects (readInfoAs)

/-- What the reference reads for a name in one of its files. -/
def reads (files : List ByteArray) (k : Nat) (lost : List Nat) (n : Nat) : List Defn :=
  match files[n]? with
  | none => []
  | some b => match readInfoAs 8 1 b with
    | .error _ => []
    | .ok g => (named n g k).filter fun d => !lost.contains d.sectionId

/-- The symbols of a name that Bald visits in one file. -/
def visited (inputs : Inputs (σ := σ)) (on : Contents) (nm a : Nat) : List (Visit σ) :=
  ((spots a (on.span a).1 (on.span a).2).filter fun p => nameAt on p == nm).filterMap (bald_resolve_walk.row inputs on)

theorem by_file (inputs : Inputs (σ := σ)) (on : Contents) (nm n : Nat) :
    symbolsOf inputs on (places on n) nm = (List.range n).flatMap (visited inputs on nm) := by
  rw [symbolsOf,places,List.filter_flatMap,List.filterMap_flatMap]; rfl

private theorem by_slot {α : Type} {slots : List Nat} (once : slots.Nodup) (F : Nat → List α) :
    (List.range slots.length).flatMap F = slots.flatMap fun n => if n ∈ slots then F (slots.idxOf n) else [] := by
  conv => rhs; rw [show slots = (List.range slots.length).map (fun a => slots.getD a 0) from by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp [List.getD_eq_getElem?_getD,h]]
  rw [List.flatMap_map]
  refine List.flatMap_congr fun a m => ?_
  have lt := List.mem_range.mp m
  have at_ : slots.getD a 0 = slots[a] := by simp [List.getD_eq_getElem?_getD,lt]
  have back : (List.range slots.length).map (fun a => slots.getD a 0) = slots := by
    refine List.ext_getElem (by simp) fun i h h' => ?_
    simp [List.getD_eq_getElem?_getD,h']
  rw [back,at_,ite_eq_left (List.getElem_mem lt),once.idxOf_getElem]

/-- Bald and the reference read the same files, `slots[a]` being the number that the reference gives to file `a`. For each
symbol of the name that Bald visits, `symbol` and `new` say what became of it in the reference. -/
structure SameName (inputs : Inputs (σ := σ)) (on : Contents) (nm : Nat) (held : List ByteArray) (k : Nat) (lost : List Nat)
    (slots : List Nat) (note : Option Nat) (row : Visit σ → Defn) : Prop where
  length : slots.length = inputs.files.val.length
  once : (slots ++ note.toList).Nodup
  file : ∀ (a : Nat) n, slots[a]? = some n → ∃ b f g symbol new visit, held[n]? = some b ∧ readInfoAs 8 1 b = .ok g ∧
    SameFile f g symbol new n k lost row visit ∧ visited inputs on nm a = (called f k).map fun x => visit x.1
  /-- The object with the note for a build ID has no global symbols. -/
  note : ∀ n, note = some n → reads held k lost n = []
  common : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm, (row o).common.isSome = (o.sym.st_shndx.val == 0xfff2)
  size : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm, (row o).size = o.sym.st_size.val
  value : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm, (row o).value = o.sym.st_value.val
  binding : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm, (row o).binding = o.sym.st_info.val / 16

/-- The symbols that Bald visits in the file with this number. -/
def visitedAt (inputs : Inputs (σ := σ)) (on : Contents) (nm : Nat) (slots : List Nat) (n : Nat) : List (Visit σ) :=
  if n ∈ slots then visited inputs on nm (slots.idxOf n) else []

/-- The definitions of the reference without those in more sections, which only Bald leaves out. -/
def rest (i : LinkResolve.Input) (more : List Nat) : List Defn := (unmasked i).filter fun d => !more.contains d.sectionId

private theorem apart (xs : List Defn) (a b : List Nat) : (xs.filter fun d => !(a ++ b).contains d.sectionId) =
    (xs.filter fun d => !a.contains d.sectionId).filter fun d => !b.contains d.sectionId := by
  rw [List.filter_filter]
  refine List.filter_congr fun d _ => ?_
  simp only [List.contains_eq_mem,List.mem_append,Bool.decide_or,Bool.not_or]
  exact Bool.and_comm _ _

open LinkObjects in
/-- Both linkers have the same definitions of a name, unless the command defines it itself. Bald can leave out more sections. -/
theorem SameName.lists {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List Part} {xs}
    (static : LinkReference.Targets.Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) {k : Nat} (public_ : external k = true)
    (free : ∀ a ∈ opt.definitions, key a.name.bytes ≠ k) {inputs : Inputs (σ := σ)} {on : Contents} {nm : Nat} {slots : List Nat} {note : Option Nat}
    {row : Visit σ → Defn} {more : List Nat} (h : SameName inputs on nm (reg ++ arc) k (LinkResolve.discarded i ++ more) slots note row)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔ n ∈ slots ∨ note = some n)
    (single : ((LinkResolve.select i).map LinkResolve.Object.fileSlot).Nodup) :
    ∃ files : List Nat, (LinkResolve.select i).map LinkResolve.Object.fileSlot = none :: files.map some ∧
      ∀ turn : Visit σ → Nat, (files.flatMap (visitedAt inputs on nm slots)).Pairwise (fun a b => turn a < turn b) →
        Lists turn row (symbolsOf inputs on (places on inputs.files.val.length) nm) (rest i more) k := by
  obtain ⟨files,order,good,all⟩ := LinkReference.Targets.name_rows static ok public_
  have order' : (LinkResolve.select i).map LinkResolve.Object.fileSlot = none :: (files.map Prod.fst).map some := by
    rw [order,List.map_map]; rfl
  refine ⟨files.map Prod.fst,order',fun turn turns => ?_⟩
  have nodup : (files.map Prod.fst).Nodup := by
    rw [order',List.nodup_cons] at single
    exact List.Nodup.of_map _ single.2
  have members : ∀ n, n ∈ files.map Prod.fst ↔ n ∈ slots ++ note.toList := by
    intro n
    have := selected n
    rw [order',List.mem_cons] at this
    simp only [reduceCtorEq,false_or,List.mem_map,Option.some.injEq,exists_eq_right] at this
    rw [List.mem_append,Option.mem_toList]
    simpa using this
  have perm : (files.map Prod.fst).Perm (slots ++ note.toList) := (List.perm_ext_iff_of_nodup nodup h.once).mpr members
  refine FileByFile.lists (slots := slots) (files := files.map Prod.fst) (visits := visitedAt inputs on nm slots)
    (defs := reads (reg ++ arc) k (LinkResolve.discarded i ++ more)) ⟨?_,?_,⟨_,perm,?_⟩,nodup,?_,h.common,h.size,h.value,fun o m => by rw [Defn.weak,h.binding o m]⟩ turns
  · rw [by_file,← h.length,by_slot (List.nodup_append.mp h.once).1]; rfl
  · have parts : (rest i more).filter (fun d => d.key == k) =
        ((unmasked i).filter fun d => d.key == k).filter fun d => !more.contains d.sectionId := by
      rw [rest,List.filter_filter,List.filter_filter]
      exact List.filter_congr fun d _ => Bool.and_comm _ _
    rw [parts,all,List.filter_append,← apart,List.filter_eq_nil_iff.mpr,List.nil_append,List.filter_flatMap,List.flatMap_map]
    · refine List.flatMap_congr fun x m => ?_
      obtain ⟨at_,read⟩ := good x m
      simp only [reads,at_,read]
    · intro d m
      obtain ⟨m,named⟩ := List.mem_filter.mp m
      obtain ⟨a,here,rfl⟩ := List.mem_map.mp m
      have : (Assignment.defn a).key = key a.name.bytes := rfl
      simp [this,free a here] at named
  · intro n m
    have : n ∉ slots := fun m' => (List.nodup_append.mp h.once).2.2 n m' n m rfl
    simp [visitedAt,this]
  · intro n m
    rcases List.mem_append.mp ((members n).mp m) with m | m
    · have lt := List.idxOf_lt_length_iff.mpr m
      have at_ : slots[slots.idxOf n]? = some n := by rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
      obtain ⟨b,f,g,symbol,new,visit,held,read,same_,seen⟩ := h.file _ _ at_
      simp only [reads,held,read,visitedAt,m,ite_true]
      rw [same_.rows,seen]
    · have no : n ∉ slots := fun m' => (List.nodup_append.mp h.once).2.2 n m' n m rfl
      rw [h.note n (Option.mem_toList.mp m)]
      simp [visitedAt,no]

#print axioms SameName.lists

open LinkObjects in
/-- The reference has every definition of the name that Bald visits. -/
theorem SameName.has {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List Part} {xs}
    (static : LinkReference.Targets.Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) {k : Nat} (public_ : external k = true)
    {inputs : Inputs (σ := σ)} {on : Contents} {nm : Nat} {slots : List Nat} {note : Option Nat}
    {row : Visit σ → Defn} {more : List Nat} (h : SameName inputs on nm (reg ++ arc) k (LinkResolve.discarded i ++ more) slots note row)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔ n ∈ slots ∨ note = some n) {o : Visit σ}
    (mem : o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm) (live : o.live = true) : row o ∈ rest i more ∧ (row o).key = k := by
  obtain ⟨files,order,good,all⟩ := LinkReference.Targets.name_rows static ok public_
  rw [by_file,List.mem_flatMap] at mem
  obtain ⟨a,small,mem⟩ := mem
  have lt : a < slots.length := h.length ▸ List.mem_range.mp small
  obtain ⟨b,f,g,symbol,new,visit,held,read,same_,seen⟩ := h.file a _ (List.getElem?_eq_getElem lt)
  have there : row o ∈ (named slots[a] g k).filter fun d => !(LinkResolve.discarded i ++ more).contains d.sectionId := by
    rw [same_.rows,← seen]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,live⟩)
  have here := (selected slots[a]).mpr (.inl (List.getElem_mem lt))
  rw [order] at here
  simp only [List.mem_map,List.mem_cons,reduceCtorEq,false_or] at here
  obtain ⟨x,mx,slot⟩ := here
  have same_slot : x.1 = slots[a] := by simpa using slot
  rw [← same_slot] at held there
  obtain ⟨at_,read'⟩ := good x mx
  obtain rfl := Option.some.inj (at_.symm.trans held)
  obtain rfl := Except.ok.inj (read'.symm.trans read)
  rw [apart] at there
  obtain ⟨there,left⟩ := List.mem_filter.mp there
  have : row o ∈ (unmasked i).filter fun d => d.key == k := by
    rw [all]
    refine List.mem_append_right _ ?_
    obtain ⟨m,kept⟩ := List.mem_filter.mp there
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x,mx,m⟩,kept⟩
  obtain ⟨m,key⟩ := List.mem_filter.mp this
  exact ⟨List.mem_filter.mpr ⟨m,left⟩,by simpa using key⟩

#print axioms SameName.has

/-! ## The winner of a name -/

private abbrev fileOf (o : Visit σ) : Nat := (show Std.U32 from o.source.file).val
private abbrev numberOf (o : Visit σ) : Nat := (show Std.U32 from o.source.sym).val

/-- The order of loading, as a number for each symbol. -/
def turnOf (files slots : List Nat) (o : Visit σ) : Nat := files.idxOf (slots.getD (fileOf o) 0) * 2^32 + numberOf o

/-- An origin is never earlier than itself. -/
private theorem not_before (x : bald_input_origin.Origin) {b} (ran : bald_input_origin.Origin.loaded_before x x = ok b) : b = false := by
  unfold bald_input_origin.Origin.loaded_before at ran
  have split {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) : ∃ y, m = ok y ∧ f y = ok out := by
    cases m <;> simp_all
  obtain ⟨n,first,ran⟩ := split ran
  split at ran
  · obtain ⟨m,second,ran⟩ := split ran
    obtain rfl : n = m := by simpa using first.symm.trans second
    split at ran <;> simpa using ran.symm
  · simpa using ran.symm

/-- Where Bald's ranks are needed, they follow the order of loading. -/
def Follows (inputs : Inputs (σ := σ)) (on : Contents) (nm : Nat) (files slots : List Nat) : Prop :=
  (∀ f ∈ inputs.files.val, ∃ b, bald_input_origin.Origin.loaded_before f.origin f.origin = ok b) ∧
  ∀ (a b : Nat) x y, a < b → inputs.files.val[a]? = some x → inputs.files.val[b]? = some y →
    (∃ p ∈ visited inputs on nm a, ∃ o ∈ visited inputs on nm b, Rivals inputs.policy.allow_multiple_def p o) → bald_input_origin.Origin.loaded_before y.origin x.origin =
      ok (decide (files.idxOf (slots.getD b 0) < files.idxOf (slots.getD a 0)))

private theorem from_file {inputs : Inputs (σ := σ)} {on : Contents} {nm a : Nat} (few : inputs.files.val.length ≤ 2^32) {o}
    (m : o ∈ visited inputs on nm a) : fileOf o = a ∧ inputs.files.val[a]? = some o.file := by
  obtain ⟨p,m,made⟩ := List.mem_filterMap.mp m
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
  simp only [bald_resolve_walk.row,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
  obtain ⟨f,at_,x,_,made⟩ := made
  cases made
  have : a < 2^32 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 few
  exact ⟨by change (BitVec.ofNat 32 a).toNat = a; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt this],at_⟩

/-- The walk takes the files in order, and the symbols of each file in order. -/
private theorem walked {inputs : Inputs (σ := σ)} {on : Contents} {nm : Nat}
    (rising : ∀ a, (visited inputs on nm a).Pairwise fun p o => numberOf p < numberOf o) (n : Nat) :
    (symbolsOf inputs on (places on n) nm).Pairwise fun p o =>
      ∃ a b, a ≤ b ∧ p ∈ visited inputs on nm a ∧ o ∈ visited inputs on nm b ∧ (a = b → numberOf p < numberOf o) := by
  rw [by_file]
  refine List.pairwise_flatMap.mpr ⟨fun a _ => ?_,?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (rising a)
    exact fun p o lt => ⟨a,a,Nat.le_refl _,p,o,fun _ => lt⟩
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro a b lt p mp o mo
    exact ⟨a,b,Nat.le_of_lt lt,mp,mo,fun e => absurd e (Nat.ne_of_lt lt)⟩

private theorem below {a b x y : Nat} (lt : a < b) (hx : x < 2^32) : a * 2^32 + x < b * 2^32 + y := by omega

open LinkObjects in
/-- After the walk over a shard, the global of a name has the definition that the reference picks, unless the reference has two
strong ones. Then Bald reports the name. -/
theorem SameName.exact {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List Part} {xs}
    (static : LinkReference.Targets.Static mode) (ok_ : decodeWith reg arc opt mode = .ok (i,ps,xs)) {k : Nat} (public_ : external k = true)
    (free : ∀ a ∈ opt.definitions, key a.name.bytes ≠ k) {inputs : Inputs (σ := σ)} {on : Contents} {nm : Nat} {slots : List Nat} {note : Option Nat}
    {row : Visit σ → Defn} {more : List Nat} (h : SameName inputs on nm (reg ++ arc) k (LinkResolve.discarded i ++ more) slots note row)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔ n ∈ slots ∨ note = some n)
    (single : ((LinkResolve.select i).map LinkResolve.Object.fileSlot).Nodup) (few : inputs.files.val.length ≤ 2^32)
    (rising : ∀ a, (visited inputs on nm a).Pairwise fun p o => numberOf p < numberOf o)
    (follows : ∀ files : List Nat, (LinkResolve.select i).map LinkResolve.Object.fileSlot = none :: files.map some → Follows inputs on nm files slots)
    (powers : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm, o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k) :
    ∃ turn, Named inputs (symbolsOf inputs on (places on inputs.files.val.length) nm) (rest i more) turn row k := by
  obtain ⟨files,order,lists⟩ := h.lists static ok_ public_ free selected single
  have once : files.Nodup := by
    rw [order,List.nodup_cons] at single; exact List.Nodup.of_map _ single.2
  have small (o : Visit σ) : numberOf o < 2^32 := by have := (show Std.U32 from o.source.sym).hBounds; scalar_tac
  have slot {n o} (m : o ∈ visitedAt inputs on nm slots n) : slots.getD (fileOf o) 0 = n ∧ o ∈ visited inputs on nm (slots.idxOf n) := by
    unfold visitedAt at m
    split at m
    · rename_i here
      refine ⟨?_,m⟩
      rw [(from_file few m).1,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr here)]
      simp
    · cases m
  refine ⟨turnOf files slots,lists _ ?_,?_,powers⟩
  · refine List.pairwise_flatMap.mpr ⟨fun n _ => ?_,?_⟩
    · have : (visitedAt inputs on nm slots n).Pairwise fun p o => numberOf p < numberOf o := by
        unfold visitedAt; split
        · exact rising _
        · exact .nil
      refine List.Pairwise.imp_of_mem ?_ this
      intro p o mp mo lt
      simp only [turnOf,(slot mp).1,(slot mo).1]; omega
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb lt p mp o mo
      simp only [turnOf,(slot mp).1,(slot mo).1]
      rw [once.idxOf_getElem,once.idxOf_getElem]
      exact below lt (small p)
  · intro before o after split p mp rivals
    have walk := walked rising inputs.files.val.length
    rw [split,List.pairwise_append] at walk
    obtain ⟨a,b,le,pa,ob,same⟩ := walk.2.2 p mp o List.mem_cons_self
    obtain ⟨fp,atp⟩ := from_file few pa
    obtain ⟨fo,ato⟩ := from_file few ob
    obtain ⟨self,ranks⟩ := follows files order
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · rw [ranks a b _ _ lt atp ato ⟨p,pa,o,ob,rivals⟩]
      congr 1
      simp only [turnOf,fp,fo,decide_eq_decide]
      have ne : files.idxOf (slots.getD b 0) ≠ files.idxOf (slots.getD a 0) := by
        have la : a < slots.length := h.length ▸ (List.getElem?_eq_some_iff.mp atp).1
        have lb : b < slots.length := h.length ▸ (List.getElem?_eq_some_iff.mp ato).1
        have inside {c} (lc : c < slots.length) : slots.getD c 0 ∈ files := by
          have := (selected (slots.getD c 0)).mpr (.inl (by simp [List.getD_eq_getElem?_getD,lc]))
          rw [order] at this; simpa using this
        intro e
        have e := (List.idxOf_inj (inside lb)).mp e
        simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem la,List.getElem?_eq_getElem lb,Option.getD_some] at e
        have := ((List.nodup_append.mp h.once).1.getElem_inj_iff).mp e
        omega
      have := small p; have := small o
      omega
    · have one : o.file = p.file := Option.some.inj (ato.symm.trans atp)
      obtain ⟨v,ran⟩ := self _ (List.mem_of_getElem? atp)
      have no := not_before _ ran
      have := same rfl
      rw [one,ran,no]
      congr 1
      simp only [turnOf,fp,fo,Bool.false_eq,decide_eq_false_iff_not]
      omega

#print axioms SameName.exact
end bald_resolve_walk
