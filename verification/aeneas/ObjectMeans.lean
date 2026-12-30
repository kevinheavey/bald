import BaldStages
import SystemLinkReaderFields
import LinkReferenceSystemReader

/-! Bald's record of an object file says what the claim about a whole link reads in the same file. `Means` speaks of
`SystemLink.ObjectFile`, while the parser's proofs compare Bald with `Relr.Elf.Objects.FileInfo`. Here the two meet, so that a
proof about a later stage can go from Bald's headers, symbols, rows and groups to the sections of the claim directly.
Nothing here depends on the kind of the output. -/
open Aeneas Aeneas.Std
namespace BaldStage
open bald_output_apply_types LinkReference LinkReference.Equivalence
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo readInfoAs sectionNames)
open CoreLink (letters ofLetters)
open SystemLink.Reader (active Header Row)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {σ : Type} [Foreign σ]

/-- Header `i` of Bald describes the section `c` of the claim. -/
structure SameContribution (u : Parsed σ) (i : Nat) (h : bald_elf_abi.Shdr) (c : SystemLink.Contribution) : Prop where
  index : c.index = i
  spelling : c.name = ofLetters (text u.file.shstrtab h.sh_name.val)
  kind : c.kind = h.sh_type.val
  size : c.size = h.sh_size.val
  align : c.align = max 1 h.sh_addralign.val
  stride : c.stride = h.sh_entsize.val
  link : c.link = h.sh_link.val
  /-- The program has it in memory. A linker leaves out what has SHF_EXCLUDE. -/
  loaded : c.alloc = (h.sh_flags.val &&& 2 != 0 && h.sh_flags.val &&& 0x80000000 == 0)
  flags : c.alloc = true → c.flags = h.sh_flags.val
  data : c.alloc = true → h.sh_type.val ≠ 8 →
    c.data = (bytesOf u.file.data).extract h.sh_offset.val (h.sh_offset.val + h.sh_size.val)
  /-- In the order of the tables. Rows of type NONE say nothing. -/
  relocs : c.alloc = true → c.relocs.toList = active ((u.rows i).map record)

/-- Symbol `i` of Bald describes the symbol `y` of the claim. -/
structure SameInput (u : Parsed σ) (i : Nat) (x : bald_elf_abi.Sym) (y : SystemLink.InputSymbol) : Prop where
  spelling : y.name = ofLetters (text u.file.strtab x.st_name.val)
  binding : y.binding = x.st_info.val / 16
  kind : y.kind = x.st_info.val % 16
  visibility : y.visibility = x.st_other.val % 4
  other : y.other = x.st_other.val / 4 * 4
  location : ∃ n k, n.val = i ∧ u.file.sym_shndx n = .ok k ∧ y.location = Short.placed (index x k.val)
  value : y.value = x.st_value.val
  size : y.size = x.st_size.val
  /-- Bald knows by the number alone whether a symbol is local. -/
  locals : y.binding = 0 ↔ i < u.file.first_global.val

/-- The sections with SHF_LINK_ORDER, each with the one that it describes. -/
def describers (hs : List bald_elf_abi.Shdr) : List (Nat × Nat) :=
  hs.zipIdx.filterMap fun (h,i) => if h.sh_flags.val &&& 0x80 != 0 then some (i,h.sh_link.val) else none

/-- A COMDAT group of Bald is this one of the claim, with the sections that describe its members. -/
structure SameComdat (look : Lookup) (u : Parsed σ) (g : bald_input_types.ComdatGroup) (c : SystemLink.Comdat) : Prop where
  hash : g.confirm.val = look.hash (letters c.signature)
  length : g.sig_len.val = (letters c.signature).length
  shard : g.shard.val = look.route (letters c.signature)
  members : c.members = SystemLink.follow (describers u.file.sections.val) (g.members.val.map fun m => (show Aeneas.Std.U32 from m).val)

/-- Bald and the claim read the same object. -/
structure SameObject (look : Lookup) (u : Parsed σ) (o : SystemLink.ObjectFile) : Prop where
  bytes : bytesOf u.file.data = o.bytes
  sections : u.file.sections.val.length = o.sections.size ∧
    ∀ (i : Nat) h c, u.file.sections.val[i]? = some h → o.sections[i]? = some c → SameContribution u i h c
  symbols : u.file.symbols.val.length = o.symbols.size ∧
    ∀ (i : Nat) x y, i ≠ 0 → u.file.symbols.val[i]? = some x → o.symbols[i]? = some y → SameInput u i x y
  /-- Symbol 0 is nothing, whatever its row says. -/
  null : ∀ y, o.symbols[0]? = some y → y.location = .undefined
  comdats : List.Forall₂ (SameComdat look u) (u.file.comdat_groups.val.filter (·.comdat)) o.comdats

private theorem at_pair {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {i : Nat} {x y}
    (a : xs[i]? = some x) (b : ys[i]? = some y) : R x y := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp b
  exact h.get hi hj

private theorem describers_same {hs : List bald_elf_abi.Shdr} {ss : List Relr.Elf.Objects.Section} (h : List.Forall₂ SameSection hs ss) :
    describers hs = SystemLink.linkedSections ss := by
  suffices all : ∀ k, (hs.zipIdx k).filterMap (fun (h,i) => if h.sh_flags.val &&& 0x80 != 0 then some (i,h.sh_link.val) else none) =
      (ss.zipIdx k).filterMap fun (s,i) => if s.flags &&& 0x80 != 0 then some (i,s.link) else none from all 0
  induction h with
  | nil => intro _; rfl
  | cons one _ ih => intro k; simp only [List.zipIdx_cons,List.filterMap_cons,one.flags,one.link,ih]

/-- Two filters that agree on each pair keep the pairs together. -/
private theorem kept_pairs {α β : Type} {R S : α → β → Prop} {p : α → Bool} {q : β → Bool} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (same : ∀ x y, R x y → p x = q y) (step : ∀ x y, y ∈ ys → R x y → S x y) : List.Forall₂ S (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact .nil
  | cons one _ ih =>
    have rest := ih fun x y mem => step x y (List.mem_cons_of_mem _ mem)
    rw [List.filter_cons,List.filter_cons,same _ _ one]
    split
    · exact .cons (step _ _ List.mem_cons_self one) rest
    · exact rest

private theorem loaded_flags {n : Nat} (h : (n &&& 2 != 0 && n &&& 0x80000000 == 0) = true) : n &&& 2 ≠ 0 := by
  simpa using (Bool.and_eq_true_iff.mp h).1

/-- **What the parser's proofs establish is what the claim reads.** -/
theorem object_means {look : Lookup} {u : Parsed σ} {path : String} {b : ByteArray} {o : SystemLink.ObjectFile} {f : FileInfo}
    (reads : Reads u b f) (tabled : Indexed look u b f) (good : ¬Malformed b f)
    (read : SystemLink.ObjectFile.read path b = .ok o) (x86 : o.machine = .x86) : SameObject look u o := by
  have kept := SystemLink.Reader.retained read x86 reads.read
  obtain ⟨raw,decode,same⟩ : ∃ raw, SystemLink.ObjectFile.decode b = .ok raw ∧ o = {raw with path,bytes := b} := by
    have ok := SystemLink.label_ok read
    cases h : SystemLink.ObjectFile.decode b with
    | error => rw [h] at ok; cases ok
    | ok raw => rw [h] at ok; exact ⟨raw,rfl,(Except.ok.inj ok).symm⟩
  obtain ⟨f',names,info,named,strings,heads,rows⟩ := SystemLink.Reader.decode_fields decode (by rw [same] at x86; exact x86)
  obtain rfl : f = f' := (SystemLink.Reader.sharedInfo reads.read info).1
  have heads : ∀ (n : Nat) c, o.sections[n]? = some c → ∃ s, f.sections[n]? = some s ∧ Header b names s c := by rw [same]; exact heads
  have rows : ∀ (n : Nat) z, f.symbols[n]? = some z → ∃ y, o.symbols[n]? = some y ∧ Row n z y := by rw [same]; exact rows
  have count := kept.reads.sections.1
  have small := kept.decoded.tables
  have placed : ∀ i (s : Relr.Elf.Objects.Section), f.sections[i]? = some s → s.index = i := by
    intro i s at_
    rw [small.sections,Array.getElem?_map,Option.map_eq_some_iff] at at_
    obtain ⟨j,at_,rfl⟩ := at_
    obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
    simp [Short.row,Relr.Elf.Format.readSection]
  -- An object without a table of symbols has none that could be in the wrong order.
  have ordered : ∀ (i : Nat) z, f.symbols[i]? = some z → LinkObjects.orderedBindings f = true := by
    intro i z at_
    refine Classical.byContradiction fun no => good (.mixed ?_ (Bool.eq_false_iff.mpr no))
    rcases small.symbols with ⟨none_,_⟩ | ⟨st,_,lone,_,table,_⟩
    · rw [none_] at at_; simp at at_
    · have mem : st ∈ f.sections.filter (·.kind == 2) := by rw [lone]; simp
      rw [Array.mem_filter] at mem
      have two : st.kind = 2 := by simpa using mem.2
      rcases small.extents st mem.1 with ⟨_,zero⟩ | ⟨nz,_⟩
      · omega
      · rw [table]; exact nz
  refine ⟨reads.bytes.trans kept.reads.bytes.symm,⟨?_,fun i h c hh hc => ?_⟩,⟨reads.symbols.1.trans kept.reads.symbols.symm,fun i x y ne hx hy => ?_⟩,fun y hy => ?_,?_⟩
  · rw [reads.sections.length_eq,count,Array.length_toList]
  · obtain ⟨s,hs,head⟩ := heads i c hc
    obtain ⟨s',hs',input⟩ := kept.reads.sections.2 i c hc
    cases Option.some.inj (hs.symm.trans hs')
    have one := at_pair reads.sections hh (by rw [Array.getElem?_toList]; exact hs)
    have place : s.index = i := placed i s hs
    obtain ⟨n,read_,spelled⟩ := head.name
    rw [place] at read_
    obtain ⟨align,title⟩ := reads.headers i h hh
    have align_ : c.align = max 1 h.sh_addralign.val := by
      rw [head.align,place]
      refine congrArg (max 1) (align _ rfl ?_).symm
      obtain ⟨k,power⟩ := head.power
      rw [head.align,place] at power
      by_cases zero : number b (number b 40 8 + 64*i + 48) 8 = 0
      · exact .inl zero
      · exact .inr ⟨k,by omega⟩
    have live := fun yes : c.alloc = true => loaded_flags (head.loaded.symm.trans yes)
    refine ⟨input.index.trans place,?_,input.kind.trans one.kind.symm,input.size.trans one.size.symm,align_,
      head.stride.trans one.stride.symm,head.link.trans one.link.symm,by rw [head.loaded,one.flags],fun yes => (head.flags yes).trans one.flags.symm,
      fun yes solid => ?_,fun yes => ?_⟩
    · rw [spelled,title names named strings n read_]
    · rw [reads.bytes,input.data yes (one.kind ▸ solid),one.start,one.size]
    · rw [x86] at input
      obtain ⟨xs,listed,eq⟩ := SystemLink.Reader.rows_listed good (input.readRows (.inl yes))
      rw [eq,← reads.relocations s (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hs)) (live yes) (head.stored.resolve_right (live yes)) xs listed,place]
  · have lt : i < f.symbols.size := kept.reads.symbols ▸ (Array.getElem?_eq_some_iff.mp hy).1
    have hz := Array.getElem?_eq_getElem lt
    obtain ⟨y',hy',row⟩ := rows i _ hz
    cases Option.some.inj (hy.symm.trans hy')
    generalize f.symbols[i] = z at *
    have one := reads.symbols.2 i x z hx hz
    refine ⟨by rw [row.name,one.spelling],by rw [row.binding,one.info]; rfl,by rw [row.kind,one.info]; rfl,by rw [row.visibility,one.other],
      by rw [row.other,one.other],?_,by rw [row.value,one.value],by rw [row.size,one.size],?_⟩
    · obtain ⟨n,k,at_,found,eq⟩ := one.sect
      refine ⟨n,k,at_,found,?_⟩
      rw [row.location,ite_eq_right ne,eq]
      split
      · rename_i big; rw [big]; rfl
      · rfl
    · rw [row.binding]; exact reads.globals (ordered i z hz) i z hz
  · have lt : 0 < f.symbols.size := kept.reads.symbols ▸ (Array.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y',hy',row⟩ := rows 0 _ (Array.getElem?_eq_getElem lt)
    cases Option.some.inj (hy.symm.trans hy')
    exact row.location
  · rw [kept.decoded.comdats]
    -- Each group section has a word, so both lists are parts of the same one.
    have listed : (f.sections.toList.filter fun s => s.kind == 17 && Short.num b s.start 4 == 1) =
        (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)).filter fun s => number b s.start 4 % 2 == 1 := by
      rw [List.filter_filter]
      refine List.filter_congr fun s mem => ?_
      by_cases kind : s.kind = 17
      · obtain ⟨_,le,_,long⟩ := kept.decoded.groups s (Array.mem_toList_iff.mp mem) kind
        have : Short.num b s.start 4 = 0 ∨ Short.num b s.start 4 = 1 := by omega
        rcases this with e | e <;> (rw [Short.num_eq,e,kind,decide_eq_true long]; rfl)
      · rw [show (s.kind == 17) = false from beq_eq_false_iff_ne.mpr kind,Bool.false_and,Bool.false_and,Bool.and_false]
    rw [listed,List.forall₂_map_right_iff]
    refine kept_pairs tabled.groups (fun g s same => same.comdat) fun g s mem same => ?_
    rw [List.mem_filter,Bool.and_eq_true] at mem
    have inside := Array.mem_toList_iff.mp mem.1
    have kind : s.kind = 17 := by simpa using mem.2.1
    obtain ⟨lt,_,named_,_⟩ := kept.decoded.groups s inside kind
    have hz : f.symbols[s.info]? = some (f.symbols[s.info]'(kept.reads.symbols ▸ lt)) := Array.getElem?_eq_getElem _
    generalize f.symbols[s.info]'(kept.reads.symbols ▸ lt) = z at hz
    obtain ⟨y,hy,row⟩ := rows _ z hz
    have get : o.symbols[s.info]! = y := by rw [getElem!_def,hy]
    obtain ⟨n,grouped,sig⟩ := SystemLink.Reader.signature_signs reads.read named strings heads hz (get ▸ row) named_
    obtain ⟨hash,length,shard⟩ := same.signature (ordered _ z hz) z n hz grouped
    refine ⟨by rw [sig]; exact hash,by rw [sig]; exact length,by rw [sig]; exact shard,?_⟩
    rw [describers_same reads.sections,same.members]
    refine congrArg _ (List.map_congr_left fun j _ => ?_)
    rw [Short.num_eq,Nat.mul_comm 4 j]

/-- **Bald's record of a file that a command selects is the one that the claim reads.** `Selected` says what of the file is as in
its bytes: the sections, and all but the bindings of the symbols. What Bald is asked for is what stage 79 delivers. -/
theorem selected_means {look : Lookup} {u : Parsed σ} {disk : CoreLink.Files} {args : List String} {p : SystemLink.Meaning.Selection}
    {file : SystemLink.ObjectFile} (asks : AsksSystem disk args p) (required : ¬Excused p) (chosen : file ∈ p.link.source.files)
    (present : file.bytes.size ≠ 0)
    (stage : ∀ f, readInfoAs 8 1 file.bytes = .ok f → Reads u file.bytes f ∧ Indexed look u file.bytes f) :
    ∃ raw f, Selected file raw f ∧ SameObject look u raw := by
  obtain ⟨_,_,raw,f,sel⟩ := selected_read asks required chosen present
  obtain ⟨reads,tabled⟩ := stage f sel.old
  exact ⟨raw,f,sel,object_means reads tabled sel.good sel.read sel.machine⟩

#print axioms object_means
#print axioms selected_means
end BaldStage
