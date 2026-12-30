import MergeStageCut
import NumberedRows

/-! A merge input of Bald is a section of one of its files. The part of the Lean linker with its number is that section, with the same bytes, alignment and flags. -/
namespace BaldStage
open LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open Relr.Elf Relr.Elf.Objects

variable {σ : Type} [bald_output_apply_types.Foreign σ] {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {t : Target}

/-- The part has the alignment that Bald's file gives the section, unless a script sets another one. A table of constructors has that of an address. -/
theorem moved_alignment {idx : Nat} {place symbol : Nat → Nat} {p : Part} {b new : ByteArray} {f g : FileInfo} {s : Relr.Elf.Objects.Section} {wrap : List ByteArray}
    (moved : Edited.Moved wrap b new f g place symbol) (read : readInfoAs 8 1 new = .ok g) (from_ : Sourced idx new p) (here : s ∈ f.sections.toList)
    (last : Edited.lasting s = true) (id : p.block.id = place s.index + LinkIndex.stride * idx) (frame : Edited.unwinds b f s = false)
    (plain : LinkArrays.isArray s.kind = false) (known : LinkArrays.legacy p.name = none) (own : p.inputAlignment = none) : p.alignment = Edited.alignment b s := by
  obtain ⟨t,there,at_,keep⟩ := moved.kept s here last
  have mt : t ∈ g.sections.toList := by
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp there
    rw [← eq]; exact Array.getElem_mem_toList lt
  obtain ⟨g',u,read',mu,id',same⟩ := from_.aligned
  rw [read] at read'
  cases read'
  obtain rfl : t = u := Edited.read_single read mt mu (by rw [at_]; omega)
  have kind : t.kind = s.kind := by
    unfold Edited.keeps at keep
    simp only [Bool.and_eq_true,beq_iff_eq] at keep
    exact keep.1.1.1.1.2
  have := same (by rw [kind]; exact plain) known
  rw [own] at this
  exact this.trans (moved.aligned s here last frame t there)

/-- Section `sec` of Bald's file `k`, as the Lean linker reads it. -/
structure IsSection (raw : List ByteArray) (k sec : Nat) (f : FileInfo) (s : Relr.Elf.Objects.Section) : Prop where
  read : ∃ bytes, raw[k]? = some bytes ∧ readInfoAs 8 1 bytes = .ok f
  here : s ∈ f.sections.toList
  number : s.index = sec
  small : sec < 2^32
  /-- It is no table for the linker itself. -/
  lasting : Edited.lasting s = true

theorem slot_of (same : SameFiles x d raw m i) {k : Nat} {bytes : ByteArray} (at_ : raw[k]? = some bytes) : ∃ n, m.slots[k]? = some n ∧ m.slots.getD k 0 = n := by
  have lt : k < m.slots.length := same.length ▸ (List.getElem?_eq_some_iff.mp at_).1
  exact ⟨m.slots[k],List.getElem?_eq_getElem lt,by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]⟩

/-- Sections of Bald have numbers of their own in the reference. -/
theorem section_once (sees : Sees x d raw m t) {k k' sec sec' : Nat} {f f' s s'} (one : IsSection raw k sec f s) (two : IsSection raw k' sec' f' s')
    (eq : m.section k sec = m.section k' sec') : k = k' ∧ sec = sec' := by
  obtain ⟨_,_,_,decoded,same,_⟩ := sees.world
  obtain ⟨a,ha,ra⟩ := one.read
  obtain ⟨c,hc,rc⟩ := two.read
  obtain ⟨n,hn,sn⟩ := slot_of same ha
  obtain ⟨n',hn',sn'⟩ := slot_of same hc
  have small := same.small k sec one.small
  have small' := same.small k' sec' two.small
  have wide : (2:Nat)^32 < LinkIndex.stride := by unfold LinkIndex.stride; omega
  unfold Match.section at eq
  rw [sn,sn'] at eq
  have slots : n = n' := by
    have := congrArg (· / LinkIndex.stride) eq
    simpa [(LinkIndex.split (by omega : m.place k sec < _)).1,(LinkIndex.split (by omega : m.place k' sec' < _)).1] using this
  subst slots
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  have files : k = k' := by
    obtain ⟨l1,e1⟩ := List.getElem?_eq_some_iff.mp hn
    obtain ⟨l2,e2⟩ := List.getElem?_eq_some_iff.mp hn'
    exact (List.Nodup.getElem_inj_iff (List.nodup_append.mp same.distinct).1).mp (e1.trans e2.symm)
  subst files
  refine ⟨rfl,?_⟩
  cases ha.symm.trans hc
  cases ra.symm.trans rc
  obtain ⟨files,contents,readable⟩ := decoded.readable
  obtain ⟨new,there,_,moved⟩ := same.same files contents k a n ha hn
  obtain ⟨g,read'⟩ := readable _ _ there
  have := (moved f g ra read').own s' two.here two.lasting sec (by rw [two.number]; omega)
  rw [this,two.number]

/-- The part with the number of a section of Bald's file comes from the reference's copy of that file. -/
theorem part_source (sees : Sees x d raw m t) {k sec : Nat} {f s} (is : IsSection raw k sec f s) {p : Part} (mp : p ∈ t.job.parts ++ t.tls)
    (id : p.block.id = m.section k sec) : ∃ bytes new g, raw[k]? = some bytes ∧ readInfoAs 8 1 bytes = .ok f ∧ Edited.Moved x.finish.wrap bytes new f g (m.place k) (m.symbol k) ∧
      readInfoAs 8 1 new = .ok g ∧ Sourced (m.slots.getD k 0) new p := by
  obtain ⟨opt,i,ps,decoded,same,kept⟩ := sees.world
  obtain ⟨bytes,at_,read⟩ := is.read
  obtain ⟨n,hn,sn⟩ := slot_of same at_
  obtain ⟨files,contents,readable⟩ := decoded.readable
  obtain ⟨new,there,_,moved⟩ := same.same files contents k bytes n at_ hn
  obtain ⟨g,read'⟩ := readable _ _ there
  refine ⟨bytes,new,g,at_,read,moved f g read read',read',?_⟩
  have mem := (kept p mp).1
  obtain ⟨ms,_,members,decode⟩ := decoded.read
  obtain ⟨ms',members',rfl⟩ := contents
  cases members.symm.trans members'
  rcases (decode_source (reading_static d) decode p mem).2 with ⟨_,common⟩ | ⟨idx,c,mc,src⟩
  · have small := same.small k sec is.small
    unfold Match.section at id
    rw [id,(LinkIndex.split (by unfold LinkIndex.stride; omega)).2] at common
    unfold LinkIndex.inputCommon at common
    omega
  obtain ⟨g',u,readc,mu,idu,_⟩ := src.source
  have wide : (2:Nat)^32 < LinkIndex.stride := by unfold LinkIndex.stride; omega
  have small := same.small k sec is.small
  have low : u.index < LinkIndex.stride := by
    obtain ⟨j,at_u⟩ := List.mem_iff_getElem?.mp mu
    rw [Array.getElem?_toList] at at_u
    have := Edited.read_sections readc at_u
    have := (Array.getElem?_eq_some_iff.mp at_u).1
    have := (tables readc).2.1
    omega
  have slots : idx = n := by
    unfold Match.section at id
    rw [sn,idu] at id
    have := congrArg (· / LinkIndex.stride) id
    simpa [(LinkIndex.split low).1,(LinkIndex.split (by omega : m.place k sec < _)).1] using this
  subst slots
  have := List.mem_indexed_iff_getElem?.mp mc
  rw [there] at this
  cases this
  rw [sn]; exact src

/-- A section that Bald accepts for merging, as its parser and `is_mergeable` leave it. It need not be loaded: `.comment` and `.debug_str` merge, too. -/
structure Merges (u : Parsed σ) (sec : Nat) (h : bald_output_apply_types.bald_elf_abi.Shdr) (got : Aeneas.Std.Slice Aeneas.Std.U8) (f : FileInfo) (s : Relr.Elf.Objects.Section) : Prop where
  header : u.file.sections.val[sec]? = some h
  /-- The parser checks where each section lies. -/
  inside : h.sh_offset.val + h.sh_size.val ≤ u.file.data.val.length
  bytes : bald_output_apply_types.bald_input_types.stored u.file.data h = .ok got
  accepted : Accepted h.sh_flags.val h.sh_entsize.val (got.val.map (·.val))
  round : ∃ k, max h.sh_addralign.val 1 = 2^k
  /-- It has contents in the file, and is no group or table of constructors. -/
  type : h.sh_type.val ≠ 0 ∧ h.sh_type.val ≠ 8 ∧ h.sh_type.val ≠ 17 ∧ LinkArrays.isArray h.sh_type.val = false
  named : Edited.unwinds (bytesOf u.file.data) f s = false
  /-- No table of relocations is about it. -/
  alone : ∀ r ∈ f.sections.toList, r.relocations = true → r.info ≠ s.index

/-- **The part is Bald's section**, with the same bytes, size, flags and size of units, and the reference may divide it. -/
theorem part_known (sees : Sees x d raw m t) (reading : SameReading us raw) {k sec : Nat} {f s} (is : IsSection raw k sec f s) {u : Parsed σ} (at_ : us[k]? = some u) {h got}
    (merges : Merges u sec h got f s) {p : Part} (mp : p ∈ t.job.parts ++ t.tls) (id : p.block.id = m.section k sec) :
    Sharing.eligible p = true ∧ p.block.sites.map Site.addend = (got.val.map fun b => (b.val : Int)) ∧ got.val.length = p.size ∧ h.sh_flags.val = p.flags ∧ h.sh_entsize.val = p.stride ∧
      -- A name like .ctors asks for the alignment of an address, and a script may set another one.
      (LinkArrays.legacy p.name = none → p.inputAlignment = none → p.alignment = 0 ∨ (∃ k, p.alignment = 2^k) → h.sh_addralign.val = p.alignment) := by
  obtain ⟨bytes,new,g,hraw,read,moved,read',src⟩ := part_source sees is mp id
  have frame : p.block.unwind = false := by obtain ⟨_,_,_,_,_,kept⟩ := sees.world; exact (kept p mp).2
  have reads : Reads u bytes f := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hraw
    obtain ⟨lt',eq'⟩ := List.getElem?_eq_some_iff.mp at_
    have := List.forall₂_iff_get.mp reading
    have := this.2 k lt' lt
    simp only [List.get_eq_getElem,eq,eq'] at this
    exact this f read
  have data := reads.bytes
  subst data
  have here : f.sections[sec]? = some s := by
    obtain ⟨j,at_s⟩ := List.mem_iff_getElem?.mp is.here
    rw [Array.getElem?_toList] at at_s
    have := Edited.read_sections read at_s
    rw [is.number] at this
    rw [this]; exact at_s
  have same : SameSection h s := by
    have := List.forall₂_iff_get.mp reads.sections
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp merges.header
    obtain ⟨lt',eq'⟩ := Array.getElem?_eq_some_iff.mp here
    have := this.2 sec lt (by simpa using lt')
    simp only [List.get_eq_getElem,eq,Array.getElem_toList,eq'] at this
    exact this
  have id' : p.block.id = m.place k s.index + LinkIndex.stride * m.slots.getD k 0 := by rw [id,is.number]; rfl
  have type := merges.type
  rw [same.kind] at type
  have full : p.zeroFill = false := by
    obtain ⟨w,there,at_w,keep⟩ := moved.kept s is.here is.lasting
    have mw : w ∈ g.sections.toList := by
      obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp there
      rw [← eq]; exact Array.getElem_mem_toList lt
    obtain ⟨_,v,rv,mv,idv,_,_,_,zero,_⟩ := src.source
    cases read'.symm.trans rv
    obtain rfl : w = v := Edited.read_single read' mw mv (by rw [at_w]; omega)
    unfold Edited.keeps at keep
    simp only [Bool.and_eq_true,beq_iff_eq] at keep
    rw [zero,keep.1.1.1.1.2]
    simpa using type.2.1
  have bare := moved_bare moved read' src is.here is.lasting id' merges.alone
  obtain ⟨bytes_,size,flags,stride⟩ := moved_bytes moved read' src is.here is.lasting id' same merges.named type.2.2.1 merges.alone merges.inside full (fun a ma => (bare a ma).1) merges.bytes
  have accepted := merges.accepted
  have loaded := src.loaded
  rw [flags,stride] at accepted
  refine ⟨eligible_of_accepted accepted ?_ (by simpa using size) loaded full frame bare,bytes_,size,flags,stride,fun known own pow => ?_⟩
  · rw [bytes_,List.map_map]; rfl
  · have al := moved_alignment moved read' src is.here is.lasting id' merges.named type.2.2.2 known own
    rw [al] at pow ⊢
    refine (reads.headers sec h merges.header).1 _ ?_ pow
    unfold Edited.alignment
    rw [is.number]

#print axioms section_once
#print axioms part_source
#print axioms part_known
end BaldStage
