import LinkReferenceOrigin
import LinkReferenceTables

/-! What the reference guarantees about the fields of the parts that it keeps,
for ordinary links and for those with a runtime. -/
namespace LinkObjects
open LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

/-- Only an ordinary name can go without a definition. The reference refuses
an undefined name that a linker could define itself. -/
def Weakly (a : Site) : Prop := a.weakUndef = true →
  ∃ n, a.key = some (key n) ∧ LinkReserved.ordinary n = true ∧ ∀ c ∈ n, c < 256

/-- The symbol table spells names with bytes. -/
def Spelled (f : FileInfo) : Prop := ∀ (i : Nat) (sym : Symbol), f.symbols[i]? = some sym → ∀ c ∈ sym.name, c < 256

private theorem spelled {b f} (ok : readInfoAs 8 1 b = .ok f) : Spelled f := by
  intro i sym row
  obtain ⟨_,_,_,_,_,_,_,_,small⟩ := (tables ok).symbol row
  exact small

private theorem weakly_key {mode idx f i k} {sym : Symbol} (small : ∀ c ∈ sym.name, c < 256) (ok : rowKey mode idx f i sym = .ok k)
    (weak : weakZero sym = true) :
    ∃ n, some k = some (key n) ∧ LinkReserved.ordinary n = true ∧ ∀ c ∈ n, c < 256 := by
  simp only [weakZero,Bool.and_eq_true,beq_iff_eq] at weak
  unfold rowKey at ok
  simp only [weak.1.1,Nat.reduceBEq,Bool.false_and,Bool.false_eq_true,ite_false] at ok
  obtain ⟨_,_,rest⟩ := bind_read ok
  simp only [pure,Except.pure,Except.ok.injEq] at rest
  exact ⟨sym.name,by rw [rest],weak.2,small⟩

/-- The fields of a part belong to it. If it has no relocations, there is one
for each of its bytes, in order. -/
structure Shaped (p : Part) : Prop where
  owners : ∀ a ∈ p.block.sites, a.owner = p.block.id
  weakly : ∀ a ∈ p.block.sites, Weakly a
  bytes : p.zeroFill = false → (∀ a ∈ p.block.sites, a.kind = .literal) → p.block.sites.map Site.offset = List.range p.size

/-- The part is this section of this file. If it has no relocations, its fields hold the
bytes of the section, in order. -/
structure Sourced (idx : Nat) (b : ByteArray) (p : Part) : Prop where
  source : ∃ f s, readInfoAs 8 1 b = .ok f ∧ s ∈ f.sections.toList ∧ p.block.id = s.index + LinkIndex.stride * idx ∧
    p.flags = s.flags ∧ p.stride = s.stride ∧ p.size = s.size ∧ p.zeroFill = (s.kind == 8) ∧ s.kind ≠ 0 ∧
    (p.zeroFill = false → (∀ a ∈ p.block.sites, a.kind = .literal) →
      p.block.sites.map Site.addend = (List.range s.size).map fun i => (literal b s 0 i).addend) ∧
    -- Without a table of relocations it only has such fields.
    (tablesFor f s = [] → ∀ a ∈ p.block.sites, a.kind = .literal ∧ a.key = none)
  /-- The reference links no other sections. -/
  loaded : p.flags &&& 2 ≠ 0
  /-- It has the alignment of the section, except for the tables of constructors. A script with SUBALIGN sets another one, and then `inputAlignment` has this. -/
  aligned : ∃ f s, readInfoAs 8 1 b = .ok f ∧ s ∈ f.sections.toList ∧ p.block.id = s.index + LinkIndex.stride * idx ∧
    (LinkArrays.isArray s.kind = false → LinkArrays.legacy p.name = none → p.inputAlignment.getD p.alignment = number b (number b 40 8 + 64*s.index + 48) 8)

private theorem kind_moves {code k} (ok : kindOf code = .ok k) : k ≠ .literal := by
  unfold kindOf at ok
  split at ok <;> first | (cases ok; simp) | (simp [throw,throwThe,MonadExceptOf.throw] at ok)

private theorem row_moves {idx b f s id p r} (small : Spelled f) (ok : readRow .reference idx b f s id p = .ok r) {a : Site} (left : r = .inl a) :
    a.owner = id ∧ a.kind ≠ .literal ∧ Weakly a := by
  unfold readRow at ok
  dsimp only at ok
  split at ok
  · rename_i sym found
    obtain ⟨kind,known,rest⟩ := bind_read ok
    obtain ⟨_,_,rest⟩ := bind_read rest
    split at rest
    · simp only [pure,Except.pure,Except.ok.injEq] at rest
      subst rest
      cases left
      exact ⟨rfl,kind_moves known,fun no => nomatch no⟩
    · obtain ⟨k,keyed,rest⟩ := bind_read rest
      simp only [pure,Except.pure,Except.ok.injEq] at rest
      subst rest
      unfold classify at left
      split at left
      · cases left
      · cases left
        exact ⟨rfl,kind_moves known,weakly_key (small _ _ found) keyed⟩
  · contradiction

private theorem runtime_moves {idx b f s id p r} (small : Spelled f) (ok : runtimeRow idx b f s id p = .ok r) {a : Site} (left : r = .inl a) :
    a.owner = id ∧ a.kind ≠ .literal ∧ Weakly a := by
  unfold runtimeRow at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,rest⟩ := bind_read ok
    split at rest
    · obtain ⟨_,_,rest⟩ := bind_read rest
      exact row_moves small rest left
    · obtain ⟨_,_,rest⟩ := bind_read rest
      obtain ⟨k,_,rest⟩ := bind_read rest
      obtain ⟨_,_,rest⟩ := bind_read rest
      simp only [pure,Except.pure,Except.ok.injEq] at rest
      subst rest
      cases left
      refine ⟨rfl,?_,fun no => nomatch no⟩
      dsimp only
      split <;> simp
  · contradiction

/-- The relocation types that a program of this kind can have. None goes through
the GOT, and none is TLS code that a linker rewrites. -/
def ordinaryCodes := [1,2,4,10,11,12,13,14,15,18,23,24,32,33]

private theorem kind_code {code k} (ok : kindOf code = .ok k) : code ∈ ordinaryCodes := by
  unfold kindOf at ok
  split at ok <;> first | (simp [ordinaryCodes]; done) | (simp [throw,throwThe,MonadExceptOf.throw] at ok)

private theorem row_code {idx b f s id p r} (ok : readRow .reference idx b f s id p = .ok r) : number b (p+8) 4 ∈ ordinaryCodes := by
  unfold readRow at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,known,_⟩ := bind_read ok
    exact kind_code known
  · contradiction

private theorem runtime_code {idx b f s id p r} (ok : runtimeRow idx b f s id p = .ok r) : number b (p+8) 4 ∈ ordinaryCodes := by
  unfold runtimeRow at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,rest⟩ := bind_read ok
    split at rest
    · obtain ⟨_,_,rest⟩ := bind_read rest
      exact row_code rest
    · rename_i h
      have : number b (p+8) 4 = 23 ∨ number b (p+8) 4 = 18 := by
        simp only [Bool.and_eq_true,bne_iff_ne] at h; omega
      rcases this with h | h <;> simp [h,ordinaryCodes]
  · contradiction

/-- Every relocation that writes to a section of such a program has one of these types. -/
theorem site_codes {mode idx b f s id r} (known : mode = .reference ∨ mode = .runtime) (full : s.kind ≠ 8)
    (ok : sitesOf mode idx b f s id = .ok r) :
    ∀ p ∈ activeRows b s (rowOffsets f s), number b (p+8) 4 ∈ ordinaryCodes := by
  unfold sitesOf readSites at ok
  split at ok
  · rename_i zero; exact absurd (by simpa using zero) full
  obtain ⟨_,_,rest⟩ := bind_read ok
  obtain ⟨rows,read,_⟩ := bind_read rest
  intro p mp
  rcases known with rfl | rfl
  · obtain ⟨r,_,row⟩ := read_all read p mp
    exact row_code row
  · obtain ⟨r,_,row⟩ := read_all read p mp
    exact runtime_code row

/-- A section without relocations only has plain bytes. -/
theorem sites_bare {mode idx b f s id r} (ok : sitesOf mode idx b f s id = .ok r) (alone : tablesFor f s = []) :
    ∀ a ∈ r.1, a.kind = .literal ∧ a.key = none := by
  have rows : rowOffsets f s = [] := by simp [rowOffsets,alone,offsetsOf]
  unfold sitesOf readSites at ok
  rw [rows] at ok
  split at ok
  · obtain ⟨_,_,rest⟩ := bind_read ok
    cases rest
    exact fun _ no => nomatch no
  obtain ⟨_,_,rest⟩ := bind_read ok
  have same : r = (completeSites b s id [] [],[]) := by
    cases mode <;>
    · simp only [activeRows,List.filter_nil,List.mapM_nil] at rest
      exact (Except.ok.inj rest).symm
  subst same
  intro a ma
  simp only [completeSites,List.nil_append,List.mem_map] at ma
  obtain ⟨_,_,rfl⟩ := ma
  exact ⟨rfl,rfl⟩

/-- How a section becomes a list of fields. -/
theorem sites_shape {mode idx b f s id sites} (small : Spelled f) (known : mode = .reference ∨ mode = .runtime)
    (ok : sitesOf mode idx b f s id = .ok (sites,[])) :
    (∀ a ∈ sites, a.owner = id ∧ Weakly a) ∧
      (s.kind ≠ 8 → (∀ a ∈ sites, a.kind = .literal) → sites.map Site.offset = List.range s.size ∧
        sites.map Site.addend = (List.range s.size).map fun i => (literal b s 0 i).addend) := by
  unfold sitesOf readSites at ok
  split at ok
  · rename_i zero
    obtain ⟨_,_,rest⟩ := bind_read ok
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at rest
    obtain ⟨rfl,_⟩ := rest
    exact ⟨by simp,fun no => absurd (by simpa using zero) no⟩
  obtain ⟨_,_,rest⟩ := bind_read ok
  obtain ⟨rows,read,rest⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at rest
  obtain ⟨rfl,none_⟩ := rest
  have moves : ∀ a ∈ rows.filterMap Sum.getLeft?, a.owner = id ∧ a.kind ≠ .literal ∧ Weakly a := by
    intro a ma
    obtain ⟨r,mr,left⟩ := List.mem_filterMap.mp ma
    have left : r = .inl a := by cases r <;> simp_all
    obtain ⟨p,_,row⟩ := (read_map read r).mp mr
    rcases known with rfl | rfl
    · exact row_moves small row left
    · exact runtime_moves small row left
  rw [none_]
  generalize rows.filterMap Sum.getLeft? = rs at moves
  constructor
  · intro a ma
    unfold completeSites at ma
    rcases List.mem_append.mp ma with ma | ma
    · exact ⟨(moves a ma).1,(moves a ma).2.2⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ma
      exact ⟨rfl,fun no => nomatch no⟩
  · intro _ plain
    have : rs = [] := by
      cases rs with
      | nil => rfl
      | cons a rs => exact absurd (plain a (by simp [completeSites])) (moves a (by simp)).2.1
    subst this
    simp [completeSites,literal,Function.comp_def]
    rw [List.filter_eq_self.mpr (by simp)]

theorem part_shape {mode idx b f md s p} (known : mode = .reference ∨ mode = .runtime)
    (whole : readInfoAs 8 1 b = .ok f) (here : s ∈ f.sections.toList)
    (ok : readPart idx b mode f md s = .ok (some (p,[]))) : Shaped p ∧ Sourced idx b p := by
  unfold readPart partFrom at ok
  split at ok
  · simp [pure,Except.pure] at ok
  rename_i taken
  have loaded : s.flags &&& 2 ≠ 0 := fun no => taken (by simp [no])
  obtain ⟨name,_,next⟩ := bind_read ok
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,fine,more⟩ := bind_read next
  have known_ : s.kind ≠ 0 := by
    intro zero
    have := checked fine
    simp [zero,LinkArrays.valid,LinkArrays.isArray,Cfi.x86Unwind] at this
  obtain ⟨⟨sites,sizes⟩,read,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨owners,bytes⟩ := sites_shape (spelled whole) known read
  exact ⟨⟨fun a ma => (owners a ma).1,fun a ma => (owners a ma).2,fun full plain => (bytes (by simpa using full) plain).1⟩,
    ⟨f,s,whole,here,rfl,rfl,rfl,rfl,rfl,known_,fun full plain => (bytes (by simpa using full) plain).2,sites_bare read⟩,loaded,
    ⟨f,s,whole,here,rfl,fun plain none_ => by
      have none_ : LinkArrays.legacy name = none := none_
      simp only [plain,none_,Option.isSome_none,Bool.and_false,Bool.or_false,Option.getD_none]
      rw [Nat.mul_comm 64]; rfl⟩⟩

theorem unit_shape {mode idx b u} (known : mode = .reference ∨ mode = .runtime) (ok : unitFile idx b mode = .ok u) :
    ∀ p ∈ u.parts, Shaped p ∧ Sourced idx b p := by
  obtain ⟨⟨unit,sizes⟩,read,rest⟩ := bind_read ok
  obtain ⟨_,only,h⟩ := bind_read rest
  change Except.ok (ε := String) unit = _ at h
  cases h
  obtain ⟨f,whole,rest⟩ := bind_read read
  obtain ⟨md,_,rest⟩ := bind_read rest
  obtain ⟨rows,mapped,h⟩ := bind_read rest
  have same : (mode == .picRuntime) = false := by rcases known with rfl | rfl <;> rfl
  simp only [same,Bool.false_eq_true,ite_false,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  have empty := checked only
  simp at empty
  intro p mem
  obtain ⟨⟨p,extra⟩,m,rfl⟩ := List.mem_map.mp mem
  have no : extra = [] := empty p extra (by simpa using m)
  subst extra
  obtain ⟨s,here,read⟩ := (read_map mapped _).mp (by simpa using m : some (p,[]) ∈ rows)
  exact part_shape known whole here read

/-- Every part that the reference reads is COMMON data or a section of an input. -/
theorem decode_source {reg arc opt mode i parts absolute} (known : mode = .reference ∨ mode = .runtime)
    (read : decodeWith reg arc opt mode = .ok (i,parts,absolute)) : ∀ p ∈ parts, Shaped p ∧
      ((p.zeroFill = true ∧ p.block.id % LinkIndex.stride = LinkIndex.inputCommon) ∨ ∃ idx b, (idx,b) ∈ (reg ++ arc).indexed ∧ Sourced idx b p) := by
  obtain ⟨units,loaded,more⟩ := bind_read read
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  have eq := assembled.2.1
  subst parts
  intro p inner
  rcases List.mem_append.mp inner with orig | common
  · obtain ⟨q,origin,rfl⟩ := List.mem_map.mp orig
    obtain ⟨u,um,present⟩ := List.mem_flatMap.mp origin
    obtain ⟨⟨idx,b⟩,file,parsed⟩ := (read_map mapped _).mp um
    obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
    have take : live idx = true := by
      cases h : live idx with
      | false => rw [empty h] at present; contradiction
      | true => rfl
    obtain ⟨shaped,sourced⟩ := unit_shape known (full take) q present
    refine ⟨⟨shaped.owners,shaped.weakly,shaped.bytes⟩,.inr ⟨idx,b,file,sourced.source,sourced.loaded,?_⟩⟩
    obtain ⟨f,s,one,two,three,al⟩ := sourced.aligned
    refine ⟨f,s,one,two,three,fun plain none_ => ?_⟩
    rw [← al plain none_]
    unfold Part.realign
    cases Part.subAlignment (opt.subRules (unitInput reg.length opt mode units)) q <;> rfl
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp common
    exact ⟨⟨by simp [commonPart],by simp [commonPart],fun no => by simp [commonPart] at no⟩,.inl ⟨rfl,(LinkIndex.split (by decide)).2⟩⟩

/-- Every part of a program is one that it selected, and has such fields. -/
theorem parse_source {reg arc gc opt mode j} (known : mode = .reference ∨ mode = .runtime)
    (ok : parseWith reg arc gc opt mode = .ok j) : ∀ p ∈ j.parts, belongs j.source p.block = true ∧ Shaped p ∧
      (p.zeroFill = true ∨ ∃ idx b, (idx,b) ∈ (reg ++ arc).indexed ∧ Sourced idx b p) := by
  obtain ⟨⟨i,parts,absolute⟩,read,rest⟩ := bind_read ok
  dsimp only [selectParts,LinkResolve.winners,keptBy] at rest
  split at rest <;> try contradiction
  obtain ⟨_,_,next⟩ := bind_read rest
  obtain ⟨_,_,extra⟩ := bind_read next
  obtain ⟨_,_,h⟩ := bind_read extra
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst j
  intro p m
  have inner := List.mem_filter.mp (List.mem_filter.mp m).1
  exact ⟨inner.2,(decode_source known read p inner.1).imp_right fun h => h.imp_left And.left⟩

theorem parse_shape {reg arc gc opt mode j} (known : mode = .reference ∨ mode = .runtime)
    (ok : parseWith reg arc gc opt mode = .ok j) : ∀ p ∈ j.parts, belongs j.source p.block = true ∧ Shaped p := fun p m =>
  let h := parse_source known ok p m
  ⟨h.1,h.2.1⟩

#print axioms decode_source
#print axioms parse_source
#print axioms parse_shape
end LinkObjects
