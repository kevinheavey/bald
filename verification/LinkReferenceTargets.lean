import LinkFinish
import LinkReferenceEquivalence
import LinkReferenceWinners
import LinkReferenceNames

/-! Every field of a program that the reference selects has a target in
that program. Reading the files and choosing the live sections already
checks this, so it holds in every layout and for the output of any linker. -/
namespace LinkReference.Targets
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192

/-- The two ways in which the reference reads the objects of a static link. -/
def Static (mode : ReadMode) : Prop := mode = .reference ∨ mode = .runtime

/-- A site belongs to its section. Only bytes without a relocation have no name. -/
structure Shaped (id size : Nat) (a : Site) : Prop where
  owner : a.owner = id
  inside : a.offset + a.kind.form.width ≤ size
  plain : a.key = none → a.weakUndef = false
  named : a.key ≠ none → a.kind ≠ .literal

private theorem kind_named {c k} (ok : kindOf c = .ok k) : k ≠ .literal := by
  unfold kindOf at ok
  split at ok <;> first | (cases ok; decide) | cases ok

private theorem moved {b : ByteArray} {f : FileInfo} {s : Section} {p : Nat} {k : LinkLayout.Kind}
    (code : kindOf (number b (p+8) 4) = .ok k) (fits : number b p 8 + k.form.width ≤ s.size) :
    LinkLegacy.destination b f s p + k.form.width ≤ s.size := by
  unfold LinkLegacy.destination
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1] at code
    cases code
    simp only [LinkLayout.Kind.form,LinkLayout.Form.width] at fits ⊢
    omega
  · exact fits

private theorem row_reference {idx b f s id p r} (ok : readRow .reference idx b f s id p = .ok r) :
    ∃ a, r = .inl a ∧ Shaped id s.size a := by
  unfold readRow at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨kind,code,ok⟩ := bind_read ok
  obtain ⟨_,fits,ok⟩ := bind_read ok
  have fits := of_decide_eq_true (checked fits)
  split at ok
  · cases ok
    exact ⟨_,rfl,rfl,fits,fun _ => rfl,fun h => absurd rfl h⟩
  · obtain ⟨k,_,ok⟩ := bind_read ok
    simp only [show (ReadMode.reference == .certificate) = false from rfl,
      show (ReadMode.reference == .reference) = true from rfl,classify,Bool.false_and,Bool.false_eq_true,
      ite_false,ite_true,pure,Except.pure,Except.ok.injEq] at ok
    subst ok
    exact ⟨_,rfl,rfl,moved code fits,fun h => (nomatch h),fun _ => kind_named code⟩

private theorem row_runtime {idx b f s id p r} (ok : runtimeRow idx b f s id p = .ok r) :
    ∃ a, r = .inl a ∧ Shaped id s.size a := by
  unfold runtimeRow at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    exact row_reference ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    obtain ⟨k,_,ok⟩ := bind_read ok
    obtain ⟨_,fits,ok⟩ := bind_read ok
    cases ok
    refine ⟨_,rfl,rfl,of_decide_eq_true (checked fits),fun h => (nomatch h),fun _ => ?_⟩
    dsimp only
    split <;> decide

theorem sites_shaped {mode idx b f s id tables ps sites sizes} (static : Static mode)
    (ok : readSites mode idx b f s id tables ps = .ok (sites,sizes)) :
    ∀ a ∈ sites, s.kind ≠ 8 ∧ Shaped id s.size a := by
  unfold readSites at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
    simp
  rename_i stored
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨rows,read,ok⟩ := bind_read ok
  cases ok
  intro a mem
  refine ⟨by simpa using stored,?_⟩
  unfold completeSites at mem
  rcases List.mem_append.mp mem with row | lit
  · obtain ⟨r,here,left⟩ := List.mem_filterMap.mp row
    obtain ⟨p,_,made⟩ := (read_map read r).mp here
    have : ∃ a, r = .inl a ∧ Shaped id s.size a := by
      rcases static with rfl | rfl
      · exact row_reference made
      · exact row_runtime made
    obtain ⟨c,rfl,shape⟩ := this
    cases left
    exact shape
  · obtain ⟨i,inside,rfl⟩ := List.mem_map.mp lit
    have := List.mem_range.mp (List.mem_filter.mp inside).1
    exact ⟨rfl,Nat.succ_le_of_lt this,fun _ => rfl,fun h => absurd rfl h⟩

/-- What reading one file says about a part of it. -/
structure Made (idx : Nat) (o : Object) (p : Part) : Prop where
  object : p.block.object = o
  id : ∃ n, 0 < n ∧ n < 2^32 ∧ p.block.id = n + LinkIndex.stride * idx
  sites : ∀ a ∈ p.block.sites, p.zeroFill = false ∧ Shaped p.block.id p.size a

private theorem part_made {mode idx b f md s p extra} (static : Static mode) (file : readInfoAs 8 1 b = .ok f)
    (here : s ∈ f.sections.toList) (ok : readPart idx b mode f md s = .ok (some (p,extra))) :
    Made idx md.object p ∧ p.block.id = s.index + LinkIndex.stride * idx := by
  unfold readPart partFrom at ok
  split at ok
  · cases ok
  obtain ⟨name,_,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
  obtain ⟨_,types,ok⟩ := bind_read ok
  obtain ⟨⟨sites,sizes⟩,read,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  have kind : s.kind ≠ 0 := by
    intro zero
    have types := checked types
    simp only [zero,LinkArrays.valid,LinkArrays.isArray,Cfi.x86Unwind,Bool.and_eq_true] at types
    simp at types
  have low : s.index < 2^32 := by
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp here
    rw [Array.getElem?_toList] at at_
    have table := tables file
    have row := (table.2.2.1 _ _ at_).2.1
    have := (Array.getElem?_eq_some_iff.mp at_).choose
    have := table.2.1
    omega
  exact ⟨⟨rfl,⟨s.index,(input_extent file here kind).1,low,rfl⟩,
    fun a mem => let ⟨k,h⟩ := sites_shaped static read a mem; ⟨by simpa using k,h⟩⟩,rfl⟩

private theorem unit_made {mode idx b u} (static : Static mode) (ok : unitFile idx b mode = .ok u) :
    (∀ p ∈ u.parts, Made idx u.object p) ∧ (u.parts.map (·.block.id)).Nodup := by
  obtain ⟨⟨unit,sizes⟩,read,rest⟩ := bind_read ok
  obtain ⟨_,_,h⟩ := bind_read rest
  cases h
  obtain ⟨f,file,rest⟩ := bind_read read
  obtain ⟨md,_,rest⟩ := bind_read rest
  obtain ⟨rows,mapped,h⟩ := bind_read rest
  have plain : (mode == .picRuntime) = false := by rcases static with rfl | rfl <;> rfl
  simp only [plain,Bool.false_eq_true,ite_false,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  constructor
  · intro p mem
    obtain ⟨⟨p,extra⟩,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,here,made⟩ := (read_map mapped _).mp (by simpa using m : some (p,extra) ∈ rows)
    exact (part_made static file here made).1
  · have index : (f.sections.toList.map (·.index)).Nodup := by
      rw [List.Nodup,List.pairwise_map,List.pairwise_iff_getElem]
      intro i j hi hj lt eq
      have row (k : Nat) (h : k < f.sections.toList.length) : f.sections.toList[k].index = k :=
        ((tables file).2.2.1 k _ (by rw [← Array.getElem?_toList]; exact List.getElem?_eq_getElem h)).2.1
      rw [row i hi,row j hj] at eq
      omega
    have walk : ∀ (ss : List Section) (rows : List (Option (Part × List SizeSite))),
        ss.mapM (readPart idx b mode f md) = .ok rows → (∀ s ∈ ss, s ∈ f.sections.toList) →
        List.Sublist (((rows.filterMap id).map Prod.fst).map fun p => p.block.id)
          (ss.map fun s => s.index + LinkIndex.stride * idx) := by
      intro ss
      induction ss with
      | nil => intro rows ok _; cases ok; simp
      | cons s ss ih =>
        intro rows ok sub
        rw [List.mapM_cons] at ok
        obtain ⟨r,one,ok⟩ := bind_read ok
        obtain ⟨rs,more,ok⟩ := bind_read ok
        cases ok
        have tail := ih rs more fun x h => sub x (List.mem_cons_of_mem _ h)
        cases r with
        | none => simpa using tail.cons _
        | some r =>
          obtain ⟨p,extra⟩ := r
          have := (part_made static file (sub s List.mem_cons_self) one).2
          simpa [this] using tail
    refine (walk _ _ mapped fun _ h => h).nodup ?_
    rw [List.Nodup,List.pairwise_map] at index ⊢
    exact index.imp fun ne eq => ne (by omega)

/-- The numbers of sections: each part has its own, zero stands for the
linker's assignments and absolute symbols have numbers of their own. -/
def Own (id : Nat) : Prop := id ≠ 0 ∧ id % LinkIndex.stride ≠ inputAbs

theorem Made.own {idx o p} (m : Made idx o p) : Own p.block.id := by
  obtain ⟨n,pos,low,id⟩ := m.id
  unfold Own
  rw [id]
  unfold LinkIndex.stride inputAbs
  omega

theorem constant_id {idx f} : ∀ a ∈ constants idx f, a.defn.sectionId % LinkIndex.stride = inputAbs := by
  intro a mem
  obtain ⟨⟨i,s⟩,_,made⟩ := List.mem_filterMap.mp mem
  dsimp only at made
  split at made
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    cases made
    simp only [fromSymbol,h.1]
    unfold LinkIndex.stride inputAbs
    omega
  · cases made

/-- A definition of a file, with the symbol behind it. -/
def Stands (idx : Nat) (row : Nat × Objects.Symbol) (d : Defn) : Prop :=
  row.2.sect ≠ 0 ∧ d = fromSymbol idx row.1 row.2 ∧ (isCommon row.2.sect = true → row.2.binding ≠ 0)

private theorem declared {mode idx f row d r} (small : f.sections.size < 0x100000000)
    (ok : readDeclaration idx mode f row = .ok (some d,r)) : Stands idx row d := by
  obtain ⟨i,s⟩ := row
  unfold Stands
  dsimp only
  have real {sec} (h : f.sections[s.sect]? = some sec) : ¬isCommon s.sect = true := by
    have := (Array.getElem?_eq_some_iff.mp h).choose
    exact LinkIndex.physical (by omega)
  unfold readDeclaration at ok
  dsimp only at ok
  split at ok
  · split at ok
    · rename_i h
      split at ok
      · cases ok
      obtain ⟨_,_,ok⟩ := bind_read ok
      cases ok
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      exact ⟨by rw [h.2]; decide,rfl,fun c => absurd (h.2 ▸ c) (by decide)⟩
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true,bne_iff_ne] at h
      split at ok
      · rename_i row
        split at ok
        · obtain ⟨_,_,ok⟩ := bind_read ok
          cases ok
          exact ⟨h.2,rfl,fun c => absurd c (real row)⟩
        · cases ok
      · cases ok
    · cases ok
  rename_i bound
  simp only [beq_iff_eq] at bound
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · cases ok
  rename_i h
  simp only [beq_iff_eq] at h
  refine ⟨h,?_,fun _ => bound⟩
  split at ok
  · cases ok; rfl
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok; rfl
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok; rfl

private theorem indexed {idx f row d r} (small : f.sections.size < 0x100000000)
    (ok : indexDeclaration idx f row = .ok (some d,r)) : Stands idx row d := by
  obtain ⟨i,s⟩ := row
  unfold indexDeclaration at ok
  dsimp only at ok
  split at ok
  · exact declared small ok
  rename_i kind
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
  rename_i h
  simp only [beq_iff_eq] at h
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  exact ⟨h,rfl,fun c => absurd (by simp only [ordinaryKind,c,Bool.or_true,Bool.true_or]) kind⟩

private theorem runtimed {idx f row d r} (small : f.sections.size < 0x100000000)
    (ok : runtimeDeclaration idx f row = .ok (some d,r)) : Stands idx row d := by
  obtain ⟨i,s⟩ := row
  unfold runtimeDeclaration at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    exact declared small ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
  rename_i h
  simp only [beq_iff_eq] at h
  obtain ⟨_,bounds,ok⟩ := bind_read ok
  cases ok
  refine ⟨h,rfl,fun c => ?_⟩
  have bounds := checked bounds
  cases row : f.sections[s.sect]? with
  | none => simp [row] at bounds
  | some sec =>
    have := (Array.getElem?_eq_some_iff.mp row).choose
    exact absurd c (LinkIndex.physical (show s.sect < 2^32 by omega))

/-- An undefined global symbol. -/
def Wanted (s : Objects.Symbol) (r : Ref) : Prop := s.binding ≠ 0 ∧ s.sect = 0 ∧ r.key = key s.name

private theorem wants {mode idx f row d r} (ok : readDeclaration idx mode f row = .ok (d,some r)) : Wanted row.2 r := by
  obtain ⟨i,s⟩ := row
  unfold readDeclaration at ok
  dsimp only at ok
  split at ok
  · repeat' first
      | (cases ok; done)
      | split at ok
      | (obtain ⟨_,_,ok⟩ := bind_read ok)
  rename_i bound
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨by simpa using bound,by simpa using h,rfl⟩
  repeat' first
    | (cases ok; done)
    | split at ok
    | (obtain ⟨_,_,ok⟩ := bind_read ok)

private theorem index_wants {idx f row d r} (ok : indexDeclaration idx f row = .ok (d,some r)) : Wanted row.2 r := by
  obtain ⟨i,s⟩ := row
  unfold indexDeclaration at ok
  dsimp only at ok
  split at ok
  · exact wants ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · rename_i h
    obtain ⟨_,bound,ok⟩ := bind_read ok
    have bound := checked bound
    simp only [Bool.and_eq_true,bne_iff_ne] at bound
    cases ok
    exact ⟨bound.1,by simpa using h,rfl⟩
  repeat' first
    | (cases ok; done)
    | split at ok
    | (obtain ⟨_,_,ok⟩ := bind_read ok)

private theorem runtime_wants {idx f row d r} (ok : runtimeDeclaration idx f row = .ok (d,some r)) : Wanted row.2 r := by
  obtain ⟨i,s⟩ := row
  unfold runtimeDeclaration at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    exact wants ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · rename_i h
    obtain ⟨_,bound,ok⟩ := bind_read ok
    have bound := checked bound
    simp only [Bool.and_eq_true,bne_iff_ne] at bound
    cases ok
    exact ⟨bound.1,by simpa using h,rfl⟩
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok

/-- A definition from a file has storage in it, and storage that the linker
allocates belongs to a name. -/
structure Proper (d : Defn) : Prop where
  placed : d.sectionId ≠ 0
  common : ∀ n ∈ d.common, d.key = key n ∧ ∀ x ∈ n, x < 256

theorem catalogued {mode idx b f md} (static : Static mode) (file : readInfoAs 8 1 b = .ok f)
    (ok : catalogue idx b mode f = .ok md) :
    (∀ d ∈ md.object.defs, Proper d) ∧ md.object.fileSlot = some idx := by
  have table := tables file
  unfold catalogue declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨rows,read,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  refine ⟨?_,rfl⟩
  intro d mem
  obtain ⟨⟨x,r⟩,here,some_⟩ := List.mem_filterMap.mp mem
  cases some_
  obtain ⟨⟨i,s⟩,at_,made⟩ := (read_map read _).mp here
  have stands : Stands idx (i,s) d := by
    rcases static with rfl | rfl
    · exact indexed table.2.1 made
    · dsimp only at made
      split at made
      · exact runtimed table.2.1 made
      · exact indexed table.2.1 made
  obtain ⟨sect,rfl,global⟩ := stands
  refine ⟨by simp only [fromSymbol]; dsimp only at sect; omega,?_⟩
  intro n common
  simp only [fromSymbol] at common
  split at common
  case isFalse => cases common
  rename_i c
  cases common
  refine ⟨by simp [fromSymbol,show ¬s.binding = 0 from global c],?_⟩
  have row := List.mk_mem_indexed_iff_getElem?.mp at_
  rw [Array.getElem?_toList] at row
  obtain ⟨_,_,_,_,_,_,_,_,short⟩ := table.symbol row
  exact short

/-- A definition of a file comes from one of its symbols. -/
private theorem defined_by {mode idx b f md} (static : Static mode) (file : readInfoAs 8 1 b = .ok f)
    (ok : catalogue idx b mode f = .ok md) :
    ∀ d ∈ md.object.defs, ∃ i s, f.symbols[i]? = some s ∧ Stands idx (i,s) d := by
  have table := tables file
  unfold catalogue declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨rows,read,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  intro d mem
  obtain ⟨⟨x,r⟩,here,some_⟩ := List.mem_filterMap.mp mem
  cases some_
  obtain ⟨⟨i,s⟩,at_,made⟩ := (read_map read _).mp here
  have stands : Stands idx (i,s) d := by
    rcases static with rfl | rfl
    · exact indexed table.2.1 made
    · dsimp only at made
      split at made
      · exact runtimed table.2.1 made
      · exact indexed table.2.1 made
  have row := List.mk_mem_indexed_iff_getElem?.mp at_
  rw [Array.getElem?_toList] at row
  exact ⟨i,s,row,stands⟩

private theorem split {mode live pool os} (trace : Trace mode live pool os) :
    ∃ rest, os = live ++ rest ∧ ∀ o ∈ rest, o ∈ pool := by
  induction trace with
  | stop => exact ⟨[],by simp⟩
  | @step live pool o result pull _ ih =>
    obtain ⟨xs,eq,pool⟩ := ih
    refine ⟨o::xs,by simp [eq],?_⟩
    intro a h
    rcases List.mem_cons.mp h with rfl | tail
    · exact pull.member
    · exact List.mem_of_mem_erase ((remainder_perm ..).mem_iff.mp (pool a tail))

/-- The files of the command come first, then the selected members of archives. -/
theorem select_split (i : Input) : ∃ rest, select i = i.regular ++ rest ∧ ∀ o ∈ rest, o ∈ i.archive :=
  split ((select_exact i _).mp rfl)

private theorem select_subset {i : Input} {o : Object} (h : o ∈ select i) : o ∈ i.regular ++ i.archive := by
  obtain ⟨xs,eq,pool⟩ := select_split i
  rw [eq] at h
  exact List.mem_append.mpr ((List.mem_append.mp h).imp_right (pool o))

private theorem distinct {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- What reading all files says about the parts, before any choice between them. -/
structure Read (opt : LinkOptions) (i : Input) (ps : List Part) (xs : List Absolute) : Prop where
  ids : (ps.map (·.block.id)).Nodup
  parts : ∀ p ∈ ps, Own p.block.id ∧ ∀ a ∈ p.block.sites, p.zeroFill = false ∧ Shaped p.block.id p.size a
  absolute : ∀ x ∈ xs, x.defn.sectionId % LinkIndex.stride = inputAbs
  assigned : ∀ k d, oracle i k = some d → d.sectionId = 0 → opt.definitions ≠ []

private theorem allocated_ids {ds : List Defn} (proper : ∀ d ∈ ds, ∀ n ∈ d.common, d.key = key n ∧ ∀ x ∈ n, x < 256) :
    ((allocations ds).map (·.key)).Nodup := by
  unfold allocations
  dsimp only
  rw [List.map_map]
  have once := distinct (ds.filterMap fun d => d.common.map (d.key,·))
  refine List.pairwise_map.mpr ((once.filter _).imp_of_mem ?_)
  intro x y hx hy ne same
  apply ne
  have name {x : Nat × List Nat} (h : x ∈ (ds.filterMap fun d => d.common.map (d.key,·)).eraseDups) :
      x.1 = key x.2 ∧ ∀ c ∈ x.2, c < 256 := by
    obtain ⟨d,here,made⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp h)
    obtain ⟨n,common,rfl⟩ := Option.map_eq_some_iff.mp made
    exact proper d here n common
  obtain ⟨a,small⟩ := name (List.mem_filter.mp hx).1
  obtain ⟨b,small'⟩ := name (List.mem_filter.mp hy).1
  have same : x.1 = y.1 := same
  exact Prod.ext same (key_unique small small' (a.symm.trans (same.trans b)))

theorem read {reg arc opt mode i ps xs} (static : Static mode)
    (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) : Read opt i ps xs := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,rfl,rfl⟩ := assembled
  have each {u} (h : u ∈ units) : ∃ idx f, u.absolute = constants idx f ∧ (∀ d ∈ u.object.defs, Proper d) ∧
      (∀ p ∈ u.parts, Made idx u.object p) := by
    obtain ⟨⟨idx,b⟩,_,parsed⟩ := (read_map mapped _).mp h
    obtain ⟨f,md,file,info,obj,abs,full,empty⟩ := input_facts parsed
    refine ⟨idx,f,abs,obj ▸ (catalogued static file info).1,?_⟩
    cases active : live idx with
    | true => exact (unit_made static (full active)).1
    | false => simp [empty active]
  have extra : opt.extra mode = [opt.command] := by rcases static with rfl | rfl <;> rfl
  have origin {o d} (chosen : o ∈ select i) (mem : d ∈ o.defs) : Proper d ∨ (d.common = none ∧ opt.definitions ≠ []) := by
    have pool : o ∈ i.regular ++ i.archive := by
      have := select_subset chosen
      exact this
    rw [← input] at pool
    simp only [unitInput,extra,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at pool
    rcases pool with rfl | h | h
    · obtain ⟨a,here,rfl⟩ := List.mem_map.mp mem
      exact .inr ⟨rfl,List.ne_nil_of_mem here⟩
    all_goals
      have : o ∈ units.map UnitFile.object := by first | exact List.mem_of_mem_take h | exact List.mem_of_mem_drop h
      obtain ⟨u,here,rfl⟩ := List.mem_map.mp this
      obtain ⟨_,_,_,defs,_⟩ := each here
      exact .inl (defs d mem)
  have loose {d} (mem : d ∈ unmasked i) : Proper d ∨ (d.common = none ∧ opt.definitions ≠ []) := by
    obtain ⟨o,chosen,here⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    exact origin chosen here
  have storage : ((allocations (unmasked i)).map (·.key)).Nodup := allocated_ids fun d mem n common => by
    rcases loose mem with proper | ⟨none,_⟩
    · exact proper.common n common
    · rw [none] at common; cases common
  constructor
  · rw [input,List.map_append]
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · have same : ((units.flatMap UnitFile.parts).map (Part.realign (opt.subRules i))).map (·.block.id) =
          units.flatMap fun u => u.parts.map (·.block.id) := by
        rw [List.map_map,List.map_flatMap]
        rfl
      rw [same]
      refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
      · intro u h
        obtain ⟨⟨idx,b⟩,_,parsed⟩ := (read_map mapped _).mp h
        obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
        cases active : live idx with
        | true => exact (unit_made static (full active)).2
        | false => simp [empty active]
      · rw [List.pairwise_iff_getElem]
        intro n m hn hm lt x left y right same
        subst same
        obtain ⟨len,slot⟩ := read_slots mapped
        have from_ (k : Nat) (h : k < units.length) (mem : x ∈ units[k].parts.map (·.block.id)) :
            x / LinkIndex.stride = k := by
          have h' : k < (reg ++ arc).indexed.length := len ▸ h
          obtain ⟨u,at_,parsed⟩ := slot k _ (List.getElem?_eq_getElem h')
          rw [List.getElem?_eq_getElem h] at at_
          cases at_
          rw [List.getElem_indexed] at parsed
          obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
          obtain ⟨p,here,rfl⟩ := List.mem_map.mp mem
          cases active : live k with
          | false => rw [empty active] at here; cases here
          | true =>
            obtain ⟨s,_,low,id⟩ := ((unit_made static (full active)).1 p here).id
            rw [id]
            unfold LinkIndex.stride
            omega
        have := from_ n hn left
        have := from_ m hm right
        omega
    · rw [List.map_map]
      refine List.pairwise_map.mpr ((List.pairwise_map.mp storage).imp ?_)
      intro x y ne same
      apply ne
      simp only [Function.comp_apply,commonPart,Common.defn] at same
      unfold LinkIndex.stride at same
      omega
    · intro x left y right same
      subst same
      obtain ⟨_,moved,rfl⟩ := List.mem_map.mp left
      obtain ⟨p,here,rfl⟩ := List.mem_map.mp moved
      obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp here
      obtain ⟨_,_,_,_,made⟩ := each unit
      obtain ⟨s,_,low,id⟩ := (made p here).id
      obtain ⟨q,here,eq⟩ := List.mem_map.mp right
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp here
      simp only [commonPart,Common.defn] at eq
      change _ = p.block.id at eq
      rw [id] at eq
      unfold LinkIndex.stride inputCommon at eq
      omega
  · intro p mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨p,here,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp here
      obtain ⟨_,_,_,_,made⟩ := each unit
      exact ⟨(made p here).own,(made p here).sites⟩
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      refine ⟨?_,fun a h => nomatch h⟩
      simp only [Own,commonPart,Common.defn]
      unfold LinkIndex.stride inputCommon inputAbs
      omega
  · intro x mem
    obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    obtain ⟨idx,f,abs,_⟩ := each unit
    rw [abs] at here
    exact constant_id x here
  · intro k d win zero
    have mem : d ∈ candidates i k := by
      unfold oracle at win
      rcases Option.or_eq_some_iff.mp win with h | ⟨_,h⟩
      · exact (List.mem_filter.mp (List.mem_of_mem_head? h)).1
      · exact List.mem_of_mem_head? h
    rcases List.mem_append.mp (List.mem_filter.mp mem).1 with h | h
    · rcases loose (List.mem_filter.mp h).1 with proper | ⟨_,some_⟩
      · exact absurd zero proper.placed
      · exact some_
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      simp only [Common.defn,inputCommon] at zero
      omega

private theorem symbol_count {mode idx b f md} (static : Static mode) (ok : catalogue idx b mode f = .ok md) : f.symbols.size ≤ 2^32 := by
  have : ∃ read, declarationTable idx b mode f read = .ok md := by rcases static with rfl | rfl <;> exact ⟨_,ok⟩
  obtain ⟨read,ok⟩ := this
  unfold declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,count,_⟩ := bind_read ok
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (checked count)).1

/-- Each definition is one of the command, or a symbol of a file. -/
private theorem stems {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    {d} (mem : d ∈ (select i).flatMap Object.defs) : (∃ a ∈ opt.definitions, d = a.defn) ∨
      ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (n : Nat) (s : Objects.Symbol), (reg ++ arc)[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ f.symbols[n]? = some s ∧ f.symbols.size ≤ 2^32 ∧
        Stands idx (n,s) d ∧ ∀ x ∈ d.common, d.key = key x ∧ ∀ c ∈ x, c < 256 := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,rfl,rfl⟩ := assembled
  have extra : opt.extra mode = [opt.command] := by rcases static with rfl | rfl <;> rfl
  obtain ⟨o,chosen,here⟩ := List.mem_flatMap.mp mem
  have pool : o ∈ i.regular ++ i.archive := select_subset chosen
  rw [← input] at pool
  simp only [unitInput,extra,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at pool
  rcases pool with rfl | h | h
  · obtain ⟨a,given,eq⟩ := List.mem_map.mp here
    exact .inl ⟨a,given,eq.symm⟩
  all_goals
    have : o ∈ units.map UnitFile.object := by first | exact List.mem_of_mem_take h | exact List.mem_of_mem_drop h
    obtain ⟨u,unit,rfl⟩ := List.mem_map.mp this
    obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map mapped _).mp unit
    obtain ⟨f,md,file,info,obj,_⟩ := input_facts parsed
    obtain ⟨n,s,row,stands⟩ := defined_by static file info d (obj ▸ here)
    exact .inr ⟨idx,b,f,n,s,List.mk_mem_indexed_iff_getElem?.mp at_,file,row,symbol_count static info,stands,
      ((catalogued static file info).1 d (obj ▸ here)).common⟩

/-- A name that leads to a section of a file is that of a global symbol there. -/
theorem global_defn {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    {w : List Nat} {d : Defn} (small : ∀ c ∈ w, c < 256) (win : oracle i (key w) = some d) (file : d.sectionId ≠ 0)
    (own : d.sectionId % LinkIndex.stride ≠ inputCommon) :
    ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (n : Nat) (s : Objects.Symbol), (reg ++ arc)[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ f.symbols[n]? = some s ∧ s.binding ≠ 0 ∧ s.name = w ∧
      d.sectionId = s.sect + LinkIndex.stride * idx := by
  have mem : d ∈ candidates i (key w) := by
    unfold oracle at win
    rcases Option.or_eq_some_iff.mp win with h | ⟨_,h⟩
    · exact (List.mem_filter.mp (List.mem_of_mem_head? h)).1
    · exact List.mem_of_mem_head? h
  obtain ⟨mem,named⟩ := List.mem_filter.mp mem
  have named : d.key = key w := by simpa using named
  rcases List.mem_append.mp mem with h | h
  · rcases stems static ok (List.mem_filter.mp (List.mem_filter.mp h).1).1 with ⟨a,_,rfl⟩ | ⟨idx,b,f,n,s,at_,read,row,_,⟨_,rfl,_⟩,_⟩
    · exact absurd rfl file
    · simp only [fromSymbol] at named
      split at named
      · exact absurd named.symm (separate_names small idx n)
      · rename_i global
        obtain ⟨_,_,_,_,_,_,_,_,short⟩ := (tables read).symbol row
        exact ⟨idx,b,f,n,s,at_,read,row,by simpa using global,key_unique short small named,rfl⟩
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact absurd (by simp only [Common.defn]; unfold LinkIndex.stride inputCommon; omega) own

/-- A name of one file stands for its symbol there, and for nothing in another file. -/
theorem local_defn {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    {idx n : Nat} {b : ByteArray} {f : FileInfo} {s : Objects.Symbol} {d : Defn} (member : (reg ++ arc)[idx]? = some b)
    (file : readInfoAs 8 1 b = .ok f) (row : f.symbols[n]? = some s) (win : oracle i (localKey idx n) = some d) :
    d = fromSymbol idx n s ∧ s.binding = 0 ∧ s.sect ≠ 0 := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,rfl,rfl⟩ := assembled
  obtain ⟨len,slot⟩ := read_slots mapped
  have extra : opt.extra mode = [opt.command] := by rcases static with rfl | rfl <;> rfl
  have from_ {d} (mem : d ∈ (select i).flatMap Object.defs) := stems static ok mem
  have mem : d ∈ candidates i (localKey idx n) := by
    unfold oracle at win
    rcases Option.or_eq_some_iff.mp win with h | ⟨_,h⟩
    · exact (List.mem_filter.mp (List.mem_of_mem_head? h)).1
    · exact List.mem_of_mem_head? h
  obtain ⟨mem,named⟩ := List.mem_filter.mp mem
  have named : d.key = localKey idx n := by simpa using named
  have small : n < 2^32 := by
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp (List.mk_mem_indexed_iff_getElem?.mpr member)
    obtain ⟨u,_,parsed⟩ := slot k _ at_
    obtain ⟨f',md,file',info,_⟩ := input_facts parsed
    rw [file] at file'
    cases file'
    exact Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp row).choose (symbol_count static info)
  rcases List.mem_append.mp mem with h | h
  · rcases from_ (List.mem_filter.mp (List.mem_filter.mp h).1).1 with ⟨a,_,rfl⟩ | ⟨idx',b',f',n',s',at_,file',row',count,⟨sect,rfl,_⟩,_⟩
    · exact absurd named (separate_names a.name.small idx n)
    · have small' : n' < 2^32 := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp row').choose count
      simp only [fromSymbol] at named
      split at named
      · rename_i loc
        obtain ⟨rfl,rfl⟩ := (local_unique small' small).mp named
        rw [member] at at_
        cases at_
        rw [file] at file'
        cases file'
        rw [row] at row'
        cases row'
        exact ⟨rfl,by simpa using loc,sect⟩
      · obtain ⟨_,_,_,_,_,_,_,_,short⟩ := (tables file').symbol row'
        exact absurd named (separate_names short idx n)
  · obtain ⟨c,mc,rfl⟩ := List.mem_map.mp h
    exfalso
    obtain ⟨⟨k,x⟩,mk,rfl⟩ := List.mem_map.mp mc
    have mk := List.mem_eraseDups.mp (List.mem_filter.mp mk).1
    obtain ⟨d,md,eq⟩ := List.mem_filterMap.mp mk
    obtain ⟨x',common,eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    have named : d.key = localKey idx n := named
    rcases from_ (List.mem_filter.mp md).1 with ⟨a,_,rfl⟩ | ⟨_,_,_,_,_,_,_,_,_,_,spelled⟩
    · cases common
    · obtain ⟨eq,short⟩ := spelled _ common
      exact separate_names short idx n (eq.symm.trans named)

/-- A part comes from a section of a file. The others hold COMMON symbols. -/
private theorem origin {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) {p} (mem : p ∈ ps) :
    (p.block.id % LinkIndex.stride = inputCommon ∧ p.block.linkOrder = none) ∨ ∃ idx b f md s q extra, (reg ++ arc)[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
      s ∈ f.sections.toList ∧ readPart idx b mode f md s = .ok (some (q,extra)) ∧ q.block = p.block ∧ q.size = p.size ∧ q.zeroFill = p.zeroFill ∧ q.flags = p.flags := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨_,rfl,_⟩ := assembled
  rcases List.mem_append.mp mem with h | h
  case inr =>
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    refine .inl ⟨?_,rfl⟩
    simp only [commonPart,Common.defn]
    unfold LinkIndex.stride inputCommon
    omega
  right
  obtain ⟨q,here,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp here
  obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map mapped _).mp unit
  obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
  have ok := full (by
    cases h : live idx with
    | true => rfl
    | false => rw [empty h] at here; cases here)
  obtain ⟨⟨unit,sizes⟩,read,rest⟩ := bind_read ok
  obtain ⟨_,_,h⟩ := bind_read rest
  cases h
  obtain ⟨f,file,rest⟩ := bind_read read
  obtain ⟨md,_,rest⟩ := bind_read rest
  obtain ⟨rows,mapped,h⟩ := bind_read rest
  have plain : (mode == .picRuntime) = false := by rcases static with rfl | rfl <;> rfl
  simp only [plain,Bool.false_eq_true,ite_false,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨⟨q,extra⟩,m,rfl⟩ := List.mem_map.mp here
  obtain ⟨s,from_,made⟩ := (read_map mapped _).mp (by simpa using m : some (q,extra) ∈ rows)
  exact ⟨idx,b,f,md,s,q,extra,List.mk_mem_indexed_iff_getElem?.mp at_,file,from_,made,rfl,rfl,rfl,rfl⟩

/-- The part with the note for a build ID holds the header of the note and zeros, without a relocation. -/
theorem note_sites {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) {p} (mem : p ∈ ps)
    {n k b} (file : (reg ++ arc)[n]? = some b) (note : LinkFinish.noteReads b k = true) (id : p.block.id = 1 + LinkIndex.stride * n) :
    p.zeroFill = false ∧ Sharing.eligible p = false ∧ p.size = (LinkFinish.idNote k).size ∧ ∀ a ∈ p.block.sites, ∃ i < p.size,
      a = ⟨p.block.id,i,.literal,none,(bytes (LinkFinish.idNote k) i : Nat),false⟩ := by
  rcases origin static ok mem with ⟨common,_⟩ | ⟨idx,c,f,md,s,q,extra,at_,info,from_,made,block,size,zero,flags⟩
  · rw [id] at common
    unfold LinkIndex.stride inputCommon at common
    omega
  obtain ⟨good,named⟩ := part_made static info from_ made
  obtain ⟨m,_,low,same⟩ := good.id
  rw [block,id] at named same
  obtain ⟨rfl,one⟩ : idx = n ∧ s.index = 1 := by
    unfold LinkIndex.stride at named same
    omega
  cases file.symm.trans at_
  unfold LinkFinish.noteReads at note
  rw [info] at note
  obtain ⟨_,note⟩ := (Bool.and_eq_true _ _).mp note
  obtain ⟨t,there,note⟩ := (Option.any_eq_true _ _).mp note
  obtain rfl : t = s := by
    obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp from_
    rw [Array.getElem?_toList] at at'
    have := ((tables info).2.2.1 j s at').2.1
    obtain rfl : j = 1 := this.symm.trans one
    exact Option.some.inj (there.symm.trans at')
  simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,List.all_eq_true,List.mem_range] at note
  obtain ⟨⟨⟨⟨kind,two⟩,length⟩,free⟩,same_⟩ := note
  unfold readPart partFrom at made
  rw [free] at made
  split at made
  · cases made
  obtain ⟨name,_,made⟩ := bind_read made
  split at made
  · obtain ⟨_,_,made⟩ := bind_read made
    cases made
  obtain ⟨_,_,made⟩ := bind_read made
  obtain ⟨⟨sites,sizes⟩,read,made⟩ := bind_read made
  obtain ⟨_,_,made⟩ := bind_read made
  cases made
  rw [← zero,← size,← block]
  refine ⟨by simp [kind],by simp [Sharing.eligible,← flags,two],length,?_⟩
  have none_ : sites = completeSites b t (t.index + LinkIndex.stride * idx) [] [] := by
    unfold readSites at read
    rw [ite_eq_right (by simp [kind])] at read
    obtain ⟨_,_,read⟩ := bind_read read
    rcases static with rfl | rfl <;> cases read <;> rfl
  rw [none_]
  intro a mem
  unfold completeSites at mem
  simp only [List.nil_append,List.mem_map] at mem
  obtain ⟨i,inside,rfl⟩ := mem
  have lt := List.mem_range.mp (List.mem_filter.mp inside).1
  exact ⟨i,lt,by rw [literal,same_ i lt]⟩

private theorem number_top (b : ByteArray) (p n : Nat) : number b p n < 256 ^ n := by
  have small : ∀ xs : List Nat, (∀ x ∈ xs, x < 256) → Relr.value xs < 256 ^ xs.length := by
    intro xs
    induction xs with
    | nil => simp [Relr.value]
    | cons x xs ih =>
      intro h
      have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self
      simp only [Relr.value,List.length_cons,Nat.pow_succ]
      omega
  have := small (Relr.Store.read (bytes b) p n) fun x mem => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    unfold bytes
    split
    · exact UInt8.toNat_lt _
    · omega
  simpa [number,Relr.Store.read] using this

private theorem index_small {b : ByteArray} {f : FileInfo} {i : Nat} {s : Objects.Symbol} (info : readInfoAs 8 1 b = .ok f) (row : f.symbols[i]? = some s) : s.sect < LinkIndex.stride := by
  obtain ⟨st,_,_,_,_,_,_,row,_⟩ := (tables info).symbol row
  have at_ := row.2.2.1
  have two := number_top b (st.start + i*24 + 6) 2
  unfold SymbolIndex at at_
  unfold LinkIndex.stride
  split at at_
  · obtain ⟨extra,_,read⟩ := at_
    have four (p) := number_top b p 4
    unfold resolveIndex at read
    dsimp only at read
    have large : extra.elim 0 (fun t => number b (t.start + 4*i) 4) < 2^32 := by
      cases extra with
      | none => simp
      | some t => exact four _
    generalize extra.elim 0 (fun t => number b (t.start + 4*i) 4) = large' at *
    generalize number b (st.start + i*24 + 6) 2 = raw at *
    have done {x y : Nat} (h : (pure x : Except String Nat) = .ok y) (lt : x < 0x200000000) : y < 0x200000000 := by
      simp only [pure,Except.pure,Except.ok.injEq] at h
      omega
    split at read
    · obtain ⟨_,_,read⟩ := bind_read read
      exact done read (by omega)
    obtain ⟨_,_,read⟩ := bind_read read
    split at read
    · obtain ⟨_,_,read⟩ := bind_read read
      exact done read (by omega)
    obtain ⟨_,_,read⟩ := bind_read read
    exact done read (by omega)
  · omega

/-- A name that leads to storage for a COMMON symbol leads to that of its own. -/
theorem common_defn {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) {k : Nat} {d : Defn}
    (win : oracle i k = some d) (own : d.sectionId % LinkIndex.stride = inputCommon) : ∃ c ∈ allocations (unmasked i), d = c.defn := by
  have mem : d ∈ candidates i k := by
    unfold oracle at win
    rcases Option.or_eq_some_iff.mp win with h | ⟨_,h⟩
    · exact (List.mem_filter.mp (List.mem_of_mem_head? h)).1
    · exact List.mem_of_mem_head? h
  rcases List.mem_append.mp (List.mem_filter.mp mem).1 with h | h
  · exfalso
    have plain := (List.mem_filter.mp h).2
    rcases stems static ok (List.mem_filter.mp (List.mem_filter.mp h).1).1 with ⟨a,_,rfl⟩ | ⟨idx,b,f,n,s,_,read,row,_,⟨_,rfl,_⟩,_⟩
    · simp [Assignment.defn,inputCommon,LinkIndex.stride] at own
    · have low := index_small read row
      change (s.sect + LinkIndex.stride * idx) % LinkIndex.stride = inputCommon at own
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low] at own
      simp [fromSymbol,own,isCommon,LinkIndex.isCommon] at plain
  · obtain ⟨c,mc,rfl⟩ := List.mem_map.mp h
    exact ⟨c,mc,rfl⟩

/-- No name leads to the note for a build ID. -/
theorem note_unnamed {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    {n k b} (file : (reg ++ arc)[n]? = some b) (note : LinkFinish.noteReads b k = true) {key_ d} (win : oracle i key_ = some d) :
    d.sectionId ≠ 1 + LinkIndex.stride * n := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,_,_⟩ := assembled
  have extra : opt.extra mode = [opt.command] := by rcases static with rfl | rfl <;> rfl
  have origin {o d} (chosen : o ∈ select i) (mem : d ∈ o.defs) : d.sectionId ≠ 1 + LinkIndex.stride * n := by
    have pool : o ∈ i.regular ++ i.archive := select_subset chosen
    rw [← input] at pool
    simp only [unitInput,extra,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at pool
    rcases pool with rfl | h | h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
      change (0 : Nat) ≠ _
      omega
    all_goals
      have : o ∈ units.map UnitFile.object := by first | exact List.mem_of_mem_take h | exact List.mem_of_mem_drop h
      obtain ⟨u,here,rfl⟩ := List.mem_map.mp this
      obtain ⟨⟨idx,c⟩,at_,parsed⟩ := (read_map mapped _).mp here
      obtain ⟨f,md,info,made,obj,_⟩ := input_facts parsed
      obtain ⟨j,s,row,sect,rfl,_⟩ := defined_by static info made d (obj ▸ mem)
      have small := index_small info row
      intro same
      simp only [fromSymbol] at same
      dsimp only at sect
      obtain ⟨rfl,one⟩ : idx = n ∧ s.sect = 1 := by
        unfold LinkIndex.stride at same small
        omega
      cases file.symm.trans (List.mk_mem_indexed_iff_getElem?.mp at_)
      unfold LinkFinish.noteReads at note
      rw [info] at note
      have all := Array.all_eq_true.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp note).1).1 j (Array.getElem?_eq_some_iff.mp row).choose
      rw [(Array.getElem?_eq_some_iff.mp row).choose_spec] at all
      exact sect (by simpa using all)
  have mem : d ∈ candidates i key_ := by
    unfold oracle at win
    rcases Option.or_eq_some_iff.mp win with h | ⟨_,h⟩
    · exact (List.mem_filter.mp (List.mem_of_mem_head? h)).1
    · exact List.mem_of_mem_head? h
  rcases List.mem_append.mp (List.mem_filter.mp mem).1 with h | h
  · obtain ⟨o,chosen,here⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_filter.mp h).1).1
    exact origin chosen here
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    simp only [Common.defn]
    unfold LinkIndex.stride inputCommon
    omega

/-- The number of a COMMON symbol tells its name. -/
theorem common_named {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    {k d} (win : oracle i k = some d) (common : d.sectionId % LinkIndex.stride = inputCommon) :
    d.sectionId = inputCommon + LinkIndex.stride * k := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,_,_⟩ := assembled
  have extra : opt.extra mode = [opt.command] := by rcases static with rfl | rfl <;> rfl
  have origin {o d} (chosen : o ∈ select i) (mem : d ∈ o.defs) (ordinary : d.common.isNone = true) :
      d.sectionId % LinkIndex.stride ≠ inputCommon := by
    have pool : o ∈ i.regular ++ i.archive := select_subset chosen
    rw [← input] at pool
    simp only [unitInput,extra,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at pool
    rcases pool with rfl | h | h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
      exact (by decide : 0 % LinkIndex.stride ≠ inputCommon)
    all_goals
      have : o ∈ units.map UnitFile.object := by first | exact List.mem_of_mem_take h | exact List.mem_of_mem_drop h
      obtain ⟨u,here,rfl⟩ := List.mem_map.mp this
      obtain ⟨⟨idx,c⟩,_,parsed⟩ := (read_map mapped _).mp here
      obtain ⟨f,md,info,made,obj,_⟩ := input_facts parsed
      obtain ⟨j,s,row,_,rfl,_⟩ := defined_by static info made d (obj ▸ mem)
      have small := index_small info row
      intro same
      simp only [fromSymbol] at same ordinary
      rw [(LinkIndex.split small).2] at same
      simp [isCommon,same] at ordinary
  have mem : d ∈ candidates i k := by
    unfold oracle at win
    rcases Option.or_eq_some_iff.mp win with h | ⟨_,h⟩
    · exact (List.mem_filter.mp (List.mem_of_mem_head? h)).1
    · exact List.mem_of_mem_head? h
  obtain ⟨mem,named⟩ := List.mem_filter.mp mem
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨h,ordinary⟩ := List.mem_filter.mp h
    obtain ⟨o,chosen,here⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
    exact absurd common (origin chosen here ordinary)
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    rw [← beq_iff_eq.mp named]
    rfl

/-- The storage of COMMON symbols is writable, so no linker merges it. -/
theorem common_writable {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    {p} (mem : p ∈ ps) (common : p.block.id % LinkIndex.stride = inputCommon) : p.flags &&& 3 = 3 := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨_,rfl,_⟩ := assembled
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨p,here,rfl⟩ := List.mem_map.mp h
    obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp here
    obtain ⟨⟨idx,b⟩,_,parsed⟩ := (read_map mapped _).mp unit
    obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
    cases active : live idx with
    | false => rw [empty active] at here; cases here
    | true =>
      obtain ⟨s,_,low,id⟩ := ((unit_made static (full active)).1 p here).id
      change p.block.id % _ = _ at common
      rw [id] at common
      unfold LinkIndex.stride inputCommon at common
      omega
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    simp only [commonPart]
    split <;> rfl

private theorem part_order {idx b mode f md s p extra} (ok : readPart idx b mode f md s = .ok (some (p,extra))) :
    p.block.linkOrder = orderedOwner idx s := by
  unfold readPart partFrom at ok
  split at ok
  · simp [pure,Except.pure] at ok
  obtain ⟨name,_,next⟩ := bind_read ok
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,_,more⟩ := bind_read next
  obtain ⟨⟨_,_⟩,_,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

/-- The section that a part follows does not depend on the options. -/
theorem same_order {reg arc opt opt' mode i i' ps ps' xs xs'} (static : Static mode)
    (one : decodeWith reg arc opt mode = .ok (i,ps,xs)) (two : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    {p q} (mp : p ∈ ps) (mq : q ∈ ps') (same : p.block.id = q.block.id) : p.block.linkOrder = q.block.linkOrder := by
  have number {p : Part} {idx b f md s} {q : Part} {extra} (info : readInfoAs 8 1 b = .ok f) (from_ : s ∈ f.sections.toList)
      (made : readPart idx b mode f md s = .ok (some (q,extra))) (block : q.block = p.block) :
      p.block.id = s.index + LinkIndex.stride * idx ∧ s.index < 2^32 ∧ f.sections[s.index]? = some s := by
    obtain ⟨good,named⟩ := part_made static info from_ made
    obtain ⟨m,_,low,id⟩ := good.id
    rw [block] at named id
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp from_
    rw [Array.getElem?_toList] at at_
    have index := ((tables info).2.2.1 j s at_).2.1
    have small := (tables info).2.1
    have lt := (Array.getElem?_eq_some_iff.mp at_).choose
    exact ⟨named,by omega,index ▸ at_⟩
  rcases origin static one mp with ⟨common,none_⟩ | ⟨idx,b,f,md,s,x,e,at_,info,from_,made,block,_⟩ <;>
    rcases origin static two mq with ⟨common',none'⟩ | ⟨idx',b',f',md',s',x',e',at',info',from',made',block',_⟩
  · rw [none_,none']
  · obtain ⟨id,low,_⟩ := number info' from' made' block'
    rw [same,id] at common
    unfold LinkIndex.stride inputCommon at common
    omega
  · obtain ⟨id,low,_⟩ := number info from_ made block
    rw [← same,id] at common'
    unfold LinkIndex.stride inputCommon at common'
    omega
  · obtain ⟨id,low,row⟩ := number info from_ made block
    obtain ⟨id',low',row'⟩ := number info' from' made' block'
    obtain ⟨rfl,eq⟩ : idx = idx' ∧ s.index = s'.index := by
      rw [id,id'] at same
      unfold LinkIndex.stride at same
      omega
    cases at_.symm.trans at'
    cases info.symm.trans info'
    rw [← eq] at row'
    cases row.symm.trans row'
    rw [← block,← block',part_order made,part_order made']

/-- A part of a file that is linked is there for all options. -/
theorem same_place {reg arc opt opt' mode i ps ps' xs xs'} (static : Static mode)
    (one : decodeWith reg arc opt mode = .ok (i,ps,xs)) (two : decodeWith reg arc opt' mode = .ok (i,ps',xs'))
    {p} (mem : p ∈ ps') (live : p.block.object ∈ select i) (own : p.block.id % LinkIndex.stride ≠ inputCommon) :
    ∃ q ∈ ps, q.block = p.block := by
  obtain ⟨units,loaded,more⟩ := bind_read one
  obtain ⟨_,mapped,active⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨units',loaded',more'⟩ := bind_read two
  obtain ⟨live',mapped',_⟩ := loaded_units loaded'
  obtain ⟨_,_,assembled'⟩ := bind_read more'
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled'
  rw [← assembled'.2.1] at mem
  rcases List.mem_append.mp mem with h | h
  case inr =>
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact absurd (LinkIndex.split (by decide)).2 own
  obtain ⟨q,here,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp here
  obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map mapped' _).mp unit
  obtain ⟨f,md,file,info,obj,_,full,empty⟩ := input_facts parsed
  have loadedHere := full (by
    cases h : live' idx with
    | true => rfl
    | false => rw [empty h] at here; cases here)
  have object := ((unit_made static loadedHere).1 q here).object
  have slot : some idx ∈ (select i).map Object.fileSlot := by
    refine List.mem_map.mpr ⟨_,live,?_⟩
    change q.block.object.fileSlot = some idx
    rw [object,obj]
    exact (catalogued static file info).2
  obtain ⟨v,there,parsed'⟩ := read_all mapped _ at_
  rw [assembled.1] at active
  obtain ⟨_,_,_,_,_,_,full',_⟩ := input_facts parsed'
  have eq := full' (active idx slot)
  rw [loadedHere] at eq
  cases eq
  refine ⟨Part.realign (opt.subRules i) q,?_,rfl⟩
  rw [← assembled.2.1,assembled.1]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨u,there,here⟩))

/-- A name is not bound to a definition in a group that lost. -/
theorem winner_survives {i : Input} {k d} (win : oracle i k = some d) (ordinary : d.sectionId % LinkIndex.stride ≠ inputCommon) :
    d.sectionId ∉ discarded i := by
  have mem : d ∈ candidates i k := by
    unfold oracle at win
    rcases Option.or_eq_some_iff.mp win with h | ⟨_,h⟩
    · exact (List.mem_filter.mp (List.mem_of_mem_head? h)).1
    · exact List.mem_of_mem_head? h
  rcases List.mem_append.mp (List.mem_filter.mp mem).1 with h | h
  · simpa using (List.mem_filter.mp (List.mem_filter.mp h).1).2
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact absurd (LinkIndex.split (by decide)).2 ordinary

/-- What selecting the live parts of an input checks. -/
structure Chosen (opt : LinkOptions) (i : Input) (ps : List Part) (xs : List Absolute) (j : Job) : Prop where
  sound : Sound i
  /-- In LLD mode no name has both a weak and a GNU unique definition. -/
  ranked : opt.ranked i = true
  input : j.source.input = i
  options : j.options = opt
  absolute : j.absolute = xs
  parts : j.parts.Sublist ps
  objects : ∀ p ∈ j.parts, p.block.object ∈ select i
  survives : ∀ p ∈ j.parts, p.block.id ∉ discarded i
  owners : ∀ p ∈ j.parts, ∀ id, p.block.linkOrder = some id → ∃ q ∈ j.parts, q.block.id = id
  /-- Unwind records can refer to functions that are not live. -/
  targets : ∀ p ∈ j.parts, p.block.unwind = false → ∀ a ∈ p.block.sites, ∀ k, a.key = some k →
    match oracle i k with
    | some d => d.sectionId = 0 ∨ (∃ q ∈ j.parts, q.block.id = d.sectionId) ∨ ∃ x ∈ xs, x.defn.sectionId = d.sectionId
    | none => a.weakUndef = true ∧ weakOnly i k = true

theorem chosen {gc opt mode i ps xs j} (ok : selectParts gc opt mode i ps xs = .ok j) : Chosen opt i ps xs j := by
  unfold selectParts at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,valid,ok⟩ := bind_read ok
  obtain ⟨_,ready,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  obtain ⟨valid,ranked⟩ := (Bool.and_eq_true _ _).mp (checked valid)
  refine ⟨(valid_exact i).mp valid,ranked,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact (List.filter_sublist).trans List.filter_sublist
  · intro p live
    exact (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp live).1).2 : _ ∧ _ ∧ _).1
  · intro p live
    exact (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp live).1).2 : _ ∧ _ ∧ _).2.1
  · intro p live id link
    have each := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (checked ready)).2 p live
    simp only [Bool.and_eq_true,link,Option.all_some,List.contains_iff_mem] at each
    obtain ⟨b,here,id⟩ := List.mem_map.mp each.1.1
    have here := List.mem_filter.mp here
    obtain ⟨from_,sel⟩ := List.mem_filter.mp here.1
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp from_
    exact ⟨q,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,sel⟩,here.2⟩,id⟩
  · intro p live code a site k key
    have each := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (checked ready)).2 p live
    simp only [code,Bool.and_false,Bool.false_or,Bool.and_eq_true] at each
    have bound := List.all_eq_true.mp each.2 a site
    have same : (winners i).find k = oracle i k := by
      rw [← lookup_oracle]
      simp [winners]
    simp only [key,Option.all_some,same] at bound
    cases win : oracle i k with
    | none =>
      simp only [win,Bool.and_eq_true] at bound
      exact ⟨bound.1.2,bound.2⟩
    | some d =>
      simp only [win,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.any_eq_true] at bound
      rcases bound with (zero | live) | abs
      · exact .inl zero
      · obtain ⟨b,here,id⟩ := List.mem_map.mp live
        refine .inr (.inl ?_)
        have here := List.mem_filter.mp here
        obtain ⟨from_,sel⟩ := List.mem_filter.mp here.1
        obtain ⟨q,mem,rfl⟩ := List.mem_map.mp from_
        exact ⟨q,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,sel⟩,here.2⟩,id⟩
      · exact .inr (.inr abs)

/-- No live code or data refers to an unwind record. -/
def Apart (i : Input) (ps : List Part) : Prop :=
  ∀ p ∈ ps, p.block.unwind = false → ∀ a ∈ p.block.sites, ∀ d, a.key.bind (oracle i) = some d →
    ∀ q ∈ ps, q.block.unwind = true → d.sectionId ≠ q.block.id

/-- A layout of these parts that puts nothing anywhere has a target for each
field of the job. The job may leave out unwind records and put some of the
parts, such as thread-local data, aside. -/
theorem covered {opt i ps xs j} (made : Read opt i ps xs) (pick : Chosen opt i ps xs j) (apart : Apart i j.parts)
    {t : Job} {qs rs : List Part} (input : t.source.input = i) (blocks : t.source.blocks = qs.map Part.block)
    (options : t.options.definitions = opt.definitions) (absolute : t.absolute = xs)
    (sub : ∀ q ∈ qs, q ∈ rs) (same : rs.Perm (j.parts.filter (!·.block.unwind))) :
    covers t.source (rs.map (fun p => ⟨p.block.id,0,0⟩) ++ t.absoluteBases) (oracle t.source.input) = true := by
  have member {q} : q ∈ rs ↔ q ∈ j.parts ∧ q.block.unwind = false := by
    rw [same.mem_iff,List.mem_filter]
    simp
  have ids : (rs.map (fun p => (⟨p.block.id,0,0⟩ : Base)) ++ t.absoluteBases).map Base.id =
      rs.map (·.block.id) ++ t.absoluteIds := by
    simp [Job.absoluteBases,Function.comp_def]
  unfold covers
  dsimp only
  rw [ids,Bool.and_eq_true]
  constructor
  · refine decide_eq_true (List.nodup_append.mpr ⟨?_,distinct _,?_⟩)
    · refine (same.map _).nodup_iff.mpr ?_
      exact ((List.filter_sublist.trans pick.parts).map _).nodup made.ids
    · intro x left y right eq
      subst eq
      obtain ⟨p,here,rfl⟩ := List.mem_map.mp left
      obtain ⟨zero,abs⟩ := (made.parts p (pick.parts.subset (member.mp here).1)).1
      rcases List.mem_append.mp (List.mem_eraseDups.mp right) with h | h
      · unfold Job.assignmentIds at h
        split at h
        · exact zero (List.mem_singleton.mp h)
        · cases h
      · obtain ⟨x,mem,eq⟩ := List.mem_map.mp h
        rw [absolute] at mem
        exact abs (eq ▸ made.absolute x mem)
  · refine List.all_eq_true.mpr fun a site => ?_
    obtain ⟨b,here,site⟩ := List.mem_flatMap.mp site
    have here := (List.mem_filter.mp (List.mem_filter.mp here).1).1
    rw [blocks] at here
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp here
    obtain ⟨live,code⟩ := member.mp (sub p mem)
    obtain ⟨_,shape⟩ := (made.parts p (pick.parts.subset live)).2 a site
    rw [Bool.and_eq_true]
    refine ⟨?_,?_⟩
    · rw [shape.owner]
      exact List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_map_of_mem (sub p mem)))
    cases key : a.key with
    | none => simp [shape.plain key]
    | some k =>
      have found := pick.targets p live code a site k key
      have real : (a.kind != .literal) = true := bne_iff_ne.mpr (shape.named (by simp [key]))
      rw [input]
      dsimp only
      rw [real,Bool.true_and]
      cases win : oracle i k with
      | none =>
        rw [win] at found
        simp [found.1,found.2]
      | some d =>
        rw [win] at found
        refine List.contains_iff_mem.mpr (List.mem_append.mpr ?_)
        rcases found with zero | ⟨q,here,id⟩ | ⟨x,here,id⟩
        · refine .inr (List.mem_eraseDups.mpr (List.mem_append_left _ ?_))
          have some_ := made.assigned k d win zero
          unfold Job.assignmentIds
          rw [options]
          simp [zero,some_]
        · refine .inl (List.mem_map.mpr ⟨q,member.mpr ⟨here,?_⟩,id⟩)
          cases unwind : q.block.unwind with
          | false => rfl
          | true => exact absurd id.symm (apart p live code a site d (by simp [key,win]) q here unwind)
        · refine .inr (List.mem_eraseDups.mpr (List.mem_append_right _ ?_))
          rw [absolute]
          exact List.mem_map.mpr ⟨x,here,id⟩

/-- The fields of these parts lie inside them, wherever thread-local storage goes. -/
theorem contained {opt i ps xs} (made : Read opt i ps xs) {t : Job} {qs : List Part}
    (sub : ∀ q ∈ qs, q ∈ ps) (block : Tls.Audit.Template) : Contained (Tls.Audit.withParts t qs block) := by
  intro a site
  obtain ⟨b,here,site⟩ := List.mem_flatMap.mp site
  have here := (List.mem_filter.mp (List.mem_filter.mp here).1).1
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp here
  obtain ⟨c,old,rfl⟩ := List.mem_map.mp site
  obtain ⟨stored,shape⟩ := (made.parts p (sub p mem)).2 c old
  refine ⟨p,mem,?_⟩
  unfold Tls.lower
  split
  · exact ⟨shape.owner.symm,stored,shape.inside⟩
  · exact ⟨shape.owner.symm,stored,shape.inside⟩

/-! ## More names of the linker itself

A linker defines names such as _end once it knows that a program needs them. The
files stay the same, so a name that leads to a section still does. -/

private def candidatesIn (ds : List Defn) (k : Nat) : List Defn := (normalizeDefs ds).filter fun d => d.key == k

private theorem same_added {cs ds es : List Defn} {k : Nat} (loose : ∀ c ∈ ds, c.common = none ∧ c.key ≠ k) :
    candidatesIn (cs ++ (ds ++ es)) k = candidatesIn (cs ++ es) k := by
  have some_ : (ds.filter fun d => d.common.isNone).filter (fun d => d.key == k) = [] := by
    simp only [List.filter_eq_nil_iff,List.mem_filter,beq_iff_eq]
    exact fun d h => (loose d h.1).2
  have names : (cs ++ (ds ++ es)).filterMap (fun d => d.common.map (d.key,·)) = (cs ++ es).filterMap fun d => d.common.map (d.key,·) := by
    have none_ : ds.filterMap (fun d => d.common.map (d.key,·)) = [] := List.filterMap_eq_nil_iff.mpr fun d h => by simp [(loose d h).1]
    rw [List.filterMap_append,List.filterMap_append,none_,List.nil_append,List.filterMap_append]
  have uses (n : Nat) : requests (cs ++ (ds ++ es)) n = requests (cs ++ es) n := by
    have none_ : ds.filter (fun d => d.common.isSome && d.key == n) = [] := List.filter_eq_nil_iff.mpr fun d h => by simp [(loose d h).1]
    unfold requests
    rw [List.filter_append,List.filter_append,none_,List.nil_append,List.filter_append]
  have strong_ : (ordinaryDefs (cs ++ (ds ++ es))).any (fun d => !d.weak && d.key == k) =
      (ordinaryDefs (cs ++ es)).any fun d => !d.weak && d.key == k := by
    have none_ : (ds.filter fun d => d.common.isNone).any (fun d => !d.weak && d.key == k) = false :=
      List.any_eq_false.mpr fun d h => by simp [(loose d (List.mem_filter.mp h).1).2]
    unfold ordinaryDefs
    rw [List.filter_append,List.filter_append,List.filter_append,List.any_append,List.any_append,none_,Bool.false_or,List.any_append]
  unfold candidatesIn normalizeDefs
  rw [List.filter_append,List.filter_append]
  congr 1
  · unfold ordinaryDefs
    rw [List.filter_append,List.filter_append,List.filter_append,List.filter_append,some_,List.nil_append,List.filter_append,List.filter_append]
  · unfold allocations
    dsimp only
    rw [names]
    simp only [List.filter_map,List.filter_filter,List.map_map]
    have make : (Common.defn ∘ fun (x : Nat × List Nat) => aggregate (cs ++ (ds ++ es)) x.1 x.2) =
        Common.defn ∘ fun (x : Nat × List Nat) => aggregate (cs ++ es) x.1 x.2 := by
      funext a
      simp only [Function.comp_apply,aggregate,uses]
    rw [make]
    congr 2
    funext a
    change (a.1 == k && _) = (a.1 == k && _)
    by_cases h : a.1 = k
    · rw [h,strong_]
    · rw [beq_eq_false_iff_ne.mpr h,Bool.false_and,Bool.false_and]

private theorem same_common {ds es : List Defn} {k : Nat} (loose : ∀ c ∈ ds, c.common = none ∧ c.key ≠ k) :
    candidatesIn (ds ++ es) k = candidatesIn es k := same_added (cs := []) loose

private theorem same_groups {o : Object} {os : List Object} (none : o.groups = [] ∧ o.linkonce.entries = []) :
    competing (o :: os) = competing os := by
  have same : LinkOnceEntry.claims (o :: os) = LinkOnceEntry.claims os := by
    funext x
    simp [LinkOnceEntry.claims,LinkOnceEntry.shared,none.1,none.2]
  unfold competing
  rw [List.flatMap_cons,none.1,none.2,same]
  rfl

/-- One of the files, as the first pass reads it. -/
private def Filed (mode : ReadMode) (files : List ByteArray) (o : Object) : Prop :=
  ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (md : Metadata), files[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
    catalogue idx b mode f = .ok md ∧ o = md.object ∧ o.fileSlot = some idx

private theorem Filed.same {mode files o p} (a : Filed mode files o) (b : Filed mode files p) (slot : o.fileSlot = p.fileSlot) : o = p := by
  obtain ⟨i,x,f,md,at_,read,made,rfl,s⟩ := a
  obtain ⟨j,y,g,me,at',read',made',rfl,s'⟩ := b
  obtain rfl : i = j := by simpa [s,s'] using slot
  cases at_.symm.trans at'
  cases read.symm.trans read'
  cases made.symm.trans made'
  rfl

private theorem same_files {mode : ReadMode} {files : List ByteArray} : ∀ {os ps : List Object}, (∀ o ∈ os, Filed mode files o) →
    (∀ p ∈ ps, Filed mode files p) → os.map Object.fileSlot = ps.map Object.fileSlot → os = ps
  | [],[],_,_,_ => rfl
  | [],_::_,_,_,h => by cases h
  | _::_,[],_,_,h => by cases h
  | o::os,p::ps,a,b,h => by
    rw [List.map_cons,List.map_cons,List.cons.injEq] at h
    rw [(a o List.mem_cons_self).same (b p List.mem_cons_self) h.1,
      same_files (fun x m => a x (List.mem_cons_of_mem _ m)) (fun x m => b x (List.mem_cons_of_mem _ m)) h.2]

/-- The command comes first, then the selected files. -/
private theorem listed {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) :
    ∃ rest, select i = opt.command :: rest ∧ ∀ o ∈ rest, Filed mode (reg ++ arc) o := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,_,_⟩ := assembled
  obtain ⟨rest,eq,pool⟩ := select_split i
  have extra : opt.extra mode = [opt.command] := by rcases static with rfl | rfl <;> rfl
  have front : i.regular = opt.command :: (units.map UnitFile.object).take reg.length := by
    rw [← input]; simp only [unitInput,extra]; rfl
  have back : i.archive = (units.map UnitFile.object).drop reg.length := by rw [← input]; rfl
  refine ⟨_,by rw [eq,front,List.cons_append],?_⟩
  intro o mem
  have here : o ∈ units.map UnitFile.object := by
    rcases List.mem_append.mp mem with h | h
    · exact List.mem_of_mem_take h
    · have := pool o h
      rw [back] at this
      exact List.mem_of_mem_drop this
  obtain ⟨u,unit,rfl⟩ := List.mem_map.mp here
  obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map mapped _).mp unit
  obtain ⟨f,md,file,info,obj,_⟩ := input_facts parsed
  exact ⟨idx,b,f,md,List.mk_mem_indexed_iff_getElem?.mp at_,file,info,obj,obj ▸ (catalogued static file info).2⟩

/-- A reference of a file comes from one of its symbols. -/
private theorem wanted_by {mode idx b f md} (static : Static mode)
    (ok : catalogue idx b mode f = .ok md) : ∀ r ∈ md.object.refs, ∃ (i : Nat) (s : Objects.Symbol), f.symbols[i]? = some s ∧ Wanted s r := by
  unfold catalogue declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨rows,read,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  intro r mem
  have mem : r ∈ rows.filterMap Prod.snd := by
    simp only [Object.refs] at mem
    rcases List.mem_append.mp mem with m | m <;> split at m <;> first | exact m | cases m
  obtain ⟨⟨x,_⟩,here,some_⟩ := List.mem_filterMap.mp mem
  cases some_
  obtain ⟨⟨i,s⟩,at_,made⟩ := (read_map read _).mp here
  have row := List.mk_mem_indexed_iff_getElem?.mp at_
  rw [Array.getElem?_toList] at row
  refine ⟨i,s,row,?_⟩
  rcases static with rfl | rfl
  · exact index_wants made
  · dsimp only at made
    split at made
    · exact runtime_wants made
    · exact index_wants made

/-- **A reference of the link comes from the command or from an undefined symbol of a file that it takes.** -/
theorem referred {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) {r : Ref}
    (mem : r ∈ (select i).flatMap Object.refs) :
    (∃ n ∈ opt.start :: opt.forced, r.key = key n.bytes) ∨ ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (j : Nat) (s : Objects.Symbol),
      some idx ∈ (select i).map Object.fileSlot ∧ (reg ++ arc)[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
        f.symbols[j]? = some s ∧ Wanted s r := by
  obtain ⟨rest,eq,files⟩ := listed static ok
  obtain ⟨o,here,mem⟩ := List.mem_flatMap.mp mem
  rw [eq] at here
  rcases List.mem_cons.mp here with rfl | here
  · obtain ⟨n,m,rfl⟩ : ∃ n ∈ opt.start :: opt.forced, Ref.mk (key n.bytes) false = r := by
      simpa only [LinkOptions.command,Object.refs,List.append_nil,List.mem_map] using mem
    exact .inl ⟨n,m,rfl⟩
  · obtain ⟨idx,b,f,md,at_,file,made,rfl,slot⟩ := files o here
    obtain ⟨j,s,row,wanted⟩ := wanted_by static made r mem
    exact .inr ⟨idx,b,f,j,s,by rw [eq,← slot]; exact List.mem_map_of_mem (List.mem_cons_of_mem _ here),at_,file,row,wanted⟩

section
variable {reg arc : List ByteArray} {mode : ReadMode} {opt opt' : LinkOptions} {i i' : Input} {ps ps' : List Part} {xs xs' : List Absolute}

theorem same_lists (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) (static : Static mode := by first | exact .inl rfl | assumption) :
    ∃ rest, select i = opt.command :: rest ∧ select i' = opt'.command :: rest := by
  obtain ⟨rest,left,filed⟩ := listed static old
  obtain ⟨rest',right,filed'⟩ := listed static new
  have same : rest' = rest := by
    rw [left,right,List.map_cons,List.map_cons,List.cons.injEq] at slots
    exact same_files filed' filed slots.2
  exact ⟨rest,left,same ▸ right⟩

theorem same_discarded (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) (static : Static mode := by first | exact .inl rfl | assumption) : discarded i' = discarded i := by
  obtain ⟨rest,left,right⟩ := same_lists old new slots
  unfold discarded
  rw [left,right,same_groups ⟨rfl,rfl⟩,same_groups ⟨rfl,rfl⟩]

/-- Only files that take part in the link have parts. -/
theorem part_selected {opt i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) {p} (mem : p ∈ ps)
    (own : p.block.id % LinkIndex.stride ≠ inputCommon) : p.block.object ∈ select i := by
  obtain ⟨rest,lists,filed⟩ := listed static ok
  have whole := ok
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  rw [← assembled.2.1] at mem
  rcases List.mem_append.mp mem with h | h
  case inr =>
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact absurd (LinkIndex.split (by decide)).2 own
  obtain ⟨q,here,rfl⟩ := List.mem_map.mp h
  change q.block.object ∈ _
  obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp here
  have extra : opt.extra mode = [opt.command] := by rcases static with rfl | rfl <;> rfl
  have front : i.regular = opt.command :: (units.map UnitFile.object).take reg.length := by
    rw [← assembled.1]; simp only [unitInput,extra]; rfl
  unfold loadUnits at loaded
  dsimp only at loaded
  split at loaded
  · rename_i none_
    have none_ : arc = [] := by
      rcases static with rfl | rfl <;> exact List.isEmpty_iff.mp ((Bool.or_eq_true_iff.mp none_).resolve_right (by decide))
    subst none_
    obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map loaded _).mp unit
    obtain ⟨f,md,file,info,obj,_,full,_⟩ := input_facts parsed
    rw [((unit_made static (full rfl)).1 q here).object]
    obtain ⟨rest',eq,_⟩ := select_split i
    rw [eq,front]
    refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
    have len : units.length = reg.length := by simpa using (read_slots loaded).1
    rw [List.take_of_length_le (by rw [List.length_map,len]; exact Nat.le_refl _)]
    exact List.mem_map_of_mem unit
  · obtain ⟨rows,first,second⟩ := bind_read loaded
    obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map second _).mp unit
    obtain ⟨f,md,file,info,obj,_,full,empty⟩ := input_facts parsed
    cases active : ((select (unitInput reg.length opt mode rows)).filterMap Object.fileSlot).contains idx with
    | false => rw [empty active] at here; cases here
    | true =>
      rw [((unit_made static (full active)).1 q here).object,obj]
      rw [List.contains_iff_mem,indexed_selection first whole] at active
      obtain ⟨o,mo,slot⟩ := List.mem_filterMap.mp active
      rw [lists] at mo
      rcases List.mem_cons.mp mo with rfl | inside
      · cases slot
      have here' : Filed mode (reg ++ arc) md.object :=
        ⟨idx,b,f,md,List.mk_mem_indexed_iff_getElem?.mp at_,file,info,rfl,(catalogued static file info).2⟩
      rw [here'.same (filed o inside) ((catalogued static file info).2.trans slot.symm),lists]
      exact List.mem_cons_of_mem _ inside

/-- Storage for a COMMON symbol. -/
theorem common_part {opt i ps xs} (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) (static : Static mode) {p : Part} :
    (p ∈ ps ∧ p.block.id % LinkIndex.stride = inputCommon) ↔ ∃ c ∈ allocations (unmasked i), p = commonPart opt c := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  constructor
  · rintro ⟨mem,common⟩
    rw [← assembled.2.1] at mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨q,here,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp here
      obtain ⟨⟨idx,b⟩,_,parsed⟩ := (read_map mapped _).mp unit
      obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
      cases active : live idx with
      | false => rw [empty active] at here; cases here
      | true =>
        obtain ⟨s,_,low,id⟩ := ((unit_made static (full active)).1 q here).id
        change q.block.id % _ = _ at common
        rw [id] at common
        unfold LinkIndex.stride inputCommon at common
        omega
    · obtain ⟨c,mc,rfl⟩ := List.mem_map.mp h
      exact ⟨c,assembled.1 ▸ mc,rfl⟩
  · rintro ⟨c,mc,rfl⟩
    refine ⟨?_,(LinkIndex.split (by decide)).2⟩
    rw [← assembled.2.1,assembled.1]
    exact List.mem_append_right _ (List.mem_map_of_mem mc)

private theorem unmasked_added (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) {added : List Assignment}
    (more : opt'.definitions = opt.definitions ++ added) (static : Static mode) :
    ∃ cs ds es, unmasked i = cs ++ es ∧ unmasked i' = cs ++ (ds ++ es) ∧ ∀ c ∈ ds, c.common = none ∧ ∃ a ∈ added, c = a.defn := by
  obtain ⟨rest,left,right⟩ := same_lists old new slots
  let keep := fun d : Defn => !((discarded i).contains d.sectionId)
  refine ⟨opt.command.defs.filter keep,(added.map Assignment.defn).filter keep,(rest.flatMap Object.defs).filter keep,?_,?_,?_⟩
  · unfold unmasked
    rw [left,List.flatMap_cons,List.filter_append]
  · unfold unmasked
    rw [right,same_discarded old new slots,List.flatMap_cons,List.filter_append,show opt'.command.defs = opt'.definitions.map Assignment.defn from rfl,more,
      List.map_append,List.filter_append,List.append_assoc]
    rfl
  · intro c h
    obtain ⟨a,here,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact ⟨rfl,a,here,rfl⟩

private theorem storage_added {cs ds es : List Defn} {c : Common} (loose : ∀ d ∈ ds, d.common = none ∧ d.key ≠ c.key) :
    c ∈ allocations (cs ++ (ds ++ es)) ↔ c ∈ allocations (cs ++ es) := by
  have names : (cs ++ (ds ++ es)).filterMap (fun d => d.common.map (d.key,·)) = (cs ++ es).filterMap fun d => d.common.map (d.key,·) := by
    have none_ : ds.filterMap (fun d => d.common.map (d.key,·)) = [] := List.filterMap_eq_nil_iff.mpr fun d h => by simp [(loose d h).1]
    rw [List.filterMap_append,List.filterMap_append,none_,List.nil_append,List.filterMap_append]
  have uses (n : Nat) : requests (cs ++ (ds ++ es)) n = requests (cs ++ es) n := by
    have none_ : ds.filter (fun d => d.common.isSome && d.key == n) = [] := List.filter_eq_nil_iff.mpr fun d h => by simp [(loose d h).1]
    unfold requests
    rw [List.filter_append,List.filter_append,none_,List.nil_append,List.filter_append]
  have strong_ : (ordinaryDefs (cs ++ (ds ++ es))).any (fun d => !d.weak && d.key == c.key) =
      (ordinaryDefs (cs ++ es)).any fun d => !d.weak && d.key == c.key := by
    have none_ : (ds.filter fun d => d.common.isNone).any (fun d => !d.weak && d.key == c.key) = false :=
      List.any_eq_false.mpr fun d h => by simp [(loose d (List.mem_filter.mp h).1).2]
    unfold ordinaryDefs
    rw [List.filter_append,List.filter_append,List.filter_append,List.any_append,List.any_append,none_,Bool.false_or,List.any_append]
  have make (k : Nat) (n : List Nat) : aggregate (cs ++ (ds ++ es)) k n = aggregate (cs ++ es) k n := by simp only [aggregate,uses]
  unfold allocations
  dsimp only
  rw [names]
  simp only [List.mem_map,List.mem_filter,make]
  constructor <;> rintro ⟨⟨k,n⟩,⟨mem,free⟩,rfl⟩ <;> refine ⟨(k,n),⟨mem,?_⟩,rfl⟩
  · exact strong_ ▸ free
  · exact strong_.symm ▸ free

/-- The storage for a name does not change with definitions of other names. -/
theorem same_storage (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) {added : List Assignment}
    (more : opt'.definitions = opt.definitions ++ added) {c : Common} (free : ∀ a ∈ added, a.defn.key ≠ c.key)
    (static : Static mode := by first | exact .inl rfl | assumption) :
    c ∈ allocations (unmasked i') ↔ c ∈ allocations (unmasked i) := by
  obtain ⟨cs,ds,es,first,second,loose⟩ := unmasked_added old new slots more static
  rw [first,second]
  exact storage_added fun d h => ⟨(loose d h).1,by obtain ⟨a,ma,rfl⟩ := (loose d h).2; exact free a ma⟩

/-- A name that the command gets no new definition for has the same winner. -/
theorem same_found (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) {added : List Assignment}
    (more : opt'.definitions = opt.definitions ++ added) {k : Nat} (free : ∀ a ∈ added, a.defn.key ≠ k) (static : Static mode := by first | exact .inl rfl | assumption) :
    oracle i' k = oracle i k := by
  obtain ⟨rest,left,right⟩ := same_lists old new slots
  let keep := fun d : Defn => !((discarded i).contains d.sectionId)
  have first : unmasked i = opt.command.defs.filter keep ++ (rest.flatMap Object.defs).filter keep := by
    unfold unmasked
    rw [left,List.flatMap_cons,List.filter_append]
  have second : unmasked i' = opt.command.defs.filter keep ++
      ((added.map Assignment.defn).filter keep ++ (rest.flatMap Object.defs).filter keep) := by
    unfold unmasked
    rw [right,same_discarded old new slots,List.flatMap_cons,List.filter_append,show opt'.command.defs = opt'.definitions.map Assignment.defn from rfl,more,
      List.map_append,List.filter_append,List.append_assoc]
    rfl
  have loose {o : List Assignment} : ∀ c ∈ (o.map Assignment.defn).filter keep, c.common = none := by
    intro c h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    rfl
  have equal : candidates i' k = candidates i k := by
    change candidatesIn (unmasked i') k = candidatesIn (unmasked i) k
    rw [first,second]
    exact same_added fun c h => ⟨loose c h,by
      obtain ⟨a,here,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact free a here⟩
  unfold oracle
  rw [equal]

/-- A name that leads to a file does so without the added names. -/
theorem same_winner (old : decodeWith reg arc opt .reference = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' .reference = .ok (i',ps',xs')) (more : ∀ a ∈ opt.definitions, a ∈ opt'.definitions)
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) {k d}
    (win : oracle i' k = some d) (file : d.sectionId ≠ 0) : oracle i k = some d := by
  obtain ⟨rest,left,filed⟩ := listed (.inl rfl) old
  obtain ⟨rest',right,filed'⟩ := listed (.inl rfl) new
  have same : rest' = rest := by
    rw [left,right,List.map_cons,List.map_cons,List.cons.injEq] at slots
    exact same_files filed' filed slots.2
  subst same
  have masks : discarded i' = discarded i := by
    unfold discarded
    rw [left,right,same_groups ⟨rfl,rfl⟩,same_groups ⟨rfl,rfl⟩]
  let keep := fun d : Defn => !((discarded i).contains d.sectionId)
  have first : unmasked i = opt.command.defs.filter keep ++ (rest'.flatMap Object.defs).filter keep := by
    unfold unmasked
    rw [left,List.flatMap_cons,List.filter_append]
  have second : unmasked i' = opt'.command.defs.filter keep ++ (rest'.flatMap Object.defs).filter keep := by
    unfold unmasked
    rw [right,masks,List.flatMap_cons,List.filter_append]
  have own {o : LinkOptions} {c} (h : c ∈ o.command.defs) : c.common = none ∧ c.weak = false ∧ c.sectionId = 0 := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,rfl,rfl⟩
  have free : ∀ c ∈ opt'.command.defs.filter keep, c.key ≠ k := by
    intro c mem key
    apply file
    have here := (List.mem_filter.mp mem).1
    let front := (strong ((ordinaryDefs (opt'.command.defs.filter keep)).filter fun d => d.key == k))
    have split : ∃ tail, strong (candidates i' k) = front ++ tail := by
      refine ⟨strong ((ordinaryDefs ((rest'.flatMap Object.defs).filter keep)).filter (fun d => d.key == k) ++
        ((allocations (unmasked i')).map Common.defn).filter fun d => d.key == k),?_⟩
      unfold candidates surviving normalizeDefs
      rw [List.filter_append]
      conv => lhs; arg 1; arg 1; rw [second]
      simp only [front,strong,ordinaryDefs,List.filter_append,List.append_assoc]
    obtain ⟨tail,split⟩ := split
    have some_ : c ∈ front := by
      simp only [front,strong,ordinaryDefs,List.mem_filter]
      have := own here
      exact ⟨⟨⟨List.mem_filter.mp mem,by simp [this.1]⟩,by simp [key]⟩,by simp [this.2.1]⟩
    cases h : front with
    | nil => rw [h] at some_; cases some_
    | cons x tail' =>
      have : x ∈ front := h ▸ List.mem_cons_self
      unfold oracle at win
      rw [split,h] at win
      cases win
      exact (own (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp this).1).1).1).1).2.2
  have equal : candidates i k = candidates i' k := by
    change candidatesIn (unmasked i) k = candidatesIn (unmasked i') k
    rw [first,second,same_common,same_common]
    · exact fun c h => ⟨(own (List.mem_filter.mp h).1).1,free c h⟩
    · intro c h
      obtain ⟨mem,kept⟩ := List.mem_filter.mp h
      refine ⟨(own mem).1,free c (List.mem_filter.mpr ⟨?_,kept⟩)⟩
      obtain ⟨a,here,rfl⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨a,more a here,rfl⟩
  unfold oracle at win ⊢
  rw [equal]
  exact win

/-- The same files give the same sections. -/
theorem same_part (old : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' mode = .ok (i',ps',xs'))
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot)
    {p} (mem : p ∈ ps') (live : p.block.object ∈ select i') (static : Static mode := by first | exact .inl rfl | assumption) :
    (∃ q ∈ ps, q.block = p.block ∧ p.block.object ∈ select i) ∨ ∃ c, p.block = (commonPart opt' c).block := by
  obtain ⟨units,loaded,more⟩ := bind_read old
  obtain ⟨_,mapped,active⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨units',loaded',more'⟩ := bind_read new
  obtain ⟨live',mapped',_⟩ := loaded_units loaded'
  obtain ⟨_,_,assembled'⟩ := bind_read more'
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled'
  rw [← assembled'.2.1] at mem
  rcases List.mem_append.mp mem with h | h
  case inr =>
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact .inr ⟨c,rfl⟩
  left
  obtain ⟨q,here,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp here
  obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map mapped' _).mp unit
  obtain ⟨f,md,file,info,obj,_,full,empty⟩ := input_facts parsed
  have loadedHere := full (by
    cases h : live' idx with
    | true => rfl
    | false => rw [empty h] at here; cases here)
  have object := ((unit_made static loadedHere).1 q here).object
  have slot : some idx ∈ (select i).map Object.fileSlot := by
    rw [← slots]
    refine List.mem_map.mpr ⟨_,live,?_⟩
    change q.block.object.fileSlot = some idx
    rw [object,obj]
    exact (catalogued static file info).2
  obtain ⟨v,there,parsed'⟩ := read_all mapped _ at_
  rw [assembled.1] at active
  obtain ⟨_,_,_,_,_,_,full',_⟩ := input_facts parsed'
  have eq := full' (active idx slot)
  rw [loadedHere] at eq
  cases eq
  have chosen : q.block.object ∈ select i := by
    obtain ⟨rest,left,right⟩ := same_lists old new slots
    have live : q.block.object ∈ select i' := live
    rw [right] at live
    rcases List.mem_cons.mp live with no | here
    · have := (catalogued static file info).2
      rw [← obj,← object,no] at this
      cases this
    · rw [left]; exact List.mem_cons_of_mem _ here
  refine ⟨Part.realign (opt.subRules i) q,?_,rfl,chosen⟩
  rw [← assembled.2.1,assembled.1]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨u,there,here⟩))

/-- Names that lead away from the unwind records still do. -/
theorem apart_of (old : decodeWith reg arc opt .reference = .ok (i,ps,xs))
    (new : decodeWith reg arc opt' .reference = .ok (i',ps',xs')) (more : ∀ a ∈ opt.definitions, a ∈ opt'.definitions)
    (slots : (select i').map Object.fileSlot = (select i).map Object.fileSlot) (apart : Apart i ps)
    {qs : List Part} (sub : ∀ q ∈ qs, q ∈ ps' ∧ q.block.object ∈ select i') : Apart i' qs := by
  intro p left code a site d key q right unwind eq
  obtain ⟨from_,live⟩ := sub p left
  obtain ⟨from',live'⟩ := sub q right
  rcases same_part old new slots from_ live with ⟨p₀,here,same,_⟩ | ⟨c,eq⟩
  case inr => rw [eq] at site; cases site
  rcases same_part old new slots from' live' with ⟨q₀,here',same',_⟩ | ⟨c,eq⟩
  case inr => rw [eq] at unwind; cases unwind
  cases name : a.key with
  | none => rw [name] at key; cases key
  | some k =>
    rw [name] at key
    have file : d.sectionId ≠ 0 := by
      rw [eq,← same']
      exact ((read (.inl rfl) old).parts q₀ here').1.1
    have win := same_winner old new more slots key file
    refine apart p₀ here (by rw [same]; exact code) a (by rw [same]; exact site) d (by rw [name]; exact win) q₀ here'
      (by rw [same']; exact unwind) ?_
    rw [eq,same']

end

/-- A layout that puts nothing anywhere. It has the right numbers, which is
all that decides whether a field has a target. -/
def blank (j : Job) (parts : List Part) : Layout :=
  parts.map (fun p => ⟨p.block.id,0,0⟩) ++ j.absoluteBases

/-- The reference reads the inputs in some way, and no field in them needs an unwind record. -/
def Unread (r : Request) : Prop :=
  ∀ ms rm i ps xs, decodeWith r.regular ms r.options rm = .ok (i,ps,xs) → Equivalence.Unread i ps

/-- An ordinary link, for any values of the names that the linker defines. -/
theorem ordinary {r c j} (found : Named.Resolves r c j) (unread : Unread r) :
    Sound j.source.input ∧
      covers (Named.unframed j).source (blank (Named.unframed j) (Named.unframed j).parts) (oracle j.source.input) = true := by
  obtain ⟨members,old,_,_,_,_,_,_,_,made,slots⟩ := found
  unfold decodedJob at made
  obtain ⟨_,_,made⟩ := bind_read made
  obtain ⟨ms,members',made⟩ := bind_read made
  obtain ⟨_,_,made⟩ := bind_read made
  obtain ⟨k,parsed,made⟩ := bind_read made
  obtain ⟨_,_,made⟩ := bind_read made
  cases made
  cases members.symm.trans members'
  obtain ⟨⟨i',ps',xs'⟩,new,pick⟩ := bind_read parsed
  have pick := chosen pick
  rw [pick.input] at slots ⊢
  refine ⟨pick.sound,?_⟩
  have apart := apart_of old new (fun a h => by
      simp [Named.Choice.request,Named.supply,Named.Choice.sections,SectionBounds.supply,WeakDynamic.supply,h])
    slots (unread _ _ _ _ _ old) (qs := j.parts) fun q h => ⟨pick.parts.subset h,pick.objects q h⟩
  have := covered (read (.inl rfl) new) pick apart (t := Named.unframed j) (qs := (Named.unframed j).parts)
    (rs := (Named.unframed j).parts) pick.input rfl (congrArg _ pick.options) pick.absolute (fun _ h => h) (.refl _)
  rwa [show (Named.unframed j).source.input = i' from pick.input] at this

/-- A link with thread-local storage or unwind records. -/
theorem runtime {r x} (found : Frames.Audit.prepare r = .ok x) (plain : r.options.script = none) (unread : Unread r) :
    Sound x.job.source.input ∧
      covers {x.job.source with blocks := (x.job.parts ++ x.tls).map Part.block, gc := false}
        (blank x.job (x.job.parts ++ x.tls)) (oracle x.job.source.input) = true ∧
      ∀ block, Contained (Tls.Audit.withParts x.job x.tls block) := by
  unfold Frames.Audit.prepare at found
  obtain ⟨⟨j,files⟩,input,found⟩ := bind_read found
  simp only [plain,Option.isSome_none,Bool.false_eq_true,ite_false] at found
  obtain ⟨_,_,found⟩ := bind_read found
  obtain ⟨_,_,found⟩ := bind_read found
  unfold Runtime.input at input
  obtain ⟨_,_,input⟩ := bind_read input
  obtain ⟨ms,members,input⟩ := bind_read input
  dsimp only at input
  obtain ⟨_,_,input⟩ := bind_read input
  obtain ⟨k,parsed,input⟩ := bind_read input
  obtain ⟨_,_,input⟩ := bind_read input
  obtain ⟨_,_,input⟩ := bind_read input
  obtain ⟨_,_,input⟩ := bind_read input
  cases input
  obtain ⟨⟨i,ps,xs⟩,decoded,pick⟩ := bind_read parsed
  have pick := chosen pick
  have made := read (.inr rfl) decoded
  have apart : Apart i j.parts := fun p h code a site d key q h' unwind =>
    unread _ _ _ _ _ decoded p (pick.parts.subset h) code a site d key q (pick.parts.subset h') unwind
  have mine : x.job.source.input = i ∧ x.job.options.definitions = r.options.definitions ∧ x.job.absolute = xs ∧
      (x.job.parts ++ x.tls).Perm (j.parts.filter (!·.block.unwind)) := by
    obtain ⟨_,_,found⟩ := bind_read found
    cases found
    refine ⟨pick.input,(congrArg LinkOptions.definitions pick.options :),pick.absolute,?_⟩
    simp only [List.partition_eq_filter_filter]
    exact List.perm_append_comm.trans (List.filter_append_perm _ _)
  clear found
  obtain ⟨input,options,absolute,parts⟩ := mine
  refine ⟨input ▸ pick.sound,covered made pick apart (t := {x.job with source := {x.job.source with
    blocks := (x.job.parts ++ x.tls).map Part.block, gc := false}}) input rfl options absolute (fun _ h => h) parts,
    fun block => contained made (fun q h => ?_) block⟩
  have := parts.mem_iff.mp (List.mem_append_right _ h)
  exact pick.parts.subset (List.mem_filter.mp this).1

end LinkReference.Targets
