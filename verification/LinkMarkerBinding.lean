import LinkMarkerSearch
import LinkReferenceNamed
import LinkReferenceNames
import LinkReferenceOrigin

/-! Stream 81. Supply the last premise of BindFinish.Whole.owns for
GNU links without placement scripts. Use the input section headers
before GC and the unresolved names before adding linker definitions.
The Rust interface present_in is external to the Bind translation. -/
namespace LinkMarkerSearch
open LinkReference LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
open LinkReserved (ascii)
set_option maxRecDepth 4096

def target (n : Name) : Option Name :=
  let pre := if (ascii "__start_").isPrefixOf n then ascii "__start_" else ascii "__stop_"
  let x := n.drop pre.length
  if pre.isPrefixOf n && sectionIdentifier x then some x else none

theorem target_spelling {x : Name} (valid : sectionIdentifier x) (stop : Bool) :
    target (ascii (if stop then "__stop_" else "__start_") ++ x) = some x := by
  cases stop <;> change (if true && sectionIdentifier x then some x else none) = some x <;> simp [valid]

theorem valid_group {x : Name} (valid : sectionIdentifier x) : group x ≠ 0 := by
  cases x with
  | nil => cases valid
  | cons c cs =>
    simp only [sectionIdentifier,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
    simp only [group]
    repeat' first | split | omega

/-- Other marker conventions may contribute extra queries to the same batch. -/
def Marks (fs : List File) (pending extra : List Name) (name : Name) : Prop :=
  ∃ x, target name = some x ∧ x ∈ present fs (pending.filterMap target ++ extra)

theorem queried {fs : List File} {pending extra : List Name} {n x : Name}
    (ask : n ∈ pending) (parsed : target n = some x) :
    (x ∈ present fs (pending.filterMap target ++ extra)) ↔ ∃ f ∈ fs, x ∈ f.names := by
  have valid : sectionIdentifier x := by
    unfold target at parsed
    dsimp only at parsed
    split at parsed <;> split at parsed <;> try contradiction
    all_goals cases parsed; exact ((Bool.and_eq_true ..).mp ‹_›).2
  rw [present_exact]
  exact ⟨fun h => h.2.2,fun h => ⟨List.mem_append_left _ (List.mem_filterMap.mpr ⟨n,ask,parsed⟩),valid_group valid,h⟩⟩

/-- For either requested endpoint the search succeeds exactly when an
input carries the section. Another name in the same batch cannot supply it. -/
theorem marker_iff {fs : List File} {ns extra : List Name} {x : Name}
    (valid : sectionIdentifier x) (stop : Bool)
    (ask : ascii (if stop then "__stop_" else "__start_") ++ x ∈ ns) :
    Marks fs ns extra (ascii (if stop then "__stop_" else "__start_") ++ x) ↔
      ∃ f ∈ fs, x ∈ f.names := by
  have parsed := target_spelling valid stop
  constructor
  · rintro ⟨y,eq,hit⟩
    cases parsed.symm.trans eq
    exact (queried ask parsed).mp hit
  · exact fun h => ⟨x,parsed,(queried ask parsed).mpr h⟩

/-- Re-read the section names from the input shstrtab, independently of
the list of parts and the selection of marker names. -/
def table (idx : Nat) (b : ByteArray) : Option File := do
  let f ← (readInfoAs 8 1 b).toOption
  let md ← (metadata idx b .reference f).toOption
  return { names := f.sections.toList.filterMap fun s =>
    (nameAt b md.strings (number b (number b 40 8 + s.index*64) 4)).toOption }

def tables (reg : List ByteArray) := reg.indexed.filterMap fun (idx,b) => table idx b

theorem raw_name {reg opt i ps ys} (decoded : decodeWith reg [] opt .reference = .ok (i,ps,ys))
    {p : Part} (mem : p ∈ ps) (valid : sectionIdentifier p.name) :
    ∃ f ∈ tables reg, p.name ∈ f.names := by
  obtain ⟨units,loaded,more⟩ := bind_read decoded
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨_,rfl,_⟩ := assembled
  rcases List.mem_append.mp mem with orig | common
  case inr =>
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp common
    have no : sectionIdentifier (commonPart opt c).name = false := by
      unfold commonPart
      cases c.large <;> rfl
    exact absurd valid (by simp [no])
  obtain ⟨q,here,rfl⟩ := List.mem_map.mp orig
  obtain ⟨u,unit,here⟩ := List.mem_flatMap.mp here
  obtain ⟨⟨idx,b⟩,at_,parsed⟩ := (read_map mapped _).mp unit
  obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
  have take : live idx = true := by
    cases h : live idx with
    | false => rw [empty h] at here; contradiction
    | true => rfl
  obtain ⟨f,md,file,context,_,sound,_⟩ := unit_parts (full take)
  obtain ⟨s,sm,read⟩ := sound q here
  unfold readPart partFrom at read
  split at read
  · simp [pure,Except.pure] at read
  obtain ⟨name,named,next⟩ := bind_read read
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,_,more⟩ := bind_read next
  obtain ⟨⟨_,_⟩,_,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,_⟩ := h
  rw [List.append_nil] at at_
  let row : File := { names := f.sections.toList.filterMap fun t =>
    (nameAt b md.strings (number b (number b 40 8 + t.index*64) 4)).toOption }
  refine ⟨row,List.mem_filterMap.mpr ⟨(idx,b),at_,?_⟩,?_⟩
  · change table idx b = some row
    unfold table
    rw [file]
    simp only [Except.toOption,Option.bind_eq_bind,Option.bind]
    rw [context]
    rfl
  · refine List.mem_filterMap.mpr ⟨s,sm,?_⟩
    rw [named]
    rfl

/-- The unresolved batch, in reference key space. A second use of a
name need not be removed. Each real key recovers its original bytes. -/
def pending (i : Input) :=
  (((select i).flatMap Object.refs).filter fun r => ((winners i).find r.key).isNone).map
    fun r => bytesOfKey r.key

theorem requested {opt i ps e} (mem : e ∈ SectionBounds.requests opt i ps) :
    e.name.bytes ∈ pending i ∧ e.name.bytes = SectionBounds.spelling e.secName e.stop ∧
    SectionBounds.named e.secName ∧
    ∃ p ∈ ps, LinkArrays.canonical p.name = e.secName := by
  obtain ⟨possible,wanted⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at wanted
  obtain ⟨⟨ref,use,same⟩,none_⟩ := wanted
  refine ⟨List.mem_map.mpr ⟨ref,List.mem_filter.mpr ⟨use,by rwa [same]⟩,?_⟩,?_⟩
  · rw [same,bytes_of_key e.name.small]
  obtain ⟨x,names,choice⟩ := List.mem_flatMap.mp possible
  obtain ⟨stop,_,edge⟩ := List.mem_filterMap.mp choice
  obtain ⟨source,valid⟩ := List.mem_filter.mp (List.mem_eraseDups.mp names)
  obtain ⟨p,part,rfl⟩ := List.mem_map.mp source
  dsimp only [SectionBounds.edge] at edge
  split at edge <;> try contradiction
  cases edge
  exact ⟨rfl,valid,p,(List.mem_filter.mp part).1,rfl⟩

/-- Array bounds use the six fixed image names. Other canonical names
with an identifier spelling have an input of exactly that spelling. -/
theorem classified {opt i ps e} (mem : e ∈ SectionBounds.requests opt i ps) :
    (∃ k : LinkArrays.Family, e.name.bytes = k.marker e.stop) ∨
    (e.name.bytes ∈ pending i ∧ target e.name.bytes = some e.secName ∧
      sectionIdentifier e.secName ∧ ∃ p ∈ ps, p.name = e.secName) := by
  obtain ⟨ask,spell,valid,p,m,canon⟩ := requested mem
  unfold SectionBounds.spelling at spell
  cases fam : LinkArrays.family e.secName with
  | some k => exact .inl ⟨k,by simpa only [fam] using spell⟩
  | none =>
    simp only [SectionBounds.named,fam,Option.isSome_none,Bool.or_false] at valid
    rw [fam] at spell
    refine .inr ⟨ask,spell.symm ▸ target_spelling valid e.stop,valid,p,m,?_⟩
    unfold LinkArrays.canonical LinkArrays.rename at canon
    cases h : LinkArrays.family p.name with
    | none => simpa only [h,Option.map_none,Option.getD_none] using canon
    | some k =>
      have eq : k.name = e.secName := by rw [h] at canon; exact canon
      rw [← eq] at valid
      cases k <;> contradiction

/-- Transport to the actual batch and file order. The pending list may
drop repetitions. A file may have incomplete features or lazy lengths,
and parallel workers may use stale masks. No search result is assumed. -/
theorem marks_mono {fs gs : List File} {ns ms extra more : List Name} {n : Name}
    (files : ∀ f ∈ fs, ∀ x ∈ f.names, ∃ g ∈ gs, x ∈ g.names)
    (batch : ∀ x ∈ ns.filterMap target ++ extra, x ∈ ms.filterMap target ++ more)
    (m : Marks fs ns extra n) : Marks gs ms more n := by
  obtain ⟨x,spell,hit⟩ := m
  obtain ⟨a,b,f,c,d⟩ := present_exact.mp hit
  exact ⟨x,spell,present_exact.mpr ⟨batch x a,b,files f c x d⟩⟩

/-- The exact final argument of Whole.owns, with must specialized as
in BindFinish.finished. For a script-free regular link, read all the
files, and search all pending names with any extra batch of queries. -/
theorem finds {r : Request} {c : Named.Choice} {j : Job} {i ps ys}
    (found : Named.Resolves r c j) (regular : r.members = .ok [])
    (decoded : decodeWith r.regular [] r.options .reference = .ok (i,ps,ys))
    {fixed : Name → Prop} (arrays : ∀ (k : LinkArrays.Family) stop, fixed (k.marker stop))
    (extra : List Name) :
    ∀ x ∈ c.bounds, fixed x.edge.name.bytes ∨ Marks (tables r.regular) (pending i) extra x.edge.name.bytes := by
  intro x mx
  obtain ⟨members,old,_,names,_⟩ := found
  cases regular.symm.trans members
  cases decoded.symm.trans old
  have edge := List.mem_map_of_mem (f := SectionBounds.Binding.edge) mx
  rw [names.1] at edge
  have req : x.edge ∈ SectionBounds.requests r.options i ps := by
    unfold SectionBounds.active at edge
    split at edge
    · exact edge
    · exact (List.mem_filter.mp edge).1
  rcases classified req with ⟨k,eq⟩ | ⟨ask,parsed,valid,p,m,eq⟩
  · exact .inl (eq.symm ▸ arrays k _)
  right
  refine ⟨_,parsed,(queried ask parsed).mpr ?_⟩
  rw [← eq] at valid ⊢
  exact raw_name decoded m valid

-- Missing section despite a same-group, same-length collision. The
-- ninth row crosses the ring boundary. Duplicates give one hit.
private def probes := [ascii "__start_items",ascii "__stop_items"].filterMap target
private def decoy : File := { names := List.replicate 8 (ascii "itEms") }
private def hit : File := { names := decoy.names ++ [ascii "items",ascii "items"] }
#guard probes == [ascii "items",ascii "items"]
#guard present [decoy] probes == []
-- Another name stays outstanding, so a stale worker scans again.
#guard present [hit,{ hit with visible := fun _ => false }] (ascii "missing" :: probes) == [ascii "items"]
#guard present [decoy,hit,hit] probes == [ascii "items"]
#guard (target (ascii "__stop_")).isNone
#guard (target (ascii "__start_9x")).isNone
#guard (target (ascii "__stop_x.y")).isNone

#print axioms marks_mono
#print axioms target_spelling
#print axioms valid_group
#print axioms queried
#print axioms marker_iff
#print axioms raw_name
#print axioms requested
#print axioms classified
#print axioms finds
end LinkMarkerSearch
