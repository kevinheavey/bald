import LinkArchiveFiles
import LinkReferenceTargets

/-! `ld --gc-sections c.o` without the library that defines `f`. Its only function calls `f`, so no linker may link it. -/
namespace LinkRefused
open LinkReference LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects LinkArchive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def options : LinkOptions := {archiveMode := .gnu, flavor := some .gnu}
def request : Request := {regular := [obj], gc := true, options}

def inputOf (r : ResultOf (Input × List Part × List Absolute)) : Input × List Part × List Absolute :=
  match r with | .ok x => x | .error _ => (⟨[],[],.lazy⟩,[],[])
evaluated decoding : ResultOf (Input × List Part × List Absolute) := decodeWith [obj] [] options .reference
evaluated decoded : Input × List Part × List Absolute := inputOf decoding
theorem decodes : decodeWith [obj] [] options .reference = .ok (decoded.1,decoded.2.1,decoded.2.2) := by rw [decoding_is,← decoded_is]; rfl
evaluated chosen : List Object := select decoded.1

/-- The first file is the only one, whatever names the linker defines. -/
theorem alone {b opt i ps xs} (ok : decodeWith [b] [] opt .reference = .ok (i,ps,xs)) : (select i).map Object.fileSlot = [none,some 0] := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨_,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨rfl,_,_⟩ := assembled
  have one : ([b] ++ [] : List ByteArray).indexed = [(0,b)] := rfl
  rw [one,List.mapM_cons] at mapped
  obtain ⟨u,parsed,rest⟩ := bind_read mapped
  obtain ⟨_,nothing,last⟩ := bind_read rest
  cases nothing
  cases last
  obtain ⟨f,md,file,info,obj,_⟩ := input_facts parsed
  obtain ⟨rest,eq,pool⟩ := Targets.select_split (unitInput [b].length opt .reference [u])
  have none_ : rest = [] := List.eq_nil_iff_forall_not_mem.mpr fun o mem => by simpa [unitInput] using pool o mem
  change (select (unitInput [b].length opt .reference [u])).map Object.fileSlot = _
  rw [eq,none_]
  simp [unitInput,LinkOptions.extra,LinkOptions.command,obj,(Targets.catalogued (.inl rfl) file info).2]

evaluated begins : Option Defn := oracle decoded.1 (key options.start.bytes)
evaluated absent : Option Defn := oracle decoded.1 (key [102])

/-- The section with `_start`, and its call. -/
theorem caller_ : ∃ p ∈ decoded.2.1, ∃ a ∈ p.block.sites, p.block.id = 1 ∧ p.block.unwind = false ∧ a.key = some (key [102]) ∧
    a.weakUndef = false ∧ p.block.object.fileSlot = some 0 ∧ ⟨key [102],false⟩ ∈ p.block.object.refs ∧ p.block.object ∈ chosen := by decide +kernel
theorem unordered : ∀ p ∈ decoded.2.1, p.block.linkOrder = none := by decide +kernel
theorem kept_all : discarded decoded.1 = [] := by decide +kernel

theorem unlost : ∀ n, ¬Spared.Lost decoded.1 decoded.2.1 n
  | _,.group h => by rw [kept_all] at h; cases h
  | _,.follower mem order _ => by rw [unordered _ mem] at order; cases order

/-- Whatever names the linker defines, the call has no target. -/
theorem broken : Broken.Contradicts .reference request := by
  have group : archiveGroup request.regular.length request.archives .reference = .ok [] := rfl
  refine ⟨⟨_,_,[],_,group,⟨[],options.markers,options.hidden,rfl,by simp⟩,decodes⟩,.inr ?_⟩
  rintro opt i ps ⟨ms,a,members,⟨defs,markers,hidden,rfl,names⟩,read⟩
  cases group.symm.trans members
  change decodeWith [obj] [] _ .reference = _ at read
  have slots := (alone read).trans (alone decodes).symm
  have found (k : Nat) (free : ∀ a ∈ defs, a.defn.key ≠ k) : oracle i k = oracle decoded.1 k := Targets.same_found decodes read slots rfl free
  obtain ⟨p,mem,x,site,id,code,name,strong,slot,ref,live⟩ := caller_
  rw [← chosen_is] at live
  have entry : oracle i (key options.start.bytes) = begins := by
    refine (found _ fun a here same => ?_).trans begins_is
    rcases (names a here).2 _ _ _ decodes _ (show oracle decoded.1 (key a.name.bytes) = some _ from (congrArg _ same).trans begins_is) with gone | no
    · exact unlost _ gone
    · exact no p mem id
  have lost : oracle i (key [102]) = none := by
    refine (found _ fun a here same => ?_).trans absent_is
    have := key_unique a.name.small (by decide) (show key a.name.bytes = key [102] from same)
    have own := (names a here).1
    unfold Broken.Reserved at own
    rw [this] at own
    exact absurd own (by decide)
  have masks : discarded i = [] := (Targets.same_discarded decodes read slots).trans kept_all
  obtain ⟨q,there,block,held⟩ : ∃ q ∈ ps, q.block = p.block ∧ p.block.object ∈ select i := by
    rcases Targets.same_part read decodes slots.symm mem live with h | ⟨c,eq⟩
    · exact h
    · rw [eq] at slot; cases slot
  refine ⟨_,key [102],q,x,(congrFun (lookup_oracle i) _).trans entry,?_,?_,by rw [block]; exact code,by rw [block]; exact site,name,strong,
    (congrFun (lookup_oracle i) _).trans lost,by decide +kernel,.inl ?_⟩
  · intro r alive n order
    have here := (List.mem_filter.mp (List.mem_filter.mp alive).1)
    have chosen_ : r.block.object ∈ select i := (of_decide_eq_true here.2).1
    rcases Targets.same_part decodes read slots here.1 chosen_ with ⟨o,old,same,_⟩ | ⟨c,eq⟩
    · rw [← same,unordered o old] at order; cases order
    · rw [eq] at order; cases order
  · refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨there,?_⟩,?_⟩
    · simp only [Function.comp_apply,belongs,Broken.rooted,LinkOptions.excluded,block]
      exact decide_eq_true ⟨held,by rw [masks]; simp,by simp [options,request]⟩
    · simp only [Function.comp_apply,reachable,Broken.rooted,block,id,LinkOptions.roots]
      simp only [request,Bool.not_true,Bool.false_or,List.contains_iff_mem,live_exact]
      exact .root (by simp)
  · unfold weakOnly
    simp only [Bool.not_eq_false',List.contains_iff_mem]
    exact List.mem_flatMap.mpr ⟨_,held,ref⟩

#print axioms broken
end LinkRefused
