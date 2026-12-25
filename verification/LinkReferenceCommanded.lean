import LinkReferenceNameRows
import LinkReferenceGroupRows
import LinkReferenceFold

/-! The definitions of the command line itself: --defsym, and the names that the linker gives to the reference. -/
namespace LinkReference.Targets
open LinkObjects LinkResolve LinkPlan Relr.Elf Relr.Elf.Objects

/-- No group can lose the section number of such definitions. -/
theorem command_kept {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (plain : ∀ o ∈ select i, o.linkonce.entries = []) : 0 ∉ discarded i := by
  intro lost
  obtain ⟨files,_,read,all,_⟩ := group_rows static ok plain
  obtain ⟨before,g,after,seq,m,_⟩ := (losers_exact ..).mp lost
  have here : g ∈ competing (select i) := by simp [seq]
  rw [all] at here
  obtain ⟨x,mem,mine⟩ := List.mem_flatMap.mp here
  obtain ⟨_,_,groups,_⟩ := read x mem
  obtain ⟨sec,_,parsed⟩ := (read_map groups g).mp mine
  unfold readGroup readGroupAs at parsed
  obtain ⟨_,_,parsed⟩ := bind_read parsed
  split at parsed
  case h_2 => simp [throw,throwThe,MonadExceptOf.throw] at parsed
  obtain ⟨_,_,parsed⟩ := bind_read parsed
  obtain ⟨_,valid,parsed⟩ := bind_read parsed
  simp only [pure,Except.pure,Except.ok.injEq] at parsed
  subst parsed
  obtain ⟨n,at_,eq⟩ := List.mem_map.mp m
  unfold need at valid
  split at valid
  case isFalse => simp at valid
  rename_i good
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
  have := (good.2 n at_).1
  omega

private theorem first_of {ds : List Assignment} {a : Assignment} (mem : a ∈ ds) (once : (ds.map (·.name.bytes)).Nodup) :
    ((ds.map Assignment.defn).filter fun d => d.key == key a.name.bytes) = [a.defn] := by
  have same (b : Assignment) : (b.defn.key == key a.name.bytes) = true ↔ b.name.bytes = a.name.bytes := by
    refine beq_iff_eq.trans ⟨fun h => key_unique b.name.small a.name.small h,fun h => ?_⟩
    simp only [Assignment.defn,h]
  induction ds with
  | nil => cases mem
  | cons b ds ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rw [List.map_cons,List.filter_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [ite_eq_left ((same a).mpr rfl)]
      congr 1
      refine List.filter_eq_nil_iff.mpr fun d m => ?_
      obtain ⟨c,here,rfl⟩ := List.mem_map.mp m
      exact fun h => once.1 (List.mem_map.mpr ⟨c,here,(same c).mp h⟩)
    · rw [ite_eq_right fun h => once.1 (List.mem_map.mpr ⟨a,mem,((same b).mp h).symm⟩)]
      exact ih mem once.2

/-- **The reference takes the command's definition of a name**, even if an object has one too. Then there are two strong ones,
and it refuses the link. -/
theorem commanded {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (plain : ∀ o ∈ select i, o.linkonce.entries = []) {a : Assignment} (mem : a ∈ opt.definitions) (once : (opt.definitions.map (·.name.bytes)).Nodup)
    (public_ : external (key a.name.bytes) = true) : oracle i (key a.name.bytes) = some a.defn := by
  obtain ⟨files,_,_,rows_⟩ := name_rows static ok public_
  have first : (opt.command.defs.filter fun d => d.key == key a.name.bytes && !(discarded i).contains d.sectionId) = [a.defn] := by
    rw [← first_of mem once]
    refine List.filter_congr fun d m => ?_
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    have : (discarded i).contains (Assignment.defn b).sectionId = false := by
      simpa [Assignment.defn] using command_kept static ok plain
    rw [this,Bool.not_false,Bool.and_true]
  rw [first] at rows_
  have parts : candidates i (key a.name.bytes) = LinkReference.Selector.rows (ordinaryDefs (unmasked i)) (key a.name.bytes) ++
      LinkReference.Selector.rows ((allocations (unmasked i)).map Common.defn) (key a.name.bytes) := by
    simp [candidates,surviving,normalizeDefs,LinkReference.Selector.rows]
  have swap : LinkReference.Selector.rows (ordinaryDefs (unmasked i)) (key a.name.bytes) =
      ((unmasked i).filter fun d => d.key == key a.name.bytes).filter fun d => d.common.isNone := by
    simp [LinkReference.Selector.rows,ordinaryDefs,List.filter_filter,Bool.and_comm]
  unfold oracle
  rw [parts,swap,rows_]
  simp [strong,Assignment.defn,Defn.weak]

/-- The same without `once`: the winner is one of the command's definitions of the name. -/
theorem commanded_some {reg arc opt mode i ps xs} (static : Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (plain : ∀ o ∈ select i, o.linkonce.entries = []) {a : Assignment} (mem : a ∈ opt.definitions) :
    ∃ b ∈ opt.definitions, b.name.bytes = a.name.bytes ∧ oracle i (key a.name.bytes) = some b.defn := by
  obtain ⟨files,_,_,rows_⟩ := name_rows static ok (external_key a.name.small a.name.named)
  have kept (b : Assignment) : (discarded i).contains (Assignment.defn b).sectionId = false := by
    simpa [Assignment.defn] using command_kept static ok plain
  have here : a.defn ∈ opt.command.defs.filter fun d => d.key == key a.name.bytes && !(discarded i).contains d.sectionId :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem mem,by rw [kept]; simp [Assignment.defn]⟩
  obtain ⟨x,rest,eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem here)
  obtain ⟨from_,named⟩ := List.mem_filter.mp (eq ▸ List.mem_cons_self : x ∈ opt.command.defs.filter _)
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp from_
  have named : key b.name.bytes = key a.name.bytes := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp named).1
  refine ⟨b,mb,key_unique b.name.small a.name.small named,?_⟩
  rw [eq] at rows_
  have parts : candidates i (key a.name.bytes) = LinkReference.Selector.rows (ordinaryDefs (unmasked i)) (key a.name.bytes) ++
      LinkReference.Selector.rows ((allocations (unmasked i)).map Common.defn) (key a.name.bytes) := by
    simp [candidates,surviving,normalizeDefs,LinkReference.Selector.rows]
  have swap : LinkReference.Selector.rows (ordinaryDefs (unmasked i)) (key a.name.bytes) =
      ((unmasked i).filter fun d => d.key == key a.name.bytes).filter fun d => d.common.isNone := by
    simp [LinkReference.Selector.rows,ordinaryDefs,List.filter_filter,Bool.and_comm]
  unfold oracle
  rw [parts,swap,rows_]
  simp [strong,Assignment.defn,Defn.weak]

#print axioms commanded
#print axioms commanded_some
end LinkReference.Targets
