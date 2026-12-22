import LinkReadyTable

/-! The selected file number can differ from the position of the
object in the original archive. Keep the physical input slot in
the ordered list and index it by its position after extraction. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkLayout LinkResolve
open Relr.Elf Relr.Elf.Objects
namespace LinkReference.Defining
set_option maxHeartbeats 3400000

def files (j : Job) := (select j.source.input).filterMap Object.fileSlot

def loadFiles (j : Job) : Result (List Nat) := do
  let os ← Selection.load j.source.input
  ok (os.filterMap Object.fileSlot)

def FitsFiles (j : Job) := (files j).length ≤ 2^32 ∧ (files j).length ≤ Std.Usize.max

theorem load_files (j : Job) : loadFiles j = ok (files j) := by
  rw [loadFiles,Selection.load_ok,bind_ok]; rfl

variable {r : Request} {j : Job} {k file : Nat} {d : Defn}

theorem selected_file (ready : prepare r = .ok j) (mem : file ∈ files j) :
    ∃ ms b f, r.members = .ok ms ∧ (r.regular ++ ms)[file]? = some b ∧
      readInfoAs 8 1 b = .ok f ∧ firstNonlocal f ≤ f.symbols.size ∧ f.symbols.size ≤ 2^32 := by
  obtain ⟨o,live,slot⟩ := List.mem_filterMap.mp mem
  obtain ⟨ms,archive,source⟩ := input_declarations ready
  rcases source.member ((select_exact _ _).mp rfl) live with cmd | ⟨idx,b,f,atFile,read,_,decl⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at cmd
    subst o
    contradiction
  cases Option.some.inj (decl.fileSlot.symm.trans slot)
  refine ⟨ms,b,f,archive,atFile,read,?_,decl.count⟩
  by_cases empty : f.table = 0
  · rw [(anonymous_table read empty).2.1]; omega
  exact (decl.partition empty).bound

theorem winner_file (ready : prepare r = .ok j) (win : lookup j.source.input k = some d)
    (raw : Winning.physical d) : d.sectionId / LinkIndex.stride ∈ files j := by
  have trace := (select_exact j.source.input _).mp rfl
  have chosen := (lookup_ordered trace k d).mp win
  have member := selected_member ((winner_exact _ _).mpr chosen)
  rw [← ordered_eq trace] at member
  rcases ((candidates_exact ..).mp member).1 with ⟨_,⟨o,live,decl⟩,_⟩ | ⟨c,_,rfl⟩
  · obtain ⟨_,_,source⟩ := input_declarations ready
    rcases source.member trace live with cmd | ⟨idx,b,f,_,_,info,rows⟩
    · simp only [LinkOptions.extra,List.mem_singleton] at cmd
      subst o
      obtain ⟨a,_,eq⟩ := List.mem_map.mp decl
      rw [← eq] at raw
      simp [Winning.physical,Assignment.defn] at raw
    obtain ⟨i,s,pos,yes,rfl⟩ := (rows.definition d).mp decl
    have bound : s.sect < LinkIndex.stride := by
      rcases ((rows.bounds i s pos).2 yes).2.2 with abs | ⟨sec,atSec,_⟩ | ⟨common,_⟩
      · rw [abs]; decide
      · have := Nat.lt_trans (Array.getElem?_eq_some_iff.mp atSec).choose info.2.1
        unfold LinkIndex.stride
        omega
      · rcases LinkIndex.isCommon_iff.mp common with h | h <;> rw [h] <;> decide
    have index : (fromSymbol idx i s).sectionId / LinkIndex.stride = idx := by
      exact (LinkIndex.split bound).1
    exact List.mem_filterMap.mpr ⟨o,live,by rw [index]; exact rows.fileSlot⟩
  · simp only [Winning.physical,Common.defn,Bool.and_eq_true,bne_iff_ne] at raw
    exact (raw.2 (LinkIndex.split (by decide : inputCommon < LinkIndex.stride)).2).elim

end LinkReference.Defining
