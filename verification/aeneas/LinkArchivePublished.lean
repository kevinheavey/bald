import LinkArchiveCount
import LinkDefiningIds

/-! Publish one retained block per selected file, in file slot order.
Only address equality is observed. Use the compact file index as the
address token for the lifetime of this fresh link. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkReference.Batch LinkReference.Defining
namespace LinkReference.Archive.Cache.Publication
set_option maxHeartbeats 3400000

def token (j : Job) (idx : Nat) := Keys.hostIndex ((files j).idxOf idx)

def publish (j : Job) (t : Catalog) (keep : Keep) : Publication :=
  ⟨files j,keep,token j,token j,t.capacity+1⟩

variable {r : Request} {j : Job} {i k : Nat} {x : InputRow}

theorem same_file (fits : FitsFiles j) (fi : i ∈ files j) (fk : k ∈ files j)
    (eq : token j i = token j k) : i = k := by
  have pos := congrArg UScalar.val eq
  unfold token at pos
  rw [Keys.host_index (List.idxOf_lt_length_iff.mpr fi |>.le.trans fits.2),
      Keys.host_index (List.idxOf_lt_length_iff.mpr fk |>.le.trans fits.2)] at pos
  have at_i := List.getElem?_idxOf fi
  rw [pos,List.getElem?_idxOf fk] at at_i
  exact Option.some.inj at_i.symm

theorem publish_valid (ready : prepare r = .ok j) (fits : FitsFiles j) (t : Catalog) (keep : Keep) :
    (publish j t keep).Valid r j where
  fits i mem := by
    obtain ⟨o,live,slot⟩ := List.mem_filterMap.mp mem
    have bound := suffix_fits ready live
    apply fits_host
    simpa [rowsOf,slot,indexRows] using bound
  occupied _ fi _ fk eq _ _ := same_file fits fi fk eq
  distinct _ mem _ fi eq _ := same_file fits fi (active_file mem) eq

theorem delivered (ready : prepare r = .ok j) (fits : FitsFiles j) (t : Catalog)
    (table : LazyTable) (f : Hashes) (keep : Keep) (mem : x ∈ activeRows r j) :
    ∃ xs, (publish j t keep).retained t table f r x.file = some xs ∧
      xs.val = words table f r keep x.file := by
  have valid := publish_valid ready fits t keep
  obtain ⟨xs,hit⟩ := (valid.available (t := t) (table := table) (f := f) ready mem).mpr
    ⟨rfl,active_file mem,rfl⟩
  exact ⟨xs,hit,(valid.hit ready mem hit).2⟩

theorem full_count (ready : prepare r = .ok j) (fits : FitsFiles j) (t : Catalog)
    (table : LazyTable) (f : Hashes) (keep : Keep) :
    Cache.selected ((publish j t keep).retained t table f r) r j = (activeRows r j).length := by
  unfold Cache.selected
  apply congrArg List.length
  apply List.filter_eq_self.mpr
  intro x mem
  obtain ⟨xs,hit,_⟩ := delivered ready fits t table f keep mem
  simp only [present,hit,Option.isSome_some]

end LinkReference.Archive.Cache.Publication
