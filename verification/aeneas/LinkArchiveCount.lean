import LinkArchiveRetrieve

/-! Count the lengths of returned slices, as the Rust resolution
pass does. A zero word is still a retained row. The count is
independent of which lookups hit inside any retained file. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkReference.Batch
namespace LinkReference.Archive.Cache
set_option maxHeartbeats 3600000

def rowed (ks : Retention) (os : List Object) :=
  (os.map fun o => ((o.fileSlot.bind ks).map (fun s => s.val.length)).getD 0).sum

def present (ks : Retention) (x : InputRow) := (ks x.file).isSome

def selected (ks : Retention) (r : Request) (j : Job) :=
  ((activeRows r j).filter (present ks)).length

variable {t : Catalog} {table : LazyTable} {f : Hashes} {r : Request} {j : Job} {p : Publication}

theorem length (valid : p.Valid r j) (t : Catalog) (table : LazyTable) (f : Hashes)
    {o : Object} (ready : prepare r = .ok j) (live : o ∈ select j.source.input)
    {idx : Nat} (slot : o.fileSlot = some idx) {xs : Slice Std.Usize}
    (hit : p.retained t table f r idx = some xs) :
    xs.val.length = (inputNames r idx).length := by
  unfold Publication.retained at hit
  split at hit
  · obtain ⟨d,key,count,rfl⟩ := read_iff.mp hit
    obtain ⟨_,_,b,inside,_,eq,look⟩ := located key
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp inside
    change d.count = (words table f r p.keep i).length at eq
    rw [stored,look,slice,Slice.from_val,List.length_take,size]
    have bound := suffix_fits ready live
    simp only [rowsOf,slot,indexRows,List.length_map,List.length_zipIdx] at bound
    have fits : (inputNames r idx).length ≤ Std.Usize.max := by
      rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with b | b <;> rw [b] <;> omega
    rw [eq,size] at count
    have same := congrArg UScalar.val count
    rw [Keys.host_index (valid.fits i mem),Keys.host_index fits] at same
    rw [same,Nat.min_eq_right fits]
  · contradiction

private theorem counted (valid : p.Valid r j) (ready : prepare r = .ok j)
    (t : Catalog) (table : LazyTable) (f : Hashes)
    (os : List Object) (sub : os ⊆ select j.source.input) :
    let ks := p.retained t table f r
    rowed ks os = ((os.flatMap (rowsOf r)).filter (present ks)).length := by
  let ks := p.retained t table f r
  change rowed ks os = _
  induction os with
  | nil => simp [rowed]
  | cons o os ih =>
    have live := sub (List.mem_cons_self ..)
    have smaller := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have one : ((o.fileSlot.bind ks).map (fun s => s.val.length)).getD 0 =
        ((rowsOf r o).filter (present ks)).length := by
      cases slot : o.fileSlot with
      | none => simp [rowsOf,slot]
      | some idx =>
        cases hit : ks idx with
        | none => simp [rowsOf,slot,indexRows,present,hit,List.filter_map,Function.comp_def]
        | some xs =>
          have len := length valid t table f ready live slot hit
          simp [rowsOf,slot,indexRows,present,hit,List.filter_map,Function.comp_def,len]
    rw [List.flatMap_cons,List.filter_append,List.length_append,← one,← smaller]
    simp [rowed]

theorem total (valid : p.Valid r j) (ready : prepare r = .ok j)
    (t : Catalog) (table : LazyTable) (f : Hashes) :
    let ks := p.retained t table f r
    rowed ks (select j.source.input) = selected ks r j ∧
      rowed ks (select j.source.input) ≤ (activeRows r j).length := by
  have eq := counted valid ready t table f _ (List.Subset.refl _)
  exact ⟨eq,eq.trans_le (List.length_filter_le ..)⟩

end LinkReference.Archive.Cache
