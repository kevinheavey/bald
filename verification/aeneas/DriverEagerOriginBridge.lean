import DriverEagerOrigin
import DriverDirectOriginsStage
import ParseOrigin

/-! Relate the MIR projection of the eager caller (verification/parse_origin.py)
to the functional translations of its callees. The catalogs generate distinct
Origin types for the parser, the origin crate and the stage. -/
open Aeneas Aeneas.Std Result
namespace DriverEagerOrigin

def words (o : bald_input_origin.Origin) : ParseOrigin.Origin :=
  ⟨o.archive_name_len.bv,o.rank.bv,o.extraction_order.bv⟩

/-- For arbitrary old words, the projected write uses the result of the
translated setter. The length assertion is checked on both sides. -/
theorem setters (o : bald_input_origin.Origin) (len rank : Std.U32) :
    (if len < 2147483648#u32 then
      ∃ mid tag, o.with_archive_name_len len = ok mid ∧ mid.with_rank rank = ok tag ∧
        ParseOrigin.withArchive (words o) len.bv = some (words mid) ∧
        ParseOrigin.withRank (words mid) rank.bv = words tag ∧
        tag.extraction_order = o.extraction_order ∧ tag.rank = rank
    else o.with_archive_name_len len = fail .assertionFailure ∧
      ParseOrigin.withArchive (words o) len.bv = none) := by
  rw [archive_exact]
  unfold ParseOrigin.withArchive
  split
  · rename_i lt
    rw [ite_eq_left (show len.bv < 2147483648 from lt)]
    refine ⟨_,_,rfl,rank_exact _ _,rfl,rfl,rfl,rfl⟩
  · rename_i ge
    rw [ite_eq_right (show ¬len.bv < 2147483648 from ge)]
    exact ⟨rfl,rfl⟩

open bald_input_parse

variable {σ : Type} [bald_input_parse.Foreign σ] [Calls σ]

def fromParser (a : bald_input_types.ObjectFile (σ := σ)) : _root_.bald_input_origin.Origin :=
  ⟨a.origin.archive_name_len,a.origin.rank,a.origin.extraction_order⟩

/-- Reassemble field 7 from the value returned by the projection. The
payload is the entire pre-write object, including name, data and storage. -/
def updated (out : bald_input_types.ObjectFile (σ := σ) × ParseOrigin.Origin) :=
  { out.1 with origin := ⟨⟨out.2.prefixBits⟩,⟨out.2.rank⟩,⟨out.2.order⟩⟩ }

/-- Use the returned object itself as the payload. Its initial origin
comes from object_file, not from the rank supplied to the eager caller. -/
theorem eager {par storage options nm d a}
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (len rank : Std.U32) (small : len < 2147483648#u32) :
    ∃ native mid tag, bald_input_storage.native_names.LinkStorage.has_native_name storage nm = ok native ∧
      ParseOrigin.objectFile (some a) native = some (a,words (fromParser a)) ∧
      (fromParser a).with_archive_name_len len = ok mid ∧ mid.with_rank rank = ok tag ∧
      ParseOrigin.eager (some a) native len.bv rank.bv = some (a,words tag) ∧
      _root_.bald_input_origin.Origin.impl.archive_name_len tag = ok len ∧
      words tag = ParseOrigin.supplied native len.bv rank.bv ∧
      updated (a,words tag) = { a with origin :=
        ⟨if native then len ||| 2147483648#u32 else len,rank,a.origin.extraction_order⟩ } := by
  obtain ⟨_,_,native,query,init⟩ := DriverDirectOrigins.object_origin run
  have first : ParseOrigin.objectFile (some a) native = some (a,words (fromParser a)) := by
    unfold fromParser
    rw [init]
    cases native <;> rfl
  obtain ⟨mid,tag,archive,ranked,prefixWrite,rankWrite,_,_⟩ :=
    ite_eq_left small ▸ setters (fromParser a) len rank
  have result : ParseOrigin.eager (some a) native len.bv rank.bv = some (a,words tag) := by
    simp [ParseOrigin.eager,first,prefixWrite,rankWrite]
  have supplied : words tag = ParseOrigin.supplied native len.bv rank.bv := (ParseOrigin.member_origin result).2.2
  refine ⟨native,mid,tag,query,first,archive,ranked,result,?_,supplied,?_⟩
  · rw [length_exact]
    exact congrArg Result.ok (congrArg (fun b => (⟨b⟩ : Std.U32)) (ParseOrigin.member_length result))
  · rw [supplied,init]
    cases native <;> rfl

#print axioms setters
#print axioms eager

end DriverEagerOrigin
