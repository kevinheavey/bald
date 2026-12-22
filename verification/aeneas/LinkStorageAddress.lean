import LinkStorageValues
import LinkNativeSections
import LinkReferenceWinnerRow

/-! Read the output base and offset for a retained COMMON symbol. The
reference layout has a packed row. An independent placement from the
image auditor can instead give each contribution its own base. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkLayout LinkPlan LinkObjects LinkResolve LinkReference.Packing
namespace LinkReference.Storage
set_option maxHeartbeats 2000000

def address (t : Native.SectionMap) (l : Layout) (sid : Nat) : Result Std.U64 :=
  match t.entries.find? (fun e => e.id == sid) with
  | none => CommonPack.value (scalar (atId l sid).address) 0#u64
  | some e =>
    match t.bases[e.output]? with
    | none => fail .panic
    | some a => CommonPack.value (scalar a) (scalar e.offset)

private theorem value_ok (base offset : Nat) (small : base + offset < 2^64) :
    CommonPack.value (scalar base) (scalar offset) = ok (scalar (base+offset)) := by
  have b := Native.scalar_ok (n := base) (by change base < 2^64; omega)
  have o := Native.scalar_ok (n := offset) (by change offset < 2^64; omega)
  obtain ⟨y,run,val⟩ := resolved (scalar base) (scalar offset) (by rw [b,o]; exact small)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [val,b,o,Native.scalar_ok small]))

private theorem address_ok {t : Native.SectionMap} {l : Layout} (valid : t.Valid l)
    (sid : Nat) (small : (atId l sid).address < 2^64) :
    address t l sid = ok (scalar (atId l sid).address) := by
  unfold address
  cases found : t.entries.find? (fun e => e.id == sid) with
  | none => exact value_ok _ 0 small
  | some e =>
    have id : e.id = sid := by simpa using List.find?_some found
    obtain ⟨a,slot,eq⟩ := valid.2 e (List.mem_of_find?_eq_some found)
    rw [id] at eq
    simp only [slot,← eq]
    exact value_ok _ _ (by rwa [eq])

variable {r : Request} {j : Job} {out : ByteArray} {l : Layout} {a : Site} {k : Nat} {d : Defn}

private theorem allocated (ready : prepare r = .ok j) (win : lookup j.source.input k = some d)
    (kind : d.sectionId % LinkIndex.stride = inputCommon) :
    ∃ c ∈ allocations (unmasked j.source.input), d = c.defn := by
  rcases (winner_origin ready win).2 with ⟨v,_,rfl⟩ | ⟨_,_,idx,b,f,i,s,_,_,rows,_,_,_,_,whereAt,rfl⟩ | h
  · simp [Assignment.defn,inputCommon] at kind
  · change (s.sect + LinkIndex.stride * idx) % LinkIndex.stride = inputCommon at kind
    unfold LinkIndex.stride inputCommon at kind
    rcases whereAt with abs | ⟨_,slot,_⟩
    · unfold inputAbs at abs; omega
    have lt := Nat.lt_trans (Array.getElem?_eq_some_iff.mp slot).choose rows.2.1
    omega
  · exact h

theorem target_ok (ready : prepare r = .ok j) (image : Implements j l out)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (win : lookup j.source.input k = some d) (kind : d.sectionId % LinkIndex.stride = inputCommon) :
    address (Native.mapFor j l) l d.sectionId = ok (scalar (target l d)) := by
  obtain ⟨c,mem,rfl⟩ := allocated ready win kind
  have kept := retains_target ready live named win
  have bound := image.1.extent (common_part ready image mem kept)
  change (atId l c.defn.sectionId).address + c.size < 2^47 at bound
  exact address_ok (Native.valid ready image) _ (by omega)

theorem packed_target (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (win : lookup j.source.input k = some d) (kind : d.sectionId % LinkIndex.stride = inputCommon) :
    ∃ s ∈ slots j, (Native.mapFor j (layout j)).entries.find? (fun e => e.id == d.sectionId)
      = some (Native.reference s) := by
  obtain ⟨c,mem,rfl⟩ := allocated ready win kind
  have kept := retains_target ready live named win
  obtain ⟨s,hit,eq⟩ := slot_for (common_part ready image mem kept)
  exact ⟨s,hit,by simpa only [eq,commonPart] using Native.packed ready image hit⟩

end LinkReference.Storage
