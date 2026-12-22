import LinkNativeMap
import OutputIndex

/-! Use the packed output sections first. An input absent from the
plan uses one shared zero base and its observed address as offset.
The output index bound is independent of the input section count. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkPlan LinkObjects
namespace LinkReference.Native
set_option maxHeartbeats 2000000

/-- Leave the shared zero entry below the first reserved u32 output index.
The four mandatory directory records already reserve enough space. -/
def SectionMap.addresses (t : SectionMap) := t.bases.take 0xfffffffb ++ [0]

def SectionMap.entry (t : SectionMap) (l : Layout) (file i : Nat) : Entry :=
  let id := i + LinkIndex.stride * file
  match t.entries.find? (fun e => e.id == id) with
  | some e => e
  | none => ⟨id,t.bases.length,(atId l id).address⟩

theorem width (t : SectionMap) : t.addresses.length ≤ 0xfffffffc := by
  simp [SectionMap.addresses]

theorem lookup {t : SectionMap} {l : Layout} (valid : t.Valid l) (file i : Nat) :
    let e := t.entry l file i
    ∃ addr, t.addresses[e.output]? = some addr ∧
      addr + e.offset = (atId l (i + LinkIndex.stride * file)).address := by
  dsimp only [SectionMap.entry,SectionMap.addresses]
  rw [List.take_of_length_le valid.1]
  cases found : t.entries.find? (fun e => e.id == i + LinkIndex.stride * file) with
  | none =>
    refine ⟨0,?_,?_⟩ <;> simp
  | some row =>
    have id : row.id = i + LinkIndex.stride * file := by simpa using List.find?_some found
    obtain ⟨addr,read,total⟩ := valid.2 row (List.mem_of_find?_eq_some found)
    rw [id] at total
    exact ⟨addr,(List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose).trans read,total⟩

/-- All selected input contributions use the packed rows in the actual table. -/
theorem selected {r : Request} {j : Job} {out : ByteArray}
    (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    {s : Slot} (hit : s ∈ slots j) {file i : Nat} (id : s.part.block.id = i + LinkIndex.stride * file) :
    (mapFor j (layout j)).entry (layout j) file i = reference s := by
  simp only [SectionMap.entry,← id,packed ready image hit]

open OutputIndex.PlacementTarget.Insts.CoreConvertFromOutputSectionId

def encode (i : Nat) : Std.U32 :=
  match («from» (scalar i)).match with
  | .ok p => p
  | _ => 0#u32

/-- Exactly the last three 32-bit output indices collide with
the MERGE, EH_FRAME and DROPPED placement sentinels. -/
theorem encoding {i : Nat} (fit : i < 2^32) :
    (2 < (encode i).val ↔ i < 0xfffffffd) ∧ (~~~ (encode i)).val = i := by
  have run : «from» (scalar i) = ok (~~~ (scalar i : Std.U32)) := by
    simp [«from»,OutputIndex.bald_layout_merge_types.OutputSectionId.impl.get,lift]
  have val : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  rw [encode,run]
  change (2 < (~~~ (BitVec.ofNat 32 i)).toNat ↔ _) ∧ (~~~ (~~~ (BitVec.ofNat 32 i))).toNat = i
  rw [BitVec.toNat_not,BitVec.not_not,val]
  omega

theorem encode_ok {i : Nat} (small : i < 0xfffffffd) :
    2 < (encode i).val ∧ (~~~ (encode i)).val = i := by
  obtain ⟨ordinary,decoded⟩ := encoding (show i < 2^32 by omega)
  exact ⟨ordinary.mpr small,decoded⟩

end LinkReference.Native
