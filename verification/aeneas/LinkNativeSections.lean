import LinkNativeMap
import OutputIndex

/-! Use the packed output sections first. For an input section with no
entry, retain the old one-section view after this shared prefix. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkPlan LinkObjects
namespace LinkReference.Native
set_option maxHeartbeats 2000000

def SectionMap.addresses (t : SectionMap) (l : Layout) (file n : Nat) :=
  t.bases.take 0xff00 ++ (List.range n).map (fun i => (atId l (i + LinkIndex.stride * file)).address)

def SectionMap.entry (t : SectionMap) (file i : Nat) : Entry :=
  let id := i + LinkIndex.stride * file
  (t.entries.find? (fun e => e.id == id)).getD ⟨id,t.bases.length+i,0⟩

theorem width (t : SectionMap) (l : Layout) (file : Nat) {n : Nat} (small : n ≤ 0xff00) :
    (t.addresses l file n).length ≤ 2*0xff00 := by
  simp only [SectionMap.addresses,List.length_append,List.length_take,List.length_map,List.length_range]
  omega

theorem lookup {t : SectionMap} {l : Layout} (valid : t.Valid l) (file : Nat)
    {i n : Nat} (inside : i < n) :
    let e := t.entry file i
    ∃ addr, (t.addresses l file n)[e.output]? = some addr ∧
      addr + e.offset = (atId l (i + LinkIndex.stride * file)).address := by
  dsimp only [SectionMap.entry,SectionMap.addresses]
  rw [List.take_of_length_le valid.1.le]
  cases found : t.entries.find? (fun e => e.id == i + LinkIndex.stride * file) with
  | none =>
    refine ⟨_,?_,rfl⟩
    simp [inside]
  | some row =>
    have id : row.id = i + LinkIndex.stride * file := by simpa using List.find?_some found
    obtain ⟨addr,read,total⟩ := valid.2 row (List.mem_of_find?_eq_some found)
    rw [id] at total
    exact ⟨addr,(List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose).trans read,total⟩

/-- All selected input contributions use the packed rows in the actual table. -/
theorem selected {r : Request} {j : Job} {out : ByteArray}
    (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    {s : Slot} (hit : s ∈ slots j) {file i : Nat} (id : s.part.block.id = i + LinkIndex.stride * file) :
    (mapFor j (layout j)).entry file i = reference s := by
  simp only [SectionMap.entry,← id,packed ready image hit,Option.getD_some]

open OutputIndex.PlacementTarget.Insts.CoreConvertFromOutputSectionId

def encode (i : Nat) : Std.U32 :=
  match («from» (scalar i)).match with
  | .ok p => p
  | _ => 0#u32

theorem encode_ok {i : Nat} (small : i < 2*0xff00) :
    2 < (encode i).val ∧ (~~~ (encode i)).val = i := by
  have run : «from» (scalar i) = ok (~~~ (scalar i : Std.U32)) := by
    simp [«from»,OutputIndex.bald_layout_merge_types.OutputSectionId.impl.get,lift]
  have fit : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [encode,run]
  change 2 < (~~~ (BitVec.ofNat 32 i)).toNat ∧ (~~~ (~~~ (BitVec.ofNat 32 i))).toNat = i
  rw [BitVec.toNat_not,BitVec.not_not,fit]
  omega

end LinkReference.Native
