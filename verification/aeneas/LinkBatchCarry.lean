import LinkBatchPacked

/-! The first pass writes a tagged key at the unsorted suffix index.
Unkeyed positions are still uninitialized. Recover exactly that index
from the absolute symbol number stored in the scattered occurrence. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve OccData
namespace LinkReference.Batch
set_option maxHeartbeats 3300000

def carried (q : Keys.Label) : Option Std.U32 :=
  if Scatter.raw q != 0#u32 then some (Scatter.raw q ||| 0x80000000#u32) else none

def carries (d : NameData) (n : Std.Usize) (r : Request) (file : Nat) :=
  (labelsFor (d.route n) r file).map carried

def saveKey (d : NameData) (n : Std.Usize) (x : InputRow) : Result (Option Std.U32) := do
  let row ← d.readRow x
  let found ← Keys.visit n row
  let k := match found with
    | none => 0#u32
    | some (_,key) => key
  if k != 0#u32 then
    let word ← KeyNumbers.encode_key k
    ok (some word)
  else ok none

def slotIndex (r : Request) (file : Nat) (pos : Std.U32) : Result Std.Usize :=
  match inputHeader r file with
  | some (_,first) => UScalar.cast .Usize pos - Keys.hostIndex first
  | none => fail .panic

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {x : InputRow} {pos : Std.U32}

theorem save_key (fresh : d.Fresh n x) (index : x.index < 2^32) :
    saveKey d n x = ok (carried (d.route n x.spelling.bytes)) := by
  obtain ⟨hit,visit,eq⟩ := NameData.resolves index fresh
  rw [saveKey,d.read_row,bind_ok,visit,bind_ok,← eq]
  cases hit with
  | none => rfl
  | some pair =>
    obtain ⟨_,k⟩ := pair
    simp only [carried,Scatter.raw,Keys.label,Keys.tagged,bind_ok]
    by_cases zero : k = 0#u32 <;> simp [zero]

theorem PhysicalSlot.index (h : PhysicalSlot r x pos) :
    ∃ i, slotIndex r x.file pos = ok i ∧ i.val = x.index := by
  obtain ⟨ms,b,f,archive,hit,read,eq,_⟩ := h
  have small : pos.val < 2^32 := pos.bv.isLt
  have fit : firstNonlocal f ≤ Std.Usize.max := by
    rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with he | he <;> rw [he] <;> omega
  have first := Keys.host_index fit
  obtain ⟨i,call,val,_⟩ := Keys.returned (UScalar.sub_spec (x := UScalar.cast .Usize pos)
    (y := Keys.hostIndex (firstNonlocal f)) (by rw [Keys.wide,first]; omega))
  refine ⟨i,?_,?_⟩
  · rw [slotIndex,header_read archive hit read]
    exact call
  · rw [val,Keys.wide,first,eq,Nat.add_sub_cancel_left]

theorem carried_slot (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (data : d.Faithful n r j) (mem : x ∈ activeRows r j) (physical : PhysicalSlot r x pos) :
    ∃ i, slotIndex r x.file pos = ok i ∧ i.val = x.index ∧
      saveKey d n x = ok (carried (d.route n x.spelling.bytes)) ∧
      (carries d n r x.file)[i.val]? = some (carried (d.route n x.spelling.bytes)) := by
  obtain ⟨i,read,idx⟩ := physical.index
  refine ⟨i,read,idx,save_key (data.fresh _ mem) ((scan_active ready host).2 _ mem),?_⟩
  rw [idx,carries,labelsFor,List.getElem?_map,List.getElem?_map,active_slot mem]
  rfl

end LinkReference.Batch
