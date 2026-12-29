import DynFlow
import RelrByteStore

/-! The x86-64 .rela.plt tail of bald-output-dyn-relocs::write_iplt.
Flow checks the guard and RelaFields checks the operands at the Rust
call site. Here the enumeration and cursor are explicit. The initial
image can already contain JUMP_SLOT and TLSDESC records. -/
namespace DriverIpltRela
open Relr Relr.Dynamic Relr.Store Relr.Elf

structure Layout where
  offset : Nat
  pltSymbols : Nat
  tlsdesc : Option Nat
  igot : Nat

def Layout.start (l : Layout) := l.offset + (l.pltSymbols + l.tlsdesc.getD 0) * 24

def requests (g : Nat) (rs : List Nat) : List Emit.Request :=
  rs.indexed.map fun (i,r) => .iplt g i r

def writes (l : Layout) (rs : List Nat) :=
  Writer.stores (Emit.Mir.stores l.start (requests l.igot rs))

def selected {α : Type} (sec sections inDyn standalone nobits : Bool) (rs : List α) :=
  if Flow.CfgMir.iplt sec rs.isEmpty sections inDyn standalone nobits then rs else []

theorem selection {α : Type} (sec sections inDyn standalone nobits : Bool) (rs : List α) :
    selected sec sections inDyn standalone nobits rs =
      if sec && sections && !inDyn && !standalone && !nobits then rs else [] := by
  rw [selected,(Flow.ipltPartition ..).1]
  cases rs <;> simp

private theorem bounds (p : Nat) (xs : List Emit.Request) :
    ∀ w ∈ Writer.stores (Emit.Mir.stores p xs),
      p ≤ w.offset ∧ w.offset + w.bytes.length ≤ p + 24*xs.length ∧
      ∀ x ∈ w.bytes, x < 256 := by
  induction xs generalizing p with
  | nil => simp [Emit.Mir.stores,Writer.stores]
  | cons x xs ih =>
    rw [Emit.Mir.stores,Writer.stores,List.map_cons,List.forall_mem_cons,List.length_cons]
    constructor
    · refine ⟨Nat.le_refl _,?_,validBytes _ _ _⟩
      simp only [byteSize,Emit.constructor,List.length_cons,List.length_nil]
      omega
    · intro w mem
      obtain ⟨lo,hi,width⟩ := ih (p+24) w mem
      exact ⟨by omega,by omega,width⟩

private theorem outside (f : File) (ws : List Write) (i : Nat)
    (apart : ∀ w ∈ ws, i < w.offset ∨ w.offset + w.bytes.length ≤ i) :
    queue f ws i = f i := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    rw [queue_cons,ih _ (fun a m => apart a (List.mem_cons_of_mem _ m))]
    exact unchanged _ _ _ (apart w (by simp))

/-- Given space for the records and the GOT, build the file and reopen
each row with the ELF reader. No hypothesis about output bytes, distinct
resolvers, or the sign of the addend. -/
theorem emitted (l : Layout) (rs : List Nat) (b : ByteArray)
    (room : l.start + 24*rs.length ≤ b.size)
    (slots : l.igot + 8*rs.length ≤ 2^64)
    (addresses : ∀ r ∈ rs, r < 2^64) :
    ∃ out, ByteStore.batch b (writes l rs) = some out ∧ out.size = b.size ∧
      (∀ j, j < l.start ∨ l.start + 24*rs.length ≤ j → bytes out j = bytes b j) ∧
      ∀ i r, rs[i]? = some r → Tls.row out (l.start+24*i) (l.igot+i*8) 0 37 r := by
  have length : (requests l.igot rs).length = rs.length := by simp [requests]
  have range := bounds l.start (requests l.igot rs)
  rw [length] at range
  obtain ⟨out,ok⟩ := ByteStore.batchTotal b (writes l rs) (by
    intro w mem
    obtain ⟨_,hi,width⟩ := range w mem
    exact ⟨Nat.le_trans hi room,width⟩)
  obtain ⟨size,file⟩ := ByteStore.batchExact _ _ _ ok
  refine ⟨out,ok,size,?_,?_⟩
  · intro j away
    rw [file]
    apply outside
    intro w mem
    obtain ⟨lo,hi,_⟩ := range w mem
    omega
  · have valid : ∀ x ∈ requests l.igot rs, (Emit.expected x).valid := by
      intro x mem
      obtain ⟨⟨i,r⟩,hit,rfl⟩ := List.mem_map.mp mem
      have lt := (List.mem_indexed hit).1
      exact ⟨by simp only [Emit.expected]; omega,by simp only [Emit.expected]; decide,
        addresses r (List.snd_mem_of_mem_indexed hit)⟩
    have rows := Emit.relocations out l.start (requests l.igot rs) (bytes b) []
      (by simp) (by rw [file,List.append_nil]; rfl) valid
    intro i r hit
    exact rows i (.iplt l.igot i r) (by
      simp [requests,List.indexed,List.getElem?_indexedFrom,hit])

#print axioms selection
#print axioms emitted
end DriverIpltRela
