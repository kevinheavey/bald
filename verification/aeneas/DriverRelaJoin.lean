import DriverRelaResolversOrder
import DriverRelaCursorRows
import DynWire

/-! The x86-64 JMPREL arm of write_iplt. Physical key order fixes both the
allocation and the resolver vector. Compare the signed RELA record sink
with the cursor projection on the same initial file. -/
namespace DriverRelaJoin
open Relr Relr.Dynamic DriverIpltRela DriverRelaResolvers DriverRelaCursor

abbrev Address := Fin (2^64)

/-- Inputs projected from configure_plt_relocations, configure_ifunc_sections
and bald-output-dyn. The two bases are from the selected output sections.
Only the count of a successful TLSDESC plan matters for this writer. -/
structure Inputs (K : Type) where
  keys : List K
  pltSyms : List Nat
  tlsdescCount : Nat
  offset : Nat
  igot : Nat

variable {K : Type}

def Inputs.layout (d : Inputs K) : Layout :=
  ⟨d.offset,d.pltSyms.length,if d.tlsdescCount = 0 then none else some d.tlsdescCount,d.igot⟩

/-- The allocator counts IFUNCs before descriptors. The writer skips
descriptors before starting the IFUNC loop. -/
def Inputs.tableEnd (d : Inputs K) :=
  d.offset + (d.pltSyms.length + d.keys.length + d.tlsdescCount) * (Wire.layout .X86_64).step

def Inputs.igotEnd (d : Inputs K) :=
  d.igot + d.keys.length * (Wire.layout .X86_64).t.width

theorem allocation (d : Inputs K) :
    extent d.layout d.keys.length = d.tableEnd ∧
    d.layout.start + 24*d.keys.length = d.tableEnd ∧
    d.layout.igot + 8*d.keys.length = d.igotEnd := by
  simp only [extent,Layout.start,Inputs.layout,Inputs.tableEnd,Inputs.igotEnd,Wire.layout]
  split <;> simp only [Option.getD] <;> omega

/-- Igot.record casts the raw u64 to i64, preserving all its bits. -/
def record (g i : Nat) (r : Address) : Wire.Record :=
  ⟨g + i * (Wire.layout .X86_64).t.width, (Wire.layout .X86_64).codes.irel,
    if r.val < 2^63 then (r.val : Int) else (r.val : Int) - 2^64⟩

theorem operands (g i : Nat) (r : Address) :
    Wire.Mir.words (Wire.layout .X86_64).t (record g i r) =
      Emit.Mir.fields (.iplt g i r.val) := by
  change [g+i*8,37,((record g i r).addend % 2^64).toNat] = [g+i*8,37,r.val]
  have := r.isLt
  simp only [record,List.cons.injEq]
  split <;> simp <;> omega

def records (g : Nat) (rs : List Address) :=
  rs.indexed.map fun (i,r) => record g i r

private theorem sameStores (g p : Nat) (rs : List Address) :
    Wire.stores .X86_64 p (records g rs) =
      Emit.Mir.stores p (DriverIpltRela.requests g (rs.map (·.val))) := by
  have indexed : (rs.map (·.val)).indexed =
      rs.indexed.map (fun (i,r) => (i,r.val)) := by
    simp [List.indexed,List.indexedFrom,List.zipIdx_map,Function.comp_def]
  rw [records,DriverIpltRela.requests,indexed,List.map_map]
  generalize rs.indexed = xs
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,Wire.stores,Emit.Mir.stores,operands,ih]
    rfl

def Published (m : Mode) (d : Inputs K) (raw : K → Option Address) (b : ByteArray) : Prop :=
    ∃ rs ops out, d.keys.mapM raw = some rs ∧
      initial m d.layout = some d.layout.start ∧
      run m d.layout b.size (rs.map (·.val)) = some (ops,d.tableEnd) ∧
      Wire.run .X86_64 b.size d.layout.start (records d.igot rs) = ⟨ops,d.tableEnd,none⟩ ∧
      ByteStore.batch b (Writer.stores ops) = some out ∧ out.size = b.size ∧
      (∀ j, j < d.layout.start ∨ d.tableEnd ≤ j → Elf.bytes out j = Elf.bytes b j) ∧
      ∀ i k, d.keys[i]? = some k → ∃ r, raw k = some r ∧
        (records d.igot rs)[i]? = some (record d.igot i r) ∧
        Wire.Typed (record d.igot i r) ∧
        Tls.row out (d.layout.start+24*i) (d.igot+i*8) 0 37 r.val

/-- No supplied resolver sequence, first cursor, copy list or readback.
The remaining bounds are on the allocated sections and host file. -/
theorem joined (m : Mode) (d : Inputs K) (raw : K → Option Address) (b : ByteArray)
    (resolved : ∀ k ∈ d.keys, ∃ r, raw k = some r)
    (file : d.tableEnd ≤ b.size) (host : b.size < 2^64) (got : d.igotEnd ≤ 2^64) :
    Published m d raw b := by
  unfold Published
  obtain ⟨rs,built⟩ := complete resolved
  obtain ⟨len,order⟩ := collected built
  obtain ⟨endEq,span,slots⟩ := allocation d
  let vals := rs.map (·.val)
  have count : vals.length = d.keys.length := by simp [vals,len]
  have room : extent d.layout vals.length ≤ b.size := by rw [count,endEq]; exact file
  have startEq := start m d.layout vals.length (Nat.lt_of_le_of_lt room host)
  have last : d.layout.start + 24*(DriverIpltRela.requests d.igot vals).length = d.tableEnd := by
    simpa [DriverIpltRela.requests,count] using span
  have ran := copies m b.size d.layout.start (DriverIpltRela.requests d.igot vals)
    (by rw [last]; exact file) host
  rw [last] at ran
  obtain ⟨out,wrote,size,frame,read⟩ := emitted d.layout vals b (by omega) (by omega) (by
    intro a mem
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    exact r.isLt)
  rw [count,span] at frame
  refine ⟨rs,_,out,built,startEq,?_,?_,wrote,size,frame,?_⟩
  · rw [run,startEq]
    exact ran
  · have finish : d.layout.start + (Wire.layout .X86_64).step*(records d.igot rs).length =
        d.tableEnd := by simpa [records,len,Wire.layout] using span
    rw [Wire.complete _ _ _ _ (by intro r _; exact fun h => nomatch h)
      (by rw [finish]; exact file) host,finish,sameStores]
    rfl
  · intro i k hit
    obtain ⟨r,found⟩ := resolved k (List.mem_of_getElem? hit)
    have at_ : rs[i]? = some r := by rw [order,hit]; exact found
    refine ⟨r,found,?_,?_,read i r.val (by simp [vals,at_])⟩
    · simp [records,List.indexed,List.getElem?_indexedFrom,at_]
    · have lt := (List.getElem?_eq_some_iff.mp hit).1
      have := r.isLt
      simp only [Wire.Typed,record,Wire.layout]
      unfold Inputs.igotEnd at got
      simp only [Wire.layout] at got
      split <;> omega

#print axioms allocation
#print axioms operands
#print axioms joined
end DriverRelaJoin
