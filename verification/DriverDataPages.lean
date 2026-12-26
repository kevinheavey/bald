import DriverDataPagesSplit
import DriverDataSplitLayout

/-! The prepared GNU reference image. The statements concern placement
and permission-bearing segments, before output or a Rust implementation. -/
namespace DriverDataPages
open Relr Relr.Dynamic.Place SystemLink
open LinkReference LinkReference.Equivalence LinkReference.Equivalence.DriverGnuDomain
open DataSplit
open DriverRouteEvidence.Witness (args o1)
open DriverSignedDisp (pc)
open DriverLoadPages (segment)

def header : Load := ⟨0x400000,0,0x400000,4,288,288,[]⟩
def text : Load := ⟨0x401000,4096,0x401000,5,9,9,[]⟩
def data : Load := ⟨0x402000,8192,0x402000,6,2,2,[]⟩

/-- Enumerate all nonempty contributions, including the provider's
one-byte text even though its symbol now denotes data. -/
def contributions (x : Image) :=
  x.plan.atoms.toList.zipIdx.filterMap fun (a,i) =>
    if a.data.size = 0 then none else
      some (i,a.file,a.data.index,a.data.flags,x.layout.atoms[i]?,
        x.layout.offsets[i]?,a.data.size)

structure Facts (x : Image) : Prop where
  machine : x.machine = .x86
  fixed : x.plan.options.kind = .exec
  static : x.plan.options.static = true
  base : x.layout.base = 0x400000
  size : x.layout.fileEnd = 8194
  table : loadsOf x.layout = [header,text,data]
  alignment : (x.layout.segments.toList.filter (·.kind == 1)).map (·.align) =
    [4096,4096,4096]
  live : contributions x =
    [(0,0,1,6,some 0x401000,some 4096,8),(1,0,3,3,some 0x402000,some 8192,1),
     (3,1,1,6,some 0x401008,some 4104,1),(4,1,2,3,some 0x402001,some 8193,1)]
  relocation : x.fields.toList.map (fun f =>
    (f.atom,f.reloc.code,f.reloc.addend,f.addr,f.rule,f.value)) =
    [(0,2,-4,0x401003,pc,0xffa)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
theorem facts : Facts image := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide_cbv⟩

theorem bounds : Bounds (loadsOf image.layout) image.layout.base image.layout.fileEnd := by
  rw [facts.table,facts.base,facts.size]
  constructor
  · decide
  · decide
  · simp [header,text,data]
  · simp [header,text,data]

theorem separated : Split (loadsOf image.layout) 0x400000 8194 text data
    0x401000 8 0x401008 1 0x401003 0x402000 0xffa := by
  have h := bounds
  rw [facts.base,facts.size] at h
  exact h.split (rx := text) (rw := data) (caller := 0x401000) (len := 8)
    (provider := 0x401008) (count := 1) (field := 0x401003) (data := 0x402000)
    (by rw [facts.table]; simp) rfl (by rw [facts.table]; simp) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Page slack is included. In particular, the last address before
0x402000 still belongs solely to RX. -/
theorem rounded :
    low text = 0x401000 ∧ high text = 0x402000 ∧
    low data = 0x402000 ∧ high data = 0x403000 ∧
    (∀ p, 0x401000 ≤ p → p < 0x402000 → (loadsOf image.layout).filter (covers p) = [text]) ∧
    (∀ p, 0x402000 ≤ p → p < 0x403000 → (loadsOf image.layout).filter (covers p) = [data]) :=
  ⟨rfl,rfl,rfl,rfl,fun _ lo hi => owner bounds.ordered separated.code.1 lo hi,
    fun _ lo hi => owner bounds.ordered separated.writable.1 lo hi⟩

/-- Evaluate the permission test directly on layout rows, independently
of any reader success. The two-byte data span cannot hold a startup word. -/
theorem rights (v : View) :
    let xs := loadsOf image.layout
    let w := {v with access := xs.map fun l => (segment l,l.flags,4096)}
    Access w xs ∧ w.allows 5 0x401000 9 = true ∧ w.allows 2 0x401000 1 = false ∧
    w.allows 6 0x402000 2 = true ∧ w.allows 1 0x402001 1 = false ∧
    w.allows 2 0x402000 8 = false := by
  rw [facts.table]
  exact ⟨access_map v _ (fun _ => 4096),rfl,rfl,rfl,rfl,rfl⟩

/-- Packing the same RW payload immediately after code preserves
disjoint byte ranges and offset congruence but destroys page ownership. -/
theorem packedControl :
    let packed := {data with v := 0x401009, p := 0x401009, f := 4105}
    text.v + text.mem ≤ packed.v ∧ packed.v % 4096 = packed.f % 4096 ∧
    [header,text,packed].filter (covers 0x401009) = [text,packed] := by
  decide +kernel

theorem target :
    let xs := loadsOf image.layout
    let rip : Int := 0x401003 + 4
    let dest := (rip + signExtend 32 0xffa).toNat
    dest = 0x402001 ∧ dest ≠ 0x402000 ∧
    Mapping.mapRange (xs.map segment) 8194 dest 1 = some 8193 ∧
    Mapping.mapRange (xs.map segment) 8194 0x402000 1 = some 8192 ∧
    (∀ p, Mapping.offsetOf (xs.map segment) p = some 8193 → p = dest) ∧
    (∀ p, Mapping.offsetOf (xs.map segment) p = some 8192 → p = 0x402000) := by
  have h := bounds.valid
  rw [facts.size] at h
  have a := separated.first.1
  have b := separated.second.1
  exact ⟨rfl,by decide,b,a,fun _ hp => Mapping.offsetOf_injective h hp (Mapping.mapRange_sound b).1,
    fun _ hp => Mapping.offsetOf_injective h hp (Mapping.mapRange_sound a).1⟩

theorem witness : Domain files args ∧ AsksSystemFor inv files args program ∧
    ¬ Excused program ∧ CrossFile program ∧ prepare o1 inputs = .ok image ∧
    Placed image ∧ Facts image ∧ Split (loadsOf image.layout) 0x400000 8194 text data
      0x401000 8 0x401008 1 0x401003 0x402000 0xffa :=
  ⟨member,asks,unexcused,crossFile,prepares,placed,facts,separated⟩

#print axioms witness
#print axioms rounded
#print axioms rights
#print axioms packedControl
#print axioms target
end DriverDataPages
