import DriverStartArrayPair
import DriverBaseIndexLayout
import DriverBssBoundary
import DriverOwesJoinStatic

namespace SystemLink.Meaning.DriverStartArrayPair
open DriverCtorOrder Stages.DriverBaseIndex LinkReference.Equivalence

variable {c : Case} {x : Image} {p : Selection} {v : View} {b : ByteArray} {name : String}

/-- The order is computed from the selection. The image supplies addresses
by atom number, before ofLayout builds the (file, section) index. -/
structure Block (x : Image) (c : Case) (name : String) : Prop where
  start : s!"__{name}_start" ∈ DriverBssBoundary.names x
  stop : s!"__{name}_end" ∈ DriverBssBoundary.names x
  size : x.layout.size ("." ++ name) = 8*(inputs c name).length
  aligned : x.layout.addr ("." ++ name) % 8 = 0
  files : (inputs c name).Pairwise fun i j => c.program.atoms[i]!.file ≤ c.program.atoms[j]!.file
  shape : ∀ i ∈ inputs c name, included c.program i = true ∧
    (c.data i).size = 8 ∧ (c.data i).align = 8
  slots : ∀ k (hk : k < (ordered c name).length),
    x.layout.atoms[(ordered c name)[k]]! = x.layout.addr ("." ++ name) + 8*k

private theorem edge (w : c.places = ofLayout x p v b) {n : String}
    (mem : n ∈ DriverBssBoundary.names x) : c.places.edge[n]? = some (x.boundary n) := by
  rw [w]
  exact (DriverBssBoundary.lookup x b c.file n).trans (ite_eq_left mem)

theorem Block.layout (h : Block x c name) (w : c.places = ofLayout x p v b)
    (atoms : c.program.atoms = x.plan.atoms)
    (distinct : ((List.range c.program.atoms.size).map (key c.program)).Nodup)
    (free : x.layout.defined = {})
    (array : name = "preinit_array" ∨ name = "init_array" ∨ name = "fini_array") :
    Layout c name (x.layout.addr ("." ++ name)) := by
  refine ⟨?_,?_,h.aligned,h.files,fun i hi => (h.shape i hi).2,?_⟩
  · rw [edge w h.start]
    rcases array with rfl|rfl|rfl
    · change some (x.boundary "__preinit_array_start") = some (x.layout.addr ".preinit_array")
      simp only [Image.boundary,free,Std.HashMap.getElem?_empty]
    · change some (x.boundary "__init_array_start") = some (x.layout.addr ".init_array")
      simp only [Image.boundary,free,Std.HashMap.getElem?_empty]
    · change some (x.boundary "__fini_array_start") = some (x.layout.addr ".fini_array")
      simp only [Image.boundary,free,Std.HashMap.getElem?_empty]
  · rw [edge w h.stop,← h.size]
    rcases array with rfl|rfl|rfl
    · change some (x.boundary "__preinit_array_end") = some (x.layout.stop ".preinit_array")
      simp only [Image.boundary,free,Std.HashMap.getElem?_empty]
    · change some (x.boundary "__init_array_end") = some (x.layout.stop ".init_array")
      simp only [Image.boundary,free,Std.HashMap.getElem?_empty]
    · change some (x.boundary "__fini_array_end") = some (x.layout.stop ".fini_array")
      simp only [Image.boundary,free,Std.HashMap.getElem?_empty]
  intro k hk
  let i := (ordered c name)[k]
  have hi : i ∈ inputs c name := List.mem_mergeSort.mp (List.getElem_mem hk)
  have base : c.places.base.Equiv (Stages.bases c.program (enumerate c.program fun j => x.layout.atoms[j]!)) := by
    rw [w]
    exact constructed x c.program v b atoms
  rw [address,base.getElem?_eq,← h.slots k hk]
  apply (indexed distinct (fun j => x.layout.atoms[j]!)).lookup _ _ |>.mpr
  exact ⟨i,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨(List.mem_filter.mp hi).1,(h.shape i hi).1⟩,rfl⟩,rfl⟩

/-- Without a script, the resolver interval comes from .rela.plt, even
when there is no section and both endpoints default to zero. -/
theorem fromImage (w : c.places = ofLayout x p v b) (opts : c.options = x.plan.options)
    (static : x.plan.options.static = true) (free : x.layout.defined = {})
    (opened : File.open b c.places.startup = .ok c.file)
    (kind : c.view.kind = 2) (bare : c.view.interp = none)
    (arrays : StaticNoDynamic.EmptyArrays c ∨ DriverCtorOrder.Arrays c)
    (live : x.layout.size ".rela.plt" ≠ 0 →
      "__rela_iplt_start" ∈ DriverBssBoundary.names x ∧ "__rela_iplt_end" ∈ DriverBssBoundary.names x ∧
      DriverStartupWords.Rows b (x.layout.addr ".rela.plt") (x.layout.stop ".rela.plt")) :
    Pair c := by
  have range : c.places.startup = some (x.layout.addr ".rela.plt",x.layout.stop ".rela.plt") := by
    rw [w]
    change x.startup = _
    simp only [Image.startup,static,ite_true,Image.boundary,free,Std.HashMap.getElem?_empty]
  have read := opened
  rw [range] at read
  refine pair (by rw [opts,static]) opened range ?_
    ((DriverNoInterpreter.noInterp_iff read).mp bare) ?_ arrays ?_
  · rw [Short.num_eq,← (DriverStaticTableJoin.reads (c := c) read).1.kind,kind]
  · rw [w]
    change (if x.plan.options.static then 0 else x.tables.rows.size) = 0
    rw [ite_eq_left static]
  intro ne
  obtain ⟨lo,hi,rows⟩ := live (fun zero => ne (by rw [SystemLink.Layout.stop,zero,Nat.add_zero]))
  refine ⟨?_,?_,rows⟩
  · simp only [edge w lo,Image.boundary,free,Std.HashMap.getElem?_empty,static,ite_true]
  · simp only [edge w hi,Image.boundary,free,Std.HashMap.getElem?_empty,static,ite_true]

set_option maxHeartbeats 1500000 in
/-- Retain only the unrelated contents obligations, also for live IPLT. -/
theorem Pair.delivers (h : Pair c) (rest : DriverOwesJoin.Contents c) :
    Delivers Stage.tables c ∧ Delivers Stage.contents c := by
  refine ⟨h.tables,?_⟩
  intro x mem own
  simp only [Case.conditions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; dsimp only at own; revert own; decide)
    | exact rest.sections
    | exact rest.routines
    | exact rest.edges
    | exact h.applied
    | exact h.written
    | exact rest.slots
    | exact rest.featured
    | exact rest.resolvers
    | exact rest.guarded

#print axioms Block.layout
#print axioms fromImage
#print axioms Pair.delivers
end SystemLink.Meaning.DriverStartArrayPair
