import DriverPcItemsGuards
import DriverPcItemsEntry
import DriverPcItemsDetails
import DriverPcItemsClasses

/-! The classifier-to-assignment boundary of the ordinary GNU pair.
The index in each observation list is the original ELF shndx, including
the skipped RELA entry. No observation is supplied by a caller. This is
pointwise in the input rows. The iterator, the effect of calling the sink
and the ordering of its consumers belong to the dispatcher. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcHosts DriverPcHosts.Geometry
open Relr.Elf (number bytes)
namespace DriverPcItems
open Mir
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The section_name projection on the original section-name table.
Geometry.Reads additionally checks the bounds and NUL at the end of
each name that reaches that call. -/
def nameAt (b : ByteArray) (i : Nat) : List Nat :=
  let h := header b i
  let t := header b (number b 62 2)
  ((List.range (t.sh_size.val - h.sh_name.val)).map fun j =>
    bytes b (t.sh_offset.val + h.sh_name.val + j)).takeWhile (· != 0)

def rowAt (b : ByteArray) (file i : Nat) : Row :=
  let h := header b i
  ⟨file,i,nameAt b i,h.sh_flags.val,h.sh_type.val,h.sh_entsize.val,h.sh_size.val,
    h.sh_addralign.val,named ((classes b)[i]?.getD 0),false⟩

def rows (b : ByteArray) (file : Nat) :=
  (List.range (number b 60 2)).map fun i => rowAt b file i

theorem original : rows PC.first 0 = aRows ∧ rows LinkShared.second 1 = bRows := by
  simp only [rows,rowAt,classes_first,classes_second]
  decide +kernel

/-- Both warning policies reach the same disposition and all IDs survive
the debug assertions and casts. The frame, priority and unique checks
are on the pre-sink inputs. -/
theorem details (r : Row) (mem : r ∈ [textA,dataA,bssA,textB,dataB,bssB]) (warnings : Bool) :
    Details.inputId r.file r.index = some (r.file,r.index) ∧
    Details.alignment r.align = some r.align ∧ Details.unique 0 = some false ∧
    Details.frame r.name = some false ∧
    classify {calls r with placed := dispositionWith r.flags r.kind warnings r.name} r =
      .send (ordinary r) := by
  have key : (r.file,r.index) ∈ [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨al,un,tx,da,bs⟩ := Details.scalars
  refine ⟨Details.ids _ key,?_,un,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact al
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact tx
    · exact da
    · exact bs
    · exact tx
    · exact da
    · exact bs
  · have same : dispositionWith r.flags r.kind warnings r.name = (calls r).placed := by
      change _ = disposition r.flags r.kind
      cases warnings
      · rfl
      obtain ⟨x,y,z⟩ := warnings_ok
      have a := (keptGuards (6,1) (by simp)).2.2
      have b := (keptGuards (3,1) (by simp)).2.2
      have c := (keptGuards (3,8) (by simp)).2.2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
      · exact x.trans a.symm
      · exact y.trans b.symm
      · exact z.trans c.symm
      · exact x.trans a.symm
      · exact y.trans b.symm
      · exact z.trans c.symm
    rw [same]
    exact kept r mem

/-- Unchunked formulation for consumers using the generated classify
body directly. The only cut is entry at Some(shndx) in block 57. -/
theorem generated (r : Row) :
    observe r = walk (calls r) r
      (fun pc => Control_bald_layout_bin_serial.fn_classify[pc]?)
      Control_bald_layout_bin_serial.data_fn_classify 128 57 [] := by
  unfold observe classify
  rw [show graph = fun pc => Control_bald_layout_bin_serial.fn_classify[pc]? from funext graph_eq]

def observations (b : ByteArray) (f : Nat) := (rows b f).map observe

theorem each :
    observations PC.first 0 = [.skip,sent textA,.skip,sent dataA,sent bssA,.skip,.skip,.skip] ∧
    observations LinkShared.second 1 = [.skip,sent textB,sent dataB,sent bssB,.skip,.skip] := by
  unfold observations
  rw [original.1,original.2]
  exact ⟨seenA,seenB⟩

theorem indexed (b : ByteArray) (f i : Nat) (h : i < number b 60 2) :
    (observations b f)[i]? = some (observe (rowAt b f i)) := by
  rw [observations,rows,List.getElem?_map,List.getElem?_map,List.getElem?_range h]
  rfl

def Payload.input (p : Payload) (file : Nat) :=
  (file,p.index,p.name,p.flags,p.kind,p.stride,p.geometry.2,p.geometry.1)

/-- Projection is partial. In particular an unsupported branch cannot
masquerade as a skipped section. -/
def requests (file : Nat) (xs : List Observation) :=
  xs.mapM fun x => match x with
    | .send p => some [p.input file]
    | .skip => some []
    | .stuck _ => none

theorem projected :
    (requests 0 (observations PC.first 0)).map List.flatten = some (inputs 0 left) ∧
    (requests 1 (observations LinkShared.second 1)).map List.flatten = some (inputs 1 right) := by
  rw [each.1,each.2]
  constructor <;> kernel_rfl

theorem pc_items :
    ∃ a b, (requests 0 (observations PC.first 0)).map List.flatten = some a ∧
      (requests 1 (observations LinkShared.second 1)).map List.flatten = some b ∧
      a = inputs 0 left ∧ b = inputs 1 right ∧ PC.program.atoms.toList.map source = a ++ b :=
  ⟨_,_,projected.1,projected.2,rfl,rfl,feed⟩

#print axioms original
#print axioms details
#print axioms generated
#print axioms each
#print axioms indexed
#print axioms projected
#print axioms pc_items
end DriverPcItems
