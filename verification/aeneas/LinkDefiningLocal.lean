import LinkDefiningSite

/-! The physical size of a local is read from its own symbol slot.
This includes the null symbol, whose declared size is always zero.
No global name or definition lookup is needed for this branch. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Dispatch.Sizes
open LinkRepair.Extracted Direct.bald_input_types
namespace LinkReference.Defining
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def sizeAt (j : Job) (a : LinkPlan.Site) := selectedSize (a.key.bind (lookup j.source.input))

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : LinkPlan.Site}
    {x : Action} {idx : Nat} {b : ByteArray} {f : FileInfo} {ms : List ByteArray}
    {t : Destination} {n : Std.U32} {sym : Objects.Symbol}

theorem size_code {k : Kind} (tag : code k = code .size32 ∨ code k = code .size64) :
    k.isSize = true := by
  cases k <;> first | rfl | exact False.elim (by revert tag; decide)

theorem required_size (den : x.denotes a)
    (value : Addressed t a.kind (place l (oracle j.source.input) a).target)
    (tag : code x.kind = code .size32 ∨ code x.kind = code .size64) :
    t.size = sizeAt j a := by
  have kind := size_code tag
  rw [den.1] at kind
  have eq := value.2.2
  simp only [operandValue,kind,ite_true,place,targetFor] at eq
  rw [sizeAt,lookup_oracle]
  cases hit : a.key.bind (oracle j.source.input) with
  | none =>
    apply UScalar.eq_of_val_eq
    simp only [hit,Option.map_none,Option.getD_none] at eq
    exact eq
  | some d =>
    simp only [hit,Option.map_some,Option.getD_some] at eq
    apply UScalar.eq_of_val_eq
    exact eq.trans (scalar64 (eq ▸ (show t.size.val < 2^64 from t.size.bv.isLt))).symm

theorem own_entry (read : readInfoAs 8 1 b = .ok f) (size : b.size ≤ Std.Usize.max)
    (inside : n.val < count f) (slot : f.symbols[n.val]? = some sym)
    (seed : ObjectFile) (file : Std.U32) :
    Entry (projectFile seed b f) ⟨file,n⟩ (scalar sym.size) := by
  obtain ⟨s,word,atRow,same⟩ := Binding.read_row size (tables read) slot
  refine ⟨toSymbol (LocalValue.symbol s),?_,?_⟩
  · simp only [projectFile,Slice.from_val,index,Keys.wide,List.getElem?_map,
      LocalValue.loaded atRow inside,Option.map_some]
  · change s.size = scalar sym.size
    rw [← same.size]
    apply UScalar.eq_of_val_eq
    exact (scalar64 s.size.bv.isLt).symm

theorem local_entry (ready : prepare r = .ok j) (image : Implements j l out)
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) (size : b.size ≤ Std.Usize.max)
    {o : Object} (decl : Declarations idx b f o) (partition : Partitioned f)
    (live : a ∈ sites j.source (oracle j.source.input)) (den : x.denotes a)
    (indexed : x.indexed idx f) (localSlot : x.row.sym.val < firstNonlocal f)
    (seed : ObjectFile) (file : Std.U32) :
    Entry (projectFile seed b f) ⟨file,x.row.sym⟩ (sizeAt j a) := by
  have slot := Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le localSlot partition.bound)
  have entry := own_entry read size indexed.1 slot seed file
  obtain ⟨_,_,_,_,_,symbol,weak⟩ := den
  have named := indexed.2
  rw [symbol,weak] at named
  by_cases zero : x.row.sym.val = 0
  · have none : a.key = none := by simpa [symbolAt,zero] using (congrArg Prod.fst named).symm
    rcases decl.zero with ⟨_,empty,_⟩ | ⟨sym,first,null⟩
    · have bound := partition.bound
      omega
    have same := Option.some.inj (slot.symm.trans (show f.symbols[x.row.sym.val]? = some sym by
      rw [zero]; exact first))
    have z : sym.size = 0 := by
      simp only [nullEntry,Bool.and_eq_true,beq_iff_eq] at null
      exact null.2
    rw [same,z] at entry
    rw [sizeAt,none]
    exact entry
  have binding := (partition.local_iff slot).mp localSlot
  simp only [symbolAt,ite_eq_right zero,slot,markerRef,ite_eq_left binding,Prod.mk.injEq] at named
  obtain ⟨_,win,_⟩ := local_address ready image archive member read slot binding live named.1.symm named.2.symm
  rw [sizeAt,← named.1,Option.bind_some,win]
  exact entry

end LinkReference.Defining
