import LinkReferenceDynamicRuntimeEdgeProofs

/-! The x86-64 glibc stack guard is addressed through FS, outside
the application's TLS template. Compiler-generated checks use
ordinary strong calls to versioned functions. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Store (read File)
open Relr.Dynamic.Runtime (Call Record)

variable {x : Subject} {b : ByteArray} {p : Program x b} {m : Correspondence}
  {s : Scan x b} {r : CallSite} {a : Import}

/-- A sequence in the original caller, disjoint from all relocation
fields and the instruction sequences open to TLS or GOT relaxation. -/
def FixedSpan (x : Subject) (f : RuntimeLabel) (off : Nat) (bs : List Nat) :=
  off+bs.length ≤ f.size ∧
  (∀ i, i < bs.length → x.code[f.offset+(off+i)]? = bs[i]?) ∧
  ∀ q ∈ x.movable, q.2 ≤ f.offset+off ∨ f.offset+off+bs.length ≤ q.1

theorem fixedSpan {v : Position} {mem : File} {off bs} (ok : Body x v mem)
    (span : FixedSpan x v.label off bs) :
    read mem (v.address+off) bs.length = bs := by
  obtain ⟨_,_,_,bytes⟩ := (indexed _ _ _ _).mpr ok
  obtain ⟨fit,h,clear⟩ := span
  apply List.ext_getElem
  · simp [Relr.Store.read]
  intro i _ lt
  rcases bytes (off+i) (List.mem_range.mpr (by omega)) with row | ⟨q,mem,_,_,lo,hi⟩
  · rw [h i lt,List.getElem?_eq_getElem lt] at row
    simpa [Relr.Store.read,Nat.add_assoc] using (Option.some.inj row).symm
  · rcases clear q mem with e | e <;> omega

/-- MOV and SUB with the FS override and the absolute disp32 form.
The register field can differ between instructions in one function. -/
def guardBytes (reg : Fin 16) (subtract : Bool) : List Nat :=
  [0x64,if reg.val < 8 then 0x48 else 0x4c,if subtract then 0x2b else 0x8b,
    8*(reg.val%8)+4,0x25,0x28,0,0,0]

theorem sameGuard (live : m ∈ p.ranges.hits) {reg subtract off}
    (input : FixedSpan x m.first.caller.label off (guardBytes reg subtract))
    (l : Schedule p.left) (z : Schedule p.right) (lc rc : List Call) :
    read (l.mem lc) (m.first.caller.address+off) 9 = guardBytes reg subtract ∧
    read (z.mem rc) (m.second.caller.address+off) 9 = guardBytes reg subtract := by
  obtain ⟨one,two,same,_⟩ := matched p.ranges live
  refine ⟨fixedSpan (body l lc one.1) input,
    fixedSpan (off := off) (bs := guardBytes reg subtract) (body z rc two.1) ?_⟩
  rw [← same]
  exact input

def StrongCall (t : Schedule s) (history : List Call) (bias : Nat)
    (caller : Position) (r : CallSite) (a : Import) :=
  ∃ i slot, Imported s.obj i a ∧
    follow (t.mem history) bias (caller.pc r.offset) r.indirect = bias+slot ∧
    (Record.mk slot 7 i 0 true ∈ s.rows ∨ Record.mk slot 6 i 0 false ∈ s.rows)

private theorem strong {t : Schedule s} {history bias caller}
    (index : x.job.imports[r.sym-1]? = some a) (required : a ∉ x.job.weakImports)
    (reaches : Reaches t history bias caller r) : StrongCall t history bias caller r a := by
  obtain ⟨i,slot,⟨_,_,symbol⟩,path,row⟩ := reaches
  rcases symbol with ⟨y,hit,req,_⟩ | ⟨_,late,_⟩
  · rw [index] at hit
    cases hit
    rw [Requested,ite_eq_right required] at req
    exact ⟨i,slot,req.2.2,path,row⟩
  · have before := (List.getElem?_eq_some_iff.mp index).choose
    omega

theorem checkedABI (source : a ∈ Libc.checks) :
    a ∈ Libc.functions ∧ a.provider = Libc.soname ∧ a.kind = 2 ∧
      ((a.name = ascii "__stack_chk_fail" ∧ a.version = some (ascii "GLIBC_2.4")) ∨
       (∃ name ∈ Libc.fortified, a.name = ascii name ∧ a.version = some (ascii "GLIBC_2.3.4"))) := by
  constructor
  · simp only [Libc.functions,List.mem_append,source,or_true]
  rcases List.mem_cons.mp source with rfl | more
  · exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨name,mem,rfl⟩ := List.mem_map.mp more
  exact ⟨rfl,rfl,.inr ⟨name,mem,rfl,rfl⟩⟩

theorem versionedCalls (live : m ∈ p.ranges.hits) (call : r ∈ calls x)
    (hit : covers m.first.caller.label r.offset 4 = true)
    (index : x.job.imports[r.sym-1]? = some a) (required : a ∉ x.job.weakImports)
    (l : Schedule p.left) (z : Schedule p.right) (lc rc : List Call) (lb rb : Nat) :
    StrongCall l lc lb m.first.caller r a ∧ StrongCall z rc rb m.second.caller r a := by
  obtain ⟨left,right⟩ := sameRequest p live call hit l z lc rc lb rb
  exact ⟨strong index required left,strong index required right⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
