import DriverImageEdgesStores
import DriverImageSectionsStores
import DriverPositiveExampleInput

/-! The scalar path returns a patched slice. Split its single FIFO emit
at the field, retaining both untouched gaps in the same job. -/
namespace LinkReference.Equivalence.DriverPairCopies
open DriverPositiveExample DriverImageEdges DriverWriters DriverJobJoin LinkRoutes
open SystemLink (Machine)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def wrapped (src dst : Nat) :=
  ((((dst : Int) + (-4)) % 2^64 - (src + 3 : Nat)) % 2^64).toNat

def field (src dst : Nat) := Machine.x86.store 4 (wrapped src dst % 2^32)

def caller (src dst : Nat) : ByteArray :=
  (field src dst).copySlice 0 (PC.first.extract 64 72) 3 4

theorem patch (src dst : Nat) :
    CoreLink.Patch.put (PC.first.extract 64 72) 3 (encoded (delta src dst)) =
      .ok (caller src dst) := by
  have bits : CoreLink.Patch.word 4 (delta src dst) = wrapped src dst % 2^32 := by
    change (delta src dst % 4294967296).toNat = wrapped src dst % 4294967296
    unfold delta wrapped
    omega
  rw [encoded,bits,← field]
  have width : (field src dst).size = 4 := by
    simp [field,Machine.store,Machine.format,Relr.Elf.Format.encode,ByteArray.size,Relr.Elf.digits_length]
  rw [CoreLink.Patch.put,width,ite_eq_left (by decide +kernel)]
  rfl

theorem split (src dst p : Nat) :
    DriverWriters.emit p (caller src dst).data.toList =
      DriverWriters.emit p [72,141,5] ++ DriverWriters.emit (p+3) (field src dst).data.toList ++ [(p+7,195)] := by
  have width : (field src dst).data.size = 4 := by
    simp [field,Machine.store,Machine.format,Relr.Elf.Format.encode,Relr.Elf.digits_length]
  have all : (field src dst).extract 0 4 = field src dst := by
    rw [← show (field src dst).size = 4 from width,ByteArray.extract_zero_size]
  have bytes : (caller src dst).data.toList =
      [72,141,5] ++ (field src dst).data.toList ++ [195] := by
    rw [caller,ByteArray.copySlice_eq_append,width]
    simp only [Nat.sub_zero,Nat.min_self,Nat.zero_add,all,ByteArray.data_append,Array.toList_append]
    rfl
  rw [bytes]
  have four : (field src dst).data.toList.length = 4 := by rw [Array.length_toList,width]
  generalize (field src dst).data.toList = bs at four ⊢
  match bs with
  | [_,_,_,_] => rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at four

/-- One serial accumulator, in dispatch order. Its lengths are the
actual returned slice lengths, including for jobs outside the pair. -/
structure Dispatch (J : Type) where
  start : J → Nat
  out : J → ByteArray
  checked : List J
  issued : List J
  plan : Plan

variable {J : Type} (q : Dispatch J)

def Dispatch.payload (j : J) := DriverWriters.emit (q.start j) (q.out j).data.toList

def Dispatch.batch (one : Content) (tables headers : Stores) : DriverImageSections.Batch J :=
  ⟨q.start,fun j => (q.out j).size,q.payload,q.checked,q.issued,q.plan,one,[],tables,headers⟩

structure Serial (size : Nat) (one : Content) (tables headers : Stores) : Prop where
  size_eq : q.plan.size = size
  pairs : q.checked.Pairwise fun j k => q.start j + (q.out j).size ≤ q.start k
  perm : q.checked.Perm q.issued
  acc : one.inputs = q.issued.flatMap q.payload
  facts : q.plan.Facts (groups one [] [] tables headers)

open DriverProductionObserve
variable {T : Types} {ε G P R D L : Type} {r : Sites T ε G P R D L}
  {c : Calls T} {x us} {prep : DriverProductionObserve.Prepared c x us} {a : R} {d : D}
  (o : Output r prep a d) {q}

/-- Realize the serial writer as a completed five-job schedule. Its
image is fixed by the local returns, with no assumed readback. -/
theorem publish (run : Serial q o.jobs.size o.jobs.one o.jobs.four o.jobs.five) :
    DriverImageSections.Published (q.batch o.jobs.one o.jobs.four o.jobs.five) o.jobs.image := by
  obtain ⟨ts,es,b,exec⟩ := DriverAppliedJobs.available
    [o.jobs.one.inputs ++ o.jobs.one.notes,[],[],o.jobs.four,o.jobs.five] (zeros q.plan.size)
  obtain ⟨joined,image,_⟩ := DriverAppliedJobs.barrier exec
  have eq : b = o.jobs.image := by
    rw [image,static_file o.jobs.one _ _ _ _ joined run.facts.apart,
      Writers.image,o.staticImage,o.noFrames,write_append,run.size_eq]
    rfl
  rw [eq] at exec
  exact (DriverImageSections.serialPublication (x := q.batch o.jobs.one o.jobs.four o.jobs.five)
    q.out run.pairs run.perm (fun _ _ => ⟨rfl,rfl⟩) run.acc run.facts exec).1

/-- Recover the complete final slice, including the bytes outside the field. -/
theorem whole (run : Serial q o.jobs.size o.jobs.one o.jobs.four o.jobs.five)
    {j : J} (mem : j ∈ q.checked) :
    o.jobs.image.extract (q.start j) (q.start j + (q.out j).size) = q.out j := by
  have job : DriverImageSections.Returned (q.batch o.jobs.one o.jobs.four o.jobs.five)
      j (q.out j) := DriverImageSections.serial mem rfl rfl
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [ByteArray.data_extract,Array.getElem?_extract]
  by_cases lt : i < (q.out j).data.size
  · have seen : o.jobs.image.data[q.start j+i]? = (q.out j).data[i]? :=
      DriverImageSections.read (publish o run) job i lt
    have inside := (Array.getElem?_eq_some_iff.mp
      (seen.trans (Array.getElem?_eq_getElem lt))).1
    rw [ite_eq_left (by rw [show (q.out j).size = (q.out j).data.size from rfl]; omega)]
    exact seen
  · rw [ite_eq_right (by rw [show (q.out j).size = (q.out j).data.size from rfl]; omega),Array.getElem?_eq_none (by omega)]

theorem scalar (run : Serial q o.jobs.size o.jobs.one o.jobs.four o.jobs.five)
    {j : J} {src dst : Nat} (mem : j ∈ q.checked) (localEq : q.out j = caller src dst) :
    Scalar o (q.start j+3) src dst := by
  have pub := publish o run
  obtain ⟨ts,es,exec,fifo⟩ := pub.done
  have size : (q.out j).size = 8 := by
    rw [localEq,(CoreLink.Patch.put_exact (patch src dst)).1]
    kernel_rfl
  obtain ⟨pre,post,inputs,_,away,other⟩ := DriverPcPreserve.scheduled
    q.start (fun k => (q.out k).size) q.payload run.facts run.pairs run.perm pub.localWrites mem
    (src := (q.out j).data.toList) (edits := []) (by rw [Array.length_toList]; exact size)
    size (by rw [List.append_nil]; rfl) exec fifo
  rw [List.append_nil,localEq,split] at inputs
  let p := q.start j
  refine ⟨pre ++ DriverWriters.emit p [72,141,5],[(p+7,195)] ++ post,wrapped src dst,rfl,?_,?_⟩
  · simpa only [List.append_assoc,field,p] using inputs
  · intro z hit
    simp only [List.mem_append,List.mem_singleton] at hit
    rcases hit with (((eq|m)|m)|m)|m
    · subst z; right; exact Nat.le_refl _
    · have := away z m; omega
    · have := other .notes (by decide) z m; omega
    · have := other .tables (by decide) z m; omega
    · have := other .headers (by decide) z m; omega

#print axioms patch
#print axioms split
#print axioms publish
#print axioms whole
#print axioms scalar
end LinkReference.Equivalence.DriverPairCopies
