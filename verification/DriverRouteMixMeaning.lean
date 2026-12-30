import DriverRouteMixPair
import DriverStaticOpenFinishExample

/-! Compare the two serializers at every byte protected by LinkFinish.
The directory may move and the file may grow. The older NOP stores
have to be overwritten, including at the last byte of the second atom.
This gives Shows with a witness checked by the Lean meaning predicate. -/
namespace LinkReference.Equivalence.DriverRouteMix
open LinkRoutes
open DriverFreshExits (argv Pool)
open DriverPositiveExample.PC (files program own)
open DriverStaticOpenFinish.Example (parsed_is)
open DriverWriteJoin (output)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 100000000

private def update (i : Nat) (old : Option UInt8) (x : Nat × UInt8) :=
  if x.1 = i then some x.2 else old

/-- Keep just the stores in a region of interest. The two files can
have different lengths as long as the query is in bounds for each. -/
private theorem project (keep : Nat → Bool) (i : Nat) (here : keep i = true)
    (b : ByteArray) (room : i < b.data.size) (xs : Stores) :
    (write b xs).data[i]? =
      (xs.filter fun x => keep x.1).foldl (update i) b.data[i]? := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (write (store b x) xs).data[i]? = _
    rw [ih _ (by simpa [store] using room),List.filter_cons]
    by_cases same : x.1 = i
    · change i < b.size at room
      simp [same,here,update,store,room]
    · cases keep x.1 <;> simp [store,same,update]

private theorem shadow (i : Nat) (xs : Stores) (a b : Option UInt8)
    (hit : a = b ∨ i ∈ xs.map Prod.fst) :
    xs.foldl (update i) a = xs.foldl (update i) b := by
  induction xs generalizing a b with
  | nil => simpa using hit
  | cons x xs ih =>
    apply ih
    by_cases h : x.1 = i
    · left; simp [update,h]
    · simpa [update,h,Ne.symm h] using hit

private theorem miss (i : Nat) (xs : Stores) (h : ∀ x ∈ xs, x.1 ≠ i) :
    xs.foldl (update i) (some 0) = some 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,show update i (some 0) x = some 0 from ite_eq_right (h x List.mem_cons_self)]
    exact ih (fun y m => h y (.tail _ m))

private def keep (i : Nat) : Bool :=
  decide (i < 8194 ∧ ¬ ((40 ≤ i ∧ i < 48) ∨ (60 ≤ i ∧ i < 64)))

private def trace (j : Jobs) := j.queue.flatten.filter fun x => keep x.1

private theorem byte (j : Jobs) {i : Nat} (h : keep i = true) (lt : i < j.size) :
    j.result.data[i]? = (trace j).foldl (update i) (some 0) := by
  have flat : j.result = write (zeros j.size) j.queue.flatten :=
    (List.foldl_flatten (f := store)).symm
  rw [flat,project keep i h _ (by simpa [zeros] using lt)]
  simp [zeros,lt,trace]

private def fill := DriverWriters.stores [(4096,⟨Array.replicate 9 144⟩)]

private theorem trace_eq (j : Jobs) (notes : j.content.notes = []) (frames : j.frames = [])
    (tail : ∀ x ∈ j.tables, 8194 ≤ x.1) :
    trace j = (j.content.inputs.filter fun x => keep x.1) ++
      (j.headers.filter fun x => keep x.1) := by
  have drop : (j.tables.filter fun x => keep x.1) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x hx h => ?_
    exact Nat.not_lt.mpr (tail x hx) (of_decide_eq_true h).1
  simp only [trace,Jobs.queue,notes,frames,List.flatten_cons,List.flatten_nil,
    List.nil_append,List.append_nil,List.filter_append,drop]

private theorem leftTrace :
    trace symtab = symtab.content.inputs ++ (symtab.headers.filter fun x => keep x.1) := by
  have c := DriverWriteJoin.checked
  have f := DriverWriters.Separation.facts (t := DriverWriteJoin.file.tail) (dynamic := [])
    c.layout c.files c.split c.extent c.inputs (by intro q m; contradiction)
    c.frames c.notes c.elf c.phdr
  have keepInputs : (symtab.content.inputs.filter fun x => keep x.1) = symtab.content.inputs := by
    decide +kernel
  rw [trace_eq symtab rfl rfl (fun x m => Nat.le_trans (show 8194 ≤ 8200 by decide)
    (f.symbols x m)),keepInputs]

private theorem prefixEq : trace stripped = fill ++ trace symtab := by
  have head : (stripped.headers.filter fun x => keep x.1) =
      (symtab.headers.filter fun x => keep x.1) := by decide +kernel
  have inputs : (stripped.content.inputs.filter fun x => keep x.1) =
      fill ++ symtab.content.inputs := by
    rw [(common .empty).2.2]
    decide +kernel
  rw [trace_eq stripped rfl rfl (DriverApartFaith.facts .empty).symbols,
    leftTrace,inputs,head,List.append_assoc]

private theorem covered : ∀ x ∈ fill, x.1 ∈ (trace symtab).map Prod.fst := by
  have h : fill.all (fun x => (symtab.content.inputs.map Prod.fst).contains x.1) = true := by
    decide +kernel
  intro x hx
  rw [leftTrace,List.map_append]
  exact List.mem_append_left _ (List.contains_iff_mem.mp (List.all_eq_true.mp h x hx))

private theorem compareByte (j k : Jobs) (pre : Stores)
    (eq : trace k = pre ++ trace j)
    (covers : ∀ x ∈ pre, x.1 ∈ (trace j).map Prod.fst)
    (i : Nat) (h : keep i = true) (l : i < j.size) (r : i < k.size) :
    j.result.data[i]? = k.result.data[i]? := by
  rw [byte j h l,byte k h r,eq,List.foldl_append]
  apply shadow
  by_cases hit : i ∈ (trace j).map Prod.fst
  · exact .inr hit
  exact .inl (miss i pre fun x hx e => hit (e ▸ covers x hx)).symm

private theorem wordSize : (Relr.Elf.Format.of own).word = 8 := by
  rw [← DriverPositiveExample.PC.file_is]
  decide_cbv

private theorem inRegion {i : Nat} {f : Relr.Elf.Format} (word : f.word = 8)
    (lt : i < 8194) (other : ¬ LinkFinish.directoryField f i) : keep i = true := by
  simp only [LinkFinish.directoryField,Relr.Elf.Format.tableField,Relr.Elf.Format.header,word] at other
  rw [keep,decide_eq_true_eq]
  exact ⟨lt,other⟩

theorem preserved {i : Nat} (lt : i < 8194)
    (other : ¬ LinkFinish.directoryField (Relr.Elf.Format.of own) i) :
    symtab.result.data[i]? = stripped.result.data[i]? := by
  have h := inRegion wordSize lt other
  have len : stripped.size = 8544 := DriverPositiveExample.PC.file_size.trans (by kernel_rfl)
  exact compareByte symtab stripped fill prefixEq covered i h
    (Nat.lt_of_lt_of_le lt (by decide)) (Nat.lt_of_lt_of_le lt (Nat.le_trans (by decide : 8194 ≤ 8544) (Nat.le_of_eq len.symm)))

theorem extendsOwn : LinkFinish.Extends own symtab.result := by
  have cut : ∃ x, LinkFinish.Image.read own = .ok x ∧ x.cut = 8194 := by
    rw [← DriverPositiveExample.PC.file_is,parsed_is]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨x,read,eq⟩ := cut
  refine .inr ⟨x,read,?_⟩
  intro i lt other _
  rw [eq] at lt
  exact (preserved lt other).trans (congrArg (fun b : ByteArray => b.data[i]?) strippedResult)

theorem meansOwn : SystemLink.Meaning.Tells program own := by
  refine SystemLink.Meaning.Means.tells (extra := []) (w := DriverPositiveExample.PC.places)
    (by kernel_rfl) DriverPositiveExample.PC.opens_own ?_ rfl
  rw [DriverPositiveExample.PC.case_is]
  exact DriverPositiveExample.PC.all_right

private theorem result_size (j : Jobs) : j.result.size = j.size := by
  rw [show j.result = write (zeros j.size) j.queue.flatten from
    (List.foldl_flatten (f := store)).symm,DriverExtent.write_size]
  exact Array.size_replicate

private theorem different {a b : ByteArray} (left : a.size = 8712) (right : b.size = 8544) :
    a ≠ b := by
  rintro rfl
  omega

/-- At the fixed snapshot and argv both guarded routes return a file
satisfying Shows. The distinct sizes rule out whole-file equality. -/
theorem shown {disk : DriverFreshExits.State} (missing : disk.cache.bind files.read = none)
    (pool : Pool) {mix : Nat → List Stores → ByteArray} (legal : Threads mix) :
    ∃ a b, linker symtab mix disk pool files argv = some a ∧
      linker stripped mix disk pool files argv = some b ∧
      referenceFor DriverFreshExits.driver files argv = some b ∧
      a.size = 8712 ∧ b.size = 8544 ∧ a ≠ b ∧
      Shows program a ∧ Shows program b ∧
      Relr.Elf.number a 4099 4 = 1 ∧ Relr.Elf.number b 4099 4 = 1 := by
  obtain ⟨left,_,right,_,ref,shows,_,_,b,a,_⟩ := pair missing pool legal
  have len : (output 11).size = 8712 :=
    (congrArg ByteArray.size (symtabResult 11).symm).trans (result_size symtab)
  have old : own.size = 8544 :=
    (congrArg ByteArray.size DriverPositiveExample.PC.file_is.symm).trans
      (DriverPositiveExample.PC.file_size.trans (by kernel_rfl))
  have ext : LinkFinish.Extends own (output 11) :=
    (congrArg (LinkFinish.Extends own) (symtabResult 11)).mp extendsOwn
  exact ⟨output 11,own,left,right,ref,len,old,different len old,
    ⟨own,ext,meansOwn⟩,shows,a,b⟩

#print axioms preserved
#print axioms extendsOwn
#print axioms meansOwn
#print axioms shown
end
end LinkReference.Equivalence.DriverRouteMix
