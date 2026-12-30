import LinkEvaluate
import SparseFile

/-! A finished file as one number, from which evaluation reads single bytes quickly. -/
namespace SparseFile
open Relr.Elf LinkEvaluate
theorem get_byte (b : ByteArray) (p : Nat) : b.get! p = UInt8.ofNat (bytes b p) := by
  unfold bytes
  split
  · rename_i h
    show b.data[p]! = _
    rw [getElem!_pos b.data p h]; simp [ByteArray.get]
  · rename_i h
    show b.data[p]! = _
    rw [getElem!_neg b.data p h]; rfl
theorem number_extract {b : ByteArray} {whole : Nat} (is : ∀ p, bytes b p = whole >>> (8*p) % 256) (i j : Nat) :
    b.extract i j = ⟨((List.range (min j b.size - i)).map fun k => UInt8.ofNat (whole >>> (8*(i+k)) % 256)).toArray⟩ := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro k
  rw [ByteArray.data_extract,Array.getElem?_extract]
  have s : b.data.size = b.size := rfl
  by_cases h : k < min j b.size - i
  · rw [s,ite_eq_left h]
    have lt : i+k < b.size := by omega
    simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_range h,Option.map_some]
    rw [Array.getElem?_eq_getElem (show i+k < b.data.size from lt),← is]
    unfold bytes; rw [dite_eq_left lt]
    simp [ByteArray.get]
  · rw [s,ite_eq_right h]; simp [Nat.not_lt.mp h]
open Lean Elab Command

set_option hygiene false in
/-- `numbered_file own 13440` defines `file` with these bytes for the sparse file `own`, and how evaluation reads it. The bytes of the file are the digits of
`whole`, the first one lowest. Lean computes and checks 64 of them at a time, which takes less memory. -/
elab "numbered_file " own:ident n:num : command => do
  let count := (n.getNat+63)/64
  let part := fun (i : Nat) => mkIdent (.mkSimple s!"part{i}")
  let same := fun (i : Nat) => mkIdent (.mkSimple s!"same{i}")
  let all := List.range count
  elabCommand (← `(def shape : {x : Nat × List (Nat × ByteArray) // $own = paint x.1 x.2} := ⟨(_,_),rfl⟩))
  elabCommand (← `(noncomputable def part (n : Nat) : Nat := (List.range 64).foldr (fun p n' => (look shape.1.2 (64*n+p)).toNat + 256*n') 0))
  for i in all do elabCommand (← `(computed $(part i) : Nat := part $(quote i)))
  let sum ← all.foldlM (init := ← `(0)) fun t i => `($t + $(part i) <<< $(quote (512*i)))
  elabCommand (← `(computed whole : Nat := $sum))
  elabCommand (← `(computed length : Nat := shape.1.1))
  elabCommand (← `(theorem small : whole >>> (8*length) = 0 := by decide +kernel))
  elabCommand (← `(def Same (q : Nat) : Prop := ((List.range 64).all fun p => (look shape.1.2 (64*q+p)).toNat == whole >>> (8*(64*q+p)) % 256) = true))
  elabCommand (← `(noncomputable instance (q : Nat) : Decidable (Same q) := by unfold Same; infer_instance))
  for i in all do elabCommand (← `(theorem $(same i) : Same $(quote i) := by decide +kernel))
  let numbers : Array Term := (all.map fun i => quote i).toArray
  let proofs : Array Term := (all.map fun i => ⟨(same i).raw⟩).toArray
  elabCommand (← `(theorem same_all : ∀ q ∈ [$numbers,*], Same q := by
    simp only [List.forall_mem_cons]
    exact ⟨$proofs,*,fun _ h => nomatch h⟩))
  elabCommand (← `(theorem same (q : Nat) (lt : q < $(quote count)) : Same q := same_all q (show q ∈ List.range $(quote count) from List.mem_range.mpr lt)))
  elabCommand (← `(theorem table : ((List.range length).all fun p => (look shape.1.2 p).toNat == whole >>> (8*p) % 256) = true := by
    refine List.all_eq_true.mpr fun p mem => ?_
    have lt : p < $n := List.mem_range.mp mem
    have := List.all_eq_true.mp (same (p/64) (by omega)) (p%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rwa [show 64*(p/64)+p%64 = p from by omega] at this))
  elabCommand (← `(noncomputable opaque filePack : {b : ByteArray // b = $own} := ⟨$own,rfl⟩))
  elabCommand (← `(noncomputable def file : ByteArray := filePack.1))
  elabCommand (← `(theorem file_is : file = $own := filePack.2))
  elabCommand (← `(theorem file_size : file.size = length := by rw [file_is,shape.2,size_paint]; exact length_is))
  elabCommand (← `(theorem file_bytes (p : Nat) : bytes file p = whole >>> (8*p) % 256 := by
    rw [file_is,shape.2,bytes_paint,length_is]
    split
    · rename_i h; simpa using List.all_eq_true.mp table p (List.mem_range.mpr h)
    · rename_i h
      have h := Nat.not_lt.mp h
      rw [show 8*p = 8*length+8*(p-length) from by omega,Nat.shiftRight_add,small]; simp))
  elabCommand (← `(theorem file_extract (a b : Nat) :
      file.extract a b = ⟨((List.range (min b length - a)).map fun i => UInt8.ofNat (whole >>> (8*(a+i)) % 256)).toArray⟩ := by
    have e : file.extract a b = (paint shape.1.1 shape.1.2).extract a b := by rw [file_is,← shape.2]
    rw [e,extract_paint,length_is]
    apply ByteArray.ext
    apply congrArg List.toArray
    apply List.map_congr_left
    intro i mem
    have h := List.mem_range.mp mem
    have t := List.all_eq_true.mp table (a+i) (List.mem_range.mpr (by omega))
    rw [← eq_of_beq t]; simp))
  elabCommand (← `(theorem file_get (p : Nat) : file.get! p = UInt8.ofNat (whole >>> (8*p) % 256) := by rw [get_byte,file_bytes]))
  elabCommand (← `(attribute [cbv_opaque] file))
  elabCommand (← `(attribute [cbv_eval] file_size file_bytes file_extract file_get))
open Lean Elab Command Term Meta in
/-- `without_lets y of x` defines `y` as the function `x` without its local names, and `y_is` says so. The kernel rejects some proofs of `cbv` about them. -/
elab "without_lets " id:ident &" of " f:ident : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ id.getId
  let f ← realizeGlobalConstNoOverload f
  let c ← getConstInfo f
  let value ← zetaReduce (c.value!)
  addDecl (.defnDecl {name,levelParams := [],type := c.type,value,hints := .abbrev,safety := .safe})
  enableRealizationsForConst name
  let t ← mkEq (mkConst f) (mkConst name)
  addDecl (.thmDecl {name := name.appendAfter "_is",levelParams := [],type := t,value := ← mkEqRefl (mkConst name)})
end SparseFile
