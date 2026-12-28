import DriverStripPairBytes
import DriverPositiveExampleFinish

/-! Finish the PC32 image with its symbol table. Keep the rebuilt
header and tail separate so the ELF reader can index the result cheaply. -/
namespace LinkReference.Equivalence.DriverStripPair
open LinkObjects Relr.Elf LinkEvaluate DriverPositiveExample.PC
open DriverRouteEvidence.Witness (j1)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

private theorem join_eq (f : Format) (b : ByteArray) (cut shoff count names : Nat) (t : ByteArray) :
    LinkFinish.join f b cut shoff count names t =
      rebuilt (b.extract 0 f.tableField ++ f.encode f.word shoff ++
        b.extract (f.tableField+f.word) (f.header-4) ++ f.encode 2 count ++ f.encode 2 names)
        b f.header cut t := by
  simp only [LinkFinish.join,rebuilt,ByteArray.append_assoc]

private theorem rebuilt_get (h b : ByteArray) (s c : Nat) (t : ByteArray) (i : Nat) :
    (rebuilt h b s c t).get! i = UInt8.ofNat (bytes (rebuilt h b s c t) i) :=
  SparseFile.get_byte _ _

attribute [local cbv_opaque] LinkFinish.join rebuilt
attribute [local cbv_eval] join_eq rebuilt_size rebuilt_bytes rebuilt_get rebuilt_extract

noncomputable def stage (m : LinkFinish.Strip) :=
  SystemLink.Finish.stage {j1.finish with strip := m} image

-- Each ELF64 field can be encoded separately. Otherwise cbv replays all
-- preceding bytes at every push into the growing section directory.
section
attribute [local cbv_opaque] ByteArray.push ByteArray.append ByteArray.empty UInt8.ofNat HDiv.hDiv HAppend.hAppend
private theorem push_append (a b : ByteArray) (v : UInt8) :
    (a ++ b).push v = a ++ b.push v := by
  apply ByteArray.ext
  simp only [ByteArray.data_push,ByteArray.data_append,Array.push_eq_append,Array.append_assoc]

private theorem push4 (v : Nat) (b : ByteArray) :
    LinkEdit.pushAs ({} : Format) 4 v b = b ++ LinkEdit.push 4 v .empty := by
  cbv
  simp only [← push_append,ByteArray.append_empty]

private theorem push8 (v : Nat) (b : ByteArray) :
    LinkEdit.pushAs ({} : Format) 8 v b = b ++ LinkEdit.push 8 v .empty := by
  cbv
  simp only [← push_append,ByteArray.append_empty]
end

private theorem write_row (h : LinkEdit.Header) (b : ByteArray) :
    h.write b {} = b ++ (
      LinkEdit.push 4 h.name .empty ++ LinkEdit.push 4 h.kind .empty ++
      LinkEdit.push 8 h.flags .empty ++ LinkEdit.push 8 h.addr .empty ++
      LinkEdit.push 8 h.start .empty ++ LinkEdit.push 8 h.size .empty ++
      LinkEdit.push 4 h.link .empty ++ LinkEdit.push 4 h.info .empty ++
      LinkEdit.push 8 h.align .empty ++ LinkEdit.push 8 h.stride .empty) := by
  simp only [LinkEdit.Header.write,push4,push8,ByteArray.append_assoc]

attribute [local cbv_eval] write_row

-- Evaluate both requests together so cbv shares the common reader and
-- writer reductions while checking each strip mode against the real file.
evaluated outcomes : ResultOf LinkFinish.Outcome × ResultOf LinkFinish.Outcome :=
  ((stage .nothing).run Command.fixedBytes file, (stage .debug).run Command.fixedBytes file)
noncomputable def full := outcomes.1
noncomputable def debug := outcomes.2
theorem full_is : (stage .nothing).run Command.fixedBytes file = full :=
  congrArg Prod.fst outcomes_is
theorem debug_is : (stage .debug).run Command.fixedBytes file = debug :=
  congrArg Prod.snd outcomes_is

noncomputable def visible : ByteArray :=
  match full with
  | .ok y => y.file
  | .error _ => .empty

theorem finished (m : LinkFinish.Strip) :
    ∃ y, (stage m).run Command.fixedBytes own = .ok y ∧
      y.file = (match m with | .all => own | _ => visible) := by
  cases m
  · rw [← file_is,full_is]; unfold full; exact ⟨_,rfl,rfl⟩
  · rw [← file_is,debug_is]; unfold debug; exact ⟨_,rfl,rfl⟩
  · exact runs

/-- Require successful ELF and symbol decoding, and distinguish an absent
table from a present table with no matching definitions. -/
def inspect (b : ByteArray) : ResultOf (Bool × Bool × Bool × Nat × Nat × Nat × Nat) := do
  let x ← LinkFinish.Image.read b
  let symbols ← x.symbols
  let found := fun (name : String) (addr : Nat) => symbols.any fun s =>
    s.name == LinkEdit.ascii name && s.defined && s.binding == 1 && !s.hidden && s.value == addr
  return (x.rows.any (·.kind == 2),found "_start" 0x401000,found "f" 0x401008,
    number b 16 2,number b 18 2,number b 24 8,number b 4099 4)

-- Keep the rebuilt arrays out of the decoder's per-byte reductions.
-- The unchanged middle still uses the checked sparse file.
private def parts : {p : ByteArray × Nat × Nat × ByteArray //
    visible = rebuilt p.1 file p.2.1 p.2.2.1 p.2.2.2} := ⟨(_,_,_,_),rfl⟩

private def digits (xs : List UInt8) := xs.foldr (fun c n => c.toNat + 256*n) 0

private theorem digit (xs : List UInt8) (i : Nat) :
    (xs[i]?.getD 0).toNat = digits xs >>> (8*i) % 256 := by
  induction xs generalizing i with
  | nil => simp [digits]
  | cons x xs ih =>
    have eq : digits (x::xs) = x.toNat + 256 * digits xs := rfl
    rw [eq]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt x.toNat_lt]
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (8*i),Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 8,show 2^8 = 256 from rfl,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt x.toNat_lt,Nat.zero_add]
      exact ih i

private theorem packed (b : ByteArray) (i : Nat) :
    bytes b i = digits b.data.toList >>> (8*i) % 256 := by
  rw [← digit,Array.getElem?_toList]
  unfold bytes
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem (show i < b.data.size from h)]; rfl
  · rename_i h
    rw [Array.getElem?_eq_none (show b.data.size ≤ i from Nat.le_of_not_lt h)]; rfl

computed headNum : Nat := digits parts.val.1.data.toList
computed tailNum : Nat := digits parts.val.2.2.2.data.toList

-- The 64-byte header and unchanged bytes up to offset 8194 precede the
-- new directory. Both boundaries and the final size are checked by reduction.
private theorem visible_bytes (i : Nat) :
    bytes visible i = if i < 64 then headNum >>> (8*i) % 256 else
      if i-64 < 8130 then bytes file (64+(i-64)) else tailNum >>> (8*(i-64-8130)) % 256 := by
  rw [parts.property,rebuilt_bytes,packed parts.val.1,packed parts.val.2.2.2,
    headNum_is,tailNum_is,file_size]
  rfl

private theorem visible_size : visible.size = 8776 := by
  rw [parts.property,rebuilt_size,file_size]
  rfl

private theorem visible_get (i : Nat) : visible.get! i = UInt8.ofNat (bytes visible i) :=
  SparseFile.get_byte _ _

private theorem visible_extract (i j : Nat) :
    visible.extract i j =
      ⟨((List.range (min j visible.size - i)).map fun k =>
        UInt8.ofNat (bytes visible (i+k))).toArray⟩ := by
  rw [parts.property,rebuilt_extract]

attribute [local cbv_opaque] visible
attribute [local cbv_eval] visible_bytes visible_size visible_get visible_extract

theorem present : inspect visible = .ok (true,true,true,2,62,0x401000,1) := by cbv
theorem absent : inspect own = .ok (false,false,false,2,62,0x401000,1) := by
  rw [← file_is]; cbv

#print axioms finished
#print axioms present
#print axioms absent
end LinkReference.Equivalence.DriverStripPair
