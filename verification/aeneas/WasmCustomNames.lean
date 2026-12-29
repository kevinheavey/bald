import Aeneas
import WasmLinkUtf8

/-! Names of custom sections. The claim has them with a character for each byte, and Rust has the bytes. -/
open Aeneas Aeneas.Std Result
namespace WasmCustomNames

/-- A name of Bald's, as the claim has it. -/
def Named (n : String) (label : Str) : Prop := n = CoreLink.spell label.utf8

/-- Rust's strings are valid UTF-8, so the names that the module gets are as well. -/
theorem Named.valid {n : String} {label : Str} (h : Named n label) (valid : label.utf8.IsValidUTF8) : WasmLink.utf8 (CoreLink.letters n) = true :=
  h ▸ WasmLink.utf8_valid valid

private theorem literal_utf8 (s : String) (h) : (toStr s h).utf8 = s.toByteArray := by
  apply ByteArray.ext
  apply Array.ext'
  have back : ∀ x : UInt8, UInt8.ofNat (⟨x.toBitVec⟩ : Std.U8).val = x := fun x => UInt8.ofNat_toNat
  simp only [Str.utf8,toStr,Slice.from_val,List.map_map,Function.comp_def,ByteArray.toList_eq_data]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
  exact back x

/-- The numbers of the letters of a name are its bytes. -/
theorem Named.letters {n : String} {label : Str} (h : Named n label) : CoreLink.letters n = label.val.map (·.val) := by
  have codes (x : ByteArray) : CoreLink.letters (CoreLink.spell x) = x.data.toList.map UInt8.toNat :=
    CoreLink.letters_exact fun c m => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp m; exact y.toNat_lt
  rw [h,codes]
  show (label.val.map fun b : Std.U8 => b.val.toUInt8).map UInt8.toNat = _
  rw [List.map_map]
  refine List.map_congr_left fun b _ => ?_
  have : b.val < 256 := b.bv.isLt
  simp only [Function.comp,Nat.toUInt8,UInt8.toNat_ofNat']
  omega

private theorem letters_inj : Function.Injective CoreLink.letters := fun a b h => by
  refine String.toList_inj.mp ((List.map_inj_right fun x y e => ?_).mp h)
  exact Char.toNat_inj.mp e

private theorem bytes_inj : ∀ x y : Std.U8, x.val = y.val → x = y := fun _ _ => UScalar.eq_of_val_eq

/-- A literal is itself in both. `plain` is decided for each. -/
theorem Named.is {n k : String} {label : Str} {h} (named : Named n label) (plain : CoreLink.spell k.toByteArray = k) : label = toStr k h ↔ n = k := by
  have mine : Named k (toStr k h) := by unfold Named; rw [literal_utf8,plain]
  constructor
  · rintro rfl
    exact named.trans mine.symm
  · rintro rfl
    exact Slice.ext _ _ ((List.map_inj_right bytes_inj).mp (named.letters.symm.trans mine.letters))

/-- And so is the question whether a name starts with it. -/
theorem Named.starts {n k : String} {label : Str} {h} (named : Named n label) (plain : CoreLink.spell k.toByteArray = k) :
    core.str.Str.starts_with core.str.pattern.PatternStr label (toStr k h) = ok (n.startsWith k) := by
  have mine : Named k (toStr k h) := by unfold Named; rw [literal_utf8,plain]
  unfold core.str.Str.starts_with
  congr 1
  rw [Bool.eq_iff_iff,String.startsWith_string_iff,← List.prefix_map_iff_of_injective (f := Char.toNat) (fun _ _ => Char.toNat_inj.mp)]
  show _ ↔ CoreLink.letters k <+: CoreLink.letters n
  rw [named.letters,mine.letters,List.prefix_map_iff_of_injective bytes_inj,← List.isPrefixOf_iff_prefix]
  simp only [core.str.pattern.width,Option.isSome_map,List.find?_cons,List.find?_nil]
  split <;> simp_all

end WasmCustomNames
