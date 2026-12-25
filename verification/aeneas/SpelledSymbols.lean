import ParallelNames
import SpelledNames

/-! The names of all symbols after both ways to write them: each place has the name of its symbol, up to the first `@`. -/
open Aeneas Aeneas.Std
open bald_layout_dyn_info
open bald_input_types (GlobalId)
open bald_layout_types (DynStringOffset DynamicSymbolHash)
open SymbolNames (Named_ closed at_)
open LookupNames (Joined)
open SpelledNames (Spelled)
namespace SpelledSymbols

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Names behind each other, each with its NUL. -/
theorem spelled_of {old table : List Std.U8} {texts : List (List Std.U8)} {places : List DynStringOffset} (is : table = old ++ texts.flatMap closed) (small : table.length < 2^32)
    (count : places.length = texts.length)
    (each : ∀ (i : Nat) o, places[i]? = some o → (old ++ (texts.take i).flatMap closed).length < 2^32 → at_ o = (old ++ (texts.take i).flatMap closed).length)
    (clean : ∀ text ∈ texts, 0#u8 ∉ text) : Spelled table places (texts.map fun text => text.map UScalar.val) := by
  refine ⟨by simpa using count,fun i o named o_ named_ => ?_⟩
  rw [List.getElem?_map] at named_
  obtain ⟨text,text_,rfl⟩ := Option.map_eq_some_iff.1 named_
  have lt := (List.getElem?_eq_some_iff.1 text_).1
  have split_ : texts = texts.take i ++ text :: texts.drop (i+1) := by
    rw [← (List.getElem?_eq_some_iff.1 text_).2,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have whole : table = (old ++ (texts.take i).flatMap closed) ++ (text ++ 0#u8 :: (texts.drop (i+1)).flatMap closed) := by
    rw [is]
    conv => lhs; rw [split_]
    simp [closed]
  have room : (old ++ (texts.take i).flatMap closed).length < 2^32 := by
    have := congrArg List.length whole
    simp only [List.length_append,List.length_cons] at this ⊢
    omega
  refine ⟨((texts.drop (i+1)).flatMap closed).map UScalar.val,?_,fun mem => ?_⟩
  · rw [show o.val = _ from each i o o_ room,whole,List.drop_left']
    · simp
    · rfl
  · obtain ⟨x,m,zero⟩ := List.mem_map.1 mem
    obtain rfl : x = 0#u8 := UScalar.eq_of_val_eq zero
    exact clean text (List.mem_of_getElem? text_) m

/-- After `name_symbols`. -/
theorem few {globals : Slice bald_resolve_types.Global} {old now : dynsym.BuiltSymbols} {order : List GlobalId} {texts : List (List Std.U8)}
    (named : Named_ (σ := σ) globals old now order texts) (first : old.name_offsets.val = []) (small : now.dynstr.val.length < 2^32) (clean : ∀ text ∈ texts, 0#u8 ∉ text) :
    Spelled now.dynstr.val now.name_offsets.val (texts.map fun text => text.map UScalar.val) := by
  obtain ⟨more,more_,long,places⟩ := named.offsets
  rw [more_,first,List.nil_append]
  exact spelled_of named.table small long places clean

/-- After `name_in_parallel`. -/
theorem many {globals : Slice bald_resolve_types.Global} {style : bald_args_elf.HashStyle} {hashed : Bool} {old table : List Std.U8} {order : List GlobalId}
    {texts : List (List Std.U8)} {offsets : List DynStringOffset} {hashes : List DynamicSymbolHash} (joined : Joined (σ := σ) globals style hashed old order texts table offsets hashes)
    (small : table.length < 2^32) (clean : ∀ text ∈ texts, 0#u8 ∉ text) : Spelled table offsets (texts.map fun text => text.map UScalar.val) :=
  spelled_of joined.table_ small joined.places.1 joined.places.2 clean

#print axioms few
#print axioms many
end SpelledSymbols
