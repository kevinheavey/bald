import MachoWordsSkips

/-! Which names a word isn't. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open RustText

theorem _root_.RustText.Text.not {a : Str} {w : String} (t : Text a w) {names : List String} (n : w ∉ names) : Not a names := by
  rintro n' m h rfl
  exact n ((bytes_inj ((text_iff.mp t).symm.trans (toStr_bytes n' h))) ▸ m)

end bald_args_macho_words
