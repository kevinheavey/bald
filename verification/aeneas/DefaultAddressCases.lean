import LayoutDefaultAddresses

/-! `options`, and `assign` with calls that place nothing: RELRO starts at 0x2000 and ends at 0x2345, and the file ends at 0x3000. -/
open Aeneas Aeneas.Std Result bald_layout_default_addresses
namespace DefaultAddressCases

instance : Foreign Unit where
instance : Calls Unit where
  function0 _ _ := ok none
  function1 outs _ g base c _ _ :=
    ok (.Ok (),outs,g,base,{ c with offset := 12288#u64, relro_start := some 8192#u64, relro_end := 9029#u64 })
  function2 _ x _ := ok x
  function3 g _ _ off _ := ok (g,off)
  function4 outs _ off := ok (.Ok (),outs,off)

/-- The RELRO range, and the end of the file. -/
def placed (relro : Bool) : Option (List Nat) :=
  match (assign (σ := Unit) (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) ⟨.from [] (by scalar_tac)⟩
    { base := 4194304#u64, headers := 176#u64, pages := ⟨4096#u64,4096#u64⟩, separate := .Code, relro, lazy := 0#u64, word := 8#u64
      apart := false, now := true }).match with
  | .ok (.Ok a,_) => some [a.relro.address.val,a.relro.offset.val,a.relro.size.val,a.file.val]
  | _ => none

/-- Without `-z relro` nothing is protected. -/
def RelroAsked := placed false
def LoadedEnd := placed true

/-- The page sizes and the bytes of a lazy GOT's header for `-z now`, for a lazy link, and for a page size that is no power of two. -/
def OptionLazy : List (Option (List Nat)) := [(true,4096#u64),(false,4096#u64),(false,5000#u64)].map fun (now,page) =>
  match (options { base := 4194304#u64, headers := 176#u64, page, relro_page := 4096#u64, separate := .Code, relro := true, now, reserved := 24#u64
                   word := 8#u64, apart := false } (.from [] (by scalar_tac))).match with
  | .ok (some o) =>
    let load : Std.U64 := o.pages.load
    let relro : Std.U64 := o.pages.relro
    some [load.val,relro.val,o.lazy.val]
  | _ => none

end DefaultAddressCases
