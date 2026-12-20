module
public import SymbolInput.Types
@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false in
/-- Library contract of memchr. Search for the first matching byte. -/
def memchr_1.memchr.memchr (byte : Std.U8) (s : Slice Std.U8) : Result (Option Std.Usize) :=
  let i := s.val.findIdx (fun x => decide (x = byte))
  ok (if h : i < s.val.length then some (Usize.ofNatCore i (by have := h.le.trans s.property; scalar_tac)) else none)
