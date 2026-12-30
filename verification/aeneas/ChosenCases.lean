import PeExportMerge

/-! Small observations of how Bald chooses exports. A request is a name, a target, whether that is in another DLL, a number and whether there
is no name. -/
open Aeneas Aeneas.Std Result bald_pe_export_merge
open bald_pe_export_merge.bald_pe_export_request (ExportRequest ExportNumbering)
namespace ChosenCases

private def word (s : String) : bstr.bstring.BString :=
  ⟨alloc.vec.Vec.from ((s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩).take 9) (by simp only [List.length_take]; scalar_tac)⟩

private def text (n : bstr.bstring.BString) : String := String.ofList (n.bytes.val.map fun b => Char.ofNat b.val)

private def number (n : Nat) : Option (core.num.nonzero.NonZero Std.U16 core.num.niche_types.NonZeroU16Inner) :=
  if h : 0 < n ∧ n < 2^16 then some ⟨⟨UScalar.ofNatCore n (by simpa using h.2),by simp [UScalar.ofNatCore_val_eq]; omega⟩⟩ else none

private def request (called target : String) (away : Bool := false) (n : Nat := 0) (nameless : Bool := false) (other : String := "") : ExportRequest :=
  { «name» := word called, target := word target, destination := if away then .Forwarder else .Local,
    numbering := match number n,nameless with
      | none,false => .Auto
      | none,true => .GnuAutoNoname
      | some n,true => .Noname n
      | some n,false => .Named n,
    data := false, «private» := false, constant := false,
    renames := if other = "" then none else some ⟨false,some (word other),none,none,false⟩ }

private def listed (r : core.result.Result (std.collections.hash.map.HashMap bstr.bstring.BString ExportRequest) anyhow.Error) (gnu : Bool) :
    Option (List (String × Option String × Nat × Bool × Option String)) := do
  let .Ok m := r | none
  let .ok (.Ok out) := (assign_ordinals m gnu).match | none
  let .ok entries := (table_entries out.deref).match | none
  some (entries.val.map fun e => (text e.name,e.target.map text,e.ordinal.val,e.noname,e.forwarder.map text))

private def vector (l : List ExportRequest) : alloc.vec.Vec ExportRequest := if h : l.length ≤ Std.Usize.max then .from l h else .new _

/-- What Bald exports with the rules of LLD. The first `n` requests are those of objects. -/
def windows (l : List ExportRequest) (n : Std.Usize) := match (merge_requests (vector l) n (.new _) (.new _)).match with
  | .ok (r,_,_) => listed r false
  | _ => none

/-- The same with those of GNU ld. -/
def gnu (l : List ExportRequest) (n : Std.Usize) := match (merge_gnu_requests (vector l) n none).match with
  | .ok (r,_) => listed r true
  | _ => none

/-- The first request for a name counts if they want different symbols, even if an object made it. -/
def ChosenFirst := windows [request "f" "f",request "f" "g"] 1#usize
/-- One for another DLL replaces a symbol. -/
def ChosenAway := windows [request "f" "f",request "f" "o.f" true] 0#usize
/-- The command replaces what an object says. -/
def ChosenCommand := windows [request "f" "f",request "f" "f" (n := 5)] 1#usize
/-- Only requests of objects can be repeated with a number. -/
def ChosenRepeat := windows [request "f" "f" (n := 5),request "f" "f" (n := 5)] 0#usize
/-- Exports with one name in the table are one. -/
def ChosenOther := windows [request "a" "x" (other := "t"),request "t" "y"] 0#usize
/-- An object repeats itself. -/
def ChosenDirective := windows [request "f" "f" (n := 5),request "f" "f" (n := 5)] 2#usize

/-- GNU ld looks at objects last, and forgets a request that says nothing new but its flags. -/
def ChosenLast := gnu [request "f" "f" (nameless := true),request "f" "f"] 1#usize
/-- Repeats change nothing. -/
def ChosenOnce := gnu [request "f" "f",request "g" "g",request "f" "f" (nameless := true)] 0#usize
/-- The last number counts. -/
def ChosenLatest := gnu [request "f" "f" (n := 3),request "f" "f" (n := 5),request "e" "e"] 0#usize
/-- Two numbers are two requests. -/
def ChosenKey := gnu [request "f" "f" (n := 3),request "f" "f" (n := 5)] 0#usize
/-- A flag of any request counts. -/
def ChosenFlag := gnu [request "f" "f",request "f" "g" (n := 4) (nameless := true)] 0#usize

/-- An export gets the number that it asks for. -/
def ChosenNumber := windows [request "f" "f" (n := 7),request "e" "e"] 0#usize
/-- The table says where another symbol is. -/
def ChosenTarget := windows [request "f" "g",request "e" "e"] 0#usize
/-- A name in another DLL is no symbol. -/
def ChosenForward := windows [request "f" "o.g" true,request "e" "e"] 0#usize

/-- The names that only the first `n` requests have. -/
private def ways (l : List ExportRequest) (n : Std.Usize) : List String := match (automatic.only_objects (vector l).deref n).match with
  | .ok s => s.keys.map text
  | _ => ["fails"]

/-- A command names `c`, an object names `b` and `c`. -/
private def named : List ExportRequest := [request "b" "b",request "c" "c",request "c" "c"]
def UnnamedObjects := ways [request "b" "b",request "c" "c"] 1#usize
def UnnamedCommand := ways named 2#usize

/-- What Bald exports if an object defines `a` twice, as code and as data, then `b` as `x` and `c` as `y`. -/
private def unnamed : Option (List (String × Option String × Nat × Bool × Option String)) := match (do
    let (.Ok m,_,_) ← merge_requests (vector named) 2#usize (.new _) (.new _) | fail .panic
    let s ← automatic.only_objects (vector named).deref 2#usize
    let (m,s) ← automatic.add_automatic m s (word "a") (word "_a") false
    let (m,s) ← automatic.add_automatic m s (word "a") (word "z") true
    let (m,s) ← automatic.add_automatic m s (word "b") (word "x") false
    let (m,_) ← automatic.add_automatic m s (word "c") (word "y") false
    ok m).match with
  | .ok m => listed (.Ok m) false
  | _ => none
def UnnamedWay := unnamed
def UnnamedOnce := unnamed
def UnnamedTarget := unnamed

/-- What `--kill-at` leaves of names. -/
private def cut (names : List String) (last : Bool) : List String := names.map fun s => match (kill_at.cut (word s).bytes.deref last).match with
  | .ok out => String.ofList (out.val.map fun b => Char.ofNat b.val)
  | _ => "fails"
/-- LLD cuts at the first `@`, and GNU ld at the last. -/
def KillLast := cut ["w@@4"] true ++ cut ["w@@4"] false
/-- Names of C++ stay. -/
def KillCxx := cut ["?f@@Y"] false
/-- `__fastcall` functions have one in front. -/
def KillFast := cut ["@f@8"] false

/-- LLD cuts the requests. -/
def KillRequests := match (kill_at.cut_requests (vector [request "f@@4" "x"])).match with
  | .ok l => match (merge_requests l 0#usize (.new _) (.new _)).match with
    | .ok (r,_,_) => listed r false
    | _ => none
  | _ => none
/-- GNU ld cuts what is left of them. -/
private def killed (l : List ExportRequest) := match (merge_gnu_requests (vector l) 0#usize none).match with
  | .ok (.Ok m,_) => match (kill_at.cut_merged m true).match with
    | .ok m => listed (.Ok m) true
    | _ => none
  | _ => none
/-- The least name before counts. -/
def KillOrder := killed [request "f@8" "a",request "f@4" "b"]
def KillMerged := killed [request "w@@4" "a"]
def KillStays := killed [request "f@4" "a"]

end ChosenCases
