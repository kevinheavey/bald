import LtoControl

/-! Fixed option lists for the native linker. -/
open Aeneas Aeneas.Std Result bald_lto_control
namespace PrefixFieldsCases

def drain : Nat → core.iter.adapters.peekable.Peekable (List Str) Str → List (String × Option String)
  | 0, _ => []
  | n + 1, p =>
    match (native.next_option { next := fun ws => ok (ws.head?,ws.tail) } p).match with
    | .ok (some x,q) => (text x.name,x.value.map text) :: drain n q
    | _ => []
where text (s : Str) := String.ofList ((Slice.val s).map (Char.ofNat ·.val))

def options (words : List Str) := drain 9 ⟨words,none⟩

/-- The first replacement has its three fields and the next has two. -/
def NativePair := options [toStr "thinlto-prefix-replace=a;b",toStr "bald-thinlto-native-prefix=a;b;c",toStr "thinlto-prefix-replace=d;e"]
/-- The other order. -/
def NativeLater := options [toStr "thinlto-prefix-replace=a;b",toStr "thinlto-prefix-replace=d;e",toStr "bald-thinlto-native-prefix=d;e;f"]
def NativeValue := options [toStr "a=b=c",toStr "O2"]

def list (s : Str) : Option Bool :=
  match (native.needs_module_list s).match with
  | .ok b => some b
  | _ => none

def NativeList := (list (toStr "a;b;"),list (toStr "a;b;c"),list (toStr "a;b"))

end PrefixFieldsCases
