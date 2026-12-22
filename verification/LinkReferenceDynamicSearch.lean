import LinkReferenceDynamicCatch
import LinkReferenceDynamicRuntimeTables

/-! Search one C++ call site's action chain in the encoded order.
Offsets are relative to the FDE's start. The caller supplies the PC
inside a call, after any return-address adjustment. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind.Search
open Exceptions (TypeEntry Table)
open Relr.Elf (bytes)

/-- A missing call site is distinct from one explicitly recording
no landing pad. The personality may terminate on an uncovered PC. -/
inductive Decision where
  | gap
  | propagate
  | cleanup (pad : Nat)
  | handler (pad index : Nat) (name : Option Name)
  deriving DecidableEq, Repr

/-- The one-byte signed displacement starts at the second byte.
The validity proof bounds this computation for every accepted root. -/
def filters (b : ByteArray) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | fuel+1, p => do
    let link := bytes b (p+1)
    if link = 0 then return [bytes b p]
    return bytes b p :: (← filters b fuel (p+1+link-128))

def typeAt (ts : List TypeEntry) (index : Nat) :=
  (ts.find? (·.index == index)).map (·.name)

/-- Only positive filters can select a catch. A missing type at a
validated positive index is the ABI's null catch-all entry. -/
def accepts (test : Name → Option Bool) (ts : List TypeEntry) (k : Nat) : Option Bool :=
  if k = 0 then some false else
  match typeAt ts k with
  | none => some true
  | some name => test name

def first (accept : Nat → Option Bool) : List Nat → Option (Option Nat)
  | [] => some none
  | k::ks => do
    if ← accept k then return some k
    first accept ks

def decideSite (test : Name → Option Bool) (ts : List TypeEntry)
    (b : ByteArray) (t : Table) (c : Exceptions.CallSite) : Option Decision := do
  if c.pad = 0 then return .propagate
  if c.action = 0 then return .cleanup c.pad
  let h ← t.chain
  let fs ← filters b h.count (t.start+c.action-1)
  match ← first (accepts test ts) fs with
  | some k => return .handler c.pad k (typeAt ts k)
  | none => return if fs.contains 0 then .cleanup c.pad else .propagate

/-- The imported profile contains only fundamental types, their
pointers and the listed standard exception classes. With a pointer
throw, allow adding const and conversion to a suitably qualified
void pointer. A thrown nullptr_t also matches any listed pointer. -/
def builtin (src dst : Name) : Bool :=
  let pointer := ascii "_ZTIP"
  let qualified := ascii "_ZTIPK"
  src == dst ||
    (pointer.isPrefixOf dst && (src == ascii "_ZTIDn" ||
      (pointer.isPrefixOf src &&
        (dst == ascii "_ZTIPKv" || (!qualified.isPrefixOf src &&
          (dst == ascii "_ZTIPv" || dst == qualified ++ src.drop pointer.length))))))

def standard (src dst : Name) : Bool :=
  let member := fun (xs : List String) => xs.any fun s => src == ascii ("_ZTISt" ++ s)
  src == dst || dst == ascii "_ZTISt9exception" ||
    (dst == ascii "_ZTISt11logic_error" &&
      member ["12out_of_range","12length_error","12domain_error","16invalid_argument"]) ||
    (dst == ascii "_ZTISt13runtime_error" &&
      member ["11range_error","15underflow_error","14overflow_error"])

/-- User classes in this profile have complete local ancestry.
Imported classes and fundamental types belong to separate families. -/
def matchesType (ds : List Rtti.Entry) (src dst : Name) : Option Bool :=
  if Cxx.imported src then
    some (Cxx.imported dst && (if Cxx.classes.contains src then standard src dst else builtin src dst))
  else (Rtti.conversion ds src dst).map Option.isSome

def dispatch (a : Source) (data : List Nat) (ds : List Rtti.Entry) (src : Name)
    (off : Nat) : Option Decision := do
  guard (a.language == .cxx)
  guard (off < a.body.row.span.size)
  guard (Cxx.imported src || (Rtti.conversion ds src src).isSome)
  let t ← (a.decode data).toOption
  let some c := select t off | return .gap
  decideSite (matchesType ds src) a.body.types (array data) t c

end LinkReference.Dynamic.RuntimeCompare.Unwind.Search
