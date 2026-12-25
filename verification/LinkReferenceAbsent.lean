import LinkReferenceSectionNames
import LinkReferenceLacking

/-! Weak requests for the endpoints of a missing C-named section, and for names that the linker of the mode doesn't define.
Do this only after ordinary resolution and archive selection. A real
section, even if empty, has its own placement and retention rules. -/
namespace LinkReference.SectionBounds.Absent
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

/-- References store the base-257 key. Recover a candidate spelling
and check its exact key again before supplying a zero value. -/
def digits (n : Nat) (acc : List Nat) : List Nat :=
  if n = 0 then acc else digits (n/257) ((n % 257 - 1) :: acc)
termination_by n
decreasing_by omega

def candidate (k : Nat) : Option Edge :=
  let raw := digits k []
  let stop := (LinkReserved.ascii "__stop_").isPrefixOf raw
  let sec := raw.drop (LinkReserved.ascii (if stop then "__stop_" else "__start_")).length
  if sectionIdentifier sec then
    match edge [] sec stop with
    | some s => if s.name.bytes == raw && key s.name.bytes == k then some s else none
    | none => none
  else none

/-- A name that the linker of the mode doesn't define. It stands for no section. -/
def undefinedIn (f : Option Flavor) (k : Nat) : Option Edge :=
  ((lacking f).find? fun n => key n.bytes == k).map fun n => ⟨[],n,false,[]⟩

def zero (f : Option Flavor) (k : Nat) : Option Edge := (candidate k).or (undefinedIn f k)

theorem either {f k s} (made : zero f k = some s) : candidate k = some s ∨ key s.name.bytes = k ∧ s.name ∈ lacking f := by
  rcases Option.or_eq_some_iff.mp made with h | ⟨_,h⟩
  · exact .inl h
  · obtain ⟨n,found,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inr ⟨by simpa using List.find?_some found,List.mem_of_find?_eq_some found⟩

theorem either_ids {f k s} (made : zero f k = some s) : s.ids = [] ∨ candidate k = some s := by
  rcases Option.or_eq_some_iff.mp made with h | ⟨_,h⟩
  · exact .inr h
  · obtain ⟨n,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl rfl

def eligible (i : Input) (ps : List Part) (es : List Edge) (s : Edge) :=
  let k := key s.name.bytes
  (lookup i k).isNone && !ps.any (fun p => LinkArrays.canonical p.name == s.secName) &&
    !es.any (fun e => e.name.bytes == s.name.bytes) &&
    weakOnly i k

def find (opt : LinkOptions) (i : Input) (ps : List Part) (es : List Edge) :=
  if opt.script.isSome then [] else
  let refs := (select i).flatMap Object.refs
  let keys := ((refs.filter Ref.weak).map Ref.key).eraseDups
  (keys.filterMap (zero opt.flavor)).filter (eligible i (surviving i ps opt) es)

/-- A full directory may omit these symbols or keep undefined weak
rows. A defined global is evidence of a different resolution. -/
def directory (b : ByteArray) (es : List Edge) : Bool :=
  match readInfoAs 8 2 b with
  | .error _ => false
  | .ok f => f.symbols.all fun s =>
      s.binding == 0 || !es.any (fun e => e.name.bytes == s.name) ||
        (s.binding == 2 && s.sect == 0 && s.value == 0 && s.size == 0)

def check (v : View) (es : List Edge) :=
  match v with
  | .audit b false => es.isEmpty || directory b es
  | _ => true

end LinkReference.SectionBounds.Absent
