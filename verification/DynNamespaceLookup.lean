import DynNamespaceResident

/-! Explicit ELF lookups. A request names the calling mapping for
RTLD_DEFAULT and RTLD_NEXT, or the mapping represented by a direct
dlopen handle. Lookup never writes a relocation slot. -/
namespace Relr.Dynamic.Namespace.Lookup

inductive Mode where
  | handle
  | defaultScope
  | next
  deriving DecidableEq, Repr

structure Query where
  mode : Mode
  key : NameBytes
  generation : Nat
  name : NameBytes
  version : Option NameBytes
  deriving DecidableEq, Repr

variable {c : Catalog}

/-- The first local list belongs to the group that brought in the
caller. A startup group grows as later global loads are published. -/
def loader (st : State c) (f : Frame c) :=
  match f.locals.head? with
  | none => []
  | some g => if st.startup == some g.key then st.globals else g.order

def path (st : State c) (f : Frame c) : Mode → Names
  | .handle => f.home.order
  | .defaultScope => f.scope st.globals
  | .next => ((loader st f).dropWhile (· != f.key)).tail

def allowed (st : State c) (q : Query) :=
  (q.mode != .handle || st.handles.contains q.key) &&
  !q.name.isEmpty && !q.name.contains 0 &&
  q.version.all (fun v => !v.isEmpty && !v.contains 0 && VersionTable.hash v != 0)

/-- In a dlvsym request, a versioned object must supply the requested
version. An object without a version table can still interpose. -/
def request (q : Query) : Symbol :=
  ⟨[],q.name,0,false,false,0,q.version,true,false,false,false,false,false⟩

/-- dlsym requests the public interface. Disable the compatibility
preference for index 2 used by unversioned *relocations*. Preserve
the original physical symbol in the result and in the unique table. -/
def publicInterface (s : Symbol) := {s with legacy := false}

def choose (dw : Bool) (rows : List Symbol) (q : Query) : Option Symbol := do
  let winner ← search dw (rows.map publicInterface) (request q)
  rows.find? fun s => publicInterface s == winner

def selected (st : State c) (f : Frame c) (q : Query) :=
  choose c.config.dynamicWeak (c.symbols (path st f q.mode)) q

def answer (st : State c) (f : Frame c) (q : Query) :=
  (selected st f q).map (Unique.canonical st.unique)

/-- Only RTLD_DEFAULT adds a lifetime dependency. Keep these pins
separate from initial relocations and lazy calls. -/
def retain (q : Query) (target : Option Symbol) (f : Frame c) :=
  let more := target.toList.filterMap fun s =>
    if q.mode == .defaultScope && f.key == q.key && !f.home.order.contains s.owner &&
        !f.lookups.contains s.owner then some s.owner else none
  {f with lookups := f.lookups ++ more}

def commit (st : State c) (q : Query) (target : Option Symbol) : State c :=
  let fresh := target.toList.filter Symbol.unique
  {st with
    unique := Unique.extend st.unique fresh
    permanent := st.permanent ++ (fresh.map Symbol.owner).filter (!st.permanent.contains ·)
    frames := st.frames.map (retain q target)}

end Relr.Dynamic.Namespace.Lookup
