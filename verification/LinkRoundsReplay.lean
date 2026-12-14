import LinkAdoption

/-! The instrumented replacement attempt reads the old output and the
current direct inputs. Check the service reply against the current ELF
names, excluding the changed inputs absent from Shelf's direct tables. -/

open LinkAdoption LinkObjects

namespace LinkRounds
open LinkClosure

/-- Changed direct files never enter Shelf's movement tables. They must
already have complete placements. All other namers must appear in the
reply, in any order, once per file. -/
def accepts (os : List LinkResolve.Object) (edited users : List Nat) (s : State) (r : Round) : Prop :=
  (∀ i ∈ edited, i ∈ s.whole) ∧ users.Nodup ∧
    users.Perm ((expected os (s.names ++ r.move.keys)).filter fun i => !edited.contains i)

def Complete (os : List LinkResolve.Object) (t : State) : Prop :=
  ∀ i ∈ expected os t.names, i ∈ t.whole

theorem adopted {os : List LinkResolve.Object} {edited users : List Nat}
    {s t : State} {r : Round} {c : Env}
    (reply : accepts os edited users s r)
    (lookup : c.users (s.names ++ r.move.keys) = some users)
    (ok : advance c s r = some t) : Complete os t := by
  obtain ⟨old,distinct,perm⟩ := reply
  obtain ⟨_,us,read,_,used,_,names,_⟩ := advance_exact.mp ok
  rw [lookup] at read
  cases read
  have all := (consume_exact used distinct).2
  intro i m
  rw [names] at m
  apply (all i).mpr
  by_cases changed : i ∈ edited
  · exact .inr (old _ changed)
  · exact .inl (perm.mem_iff.mpr (List.mem_filter.mpr ⟨m,by simp [changed]⟩))

def verify (os : List LinkResolve.Object) (edited users : List Nat) (s : State) (r : Round)
    (c : Env) (lookup : c.users (s.names ++ r.move.keys) = some users) :
    ResultOf {t : State // Complete os t} := do
  if h : (∀ i ∈ edited, i ∈ s.whole) ∧ users.Nodup ∧
      users.Perm ((expected os (s.names ++ r.move.keys)).filter fun i => !edited.contains i) then
    match ok : advance c s r with
    | none => throw "unexpected successful adoption"
    | some t => return ⟨t,adopted h lookup ok⟩
  else throw "inconsistent movement users or missing whole input"

end LinkRounds

private structure Files where
  paths : List String
  bytes : List ByteArray
  objects : List LinkResolve.Object
  edited : List Nat
  priorSize : Nat

private def number (s : String) : ResultOf Nat := do
  let some n := s.toNat? | throw s!"invalid number {s}"
  return n

private def bit (s : String) : ResultOf Bool :=
  match s with
  | "1" => .ok true
  | "0" => .ok false
  | _ => .error s!"expected bit {s}"

private def names (words : List String) :=
  words.map fun s => key (s.toUTF8.data.toList.map UInt8.toNat)

private def index (paths : List String) (path : String) : ResultOf Nat := do
  unless path ∈ paths do throw s!"missing object {path}"
  return paths.indexOf path

private def row (f : Files) (path len : String) : ResultOf Nat := do
  let i ← index f.paths path
  unless (← number len) == (f.bytes[i]!).size do throw s!"size mismatch for {path}"
  return i

private def state (f : Files) (entries : List String) : ResultOf Objects := do
  let fields ← entries.mapM fun s => do
    let [path,len,whole] := s.splitOn ":" | throw s!"bad changed key {s}"
    return (← row f path len, ← bit whole)
  let held := fields.map Prod.fst
  unless held.Nodup do throw "duplicate changed key"
  return ⟨held,(fields.filter Prod.snd).map Prod.fst⟩

private def same (s t : Objects) : Bool :=
  s.held == t.held && decide (s.whole.Perm t.whole.eraseDups)

private def phase (label : String) (words : List String) : ResultOf (List String) := do
  let tag :: rest := words | throw s!"missing {label}"
  unless tag == label do throw s!"expected {label}, got {tag}"
  return rest

private def step (f : Files) (previous : Option State) (rows : List (List String)) :
    ResultOf State := do
  let [begin,prior,known,required,moving,accumulated,readers,objects,bytes,after,done] := rows
    | throw "incomplete movement round"
  let ["begin",rounds,image,rust,ordinary,x86,pie,dynamic] := begin | throw "bad movement header"
  let start ← state f (← phase "before" prior)
  let s := previous.getD (initial start)
  if previous.isNone then
    unless start.held.Perm f.edited do throw "initial changed keys"
  else
    unless same start s.toObjects do throw "broken movement chain"
  unless s.rounds == (← number rounds) && f.priorSize == (← number image) do
    throw "wrong movement counter or previous image size"
  unless (names (← phase "prior" known)).Perm s.names.eraseDups do throw "prior names"
  let keys := names (← phase "addresses" moving)
  let all := names (← phase "accumulated" accumulated)
  unless !keys.isEmpty && decide (all.Perm (s.names ++ keys).eraseDups) do
    throw "movement accumulation"
  let users ← (← phase "users" readers).mapM fun k => do
    let [path,len] := k.splitOn ":" | throw s!"bad user {k}"
    row f path len
  let c : Env := ⟨f.priorSize,← bit rust,← bit ordinary,← bit x86,← bit pie,← bit dynamic,
    false,false,names (← phase "required" required),fun i => f.bytes[i]!.size,fun _ => some users⟩
  unless c.x86 && !c.pie && !c.dynamic do throw "expected static x86-64"
  let r : Round := ⟨.addresses keys,fun _ => false,fun _ => false⟩
  let t := (← LinkRounds.verify f.objects f.edited users s r c rfl).val
  let ["objects",count,most] := objects | throw "missing object budget"
  let ["bytes",amount,limit] := bytes | throw "missing byte budget"
  let charged := start.held ++ fresh start users
  unless (← number count) == charged.length && (← number most) == Mir.objects c.image c.rust &&
      (← number amount) == cost c charged && (← number limit) == Mir.bytes c.image c.rust do
    throw "movement budget mismatch"
  let ["done",counter] := done | throw "movement stopped before success"
  unless t.rounds == (← number counter) && same (← state f (← phase "after" after)) t.toObjects do
    throw "wrong adopted keys or next round number"
  return t

def main (args : List String) : IO Unit := do
  let dir :: size :: files := args | throw (IO.userError "expected snapshot and object names")
  let paths := files.takeWhile (· != ":")
  let rest := (files.drop paths.length).drop 1
  let edits := rest.takeWhile (· != ":")
  let moved := names ((rest.drop edits.length).drop 1)
  unless !edits.isEmpty && decide paths.Nodup do throw (IO.userError "invalid movement inputs")
  let data ← paths.mapM fun p => IO.FS.readBinFile (System.FilePath.mk dir / System.FilePath.mk p)
  let (source,_) ← IO.ofExcept (decode data [] none)
  let f : Files := ⟨paths,data,source.regular,← IO.ofExcept (edits.mapM (index paths)),
    ← IO.ofExcept (number size)⟩
  let input ← IO.getStdin
  let mut last := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let mut rows := [line.trim.splitOn " "]
    for _ in [:10] do
      rows := (← input.getLine).trim.splitOn " " :: rows
    rows := rows.reverse
    let current ← IO.ofExcept (step f last rows)
    -- A removed reader must fail the independent ELF comparison.
    if rows[6]!.length > 1 then
      match step f last (rows.set 6 ["users"]) with
      | .error "inconsistent movement users or missing whole input" => pure ()
      | _ => throw (IO.userError "failed to detect omitted movement reader")
    -- Exercise the inventory, user, request, charge and state comparisons.
    for (i,change) in [(1,["before"]),(4,["addresses"]),(5,["accumulated"]),
        (6,rows[6]! ++ ["unknown.o:0"]),(7,["objects","0","0"]),
        (8,["bytes","0","0"]),(9,["after"]),(10,["done","0"])] do
      if let .ok _ := step f last (rows.set i change) then
        throw (IO.userError s!"accepted changed movement row {i}")
    last := some current
  let some result := last | throw (IO.userError "missing movement sequence")
  unless moved.all result.names.contains do throw (IO.userError "movement request missing for changed address")
  IO.println result.rounds
