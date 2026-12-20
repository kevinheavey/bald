import CliMode
import CliPolicy

/-!
A fragment of expanded ELF argv after one ordinary input. A word outside
this grammar is out of scope, not necessarily invalid in Bald.
-/
namespace CliArgs
open CliMode

inductive Event where
  | mode (k : Kind)
  | search (archive : Bool)
  | whole (on : Bool)
  | needed (on : Bool)
  | copy (on : Bool)
  | policy (flag : CliPolicy.Flag)
  | push | pop
  | lib (name : String)
  | output (name : String)
  deriving Repr, DecidableEq

def words : Event → List String
  | .mode .exe => ["-no-pie"]
  | .mode .pie => ["-pie"]
  | .mode .shared => ["-shared"]
  | .mode .reloc => ["-r"]
  | .search true => ["-Bstatic"]
  | .search false => ["-Bdynamic"]
  | .whole true => ["--whole-archive"]
  | .whole false => ["--no-whole-archive"]
  | .needed true => ["--as-needed"]
  | .needed false => ["--no-as-needed"]
  | .copy true => ["--copy-dt-needed-entries"]
  | .copy false => ["--no-copy-dt-needed-entries"]
  | .policy f => CliPolicy.words f
  | .push => ["--push-state"]
  | .pop => ["--pop-state"]
  | .lib n => ["-l", n]
  | .output n => ["-o", n]

inductive Error where
  | missing (option : String)
  | outside (word : String)
  | unsupportedCopy
  | underflow
  | conflict (reason : Conflict)
  deriving Repr, DecidableEq

def plain : String → Option Event
  | "-r" | "--relocatable" => some (.mode .reloc)
  | "-shared" | "--shared" | "-Bshareable" => some (.mode .shared)
  | "-pie" | "--pic-executable" => some (.mode .pie)
  | "-no-pie" | "--no-pie" => some (.mode .exe)
  | "--push-state" => some .push
  | "--pop-state" => some .pop
  | "--whole-archive" => some (.whole true)
  | "--no-whole-archive" => some (.whole false)
  | "--copy-dt-needed-entries" => some (.copy true)
  | "--no-copy-dt-needed-entries" => some (.copy false)
  | "--as-needed" => some (.needed true)
  | "--no-as-needed" => some (.needed false)
  | "-Bstatic" | "-dn" | "-non_shared" => some (.search true)
  | "-Bdynamic" | "-dy" | "-call_shared" => some (.search false)
  | "--unresolved-symbols=ignore-all" => some (.policy (.report false false))
  | "--unresolved-symbols=ignore-in-object-files" => some (.policy (.report false true))
  | "--unresolved-symbols=ignore-in-shared-libs" => some (.policy (.report true false))
  | "--unresolved-symbols=report-all" => some (.policy (.report true true))
  | "--no-allow-shlib-undefined" => some (.policy (.allow false))
  | "--allow-shlib-undefined" => some (.policy (.allow true))
  | "--warn-unresolved-symbols" => some (.policy (.warn true))
  | "--error-unresolved-symbols" => some (.policy (.warn false))
  | "--noinhibit-exec" => some (.policy .forceOutput)
  | "--fatal-warnings" => some (.policy (.fatal true))
  | "--no-fatal-warnings" => some (.policy (.fatal false))
  | "-w" => some (.policy .quiet)
  | _ => none

def read : List String → Except Error (List Event)
  | [] => .ok []
  | w :: ws =>
    if w == "-l" || w == "-o" then
      match ws with
      | [] => .error (.missing w)
      | n :: rest => (read rest).map ((if w == "-l" then Event.lib n else .output n) :: ·)
    else if w == "-z" then
      match ws with
      | [] => .error (.missing w)
      | n :: rest =>
        if n == "defs" || n == "undefs" then
          (read rest).map (.policy (.defs (n == "defs")) :: ·)
        else .error (.outside n)
    else match plain w with
      | none => .error (.outside w)
      | some e => (read ws).map (e :: ·)

/-- No assumption about the operand, even if it is itself an option. -/
theorem ownership (e : Event) (ws : List String) :
    read (words e ++ ws) = (read ws).map (e :: ·) := by
  cases e with
  | policy f =>
    cases f with
    | report a b => cases a <;> cases b <;> cases ws <;> rfl
    | defs b | allow b | warn b | fatal b => cases b <;> cases ws <;> rfl
    | _ => cases ws <;> rfl
  | mode k => cases k <;> (cases ws <;> rfl)
  | search b | whole b | needed b | copy b => cases b <;> (cases ws <;> rfl)
  | _ => (cases ws <;> rfl)

/-- Substitutions apply to option heads, including in front of a malformed suffix. -/
theorem aliases (ws : List String) :
    read ("--relocatable" :: ws) = read ("-r" :: ws) ∧
    read ("--shared" :: ws) = read ("-shared" :: ws) ∧
    read ("-Bshareable" :: ws) = read ("-shared" :: ws) ∧
    read ("--pic-executable" :: ws) = read ("-pie" :: ws) ∧
    read ("--no-pie" :: ws) = read ("-no-pie" :: ws) ∧
    read ("-dn" :: ws) = read ("-Bstatic" :: ws) ∧
    read ("-non_shared" :: ws) = read ("-Bstatic" :: ws) ∧
    read ("-dy" :: ws) = read ("-Bdynamic" :: ws) ∧
    read ("-call_shared" :: ws) = read ("-Bdynamic" :: ws) := by
  cases ws <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem decode (es : List Event) : read (es.flatMap words) = .ok es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.flatMap_cons, ownership, ih]; rfl

theorem unique {a b : List Event} (h : a.flatMap words = b.flatMap words) : a = b := by
  have eq := congrArg read h
  rwa [decode, decode, Except.ok.injEq] at eq

structure Settings where
  archive : Bool := false
  whole : Bool := false
  needed : Bool := false
  copy : Bool := false
  deriving Repr, DecidableEq

structure State where
  mode : Summary
  policy : CliPolicy.Policy := {}
  localFlags : Settings := {}
  stack : List Settings := []
  output : String := "a.out"
  libs : List (String × Settings) := []
  deriving Repr, DecidableEq

def isLld : Summary → Bool
  | .lld .. => true
  | .gnu .. => false

def apply (s : State) : Event → Except Error State
  | .mode k =>
    match step s.mode k with
    | .error reason => .error (.conflict reason)
    | .ok m =>
      let flags := if !isLld m && k == .reloc then { s.localFlags with archive := true }
                   else s.localFlags
      .ok { s with mode := m, localFlags := flags }
  | .policy f => .ok { s with policy := CliPolicy.step (isLld s.mode) s.policy f }
  | .search b => .ok { s with localFlags.archive := b }
  | .whole b => .ok { s with localFlags.whole := b }
  | .needed b => .ok { s with localFlags.needed := b }
  | .copy b =>
    if isLld s.mode && b then .error .unsupportedCopy
    else .ok { s with localFlags.copy := b }
  | .push => .ok { s with stack := s.localFlags :: s.stack }
  | .pop => match s.stack with
    | [] => .error .underflow
    | top :: rest => .ok { s with localFlags := top, stack := rest }
  | .lib n => .ok { s with libs := (n, s.localFlags) :: s.libs }
  | .output n => .ok { s with output := if isLld s.mode && n.isEmpty then "a.out" else n }

def eval (s : State) (es : List Event) := es.foldlM apply s

def requests (es : List Event) := es.filterMap fun
  | .mode k => some k
  | _ => none

theorem project_step {s t : State} {e : Event} (ok : apply s e = .ok t) :
    run s.mode (requests [e]) = .ok t.mode := by
  cases e <;> simp [apply] at ok
  all_goals try split at ok
  all_goals simp_all [requests, run]
  all_goals subst t; rfl

theorem project {s t : State} {es : List Event} (ok : eval s es = .ok t) :
    run s.mode (requests es) = .ok t.mode := by
  induction es generalizing s with
  | nil => cases ok; rfl
  | cons e es ih =>
    rw [eval, List.foldlM_cons] at ok
    cases one : apply s e with
    | error err => rw [one] at ok; contradiction
    | ok u =>
      rw [one] at ok
      have head := project_step one
      have tail := ih (s := u) ok
      cases e <;> simp [requests, run] at head ⊢ <;> simp_all [requests]
      split at head <;> simp_all

/-- Well-bracketed subcommands, including arbitrary nested scopes. -/
inductive Balanced : List Event → Prop where
  | nil : Balanced []
  | single (e : Event) (a : e ≠ .push) (b : e ≠ .pop) : Balanced [e]
  | append {xs ys} : Balanced xs → Balanced ys → Balanced (xs ++ ys)
  | nest {xs} : Balanced xs → Balanced (.push :: xs ++ [.pop])

theorem split_eval {s t : State} {xs ys : List Event} (ok : eval s (xs ++ ys) = .ok t) :
    ∃ u, eval s xs = .ok u ∧ eval u ys = .ok t := by
  rw [eval, List.foldlM_append] at ok
  cases h : xs.foldlM apply s with
  | error err => rw [h] at ok; contradiction
  | ok u => rw [h] at ok; exact ⟨u, h, ok⟩

theorem balanced_stack {xs : List Event} (bal : Balanced xs) {s t : State}
    (ok : eval s xs = .ok t) : t.stack = s.stack := by
  induction bal generalizing s t with
  | nil => cases ok; rfl
  | single e a b =>
    change apply s e >>= (fun u => Except.ok u) = Except.ok t at ok
    cases e <;> try contradiction
    all_goals simp only [apply] at ok
    all_goals try split at ok
    all_goals cases ok <;> rfl
  | append _ _ left right =>
    obtain ⟨u, x, y⟩ := split_eval ok
    exact (right y).trans (left x)
  | @nest xs _ ih =>
    obtain ⟨u, body, pop⟩ := split_eval ok
    have eq := ih (s := {s with stack := s.localFlags :: s.stack}) body
    simp [eval, apply, eq] at pop
    cases pop; rfl

/-- Pop restores the saved settings and preserves every global decision,
including the library records captured while the scope was open. -/
theorem restore {xs : List Event} (bal : Balanced xs) {s u : State}
    (ok : eval s (.push :: xs) = .ok u) :
    apply u .pop = .ok { u with stack := s.stack, localFlags := s.localFlags } := by
  have eq := balanced_stack bal (s := {s with stack := s.localFlags :: s.stack}) ok
  simp [apply, eq]

def effective (k : Kind) (s : State) : List (String × Settings) :=
  s.libs.reverse.map fun (n, f) => (n, { f with archive := k == .reloc || f.archive })

theorem effective_order (k : Kind) (s : State) :
    (effective k s).map Prod.fst = s.libs.reverse.map Prod.fst := by
  simp [effective, Function.comp_def]

theorem partial_search (s : State) :
    ∀ p ∈ effective .reloc s, p.2.archive = true := by
  intro p hp
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hp
  rfl

end CliArgs
