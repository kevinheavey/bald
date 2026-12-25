import DrainStep

/-! What one call of `speculate` does. It takes a segment of the queue. The references that want a member at its start claim their
members in order. Then the references of all claimed members are read at once, with the table of the start and the flags of the end,
and those to names that the segment has defined by then are dropped. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
namespace SegmentClaims
open DrainRun AppendRows ClaimStep ClaimRows
open SeedNeeds (Table Entry)
open ServeStep (Member range)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The references of the segment that want a member, as (position, member). -/
inductive Picks (t : Table) (flags : Slice Bool) : Nat → List Entry → List (Std.Usize × Std.Usize) → Prop
  | nil {n} : Picks t flags n [] []
  | skip {n q qs ps} : (q.settled t = ok true ∨ q.settled t = ok false ∧ ∃ i : Std.Usize, q.target = ok i ∧ flags.val[i.val]? = some true) →
      Picks t flags (n+1) qs ps → Picks t flags n (q :: qs) ps
  | pick {n q qs ps} {off i : Std.Usize} : off.val = n → q.settled t = ok false → q.target = ok i → flags.val[i.val]? = some false →
      Picks t flags (n+1) qs ps → Picks t flags n (q :: qs) ((off,i) :: ps)

section
variable {M R : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))) (m : M) (rename : R) (why : Bool)

/-- `ks` are the names of several archives that member `i` defines. -/
def NamesOf (t : Table) (i : Std.Usize) (ks : List Std.Usize) : Prop := ∃ o, members.call m i = ok o ∧ match o with
  | none => ks = []
  | some row => ∃ rs : List Std.Usize, rs.map (·.val) = List.range (min row.1.val.length row.2.2.val.length) ∧ Keys (σ := σ) t row rs ks

/-- The claims, in order. A member that was claimed before in the segment is loaded. The last list has the claims that load a member. -/
inductive Claiming (t : Table) (seg : List Entry) : List (Std.Usize × Std.Usize) → List Std.Usize → Chosen (σ := σ) → List (Std.Usize × Std.Usize) → Chosen (σ := σ) → Prop
  | nil {taken c} : Claiming t seg [] taken c [] c
  | again {off i ps taken c out c'} : i ∈ taken → Claiming t seg ps taken c out c' → Claiming t seg ((off,i) :: ps) taken c out c'
  | refuse {ps taken c admitted out c' q} {off i : Std.Usize} : i ∉ taken → seg[off.val]? = some q → Chosen.admits c t q i = ok (false,admitted) →
      Claiming t seg ps taken admitted out c' → Claiming t seg ((off,i) :: ps) taken c out c'
  | claim {ps taken c admitted noted before claimed out c' q kind ks} {off i : Std.Usize} : i ∉ taken → seg[off.val]? = some q → Chosen.admits c t q i = ok (true,admitted) →
      noted.providers = admitted.providers → noted.contested = admitted.contested ∧ noted.group_shadows = admitted.group_shadows → Chosen.note_lld_pick noted t q i = ok before →
      NamesOf (σ := σ) members m t i ks → After t.order i kind ks before claimed → (before.contested.1 = true → claimed.contested.1 = true) →
      Claiming t seg ps (taken ++ [i]) claimed out c' → Claiming t seg ((off,i) :: ps) taken c ((off,i) :: out) c'

/-- The references that member `i` makes, read with this table and these flags. -/
def Finds (t : Table) (c : Chosen (σ := σ)) (flags : Slice Bool) (i : Std.Usize) (es : List Entry) : Prop := ∃ o, members.call m i = ok o ∧ match o with
  | none => es = []
  | some row => ∃ causes entries n, n = core.cmp.impls.OrdUsize.min row.1.len row.2.2.len ∧
      bald_resolve_extract_symbols.append_rows false names range t c row { start := 0#usize, «end» := n } rename why i flags (.new Entry) (.new _) = ok (.Ok (),causes,entries) ∧ es = entries.val

/-- The row defines a name. -/
def Defining : Symbol → Prop
  | .Common _ | .Def _ | .StrongDef _ => True
  | _ => False

/-- Member `i` defines the name with this key. -/
def Defines (i : Std.Usize) (k : Std.Usize) : Prop := ∃ row : Member, members.call m i = ok (some row) ∧ ∃ (r : Nat) (x : Symbol) (e : Name),
  row.1.val[r]? = some x ∧ Defining x ∧ row.2.2.val[r]? = some (some e) ∧ e.key = ok k

/-- One of these references is to the name with this key, and the table has a definition of it. -/
def Rose (t : Table) (found : List (List Entry)) (k : Std.Usize) : Prop := ∃ es ∈ found, ∃ q ∈ es, q.entry.key = ok k ∧ q.definition_state t ≠ ok .None

/-- The reference is dropped: one of the members `upto` defines its name. -/
def Dropped (t : Table) (found : List (List Entry)) (upto : List Std.Usize) (q : Entry) : Prop :=
  ∃ k, q.entry.key = ok k ∧ Rose t found k ∧ ∃ i ∈ upto, Defines members m i k

open Classical in
/-- What is left of the references of each member, when those before it in the segment are `done`. -/
noncomputable def keep (t : Table) (found : List (List Entry)) : List Std.Usize → List Std.Usize → List (List Entry) → List (List Entry)
  | done, i :: is, es :: ess => es.filter (fun q => ¬Dropped members m t found (done ++ [i]) q) :: keep t found (done ++ [i]) is ess
  | _, _, _ => []

/-- One call of `speculate`, from `head` to `head'`. `later` is the table with the names of the claimed members raised. In the
translation that is `t` itself, because the bytes are atomics. `claimed` are the members loaded, with the positions of the references
that load them, and `added` what each adds to the queue. -/
structure Batch (t later : Table) (head : Std.Usize) (c : Chosen (σ := σ)) (queue : alloc.vec.Vec Entry) (flags : Slice Bool)
    (head' : Std.Usize) (c' : Chosen (σ := σ)) (queue' : alloc.vec.Vec Entry) (flags' : Slice Bool)
    (claimed : List (Std.Usize × Std.Usize)) (added : List (List Entry)) : Prop where
  onward : head.val ≤ head'.val
  inside : head'.val ≤ queue.val.length
  claims : ∃ picks last, Picks t flags 0 ((queue.val.take head'.val).drop head.val) picks ∧
    Claiming members m t ((queue.val.take head'.val).drop head.val) picks [] c claimed last ∧ (∀ n, got c' n = got last n) ∧ c'.contested = last.contested ∧ c'.group_shadows = last.group_shadows
  marks : flags'.val = claimed.foldl (fun l x => l.set x.2.val true) flags.val
  finds : ∃ found, List.Forall₂ (fun x es => Finds members names m rename why t c' flags' x.2 es) claimed found ∧ added = keep members m later found [] (claimed.map Prod.snd) found
  grows : queue'.val = queue.val ++ added.flatten

/-- `later` is `t` after the names of these members are raised. `raise` is about one member. -/
inductive Raised (raise : Table → Member → Table → Prop) : Table → List Std.Usize → Table → Prop
  | nil {t} : Raised raise t [] t
  | without {t t' i is} : members.call m i = ok none → Raised raise t is t' → Raised raise t (i :: is) t'
  | row {t t1 t' i is row} : members.call m i = ok (some row) → raise t row t1 → Raised raise t1 is t' → Raised raise t (i :: is) t'
end
end SegmentClaims
