import DriverProductionMissingLive

/-! Projection of the GNU x86-64 final executable branch of
bald-resolve-bind-undefined/src/bind.rs (import, relaxes_away,
is_tls_resolver). Apply it to unresolved rows after provider lookup.
DeferredUndef is excluded before candidate enumeration. Once diagnosis
returns Err, bald-elf-finish-resolution/src/resolution.rs propagates it
even when DSO hints are emitted. These are model functions, not an
extraction of either caller. -/
namespace LinkReference.Equivalence.DriverProductionMissing
open SystemLink SystemLink.Meaning SystemLink.Stages DriverMissingStrong

/-- Both spellings are tested even on x86-64. The offset spelling is
specific to s390x. The GNU branch of waives_undefined is always false. -/
def resolver (name : String) : Bool :=
  name == "__tls_get_addr" || name == "___tls_get_addr"

def deferred (g : DriverMissingStrong.Row) : Bool :=
  g.visibility == 0 && g.strong != 0 && resolver g.name

def classify (g : DriverMissingStrong.Row) : DriverMissingStrong.Row :=
  {g with weakUndef := g.weakUndef && !deferred g}

def classified (d : Table) : Table := {d with globals := d.globals.map classify}

variable {p : Selection} {a : Atom} {r : Reloc} {ch : Chosen}
  {d : Table} {live : List (Nat × Reloc)} {id : Nat} {g : DriverMissingStrong.Row}

/-- A row can only be removed by deferral. In particular unrelated
deferred names cannot suppress a failure at this ID. -/
theorem error_iff (row : d.globals[id]? = some g) :
    id ∈ (classified d).errors live ↔ id ∈ d.errors live ∧ deferred g = false := by
  simp only [Table.errors,classified,Array.size_map,List.mem_filter,
    Array.getElem?_map,row,Option.map_some,Option.any_some,classify,
    Bool.and_eq_true,Bool.not_eq_true']
  simp only [and_assoc,and_left_comm,and_comm]

/-- Track the actual binding name, not the spelling at a raw symbol index. -/
def Early (p : Selection) (k : Key) : Prop :=
  p.link.source.globals[k]!.visibility ≠ 0 ∨
    (p.link.name k ≠ "__tls_get_addr" ∧ p.link.name k ≠ "___tls_get_addr")

/-- Only the current relocation has to occur in the diagnostic input.
Tracks describes the unresolved rows *before* TLS deferral. -/
theorem reached (ev : Evidence p ch a r) (track : Tracks p ch d)
    (seen : (a.file,r) ∈ live) :
    ∃ id, d.lookup a.file r.symbol = some id ∧ id ∈ d.errors live ∧
      (id ∈ (classified d).errors live ↔ Early p (p.link.key a.file r.symbol)) := by
  obtain ⟨id,g,key,row,name,_,strong,vis⟩ := track.rows a.file r ev.use ev.used
  obtain ⟨j,lookup,bad⟩ := diagnostic ev track (List.Subset.refl _)
  cases Option.some.inj (key.symm.trans lookup)
  have now : id ∈ d.errors live := by
    obtain ⟨listed,test⟩ := List.mem_filter.mp bad
    have hit : (live.any fun (f,t) => d.lookup f t.symbol == some id) = true :=
      List.any_eq_true.mpr ⟨(a.file,r),seen,by simp [key]⟩
    refine List.mem_filter.mpr ⟨listed,?_⟩
    simp only [row,Option.any_some,Bool.and_eq_true] at test ⊢
    exact ⟨test.1,hit⟩
  refine ⟨id,key,now,?_⟩
  rw [error_iff row,and_iff_right now]
  by_cases visible : p.link.source.globals[p.link.key a.file r.symbol]!.visibility = 0 <;>
    simp [deferred,strong,ev.strong,resolver,name,vis,Early,visible]

variable {i : Between} {c : LinkRoutes.Calls i.types} {x : LinkRoutes.Program i.types}
  {fs : CoreLink.Files} {xs : List String}

/-- Interpret a reached Rust result. Outer translation failures and
missing prerequisites have no representation in this function. -/
def finish {ε : Type} (result : Except ε _root_.Unit) : Option _root_.Unit :=
  result.toOption

/-- Correspondence of the stage function with an independently given
diagnostic on all programs. This relates both success and failure. -/
def Projects {ε : Type} (c : LinkRoutes.Calls i.types)
    (run : LinkRoutes.Program i.types → Except ε _root_.Unit) : Prop :=
  ∀ z, c.undefined z.settings z.files z.binding z.live = finish (run z)

/-- A translated diagnostic error can enter here via a projection
of the inner Rust Result. No TLS exception after the call. -/
theorem propagated {ε : Type} {run : LinkRoutes.Program i.types → Except ε _root_.Unit}
    (project : Projects c run) (err : ∃ e, run x = .error e) :
    c.undefined x.settings x.files x.binding x.live = none := by
  obtain ⟨e,bad⟩ := err
  rw [project x,bad]
  rfl

/-- The sufficient error list is a model of the strict object check.
Its empty case does not establish success of Rust or of a link. -/
def diagnose (d : Table) (live : List (Nat × Reloc)) : Except (List Nat) _root_.Unit :=
  match (classified d).errors live with
  | [] => .ok ()
  | j :: rest => .error (j :: rest)

theorem rejected (hit : id ∈ (classified d).errors live) :
    diagnose d live = .error ((classified d).errors live) := by
  unfold diagnose
  cases eq : (classified d).errors live with
  | nil => rw [eq] at hit; cases hit
  | cons => rfl

/-- Specialize the projection to the strict object check. The rows
and live uses may use the implementation's own global IDs. -/
theorem handoff {rows : LinkRoutes.Program i.types → Table}
    {uses : LinkRoutes.Program i.types → List (Nat × Reloc)}
    (project : Projects c (fun z => diagnose (rows z) (uses z)))
    (ev : Evidence p ch a r) (track : Tracks p ch (rows x))
    (seen : (a.file,r) ∈ uses x) (early : Early p (p.link.key a.file r.symbol)) :
    c.undefined x.settings x.files x.binding x.live = none := by
  obtain ⟨_,_,_,iff⟩ := reached ev track seen
  exact propagated project ⟨_,rejected (iff.mpr early)⟩

theorem linkNone (sel : LinkRoutes.Stage.inputs c fs xs = some x)
    (fail : c.undefined x.settings x.files x.binding x.live = none) :
    (driven c).link fs xs = none := by
  rw [driven_link]
  unfold LinkRoutes.Stage.link
  simp [sel,LinkRoutes.Stage.scan,fail]

#print axioms error_iff
#print axioms reached
#print axioms propagated
#print axioms rejected
#print axioms handoff
#print axioms linkNone
end LinkReference.Equivalence.DriverProductionMissing
