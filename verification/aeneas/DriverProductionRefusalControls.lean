import DriverProductionRefusalRun
import UndefinedCandidatesCases

/-! Replay the guard with the catalog's object and a packed ELF64 PC32
record. The candidate, discard bit and fallback are varied independently. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose
namespace LinkReference.Equivalence.DriverProductionRefusal.Controls
open bald_input_types (GlobalId)
open bald_elf_abi (Rela Sym)
open DriverDiagLive DriverDiagnosticRoom UndefinedCandidatesCases

private def pc : Rela := ⟨4#u64,0x100000002#u64,(-4)#i64⟩
private def records := Slice.from [pc] (by scalar_tac)

local instance : Calls Unit := { (inferInstance : Calls Unit) with
  function29 := fun r => ok ⟨BitVec.ofNat 32 (r.r_info.val / 2^32)⟩
  function42 := fun _ _ => ok textName
  function45 := fun _ _ => ok (.Ok (.Full records)) }

private def sym (weak : Bool) : Sym :=
  ⟨0#u32,if weak then 0x20#u8 else 0x10#u8,0#u8,0#u16,0#u64,0#u64⟩

private def obj (weak : Bool) :=
  { object with symbols := Slice.from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,sym weak] (by scalar_tac) }

private def names : Slice GlobalId := Slice.from [0#u32] (by scalar_tac)

private def resolution (weak : Bool) : bald_resolve_types.Resolution (σ := Unit) where
  lld_symbol_ranks := alloc.vec.Vec.new _
  lazy_definitions := alloc.vec.Vec.new _
  lazy_default_versions := alloc.vec.Vec.new _
  name_hash_keys := ()
  globals := alloc.vec.Vec.from [global 0#u8 (if weak then 0#u32 else 3#u32)] (by scalar_tac)
  values := alloc.vec.Vec.new _
  file_globals := alloc.vec.Vec.from [names] (by scalar_tac)
  shards := ⟨alloc.vec.Vec.new _,none⟩
  start_stop_defined := alloc.vec.Vec.new _
  start_stop_renamed := alloc.vec.Vec.new _
  linker_aliases := alloc.vec.Vec.new _
  defsym_aliases := alloc.vec.Vec.new _
  has_common := false
  mixed_tls := false
  undefined := alloc.vec.Vec.new _
  undefined_tail := 0#usize
  positional_history := alloc.vec.Vec.new _
  strong_dynamic_references := alloc.vec.Vec.new _
  absolute_assigned := alloc.vec.Vec.new _
  fixed_assigned := alloc.vec.Vec.new _
  moving_absolute_assigned := alloc.vec.Vec.new _
  script_symbols := alloc.vec.Vec.new _
  dso_name_globals := alloc.vec.Vec.new _
  rejected_symbols := alloc.vec.Vec.new _
  active_script_provides := .Resolved
  script_locals := ⟨[]⟩
  inherited_version_nodes := none
  original_script_defs := ⟨[]⟩
  discarded_dynamic_sizes := ⟨[]⟩
  excluded_visibility := none
  gc_parents := none
  gc_dead_globals := alloc.vec.Vec.new _
  undefined_assigned := alloc.vec.Vec.new _
  script_sections := none
  cross_ref_sections := none
  debug_unwraps := alloc.vec.Vec.new _

private def job (dead weak : Bool) : Job Unit :=
  ⟨(),resolution weak,⟨true,false,false,none,
    Slice.from [some (alloc.vec.Vec.from [dead] (by scalar_tac))] (by scalar_tac),
    Slice.from [obj weak] (by scalar_tac),.Default,.Fail,Slice.new _,Slice.new _,false,false,false,.Keep⟩⟩

private def live := job false false

private theorem consistent : Consistent live.res live.args := by
  have one : ∀ (id : GlobalId) g, live.res.globals.val[(show Std.U32 from id).val]? = some g →
      g = global 0#u8 3#u32 :=
    fun _ g h => List.mem_singleton.mp (show g ∈ [global 0#u8 3#u32] from List.mem_of_getElem? h)
  constructor
  · intro id g h bad
    rw [one id g h] at bad
    exact absurd bad (by simp [global])
  · intro id g h small
    rw [one id g h] at small
    exact absurd small (by decide)

private def ref : Reference live.res live.args 0#u32 where
  sym := sym false
  source := ⟨0,obj false,rfl,1#u32,rfl,by decide,names,rfl,rfl⟩
  info := rfl
  missing := by
    intro s occ
    have eq := List.mem_singleton.mp (show occ.obj ∈ [obj false] from List.mem_of_getElem? occ.atFile)
    have mem := List.mem_of_getElem? occ.atSymbol
    rw [eq] at mem
    change s ∈ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,sym false] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  inRange := by change 0 < 1; decide

private theorem reads (o : bald_input_types.ObjectFile (σ := Unit)) (s : Std.Usize) :
    bald_undefined_collect.Reads o s [pc] := by
  refine ⟨.Full records,.Full ⟨records,0⟩,rfl,rfl,?_⟩
  refine .cons (it' := .Full ⟨records,1⟩) ?_ (.nil (it' := .Full ⟨records,1⟩) ?_)
  all_goals exact bind_ok _ _

/-- All PC32 evidence except the platform width is concrete. -/
def witness (host : Std.Usize.max = 2^64 - 1) : Hit live where
  strict := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  tables := consistent
  id := 0#u32
  ref := ref
  rows := fun _ _ => [pc]
  site := {
    machine := rfl, wide := rfl, little := rfl
    sec := 0#usize
    header := ⟨0#u32,1#u32,6#u64,0#u64,0#u64,32#u64,0#u32,0#u32,16#u64,0#u64⟩
    atSection := rfl, code := rfl, flags := rfl, allocFlag := rfl, exclude := rfl
    named := rfl, validation := rfl, classified := rfl
    mask := alloc.vec.Vec.from [false] (by scalar_tac)
    atMask := rfl, clear := rfl, relocation := pc
    within := by decide
    packed := by decide
    decode := fun _ => rfl
    recorded := List.mem_cons_self
    available := ⟨.Full records,rfl⟩ }
  host := host
  few := by change 1 < 2^32; decide
  files := by change 1 ≤ 2^32; decide
  decoded := fun o _ s _ _ _ => reads o s
  extra := fun s _ _ _ => ⟨_,reads _ s⟩
  small := by
    intro o mem
    have eq := List.mem_singleton.mp (show o ∈ [obj false] from mem)
    subst o
    change 1 < 2^32
    decide
  prefixOK := rfl

theorem weakPass : observe (some (job false true)) = .returned (.ok ()) :=
  Clear.success ⟨fun _ _ _ _ => rfl,rfl,rfl,rfl,rfl,by decide⟩

-- The real caller overrides an accepting fallback on a hit, and a
-- rejecting fallback for either a discarded site or a weak reference.
private def rejected (o : Observation Unit) : Bool :=
  match route (some ()) o with
  | .error (some _) => true
  | _ => false

private def passed (o : Observation Unit) : Bool :=
  match route none o with
  | .ok _ => true
  | _ => false

#guard rejected (observe (some live))
#guard passed (observe (some (job true false)))
#guard passed (observe (some (job false true)))

private def panicResult := inspect (ε := Unit) (α := Unit) (β := Unit) (fail .panic)
private def divergent := inspect (ε := Unit) (α := Unit) (β := Unit) .div

theorem boundaries :
    observe (σ := Unit) none = .outside ∧ panicResult = .failed .panic ∧ divergent = .diverged := by
  simp [observe,panicResult,divergent,inspect]

#guard [observe (σ := Unit) none,panicResult,divergent].all fun o => !rejected o && !passed o

#print axioms witness
#print axioms weakPass
#print axioms boundaries
end LinkReference.Equivalence.DriverProductionRefusal.Controls
