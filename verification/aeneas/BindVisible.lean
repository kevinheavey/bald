import BindFinish
import BindRanks
import SettledVisible
import WalkNoted

/-! The visibility of a name that an object defines, from the walk to the finished table. It stays the one that the Lean linker notes. -/
open Aeneas Aeneas.Std Result
namespace BindFinish
open bald_resolve_bind_undefined (Open)
open bald_resolve_walk (Inputs Contents Occurs Place places nameAt mentions visible spelling Loads ReadAll)
open Relr.Elf.Objects (FileInfo)
open SystemLink (Choosing Resolved noted Entered)
variable {σ τ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_assign.Calls σ] [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
  [bald_resolve_walk.Foreign ρ] [bald_output_apply_types.Foreign α]

/-- The rank and visibility of each global are the same in both translations. -/
def Seen (gs : List (Assign.Global (σ := σ))) (hs : List (Undef.Global (σ := τ))) : Prop :=
  gs.length = hs.length ∧ ∀ (i : Nat) (g : Assign.Global (σ := σ)) h, gs[i]? = some g → hs[i]? = some h → g.rank = h.rank ∧ g.visibility = h.visibility

/-- Without `-r`, the step `bind` of `resolve_finish` runs `bind_all` on names from a list without repetitions. What else it does changes no rank or visibility, unless names have versions
or LLD wraps names or gets a `--defsym` for `__ehdr_start`. Unlike `Handled`, this is about every kind of output. -/
def Runs {O S : Type} (inst : bald_resolve_assign.order.Others (σ := σ) O) (inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S)
    (rules : bald_resolve_bind_undefined.bind.Rules) : Prop :=
  rules.relocatable = false ∧ ∀ s sh gs v r, inst.bind s sh gs v = ok r → ∃ (hs hs' : Slice (Undef.Global (σ := τ))) (candidates : Slice bald_resolve_bind_undefined.bald_input_types.GlobalId)
    (undefined : alloc.vec.Vec Std.Usize) (t t' : S) (out out' : _), Seen gs.val hs.val ∧ Seen r.2.1.val hs'.val ∧ (candidates.val.map fun c => (show Std.U32 from c).val).Nodup ∧
      bald_resolve_bind_undefined.bind.pending hs candidates = ok undefined ∧
      bald_resolve_bind_undefined.bind.bind_all inner rules t hs (alloc.vec.Vec.deref undefined) out = ok (hs',out',t')

omit [bald_resolve_assign.Calls σ] in
/-- **The step for undefined names leaves all ranks alone, and the visibility of names with a definition.** -/
theorem leaves {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O} {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} (runs : Runs inst inner rules) {s sh gs v r} (ran : inst.bind s sh gs v = ok r)
    (i : Nat) (g : Assign.Global (σ := σ)) (here : gs.val[i]? = some g) :
    ∃ g', r.2.1.val[i]? = some g' ∧ g'.rank = g.rank ∧ (g.rank ≠ 0#u8 → g'.visibility = g.visibility) := by
  obtain ⟨hs,hs',candidates,undefined,t,t',out,out',before,after,once,pending,all⟩ := runs.2 _ _ _ _ _ ran
  have list := bald_resolve_bind_undefined.pending_exact pending
  have plain : (alloc.vec.Vec.deref undefined).val = undefined.val := by simp [alloc.vec.Vec.deref]
  have few : ((alloc.vec.Vec.deref undefined).val.map (·.val)).Nodup := by rw [plain,list]; exact once.filter _
  have done_ := bald_resolve_bind_undefined.all_steps few all
  rw [plain,list] at done_
  have i1 : i < hs.val.length := by rw [← before.1]; exact (List.getElem?_eq_some_iff.mp here).1
  have i2 : i < hs'.val.length := by rw [done_.1]; exact i1
  have i3 : i < r.2.1.val.length := by rw [after.1]; exact i2
  have a1 := List.getElem?_eq_getElem i1
  have a2 := List.getElem?_eq_getElem i2
  have old := before.2 i g _ here a1
  have new := after.2 i _ _ (List.getElem?_eq_getElem i3) a2
  have step := done_.2 i _ _ a1 a2
  refine ⟨_,List.getElem?_eq_getElem i3,?_⟩
  split at step
  · next mem =>
    obtain ⟨_,_,_,_,_,_,_,_,step⟩ := step
    refine ⟨by rw [new.1,bald_resolve_bind_undefined.bind_rank runs.1 step,old.1],fun defined => ?_⟩
    have := (List.mem_filter.mp mem).2
    rw [Open,a1] at this
    simp only [Option.any_some,Bool.and_eq_true,beq_iff_eq] at this
    have zero : hs.val[i].rank = 0#u8 := UScalar.eq_of_val_eq this.1
    exact absurd (old.1.trans zero) defined
  · exact ⟨by rw [new.1,step,old.1],fun _ => by rw [new.2,step,old.2]⟩

/-- So a name that has a definition in the end keeps the visibility that it had after the walk. -/
theorem finished_visible {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O} {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} (runs : Runs inst inner rules) (idle : bald_resolve_assign.Idle inst) {plan : bald_resolve_assign.order.Plan}
    {arena shards values s r keys} {gs : alloc.vec.Vec (Assign.Global (σ := σ))} (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    {i : Nat} {g g' : Assign.Global (σ := σ)} (was : gs.val[i]? = some g) (now : r.2.2.1.val[i]? = some g') (defined : g'.rank ≠ 0#u8) : g'.visibility = g.visibility :=
  bald_resolve_assign.settled_visible idle (leaves runs) ran was now defined

/-- **In the finished table, a name with a definition has the visibility that the Lean linker notes for it**, whether an object, `--defsym` or one of GNU ld's bounds defines it. `SelectionVisible.shown_open` asks for this. `h` is what the walk left for the name of place `p`, and `g` is the same global in the
table with which the steps after the walk start. -/
theorem visible_exact {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O} {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} (runs : Runs inst inner rules) (idle : bald_resolve_assign.Idle inst) {plan : bald_resolve_assign.order.Plan}
    {arena shards values s r keys} {gs : alloc.vec.Vec (Assign.Global (σ := σ))} (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    {inputs : Inputs (σ := ρ)} {on : Contents} {infos : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat} {ch : Choosing} {es : List Entered} {entry : Nat → Nat}
    {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand}
    (all : ReadAll α inputs on infos es entry) (occurs : Occurs inputs on infos route sh) (history : ch.History base needs es) (sorted : SystemLink.Sorted base es)
    (loads : Loads inputs ch entry) (unwrapped : ∀ p ∈ places on inputs.files.val.length, (on.at_ p.1 p.2).wrapped = false)
    (roots : List String) {p : Place} (here : p ∈ places on inputs.files.val.length) (free : inputs.policy.lld_duplicates = false → inputs.policy.allow_multiple_def = true → ∀ o ∈ base.offers, o.name ≠ CoreLink.ofLetters (spelling infos on p))
    (open_ : (∀ f ∈ ch.files, f.withheld = false) ∨ noted (Resolved.notes ch roots) (CoreLink.ofLetters (spelling infos on p)) = 0 ∨
      noted (Resolved.notes ch roots) (CoreLink.ofLetters (spelling infos on p)) = 3)
    {h : Walk.Global (σ := ρ)} (walked : h.visibility.val = visible inputs.policy (mentions inputs on (places on inputs.files.val.length) (nameAt on p)))
    {i : Nat} {g g' : Assign.Global (σ := σ)} (was : gs.val[i]? = some g) (joined : g.visibility = h.visibility) (now : r.2.2.1.val[i]? = some g') (defined : g'.rank ≠ 0#u8) :
    g'.visibility.val = noted (Resolved.notes ch roots) (CoreLink.ofLetters (spelling infos on p)) := by
  rw [finished_visible runs idle ran was now defined,joined,walked,bald_resolve_walk.noted_exact all occurs history sorted loads unwrapped roots here free open_]

#print axioms leaves
#print axioms finished_visible
#print axioms visible_exact
end BindFinish
