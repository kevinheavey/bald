import DriverRefusalWeakCaller
import DriverRefusalWeakSources
import DriverRefusalWeakGate
import DriverRefusalWeakPublish

/-! The table side of the missing GNU PC32 diagnostic. The candidate
row comes from the translated walk, assignment and undefined binding.
See Boundary.root for the remaining PC32 and completion interface. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Contents places spelling nameAt)
open bald_resolve_assign (Tabled At Three)
open Relr.Elf.Objects (FileInfo)
open bald_undefined_diagnose DriverDiagLive
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {α δ ρ σ : Type} [SharedTypes.Foreign α] [bald_undefined_diagnose.Foreign δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : Job δ}
open bald_input_types (GlobalId)
variable {b : Batch ρ p}

open DriverGnuDomain.MissingPair

structure ResultForPair (p : BaldStage.Program α) (j : Job δ) : Prop where
  live : DriverMissingStrong.Evidence DriverGnuDomain.MissingPair.program report code use
  start : Retained p j 0 1
  provider : Retained p j 1 1
  missing : Nonempty (Boundary j 0 2)
  binding : ∀ (id : GlobalId) g, j.res.globals.val[(show Std.U32 from id).val]? = some g →
    g.strong.val < 3 → ∀ sym, Occurs j.res j.args id sym → sym.st_shndx = 0#u16 →
    sym.st_info ≠ 0x10#u8
  sources : ∀ (id : GlobalId) g, j.res.globals.val[(show Std.U32 from id).val]? = some g →
    (g.rank ≠ 0#u8 ∨ g.def ≠ .WeakUndef) →
    Image p id ∨ ∃ s, Nonempty (Occurs j.res j.args id s) ∧ s.st_shndx ≠ 0#u16
  incompatible : ¬ Consistent j.res j.args

/-- Join the actual assignment and walk tables at the same index as
the placed shard lists. No candidate, post-assignment row, coverage
check or diagnostic result is supplied. -/
theorem gnuPair [bald_resolve_assign.Calls σ] {τ O S : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
    {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    {plan : bald_resolve_assign.order.Plan} {arena shards values s r base}
    {gs : alloc.vec.Vec (Assign.Global (σ := σ))}
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (delivered : Delivered inst inner rules marks spell)
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle inst)
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val) (joined : Joined spell b.read base b.shown gs.val)
    (encoded : ∀ sh n h g, b.shown sh n = some h → gs.val[base sh + n]? = some g → g.strong = h.strong)
    (bounds : plan.bounds = true) (free : plan.numbers.val = []) (none : plan.forced.val = [])
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    (published : Published b base)
    (size : p.binding.globals.length = r.2.2.1.val.length)
    (copy : ∀ (i : Nat) g u, r.2.2.1.val[i]? = some g → p.binding.globals[i]? = some u →
      u.def = last g.def ∧ u.rank = g.rank ∧ u.strong = g.strong ∧ Spells u (spell g.name))
    (same : Projection p j)
    (raw : b.raw = [first,LinkShared.second])
    (within : ∀ sh k h, b.shown sh k = some h → sh < 16)
    (view : Policy rules j) (action : rules.undef_action = .Fail)
    (unresolved : rules.unresolved = .Default)
    {β : Type} [bald_resolve_shard_state.Foreign β]
    {tables : List (DriverProductionEligibility.ShardTable β)} {out lists}
    (ids : Gathered j gs.val.length tables out lists)
    (ranks : ((tables.flatMap (·.val)).map (·.rank)) = gs.val.map (·.rank)) :
    ResultForPair p j := by
  have rows := pair raw
  have carried := carry rows.ordered published joined (by omega) size copy
  let t := produce (b := b) static_ gnu weak delivered finds idle few tabled joined encoded
    bounds free none ran carried same
  have room : j.res.globals.val.length < 2^32 := by
    rw [t.same.size,t.carried.size]
    exact t.room
  have files : j.args.files.val.length ≤ 2^32 := by
    rw [same.files,b.sizes]; exact (b.job 0 (by decide)).few
  have check := t.prefixOK ids ranks (by change gs.val.length < 2^32; omega)
  obtain ⟨flag⟩ := reference t rows.ordered rows.missing rows.absent short.1 short.2
  obtain ⟨entry,callee⟩ := rows.retains t
  exact ⟨actual.2.2,entry,callee,⟨flag,view.strict gnu static_.relocatable action unresolved,
    check,room,files⟩,rows.binding t,rows.sources t within,rows.incompatible t room⟩

theorem ResultForPair.noHit [Calls δ] (r : ResultForPair p j) : ¬ Nonempty (Hit j) :=
  fun ⟨hit⟩ => r.incompatible hit.tables

#print axioms gnuPair
#print axioms ResultForPair.noHit
end LinkReference.Equivalence.DriverRefusalWeak
