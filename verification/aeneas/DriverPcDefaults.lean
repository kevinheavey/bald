import DriverPcDefaultsExtracted
import DriverPcRelroRoute

/-! Defaults in the successful ordinary GNU caller. The projection of
hashbrown through std::HashMap retains the number of entries. At zero
this determines the entire Aeneas map, independently of bucket order.
See driver_pc_defaults.py for the check against Charon and Aeneas. -/
open Aeneas Aeneas.Std Result
namespace DriverPcDefaults
open bald_layout_assign_addresses DriverAddressPass.Route

abbrev Map := Aeneas.Std.std.collections.hash.map.HashMap

/-- Decode only counts that uniquely determine the entries. -/
def decode (K V : Type) (count : Nat) : Result (Map K V) :=
  if count = 0 then ok ⟨[]⟩ else fail .panic

/-- The actual projected operand has exactly one representation. -/
theorem map_exact (K V : Type) :
    decode K V Extracted.items = ok ⟨[]⟩ ∧
    ∀ m : Map K V, m.entries.length = Extracted.items ↔ m = ⟨[]⟩ := by
  refine ⟨rfl,?_⟩
  rintro ⟨entries⟩
  simp [Extracted.items]

/-- The only trait call on the normal path of HashMap::default is
S::default. All three call sites supply FxBuildHasher. -/
def mapDefault (K V : Type) {S : Type} (d : core.default.Default S) : Result (Map K V) := do
  let _ ← d.default
  decode K V Extracted.items

theorem maps (K V : Type) :
    mapDefault K V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩ :=
  by simp [mapDefault,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,(map_exact K V).1]

section
variable {σ : Type} [Foreign σ]

/-- Supply the same projected default inside the derived script constructor. -/
def Extracted.script := Extracted.scriptWith (σ := σ) mapDefault

/-- Change only the three default slots. In particular the memory and
file overflow handlers (2 and 6) remain completely arbitrary. -/
@[instance_reducible] def install (other : Calls σ) : Calls σ :=
  { other with
    function0 := mapDefault
    function1 := Extracted.script
    function5 := Extracted.blocks }

theorem script : Extracted.script (σ := σ) = ok ⟨nil,⟨[]⟩,none,nil,none,nil,none,none⟩ := by
  simp [Extracted.script,Extracted.scriptWith,maps,alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  exact ⟨rfl,rfl,rfl⟩

theorem blocks : Extracted.blocks (σ := σ) = ok ⟨none,nil,0#u64,nil⟩ := by
  simp [Extracted.blocks,alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  exact ⟨rfl,rfl,rfl⟩

/-- Exact success continuation before interpreting any defaults. The
four binds expose the two distinct type arguments of slot 0 and the
update of script_writes. Neither overflow handler is in this expression. -/
theorem continuation (other : Calls σ)
    (i : AddressInputs (σ := σ)) (o : bald_layout_assign_addresses.bald_layout_default_addresses.Options)
    (xs ys : Slice (OrdinaryRoute.Section σ)) (gs : alloc.vec.Vec OrdinaryRoute.Segment)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := σ)))
    (a : bald_layout_assign_addresses.bald_layout_default_addresses.Addresses)
    (run : other.function4 xs i.order gs o = ok (.Ok a,ys)) :
    @ordinary.addresses σ _ other i o xs gs writes = (do
      let bb ← other.function5
      let ps ← other.function1
      let syms ← other.function0 (alloc.vec.Vec Std.U8) Std.U64 rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      let sections ← other.function0 (alloc.vec.Vec Std.U8) (bald_script_expr.eval.SymbolSection (σ := σ))
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
      ok (.Ok { headers_addr := if a.base != i.base then some a.base else none,
                adjusted_phnum := none, unused_phdrs := 0#u64, order := none,
                segments := a.segments, vaddr := a.memory, file_data_end := a.file,
                block_bases := bb, script := {ps with script_writes := writes},
                script_syms := syms, script_sym_sections := sections,
                relro_addr := a.relro.address, relro_offset := a.relro.offset, relro_size := a.relro.size },ys)) := by
  unfold ordinary.addresses
  exact (Straight.pass run _).trans ((Straight.pass rfl _).trans
    ((Straight.pass rfl _).trans (Straight.pass rfl _)))

/-- Apply the projected defaults to the existing caller proof. -/
theorem success (other : Calls σ)
    (i : AddressInputs (σ := σ)) (o : bald_layout_assign_addresses.bald_layout_default_addresses.Options)
    (xs ys : Slice (OrdinaryRoute.Section σ)) (gs : alloc.vec.Vec OrdinaryRoute.Segment)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := σ)))
    (a : bald_layout_assign_addresses.bald_layout_default_addresses.Addresses)
    (run : other.function4 xs i.order gs o = ok (.Ok a,ys)) :
    ∃ r, @ordinary.addresses σ _ (install other) i o xs gs writes = ok (.Ok r,ys) ∧
      OrdinaryRoute.Carried i writes a r ∧
      r.block_bases = ⟨none,nil,0#u64,nil⟩ ∧
      r.script = ⟨nil,⟨[]⟩,none,writes,none,nil,none,none⟩ ∧ r.script_syms = ⟨[]⟩ ∧ r.script_sym_sections = ⟨[]⟩ :=
  @DriverPcRelro.success σ _ (install other) i o xs ys gs writes a run blocks script maps

end

/-- At the two concrete key/value pairs and hasher in ordinary.rs, the
extracted calls agree with precisely the fields used by PcRelro. -/
theorem slots :
    (install calls).function5 = calls.function5 ∧ (install calls).function1 = calls.function1 ∧
    (install calls).function0 (alloc.vec.Vec Std.U8) Std.U64 rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault =
      calls.function0 (alloc.vec.Vec Std.U8) Std.U64 rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault ∧
    (install calls).function0 (alloc.vec.Vec Std.U8) (bald_script_expr.eval.SymbolSection (σ := Unit))
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault =
      calls.function0 (alloc.vec.Vec Std.U8) (bald_script_expr.eval.SymbolSection (σ := Unit))
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault :=
  ⟨blocks,script,maps _ _,maps _ _⟩

theorem addresses (i : AddressInputs (σ := Unit))
    (o : bald_layout_assign_addresses.bald_layout_default_addresses.Options)
    (xs : Slice Section) (gs : alloc.vec.Vec Segment)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit))) :
    @ordinary.addresses Unit model (install calls) i o xs gs writes =
      @ordinary.addresses Unit model calls i o xs gs writes := by
  unfold ordinary.addresses
  simp only [bald_layout_script_types.BlockBases.Insts.CoreDefaultDefault.default,
    bald_layout_assign_state.PreparedScript.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    slots.1,slots.2.1,slots.2.2.1,slots.2.2.2]
  rfl

/-- Replacing the slots inside the translated caller preserves its whole
result, including both vectors taken from the caller. -/
theorem compatible (i : AddressInputs (σ := Unit)) (planned : Bool)
    (xs : Slice Section) (gs : alloc.vec.Vec Segment)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit))) :
    @ordinary.route Unit model (install calls) i planned xs gs writes =
      @ordinary.route Unit model calls i planned xs gs writes := by
  unfold ordinary.route
  simp only [addresses]
  rfl

open LinkReference.Equivalence.DriverPositiveExample.PC (program)
open DriverAddressPass LoadStage

theorem routed {i : AddressInputs (σ := Unit)} (site : Site i program)
    {xs ys : Slice Step.Section} {after : Slice LoadBody.Id} {gs : alloc.vec.Vec DefaultCalls.Given.Segment}
    {o : _root_.bald_layout_default_addresses.Options} {a : _root_.bald_layout_default_addresses.Addresses}
    {ns : List bald_elf_stack_policy.Note} {s : Scans} {last : Slice FinishPages.Segment}
    (run : Prepared program (some false) ns xs ys i.order after i.base i.headers_size i.headers_apart
      gs o a (some 0#u64,false) s last)
    (first : ∃ g, gs.val[0]? = some g ∧ g.flags.val.testBit 1 = false)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit))) :
    ∃ r rest w, @ordinary.route Unit model (install calls) i false (over wrap (over DefaultCalls.given xs))
        (DefaultCalls.vec seg gs) writes =
      ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) ∧ OrdinaryRoute.Carried i writes (answer a) r ∧
      r.block_bases = ⟨none,nil,0#u64,nil⟩ ∧ r.script = ⟨nil,⟨[]⟩,none,writes,none,nil,none,none⟩ ∧
      r.script_syms = ⟨[]⟩ ∧ r.script_sym_sections = ⟨[]⟩ := by
  simp only [compatible]
  exact DriverPcRelro.routed DriverPcRelro.enabled site run first writes

#print axioms map_exact
#print axioms maps
#print axioms script
#print axioms blocks
#print axioms continuation
#print axioms success
#print axioms slots
#print axioms addresses
#print axioms compatible
#print axioms routed
end DriverPcDefaults
