import WasmGlobalSpace
import WasmExportClaim

/-! The linker's own globals hold what the claim asks of their names (`Link.Made`), if layout has given the numbers of the image. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_wasm_image_sections ParseRun WasmExportRow WasmExportClaim LinkBytes
open bald_wasm_options (SyntheticGlobal)
open WasmLink.Meaning (Link Image StartsAt Changes isGlobal importsOf)
namespace WasmGlobalMade
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
/-- A global that starts with an address does so in the module, at the number of its place. -/
theorem holds_starts {m a gs k g address mutable} (around : Around m a gs) (small : address < 2^64) (at_ : gs[k]? = some g) (holds : Holds a address mutable g) :
    StartsAt m (a.imported.val+k) address mutable := by
  have lt : k < gs.length := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨⟨WasmValues.global g.1,bytes g.2.val⟩,?_,?_,?_⟩
  · unfold WasmLink.Meaning.defined?
    simp only
    rw [around.imported,ite_eq_right (by omega),around.globals]
    simp [WasmTail.moduleGlobals,at_]
  · have type := holds.type
    rw [around.pointer] at type
    simp only [WasmLink.Meaning.pointerType,around.wide]
    cases mutable <;> cases wide : a.memory64 <;> rw [wide] at type <;> simp [WasmValues.global] at type ⊢
    all_goals exact ⟨by simp [WasmValues.value,type],by omega⟩
  · rw [holds.init]
    unfold number
    split
    · rw [WasmLink.Meaning.constant_i64,Nat.mod_eq_of_lt small]
    · rename_i narrow
      rw [WasmLink.Meaning.constant_i32,Nat.mod_eq_of_lt (holds.small (by simpa using narrow))]

/-- The numbers that `make_globals` starts with. `late` says that code of the linker's sets the base of thread-locals. -/
structure From (x : Input) (i : globals.Initial) : Prop where
  stack : i.stack_top = x.stack_top
  table : i.table_base = x.patcher.opts.module.table_base
  base : i.tls_base = x.tls_base
  size : i.tls_size = x.tls_size
  alignment : i.tls_alignment = x.tls_alignment

/-- **Each of the linker's own globals** is behind the imports, at its place in their list, and starts as `start` says. -/
theorem own_starts {x : Input} {a : exports.Addresses} {gs : alloc.vec.Vec Global} (run : make_globals x a = ok (.Ok gs)) {m more}
    (around : Around m a (gs.val ++ more)) : ∃ i, From x i ∧
      ∀ (k : Nat) g asked, x.synthetic_globals.val[k]? = some (g,asked) →
        StartsAt m (a.imported.val+k) (WasmGlobalsOwn.start i asked g).2 (WasmGlobalsOwn.start i asked g).1 := by
  unfold make_globals at run
  obtain ⟨b,_,run⟩ := bind_ok.mp run
  obtain ⟨b1,_,run⟩ := bind_ok.mp run
  obtain ⟨b2,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,g1⟩,h1,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨⟨r,g2⟩,h2,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨⟨r,g3⟩,h3,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  cases same run
  obtain ⟨own,e1,o1⟩ := WasmGlobalsOwn.own_exact h1
  obtain ⟨live,e2,-⟩ := WasmGlobalsLive.live_exact h2
  obtain ⟨_,rest,_,e3,-⟩ := WasmGlobalsAddress.addresses_exact h3
  refine ⟨⟨x.stack_top,x.patcher.opts.module.table_base,x.tls_base,x.tls_size,x.tls_alignment,b,b2⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,fun k g asked at_ => ?_⟩
  have at_ : x.synthetic_globals.deref.val[k]? = some (g,asked) := by simpa [alloc.vec.Vec.deref] using at_
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  have lt' : k < own.length := o1.length_eq ▸ lt
  have holds := (List.forall₂_iff_get.mp o1).2 k lt lt'
  simp only [List.get_eq_getElem,is] at holds
  refine holds_starts around (WasmGlobalSpace.start_small _ _ _) ?_ holds
  rw [e3,e2,e1]
  simp [List.getElem?_append_left lt',lt']

omit [Calls σ] in
/-- **The claim about their names.** The program may change none of the bases and sizes that a loader or layout gives, so they are immutable. `__tls_base` is left
out if code of the linker's sets it. -/
theorem made_ok {x : Input} {i : globals.Initial} (from_ : From x i) {l : Link} {m : WasmLink.Module} {im : Image} {n : Nat} {g : SyntheticGlobal} {asked : Bool}
    (starts : StartsAt m n (WasmGlobalsOwn.start i asked g).2 (WasmGlobalsOwn.start i asked g).1) (fixed : (g = .MemoryBase ∨ g = .TableBase) → asked = false) :
    match (motive := SyntheticGlobal → Prop) g with
    | .StackPointer => im.stackTop = some x.stack_top.val → x.stack_top.val%16 = 0 → l.options.stackSize ≤ x.stack_top.val →
        x.stack_top.val ≤ WasmLink.Meaning.memorySize m → l.Made m im n "__stack_pointer"
    | .MemoryBase => l.Made m im n "__memory_base"
    | .TableBase => im.tableBase = x.patcher.opts.module.table_base.val → l.Made m im n "__table_base"
    | .TlsSize => im.threadSize = x.tls_size.val → l.Made m im n "__tls_size"
    | .TlsAlign => im.threadAlign = (match x.tls_alignment with | none => 0 | some log2 => 2^(log2.val%64)) → l.Made m im n "__tls_align"
    | .TlsBase => im.threadBase = x.tls_base.val → l.options.shared = false → l.options.movable = false → i.late_tls_base = false → l.Made m im n "__tls_base"
    | _ => True := by
  obtain ⟨stack,table,base,size,alignment⟩ := from_
  cases g <;> simp only [WasmGlobalsOwn.start,stack,table,base,size,alignment] at starts ⊢
  case StackPointer => exact fun top round room inside => ⟨_,top,starts,round,room,inside⟩
  case MemoryBase => rw [fixed (.inl rfl)] at starts; exact starts
  case TableBase => rw [fixed (.inr rfl)] at starts; exact fun is => by unfold Link.Made; rw [is]; exact starts
  case TlsSize => exact fun is => by unfold Link.Made; rw [is]; exact starts
  case TlsAlign => exact fun is => by unfold Link.Made; rw [is]; exact starts
  case TlsBase =>
    intro is own still early
    unfold Link.Made
    rw [early] at starts
    simp only [own,still,Bool.false_eq_true,ite_false,is] at starts ⊢
    cases asked
    · exact .inl starts
    · exact .inr starts

omit [Foreign σ] [Calls σ] in
/-- `__tls_base` with shared memory: each thread sets it. `first` is what the code that fills memory does. -/
theorem base_shared {i : globals.Initial} {l : Link} {m : WasmLink.Module} {im : Image} {n : Nat}
    (starts : StartsAt m n (WasmGlobalsOwn.start i true .TlsBase).2 (WasmGlobalsOwn.start i true .TlsBase).1) (shared : l.options.shared = true)
    (first : im.threadSize = 0 ∨ WasmLink.Meaning.firstValue? m n = some ⟨WasmLink.Meaning.homeBase m,im.threadBase⟩) : l.Made m im n "__tls_base" := by
  obtain ⟨g,there,type,_⟩ := starts
  unfold Link.Made
  simp only [shared,ite_true]
  exact ⟨⟨g,there,type⟩,first⟩

#print axioms own_starts
#print axioms made_ok
#print axioms base_shared
end WasmGlobalMade
