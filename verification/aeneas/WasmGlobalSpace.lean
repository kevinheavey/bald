import WasmGlobalsOwn
import WasmGlobalsLive
import WasmGlobalsAddress
import WasmTableEntries

/-! The number of each global that Bald copies from its inputs, and that it is the global of its file. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList WasmFramed WasmTail WasmTableEntries
open WasmGlobalsLive (Copied)
open bald_wasm_object.numbering (FinalInputs)
open WasmLink.Meaning (importsOf isGlobal defined? SameStart)
namespace WasmGlobalSpace
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem start_small (i : globals.Initial) (asked : Bool) (g : bald_wasm_options.SyntheticGlobal) : (WasmGlobalsOwn.start i asked g).2 < 2^64 := by
  cases g <;> simp only [WasmGlobalsOwn.start]
  case TlsAlign =>
    split
    · decide
    · exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
  case TlsBase | InitTlsBase =>
    split
    · decide
    · scalar_tac
  all_goals first | decide | scalar_tac

/-- The module's globals: the linker's own, then those of the inputs, then those that hold addresses. All but those of the inputs hold an address. -/
theorem make_exact {x : Input} {a : exports.Addresses} {gs : alloc.vec.Vec Global} (run : make_globals x a = ok (.Ok gs)) :
    ∃ own live rest, gs.val = own ++ (live ++ rest) ∧ own.length = x.synthetic_globals.val.length ∧
      List.Forall₂ (Copied x.patcher x.code_offsets) x.live_globals.val live ∧
      ∀ g ∈ own ++ rest, ∃ address mutable, address < 2^64 ∧ Holds a address mutable g := by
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
  obtain ⟨live,e2,o2⟩ := WasmGlobalsLive.live_exact h2
  obtain ⟨_,rest,_,e3,o3⟩ := WasmGlobalsAddress.addresses_exact h3
  refine ⟨own,live,rest,by rw [e3,e2,e1]; simp,?_,o2,fun g mem => ?_⟩
  · simpa [alloc.vec.Vec.deref] using o1.length_eq.symm
  have right {α β : Type} {R : α → β → Prop} {l : List α} {k : List β} (h : List.Forall₂ R l k) {b} (m : b ∈ k) : ∃ a, R a b := by
    induction h with
    | nil => cases m
    | cons r _ ih => rcases List.mem_cons.mp m with rfl | m; exacts [⟨_,r⟩,ih m]
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨o,h⟩ := right o1 mem
    exact ⟨_,_,start_small _ _ _,h⟩
  · obtain ⟨row,value,mutable,_,h⟩ := right o3 mem
    exact ⟨_,_,by scalar_tac,h⟩

/-- What Bald has read of global `r` is what the file says: its type in this module's numbers, and its initial value, which names no
function, global or type. That is for the reader of objects to prove, and for relocations. -/
structure Reads (p : bald_wasm_patch.Patcher) (offsets : bald_wasm_compress.compress.locations.Locations) (r : Ref) (g : WasmLink.Global) : Prop where
  type : ∀ objects o ty rows row ty', FinalInputs.objects p.inputs = ok objects → objects.val[r.1.val]? = some o → o.global_types.val[r.2.val]? = some ty →
    FinalInputs.rows p.inputs = ok rows → rows.val[r.1.val]? = some row →
    bald_wasm_value_types.remap_value ty (alloc.vec.Vec.deref row) = ok (.Ok ty') → WasmValues.global ty' = g.type
  refs : ∀ objects o refs, FinalInputs.objects p.inputs = ok objects → objects.val[r.1.val]? = some o → o.global_refs.val[r.2.val]? = some refs → refs.val = []
  init : ∀ source patched, bald_wasm_patch.Patcher.global p r.1 r.2 = ok source → bald_wasm_patch.PatchSource.patch source offsets = ok (.Ok patched) →
    SameStart g.init (bytes patched.val)

/-- **A global that Bald copies is that of its file, at the number of its place**: behind imports and the linker's own globals.
Exports may add more globals after `gs`. -/
theorem global_placed {x : Input} {a : exports.Addresses} {gs : alloc.vec.Vec Global} (run : make_globals x a = ok (.Ok gs)) {m : WasmLink.Module}
    {imports : List WasmElementSection.Import} (imported : Imported m imports) {more : List Global} (globals : m.globals = moduleGlobals (gs.val ++ more))
    {l : WasmLink.Meaning.Link} {im : WasmLink.Meaning.Image} {f i k : Nat} {r : Ref} {o g} (file : l.files[f]? = some o)
    (has : defined? o.module isGlobal o.module.globals i = some g) (at_ : x.live_globals.val[k]? = some r) (reads : Reads x.patcher x.code_offsets r g) :
    l.Placed m im (imports.length+x.synthetic_globals.val.length+k) (.global f i) := by
  obtain ⟨own,live,rest,rfl_,length,copied,-⟩ := make_exact run
  obtain ⟨h,there,objects,b,ty,rows,row,source,patched,refs,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ :
      ∃ h, live[k]? = some h ∧ Copied x.patcher x.code_offsets r h := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    have lt' : k < live.length := copied.length_eq ▸ lt
    have := List.forall₂_iff_get.mp copied |>.2 k lt lt'
    exact ⟨live[k],List.getElem?_eq_getElem lt',by simpa [is] using this⟩
  refine ⟨o,g,⟨WasmValues.global h.1,bytes h.2.val⟩,file,has,?_,reads.type _ _ _ _ _ _ h1 h2 h3 h4 h5 h6,?_⟩
  · unfold defined?
    rw [show importsOf m isGlobal = _ from imported,globals,rfl_]
    have : imports.length+x.synthetic_globals.val.length+k-imports.length = own.length+k := by omega
    simp only [List.size_toArray,List.length_map,this]
    rw [ite_eq_right (by omega)]
    simp only [moduleGlobals,List.getElem?_toArray,List.getElem?_map,List.append_assoc]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1,there]
    rfl
  · show SameStart g.init (bytes h.2.val)
    rw [h10 (reads.refs _ _ _ h1 h2 h9)]
    exact reads.init _ _ h7 h8

#print axioms make_exact
#print axioms global_placed
end WasmGlobalSpace
