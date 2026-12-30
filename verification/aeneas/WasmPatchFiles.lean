import WasmPatchContents
import WasmLinkFilled
import WasmLinkBald

/-! What the patcher has to know of a function body or a data segment (`Read`), from what Bald's objects hold of the files (`Files`) and what
the earlier stages say (`Filling`). -/
open Aeneas Aeneas.Std Result bald_wasm_patch WasmLink.Meaning
namespace WasmPatch
variable {σ : Type} [Foreign σ] [Calls σ] {p : Patcher} {object : Nat → Nat} {l : Link} {k : Kept} {im : Image}

/-- A chunk of an object has these bytes and these relocations. -/
def Has (o : bald_wasm_object.object.Object) (c : bald_wasm_object.object.Chunk) (body : ByteArray) (fixups : List WasmLink.Fixup) : Prop :=
  WasmField.bytes c.bytes.val = body.toList ∧ ∃ relocs, fields o c = some relocs ∧ relocs.map fixup = fixups

/-- **Bald's objects have the function bodies and segments of their files, with their relocations.** That is for the reader of objects. -/
structure Files (p : Patcher) (object : Nat → Nat) (l : Link) : Prop where
  code : ∀ f i j file (g : WasmLink.Function) (fixups : _root_.Array WasmLink.Fixup), l.files[f]? = some file → l.keeps f (.func i) = true → file.own .func i = some j →
    defined? file.module isFunc file.module.functions i = some g → defined? file.module isFunc file.code i = some fixups →
    ∃ o c, p.inputs.objects.val[object f]? = some o ∧ o.code.val[j]? = some c ∧ Has o c g.body fixups.toList
  data : ∀ f s info body fixups, l.segment? f s = some (info, body, fixups) →
    ∃ o c, p.inputs.objects.val[object f]? = some o ∧ o.data.val[s]? = some c ∧ Has o c body fixups

/-- What is to be read of a data segment. -/
theorem Files.segment (files : Files p object l) (fill : Filling l k im (records p object)) {f s n info body fixups} (at_ : im.at (.data f s 0) = some n)
    (segment : l.segment? f s = some (info, body, fixups)) {oi : Std.Usize} (same : object f = oi.val) :
    ∃ o c, p.inputs.objects.val[oi.val]? = some o ∧ o.data.val[s]? = some c ∧ WasmField.bytes c.bytes.val = body.toList ∧
      Read p object l im (l.Uses im) f oi c (some n) fixups := by
  obtain ⟨o, c, ho, hc, bytes, relocs⟩ := files.data f s info body fixups segment
  obtain ⟨whole, plain⟩ := Fillable.segment fill.files segment
  have each := fill.field at_ (f := f) (fixups := fixups) (by simp [Link.fields?, segment])
  rw [same] at ho
  obtain ⟨relocs, list, is⟩ := relocs
  exact ⟨o, c, ho, hc, bytes, same, ⟨o, relocs, ho, list, is⟩, by rw [bytes]; exact whole, plain, fun fx mem => (each fx mem).1,
    fun fx mem => (each fx mem).2⟩

/-- What is to be read of a function body. -/
theorem Files.body (files : Files p object l) (fill : Filling l k im (records p object)) {f i j n file g fixups} (at_ : im.at (.func f i) = some n)
    (hf : l.files[f]? = some file) (keep : l.keeps f (.func i) = true) (own : file.own .func i = some j)
    (hg : defined? file.module isFunc file.module.functions i = some g) (hx : defined? file.module isFunc file.code i = some fixups)
    {oi : Std.Usize} (same : object f = oi.val) :
    ∃ o c, p.inputs.objects.val[oi.val]? = some o ∧ o.code.val[j]? = some c ∧ WasmField.bytes c.bytes.val = g.body.toList ∧
      Read p object l im (l.Uses im) f oi c none fixups.toList := by
  obtain ⟨o, c, ho, hc, bytes, relocs⟩ := files.code f i j file g fixups hf keep own hg hx
  obtain ⟨whole, plain⟩ := (fill.files file (Array.mem_of_getElem? hf)).body hg hx
  have each := fill.field at_ (f := f) (fixups := fixups.toList) (by simp [Link.fields?, hf, hx])
  rw [same] at ho
  obtain ⟨relocs, list, is⟩ := relocs
  exact ⟨o, c, ho, hc, bytes, same, ⟨o, relocs, ho, list, is⟩, by rw [bytes]; exact whole, plain, fun fx mem => (each fx mem).1,
    fun fx mem => (each fx mem).2⟩

#print axioms Files.segment
#print axioms Files.body
end WasmPatch
