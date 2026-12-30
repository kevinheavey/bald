import WasmLinkerBodies
import WasmFunctionSpace

/-! The functions that Bald writes itself are in the code section at the numbers that they have. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_linker_code LinkBytes
open CoreLink (Codec putAll)
open WasmFunctionSpace (Before Fun Own space one)
namespace WasmLinkerParts

abbrev Body := List Std.U8

/-- Bodies in a code section, each after its size. -/
def section_ (ts : List Body) : ByteArray := putAll Codec.blob.put (ts.map bytes)

theorem section_append (a b : List Body) : section_ (a ++ b) = section_ a ++ section_ b := by
  induction a with
  | nil => simp [section_]
  | cons x a ih => simp only [section_, List.cons_append, List.map_cons, CoreLink.putAll_cons, ByteArray.append_assoc] at ih ⊢; rw [ih]

def list (b : Option Buffer) : List Body := (b.map (·.val)).toList

/-- What stands for a function that no file defines. -/
def trap : Body := [0#u8, 0#u8, 11#u8]

private theorem blob_same : @bald_wasm_linker_code.bald_wasm_binary.binary.blob = @_root_.bald_wasm_binary.binary.blob := rfl

theorem blob_put (out : Buffer) (s : Slice Std.U8) (small : s.val.length < 2^32) :
    Puts out (section_ [s.val]) (bald_wasm_linker_code.bald_wasm_binary.binary.blob out s) := by
  have := WasmBytes.blob_put out s small
  rw [blob_same]
  simpa [section_, putAll] using this

theorem optional_put (out : Buffer) (b : Option Buffer) (small : ∀ t ∈ list b, t.length < 2^32) : Puts out (section_ (list b)) (optional out b) := by
  cases b with
  | none => exact (Puts.done out).as rfl
  | some b =>
    have same : b.deref.val = b.val := by simp [alloc.vec.Vec.deref]
    have := blob_put out b.deref (by rw [same]; exact small b.val (by simp [list]))
    rw [same] at this
    exact this

theorem traps_put (hi : Std.Usize) : ∀ (n : Nat) (lo : Std.Usize) (out : Buffer), hi.val - lo.val = n →
    Puts out (section_ (List.replicate n trap)) (Bodies.parts_loop ⟨lo,hi⟩ out)
  | 0, lo, out, left => by
    refine Puts.as (Puts.done out) ?_
    rw [Bodies.parts_loop,loop.eq_def]
    have stop : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
      simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,show ¬ lo.val < hi.val by omega]
    simp only [Bodies.parts_loop.body,stop,bind_ok,uncurry]
  | n+1, lo, out, left => by
    obtain ⟨next,run,value⟩ := WasmLinkerBodies.step lo hi (by omega)
    have one := blob_put out (Array.to_slice TRAP) (by simp [TRAP])
    rw [show (Array.to_slice TRAP).val = trap by simp [TRAP, trap]] at one
    rw [List.replicate_succ, show trap :: List.replicate n trap = [trap] ++ List.replicate n trap from rfl, section_append]
    refine Puts.as (one.bind fun w => traps_put hi n next w (by omega)) ?_
    rw [Bodies.parts_loop,loop.eq_def]
    simp only [Bodies.parts_loop.body,run,bind_ok,uncurry,lift]
    refine (WasmSections.assoc _ _ _).trans ?_
    simp only [bind_ok]
    exact congrArg (Std.bind _) (funext fun w => by simp only [Bodies.parts_loop,Bodies.parts_loop.body,lift,bind_ok])

def before (b : Bodies) : List Body := list b.constructors ++ list b.init_tls
def after (b : Bodies) : List Body :=
  List.replicate b.missing.val trap ++ (list b.data_relocs ++ (list b.init_memory ++ (list b.global_relocs ++ list b.start)))

/-- **The bodies are written one after the other.** -/
theorem parts_ok (b : Bodies) (small : ∀ t ∈ before b ++ after b, t.length < 2^32) (room : (section_ (before b)).size + (section_ (after b)).size ≤ Std.Usize.max) :
    ∃ u v, Bodies.parts b = ok (u,v) ∧ bytes u.val = section_ (before b) ∧ bytes v.val = section_ (after b) := by
  have few : ∀ t ∈ before b ++ after b, t.length < 2^32 := small
  simp only [before, after, List.mem_append] at few
  obtain ⟨u,run,is⟩ := ((optional_put (alloc.vec.Vec.new Std.U8) b.constructors fun t m => few t (by simp [m])).bind fun w =>
    optional_put w b.init_tls fun t m => few t (by simp [m])) (by rw [← section_append]; simp; exact Nat.le_trans (Nat.le_add_right _ _) room)
  obtain ⟨v,run',is'⟩ := ((traps_put b.missing b.missing.val 0#usize (alloc.vec.Vec.new Std.U8) (by simp)).bind fun w =>
    (optional_put w b.data_relocs fun t m => few t (by simp [m])).bind fun w =>
      (optional_put w b.init_memory fun t m => few t (by simp [m])).bind fun w =>
        (optional_put w b.global_relocs fun t m => few t (by simp [m])).bind fun w =>
          optional_put w b.start fun t m => few t (by simp [m])) (by
      rw [← section_append, ← section_append, ← section_append, ← section_append]; simp; exact Nat.le_trans (Nat.le_add_left _ _) room)
  refine ⟨u,v,?_,by rw [is, ← section_append]; simp [before],by rw [is']; simp only [← section_append]; simp [after]⟩
  have same : Bodies.parts b = Std.bind (Std.bind (optional (alloc.vec.Vec.new Std.U8) b.constructors) fun w => optional w b.init_tls) fun u =>
      Std.bind (Std.bind (Bodies.parts_loop ⟨0#usize,b.missing⟩ (alloc.vec.Vec.new Std.U8)) fun w => Std.bind (optional w b.data_relocs) fun w =>
        Std.bind (optional w b.init_memory) fun w => Std.bind (optional w b.global_relocs) fun w => optional w b.start) fun v => ok (u,v) := by
    unfold Bodies.parts
    simp only [WasmSections.assoc]
  rw [same,run,bind_ok,run',bind_ok]

/-- The body of one of these functions. -/
def bodyOf (b : Bodies) : Own → Option Buffer
  | .constructors => b.constructors
  | .thread => b.init_tls
  | .data => b.data_relocs
  | .memory => b.init_memory
  | .globals => b.global_relocs
  | .start => b.start

/-- Which body a function has, if it is one of these. -/
def Is (b : Bodies) : Fun → Body → Prop
  | .own x, t => (bodyOf b x).map (·.val) = some t
  | .missing _, t => t = trap
  | _, _ => True

/-- The bodies are those that layout has numbered. -/
structure Fits (p : Before) (b : Bodies) : Prop where
  constructors : p.constructors = b.constructors.isSome
  thread : p.thread = b.init_tls.isSome
  missing : p.missing = b.missing.val
  data : p.data = b.data_relocs.isSome
  memory : p.memory = b.init_memory.isSome
  globals : p.globals = b.global_relocs.isSome
  start : p.start = b.start.isSome

private theorem one_is {b : Bodies} {x : Own} {flag : Bool} (h : flag = (bodyOf b x).isSome) : List.Forall₂ (Is b) (one flag x) (list (bodyOf b x)) := by
  subst h
  cases e : bodyOf b x with
  | none => exact .nil
  | some v => exact .cons (by simp [Is, e]) .nil

private theorem any_is {b : Bodies} : ∀ {ks : List (Nat × Nat)} {ts : List Body}, ts.length = ks.length → List.Forall₂ (Is b) (ks.map WasmFunctionSpace.input) ts
  | [], [], _ => .nil
  | _::_, _::_, h => .cons trivial (any_is (by simpa using h))

/-- **At its number, each of these functions has its body.** `ts` and `us` are the bodies of the inputs, around those of `after`, and `last` those that wrap commands. -/
theorem parts_placed {p : Before} {b : Bodies} {fs : List (Nat × Nat)} (fits : Fits p b) {ts us last : List Body}
    (first : ts.length = (fs.take p.stubs).length) (second : us.length = (fs.drop p.stubs).length) {n : Nat} {f : Fun}
    (at_ : (space p fs)[n]? = some f) (own : p.imported ≤ n) :
    ∃ t, (before b ++ ts ++ after b ++ us ++ last)[n-p.imported]? = some t ∧ Is b f t := by
  have all : List.Forall₂ (Is b) ((space p fs).drop p.imported) (before b ++ ts ++ after b ++ us) := by
    have cut : (space p fs).drop p.imported = one p.constructors .constructors ++ (one p.thread .thread ++ ((fs.take p.stubs).map WasmFunctionSpace.input ++
        ((List.range p.missing).map .missing ++ (one p.data .data ++ (one p.memory .memory ++ (one p.globals .globals ++ (one p.start .start ++
          (fs.drop p.stubs).map WasmFunctionSpace.input))))))) := by
      unfold space
      exact List.drop_left' (by simp)
    have missing : List.Forall₂ (Is b) ((List.range p.missing).map Fun.missing) (List.replicate b.missing.val trap) := by
      rw [fits.missing]
      refine List.forall₂_iff_get.mpr ⟨by simp, fun i _ _ => ?_⟩
      simp [Is]
    rw [cut]
    simp only [before, after, List.append_assoc]
    have (x : Own) (flag : Bool) (h : flag = (bodyOf b x).isSome) := one_is h
    exact List.rel_append (this .constructors _ fits.constructors) <| List.rel_append (this .thread _ fits.thread) <| List.rel_append (any_is first) <|
      List.rel_append missing <| List.rel_append (this .data _ fits.data) <| List.rel_append (this .memory _ fits.memory) <|
      List.rel_append (this .globals _ fits.globals) <| List.rel_append (this .start _ fits.start) (any_is second)
  have here : ((space p fs).drop p.imported)[n-p.imported]? = some f := by
    rw [List.getElem?_drop, show p.imported+(n-p.imported) = n by omega]
    exact at_
  obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨same, each⟩ := List.forall₂_iff_get.mp all
  have lt' := same ▸ lt
  refine ⟨_, (List.getElem?_append_left lt').trans (List.getElem?_eq_getElem lt'), ?_⟩
  have := each _ lt lt'
  simp only [List.get_eq_getElem, is] at this
  exact this

#print axioms parts_ok
#print axioms parts_placed
end WasmLinkerParts
