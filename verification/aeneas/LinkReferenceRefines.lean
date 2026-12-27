import LinkReferenceRefinement
import LinkBindingRefines
import LinkBindingGnu
import LinkRepairSize

/-! A strict GNU binding fold followed by one static relocation.
The fold threads the *returned Rust Global* through every call. The
target table is indexed by the symbol ID in the final Global. Neither
the definition nor its rank comes from the reference selector. -/
open Aeneas Aeneas.Std Result
open bald_resolve_binding bald_resolve_binding.bald_resolve_types
open bald_resolve_binding.bald_input_types
open bald_elf_replace_reloc
open LinkResolve LinkLayout LinkRepair.Extracted

namespace LinkReference.Extracted
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Inputs where
  symbol : Defn → InputSymbolId
  extracted : Defn → Bool
  initial : Global

abbrev State := Bool × Global

def start (g : Global) : Global := { g with rank := 0#u8, unique := 0#u8 }

/-- Preserve the ELF binding nibble. Abstract definitions outside the
ELF domain retain the reference's non-weak behavior. -/
def bindingByte (d : Defn) : Std.U8 :=
  if d.binding < 16 then ⟨BitVec.ofNat 8 d.binding⟩ else 1#u8

theorem binding_value {d : Defn} (bound : d.binding < 16) : (bindingByte d).val = d.binding := by
  rw [bindingByte,ite_eq_left bound]
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (show d.binding < 256 by omega))

theorem binding_weak (d : Defn) : bindingByte d = 2#u8 ↔ d.weak = true := by
  rw [Defn.weak,beq_iff_eq]
  by_cases h : d.binding < 16
  · exact ⟨fun w => (binding_value h).symm.trans (congrArg UScalar.val w),
      fun w => UScalar.eq_of_val_eq ((binding_value h).trans w)⟩
  rw [bindingByte,ite_eq_right h]
  exact iff_of_false (by decide) (by omega)

def stepWith (p : Inputs) (state : State) (d : Defn) (binding : Std.U8)
    (lld : Bool := false) : Result State := do
  let (collision,next) ← bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..)
    state.2 (p.symbol d) binding ⟨lld,false⟩
    (p.extracted d) (fun _ => ok false) (fun _ => ok ())
  ok (state.1 || collision.isSome,next)

/-- Surviving definitions are already in effective load order. Earlier
weak definitions win ties. Displacement bookkeeping is outside this result. -/
def step (p : Inputs) (state : State) (d : Defn) : Result State :=
  stepWith p state d (bindingByte d)

theorem step_normalized (p : Inputs) (state : State) (d : Defn) :
    step p state d = stepWith p state d (if d.weak then 2#u8 else 1#u8) := by
  unfold step stepWith
  rw [LinkBinding.Extracted.gnu _ _ (bindingByte d)]
  simp only [binding_weak]

def fold (p : Inputs) : List Defn → State → Result State
  | [], s => ok s
  | d :: ds, s => do
    let next ← step p s d
    fold p ds next

def image (p : Inputs) (b : Binding) : State :=
  (b.collision, match b.winner with
  | none => start p.initial
  | some d => { p.initial with
      «def» := .Section (p.symbol d)
      rank := if d.weak then 1#u8 else 3#u8
      unique := 0#u8 })

theorem strongRef (g : Global) : ∃ ref, g.strong_ref = ok ref := by
  unfold Global.strong_ref
  split <;> try exact ⟨_,rfl⟩
  rename_i _ h0 h1 h2
  have bound : StrongReference.FILE_BASE.val ≤ g.strong.val := by
    have a : g.strong ≠ 0#u32 := h0
    have b : g.strong ≠ 1#u32 := h1
    have c : g.strong ≠ 2#u32 := h2
    simp [StrongReference.FILE_BASE] at a b c ⊢
    omega
  obtain ⟨d,eq,_⟩ := LinkRepair.Extracted.returns (UScalar.sub_spec bound)
  -- The file arm excludes all three tags, so the wrapping subtraction
  -- in the unchecked translation returns the same file index.
  have sub := UScalar.sub_equiv g.strong StrongReference.FILE_BASE
  rw [eq] at sub
  have wrapped : lift (Std.U32.wrapping_sub g.strong StrongReference.FILE_BASE) = ok d :=
    congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr sub.2.2.symm)
  simp [And.intro eq wrapped, FileId.from_u32]

open LinkBinding.Extracted in
theorem step_refines (p : Inputs) (b : Binding) (d : Defn) :
    step p (image p b) d = ok (image p (LinkResolve.bind b d)) := by
  rw [step_normalized]
  obtain ⟨old,seen⟩ := b
  cases old with
  | none =>
    change (do
      let (c,next) ← run p.initial (p.symbol d) (p.symbol d) .undef d.weak false false
        (p.extracted d) (fun _ => ok false) (fun _ => ok ())
      ok (seen || c.isSome,next)) = _
    rw [ordinary]
    have initialEq : initial p.initial (p.symbol d) .undef = start p.initial := rfl
    obtain ⟨ref,init⟩ := strongRef (start p.initial)
    simp only [projected,initialEq,ite_true,init,bind_ok]
    match ref with
    | none | some .Forced | some .Expression | some (.File _) =>
      cases h : d.weak <;>
        simp [LinkBinding.Mir.select,applyUpdate,LinkResolve.bind,
          image,h,start,demand] <;> exact ⟨rfl,rfl⟩
  | some x =>
    let prior := if x.weak then LinkBinding.Mir.Rank.weak else .strong
    let g := (image p ⟨some x,seen⟩).2
    have fixed : initial g (p.symbol x) prior = g := by
      cases old : x.weak <;> simp [prior,old,initial,g,image]
    unfold stepWith
    change (do
      let (c,next) ← bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) g
        (p.symbol d) (if d.weak then 2#u8 else 1#u8) ⟨false,false⟩ (p.extracted d)
        (fun _ => ok false) (fun _ => ok ())
      ok (seen || c.isSome,next)) = _
    have actual := ordinary g (p.symbol x) (p.symbol d) prior d.weak false false
      (p.extracted d) (fun _ => ok false) (fun _ => ok ())
    rw [run,fixed] at actual
    rw [actual,projected,fixed]
    cases old : x.weak <;> cases h : d.weak <;>
      simp [prior,old,h,LinkBinding.Mir.select,applyUpdate,LinkResolve.bind,g,image] <;> exact ⟨rfl,rfl⟩

theorem fold_refines (p : Inputs) (ds : List Defn) :
    fold p ds (false,start p.initial) = ok (image p (spec ds)) := by
  have exactFold (xs : List Defn) (b : Binding) :
      fold p xs (image p b) = ok (image p (xs.foldl LinkResolve.bind b)) := by
    induction xs generalizing b with
    | nil => rfl
    | cons d xs ih =>
      rw [fold,step_refines p,bind_ok,List.foldl_cons]
      exact ih _
  rw [← resolve_exact]
  exact exactFold ds ⟨none,false⟩

structure Use where
  kind : Kind
  file : Nat
  buffer : Buffer
  base : Std.U64
  offset : Std.U64
  addend : Std.I64
  exec : Bool
  target : InputSymbolId → Target
  context : Context

def Use.operand (u : Use) : Operand :=
  ⟨u.kind,u.file,u.buffer.val.length,u.base.val,u.offset.val,u.addend.val⟩

/-- Missing weak symbols have no symbol ID. The caller supplies the
static ABI target directly, so no arbitrary table row is read. -/
def weakTarget : Target :=
  ⟨0#u64,0#u64,false,none,none,none,true,false,false,false,false,none,none⟩

def resolveM (p : Inputs) (ds : List Defn) (target : InputSymbolId → Result Target)
    (weakUndef : Bool) :
    Result (Resolution Target) := do
  let (collision,g) ← fold p ds (false,start p.initial)
  if collision then ok .duplicate
  else if g.rank.val = 0 then
    if weakUndef then ok (.resolved weakTarget) else ok .missing
  else match g.def with
    | .Section id => do let t ← target id; ok (.resolved t)
    | _ => ok .missing

def resolveWith (p : Inputs) (ds : List Defn) (target : InputSymbolId → Target) (weakUndef : Bool) :=
  resolveM p ds (fun id => ok (target id)) weakUndef

def resolveTarget (p : Inputs) (ds : List Defn) (u : Use) (weakUndef : Bool) :=
  resolveWith p ds u.target weakUndef

def Matches (u : Use) : Resolution (Option Relr.Store.Write) → Resolution Target → Prop
  | .missing, .missing => True
  | .duplicate, .duplicate => True
  | .resolved w, .resolved t =>
    (t.weak_undefined → t.address.val = 0) ∧ t.import = none ∧
      u.operand.encode (operandValue u.kind t).val = w
  | _, _ => False

theorem resolve_target (p : Inputs) (ds : List Defn) (u : Use) (value : Defn → Nat)
    (weakUndef : Bool)
    (table : ∀ d ∈ ds, let t := u.target (p.symbol d)
      t.weak_undefined = false ∧ t.import = none ∧ (operandValue u.kind t).val = value d) :
    ∃ r, resolveTarget p ds u weakUndef = ok r ∧ Matches u (u.operand.relocate ds value weakUndef) r := by
  rw [resolveTarget,resolveWith,resolveM,fold_refines p,Operand.relocate]
  cases collision : (spec ds).collision with
  | true => exact ⟨.duplicate,by simp [image,collision],by simp [Matches]⟩
  | false =>
    cases winner : (spec ds).winner with
    | none =>
      cases weakUndef
      · exact ⟨.missing,by simp [image,collision,winner,start],by simp [Matches]⟩
      · refine ⟨.resolved weakTarget,by simp [image,collision,winner,start],?_⟩
        simp [Matches,operandValue,weakTarget]
    | some d =>
      obtain ⟨defined,plain,exactValue⟩ := table d (selected_member winner)
      refine ⟨.resolved (u.target (p.symbol d)),?_,?_⟩
      · cases weak : d.weak <;> simp [image,collision,winner,weak]
      · simp only [Bool.false_eq_true,ite_false,Matches]
        exact ⟨by simp [defined],plain,by rw [exactValue]⟩

def execute (p : Inputs) (ds : List Defn) (u : Use) (weakUndef : Bool) :
    Result (Resolution Reply) := do
  let selected ← resolveTarget p ds u weakUndef
  match selected with
  | .missing => ok .missing
  | .duplicate => ok .duplicate
  | .resolved t => do
    let reply ← bald_elf_replace_reloc.apply u.buffer u.base u.exec
      (code u.kind,u.offset,u.addend) t u.context
    ok (.resolved reply)

def conforms (u : Use) : Resolution (Option Relr.Store.Write) → Resolution Reply → Prop
  | .missing, .missing => True
  | .duplicate, .duplicate => True
  | .resolved w, .resolved r => effect u.buffer u.file u.offset.val w r
  | _, _ => False

/-- The projection concerns the entire input table. There is no hypothesis
about a chosen definition or the contents of the result buffer. -/
theorem relocate (p : Inputs) (ds : List Defn) (u : Use) (value : Defn → Nat)
    (weakUndef : Bool)
    (ordinary : WordField u.kind) (fixed : u.context.pie = false)
    (mode : u.kind = .size32 → u.context.lld = false)
    (host : u.offset.val ≤ Std.Usize.max)
    (table : ∀ d ∈ ds, let t := u.target (p.symbol d)
      t.weak_undefined = false ∧ t.import = none ∧ (operandValue u.kind t).val = value d) :
    ∃ r, execute p ds u weakUndef = ok r ∧ conforms u (u.operand.relocate ds value weakUndef) r := by
  obtain ⟨t,run,matchTarget⟩ := resolve_target p ds u value weakUndef table
  rw [execute,run,bind_ok]
  cases h : u.operand.relocate ds value weakUndef <;> rw [h] at matchTarget <;>
    cases t <;> try contradiction
  · exact ⟨.missing,rfl,trivial⟩
  · exact ⟨.duplicate,rfl,trivial⟩
  rename_i w t
  obtain ⟨weak,plain,same⟩ := matchTarget
  obtain ⟨reply,applyOk,post⟩ := returns (writer_all u.kind ordinary u.file u.buffer u.base
    u.offset u.exec u.addend t u.context weak plain fixed mode host)
  refine ⟨.resolved reply,by simp [applyOk],?_⟩
  rw [← same,← Operand.writer _ ordinary.1]
  exact post

open LinkPlan LinkObjects

def SiteAgrees (b : ByteArray) (l : Layout) (os : List Object)
    (a : Site) (k : Nat) (part : Part) : Prop :=
  ∀ (p : Inputs) (u : Use),
    4 ≤ a.kind.form.width → u.operand = operand l part.size a → u.context.pie = false →
    (u.kind = .size32 → u.context.lld = false) →
    (∀ d ∈ ordered os k, let t := u.target (p.symbol d)
      t.weak_undefined = false ∧ t.import = none ∧ (operandValue u.kind t).val = targetFor l a.kind d) →
    ∃ (bytes : List Nat) (r : Reply),
      execute p (ordered os k) u a.weakUndef = Result.ok (.resolved r) ∧ r.1 = .Ok none ∧
      bytes.length = a.kind.form.width ∧
      memory b ((atId l a.owner).address + a.offset) bytes.length = bytes.map some ∧
      r.2.val.map UScalar.val = (u.buffer.val.take a.offset).map UScalar.val ++ bytes ++
        (u.buffer.val.drop (a.offset + bytes.length)).map UScalar.val

/-- Connect the returned Rust slice to the bytes a loader observes at
the relocation's virtual address. The surrounding bytes of the input
slice may be arbitrary. This also applies to a noncanonical placement
when a candidate image passes the independent validator. -/
theorem loaded_site {j : Job} {l : Layout} {b : ByteArray}
    (ok : Implements j l b) (scope : Supported j)
    {os : List Object} (trace : j.source.input.extraction os)
    {a : Site} {k : Nat} (live : Active j.source os a) (named : a.key = some k) :
    ∃ part ∈ j.parts, part.block.id = a.owner ∧
      SiteAgrees b l os a k part := by
  obtain ⟨ordinary,part,m,id,fit,w,store,_,width,read⟩ := relocation ok scope trace live named
  refine ⟨part,m,id,?_⟩
  intro p u sizeOk args fixed mode table
  have kind : u.kind = a.kind := congrArg Operand.kind args
  have off : u.offset.val = a.offset := congrArg Operand.offset args
  have host : u.offset.val ≤ Std.Usize.max := by
    apply Nat.le_trans _ u.buffer.length_ineq
    change u.operand.offset ≤ u.operand.size
    rw [args]
    exact Nat.le_trans (Nat.le_add_right ..) fit
  obtain ⟨r,run,post⟩ := relocate p (ordered os k) u (targetFor l a.kind) a.weakUndef
    (by rw [kind]; exact ⟨ordinary,sizeOk⟩) fixed mode host table
  rw [args,store] at post
  cases r with
  | duplicate | missing => contradiction
  | resolved reply =>
    change effect u.buffer u.file u.offset.val (some w) reply at post
    rw [off] at post
    exact ⟨w.bytes,reply,run,post.1,width,read,post.2.2⟩

/-- A single archive extraction trace works for all symbolic uses. -/
def Agrees (j : Job) (l : Layout) (b : ByteArray) : Prop :=
  ∃ os, j.source.input.extraction os ∧ Admissible os ∧
    ∀ a k, Active j.source os a → a.key = some k →
      ∃ part ∈ j.parts, part.block.id = a.owner ∧ SiteAgrees b l os a k part

theorem image_agrees {j : Job} {l : Layout} {b : ByteArray} (ok : Implements j l b)
    (scope : Supported j) : Agrees j l b := by
  obtain ⟨os,trace,legal⟩ := (accepted_exact _).mp ((valid_exact _).mpr ok.2.resolved)
  exact ⟨os,trace,legal,fun _ _ live named => loaded_site ok scope trace live named⟩

theorem link_agrees {q : Request} {b : ByteArray} (ok : link q = .ok b) :
    ∃ j, prepare q = .ok j ∧ Agrees j (layout j) b := by
  obtain ⟨j,h,cert⟩ := linked ok
  exact ⟨j,h,image_agrees cert (supported h)⟩

theorem audit_agrees {q : Request} {j : Job} {b : ByteArray} {l : Layout}
    (read : prepare q = .ok j) (ok : auditImage j b = .ok l) : Agrees j l b :=
  image_agrees ((auditImage_iff ..).mp ok).2 (supported read)

end LinkReference.Extracted

#print axioms LinkReference.Extracted.fold_refines
#print axioms LinkReference.Extracted.resolve_target
#print axioms LinkReference.Extracted.relocate
#print axioms LinkReference.Extracted.loaded_site
#print axioms LinkReference.Extracted.link_agrees
#print axioms LinkReference.Extracted.audit_agrees
