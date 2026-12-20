import LinkFreshControl
import LinkFreshInstall
import LinkReferenceRefines

/-! Successful writes of the full linker and replacement linker agree at
every ordinary symbolic site. The full-link result is the static projection
of the control graph, using Aeneas's functional translations of the leaves.
The replacement writer and binding transition are translated in full. -/
open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkResolve LinkRepair.Extracted LinkReference.Extracted
namespace LinkReference.Fresh
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Project a successful static store. Redirected PC references and
dynamic words are excluded by this interpretation of the graph. -/
def project (k : Kind) (s : Buffer) (i : Std.Usize) (base off : Std.U64) (t : bald_elf_replace_reloc.Target)
    (a : Std.I64) : Result (Option Buffer) := do
  let fits ← field_fits s i (code k)
  if fits then
    match Control.recover Control.caller Control.basic (code k).val (t.address.val == 0) with
    | some .pc32 => relative32 s i t.address a base off
    | some .abs64 => put64 s i (word t.address a)
    | some .pc64 => put64 s i (pc t.address a base off)
    | some .signed => absolute s i (word t.address a) true
    | some .unsigned => absolute s i (word t.address a) false
    | some .size32 => size32 s i (word t.size a)
    | some .size64 => size64 s i t.size a
    | none => ok none
  else ok none

theorem writer (k : Kind) (ordinary : k ≠ .literal) (loc : Nat) (s : Buffer)
    (i : Std.Usize) (base off : Std.U64) (t : bald_elf_replace_reloc.Target) (a : Std.I64)
    (idx : i.val = off.val) (small : s.val.length + 8 ≤ Std.Usize.max) :
    transfer s loc off.val
      (LinkRepair.Mir.run k loc s.val.length base.val off.val (operandValue k t).val a.val)
      (project k s i base off t a) := by
  have route : (code k).val = Control.route k := by cases k <;> rfl
  obtain ⟨b,checked,hb⟩ := returns (bounds k ordinary s i small)
  rw [project,checked,bind_ok,hb,route,Control.paths _ _ ordinary]
  by_cases room : i.val + k.form.width ≤ s.val.length
  · rw [decide_eq_true room,ite_eq_left rfl]
    cases k with
    | literal => contradiction
    | pc32 | plt32 =>
      have h := relative_eq s i t.address a base off loc room
      rw [idx] at h
      exact h
    | abs64 =>
      have h := put64_eq s i _ loc _ (wordEq t.address a) room
      rw [idx] at h
      exact h
    | pc64 =>
      have h := put64_eq s i _ loc _ (pcEq t.address a base off) room
      rw [idx] at h
      exact h
    | abs32 =>
      have h := absolute_eq s i _ loc _ false (wordEq t.address a) room
      rw [idx] at h
      exact h
    | size32 =>
      have h := size32_eq s i _ loc _ (wordEq t.size a) room
      rw [idx] at h
      exact h
    | size64 =>
      have h := size64_eq s i t.size a loc room
      rw [idx] at h
      exact h
    | signed32 =>
      have h := absolute_eq s i _ loc _ true (wordEq t.address a) room
      rw [idx] at h
      exact h
  · rw [decide_eq_false room,ite_eq_right (by decide)]
    rw [idx] at room
    cases k <;> try contradiction
    all_goals
      simp [Kind.form,Form.width] at room
      simp [LinkRepair.Mir.run,transfer,Nat.not_le.mpr room]

/-- The fresh and replacement projections use the same resolution
including weak undefined uses and duplicate diagnostics. -/
def execute (p : Inputs) (ds : List Defn) (u : Use) (weakUndef : Bool) (i : Std.Usize) :
    Result (Resolution (Option Buffer)) := do
  let selected ← resolveTarget p ds u weakUndef
  match selected with
  | .missing => ok .missing
  | .duplicate => ok .duplicate
  | .resolved t => do
    let out ← project u.kind u.buffer i u.base u.offset t u.addend
    ok (.resolved out)

/-- Both writers receive the same resolved target, regardless of
which lookup or binding pass produced it. -/
theorem write_target (sym : bald_elf_replace_reloc.Target)
    (weak : sym.weak_undefined → sym.address.val = 0) (plain : sym.import = none)
    (u : Use) (ordinary : u.kind ≠ .literal)
    (fixed : u.context.pie = false) (mode : u.kind = .size32 → u.context.lld = false)
    (i : Std.Usize) (idx : i.val = u.offset.val) (small : u.buffer.val.length + 8 ≤ Std.Usize.max)
    {w : Relr.Store.Write} (field : u.operand.encode (operandValue u.kind sym).val = some w) :
    ∃ out, bald_elf_replace_reloc.apply u.buffer u.base u.exec (code u.kind,u.offset,u.addend)
        sym u.context = ok (.Ok none,out) ∧
      project u.kind u.buffer i u.base u.offset sym u.addend = ok (some out) ∧
      out.val.map UScalar.val = (u.buffer.val.take i.val).map UScalar.val ++ w.bytes ++
        (u.buffer.val.drop (i.val + w.bytes.length)).map UScalar.val := by
  have host : u.offset.val ≤ Std.Usize.max := by
    rw [← idx,Std.Usize.max,Std.Usize.numBits]
    have h := i.hmax
    omega
  have mir := Operand.writer u.operand ordinary (operandValue u.kind sym).val
  rw [field] at mir
  change LinkRepair.Mir.run u.kind u.file u.buffer.val.length u.base.val
    u.offset.val (operandValue u.kind sym).val u.addend.val = some w at mir
  obtain ⟨reply,applied,post⟩ := returns (writer_all u.kind ordinary u.file u.buffer u.base
    u.offset u.exec u.addend sym u.context weak plain fixed mode host)
  have fresh := writer _ ordinary u.file u.buffer i u.base u.offset sym u.addend idx small
  rw [mir] at post fresh
  obtain ⟨ack,_,unchanged⟩ := post
  obtain ⟨out,action,_,frame⟩ := fresh
  have same : out = reply.2 := (Slice.eq_iff ..).mpr
    ((List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)) (frame.trans unchanged.symm))
  exact ⟨out,by rw [applied,same,← ack],action,by rw [idx]; exact frame⟩

/-- Both executions return the same slice, including all bytes outside
the field. Its starting contents, even inside the field, are arbitrary. -/
theorem same_buffer (p : Inputs) (ds : List Defn) (u : Use) (value : Defn → Nat)
    (weakUndef : Bool)
    (ordinary : u.kind ≠ .literal) (fixed : u.context.pie = false)
    (mode : u.kind = .size32 → u.context.lld = false)
    (i : Std.Usize) (idx : i.val = u.offset.val) (small : u.buffer.val.length + 8 ≤ Std.Usize.max)
    (table : ∀ d ∈ ds, let t := u.target (p.symbol d)
      t.weak_undefined = false ∧ t.import = none ∧ (operandValue u.kind t).val = value d)
    {w : Relr.Store.Write} (store : u.operand.relocate ds value weakUndef = .resolved (some w)) :
    ∃ t, execute p ds u weakUndef i = ok (.resolved (some t)) ∧
      Extracted.execute p ds u weakUndef = ok (.resolved (.Ok none,t)) ∧
      t.val.map UScalar.val = (u.buffer.val.take i.val).map UScalar.val ++ w.bytes ++
        (u.buffer.val.drop (i.val + w.bytes.length)).map UScalar.val := by
  obtain ⟨target,action,correct⟩ := resolve_target p ds u value weakUndef table
  rw [store] at correct
  cases target with
  | missing | duplicate => contradiction
  | resolved sym =>
    obtain ⟨t,repair,fresh,frame⟩ :=
      write_target sym correct.1 correct.2.1 u ordinary fixed mode i idx small correct.2.2
    exact ⟨t,by simp [execute,action,fresh],by simp [Extracted.execute,action,repair],frame⟩

open LinkObjects LinkPlan

def SiteAgrees (b : ByteArray) (l : Layout) (os : List Object)
    (a : Site) (k : Nat) (part : Part) : Prop :=
  ∀ (p : Inputs) (u : Use),
    u.operand = operand l part.size a → u.context.pie = false →
    (u.kind = .size32 → u.context.lld = false) →
    u.buffer.val.length + 8 ≤ Std.Usize.max →
    (∀ d ∈ ordered os k, let t := u.target (p.symbol d)
      t.weak_undefined = false ∧ t.import = none ∧ (operandValue u.kind t).val = targetFor l a.kind d) →
    ∃ (i : Std.Usize) (bytes : List Nat) (t : Buffer),
      i.val = a.offset ∧
      execute p (ordered os k) u a.weakUndef i = ok (.resolved (some t)) ∧
      Extracted.execute p (ordered os k) u a.weakUndef = ok (.resolved (.Ok none,t)) ∧
      bytes.length = a.kind.form.width ∧
      memory b ((atId l a.owner).address + a.offset) bytes.length = bytes.map some ∧
      t.val.map UScalar.val = (u.buffer.val.take a.offset).map UScalar.val ++ bytes ++
        (u.buffer.val.drop (a.offset + bytes.length)).map UScalar.val

def Agrees (j : Job) (l : Layout) (b : ByteArray) : Prop :=
  ∃ os, j.source.input.extraction os ∧ Admissible os ∧
    ∀ a k, Active j.source os a → a.key = some k →
      ∃ part ∈ j.parts, part.block.id = a.owner ∧ SiteAgrees b l os a k part

theorem image_agrees {j : Job} {l : Layout} {b : ByteArray} (ok : Implements j l b)
    (scope : Supported j) : Agrees j l b := by
  obtain ⟨os,trace,legal⟩ := (accepted_exact _).mp ((valid_exact _).mpr ok.2.resolved)
  refine ⟨os,trace,legal,?_⟩
  intro a k live named
  obtain ⟨ordinary,part,m,id,fit,w,store,_,width,read⟩ := relocation ok scope trace live named
  refine ⟨part,m,id,?_⟩
  intro p u args fixed mode small table
  have kind : u.kind = a.kind := congrArg Operand.kind args
  have off : u.offset.val = a.offset := congrArg Operand.offset args
  have host : u.offset.val ≤ Std.Usize.max := by
    apply Nat.le_trans _ u.buffer.length_ineq
    change u.operand.offset ≤ u.operand.size
    rw [args]
    exact Nat.le_trans (Nat.le_add_right ..) fit
  obtain ⟨i,_,idx⟩ := castPos u.offset host
  rw [← args] at store
  obtain ⟨t,fresh,repair,frame⟩ := same_buffer p (ordered os k) u (targetFor l a.kind) a.weakUndef
    (by rw [kind];exact ordinary) fixed mode i idx small table store
  rw [idx,off] at frame
  exact ⟨i,w.bytes,t,idx.trans off,fresh,repair,width,read,frame⟩

theorem link_agrees {q : Request} {b : ByteArray} (ok : link q = .ok b) :
    ∃ j, prepare q = .ok j ∧ Agrees j (layout j) b := by
  obtain ⟨j,h,cert⟩ := linked ok
  exact ⟨j,h,image_agrees cert (supported h)⟩

theorem audit_agrees {q : Request} {j : Job} {b : ByteArray} {l : Layout}
    (read : prepare q = .ok j) (ok : auditImage j b = .ok l) : Agrees j l b :=
  image_agrees ((auditImage_iff ..).mp ok).2 (supported read)

end LinkReference.Fresh
#print axioms LinkReference.Fresh.writer
#print axioms LinkReference.Fresh.same_buffer
#print axioms LinkReference.Fresh.link_agrees
#print axioms LinkReference.Fresh.audit_agrees
