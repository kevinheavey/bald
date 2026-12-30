import FieldSteps
import PeFieldMeant
import FieldRefused
import FieldRouted

/-! **The fields of a whole section.** If Bald writes a section and each relocation leads to what it means, then the section is filled as the claim asks,
and the list of base relocations grows by exactly the fields that the loader has to correct. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open PeLink PeLink.Meaning PeLink.Reloc PeRelocWhole
open LinkBytes (bytes)
open ParseRun (tested)
open WriteRun (bound ok_inj)
open FieldSteps (Did)
namespace FieldSection
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem mapped {r : core.result.Result relocations.Plan anyhow.Error} {plan : relocations.Plan}
    (h : core.result.Result.map P.Insts.CoreOpsFunctionFnOnceTuplePlanStep r relocations.Step.Apply.constructor = ok (.Ok (.Apply plan))) : r = .Ok plan := by
  cases r with
  | Ok p =>
    obtain ⟨_,made,h⟩ := bound h
    cases ok_inj made
    cases ok_inj h
    rfl
  | Err => cases ok_inj h

/-- The relocation's symbol, as Bald reads it from the file. -/
def Row (d : relocations.Decide) (r : bald_coff_types.Reloc) (symbol : bald_coff_types.Symbol) : Prop :=
  ∃ i, bald_coff_types.SymbolId.index r.symbol = ok i ∧ bald_coff_index.symbols.Symbols.get d.object.symbols i = ok (some symbol)

/-- A plan comes from the target of the relocation. -/
theorem step_plans {d : relocations.Decide} {r : bald_coff_types.Reloc} {plan : relocations.Plan} (without : ∀ s p, relocations.Decide.without_target d s ≠ ok (some (.Apply p)))
    (is : relocations.Decide.step d r = ok (.Ok (.Apply plan))) :
    ∃ symbol target, Row d r symbol ∧
      bald_pe_resolve_target.resolve_target d.object symbol r.symbol d.context d.discarded_local = ok (.Ok target) ∧
      relocations.Decide.plan d target r.rtype = ok (.Ok plan) := by
  unfold relocations.Decide.step at is
  obtain ⟨i,index,is1⟩ := bound is
  clear is
  obtain ⟨o,row_,is2⟩ := bound is1
  clear is1
  obtain ⟨c,named,is3⟩ := bound is2
  clear is2
  obtain ⟨cf,tried,is4⟩ := bound is3
  clear is3
  cases c with
  | Err e =>
    cases ok_inj tried
    obtain ⟨_,_,is4⟩ := bound is4
    cases ok_inj is4
  | Ok symbol =>
  cases ok_inj tried
  obtain ⟨t,found,is5⟩ := bound is4
  cases t with
  | Err e =>
    obtain ⟨o1,left_,is6⟩ := bound is5
    cases o1 with
    | none => cases ok_inj is6
    | some s => cases ok_inj is6; exact absurd left_ (without _ _)
  | Ok target =>
  have row : o = some symbol := by
    cases o with
    | some s => simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at named; rw [named]
    | none =>
      cases ok_inj named
  subst row
  refine ⟨symbol,target,⟨i,index,row_⟩,found,?_⟩
  have last : ∀ {x : Result (core.result.Result relocations.Step anyhow.Error)}, x = (do
      let r2 ← relocations.Decide.plan d target r.rtype
      core.result.Result.map P.Insts.CoreOpsFunctionFnOnceTuplePlanStep r2 relocations.Step.Apply.constructor) → x = ok (.Ok (.Apply plan)) →
      relocations.Decide.plan d target r.rtype = ok (.Ok plan) := by
    rintro _ rfl h
    obtain ⟨r2,did,h⟩ := bound h
    rw [did,mapped h]
  obtain ⟨b,_,is6⟩ := bound is5
  obtain ⟨_,is7⟩ | ⟨_,is7⟩ := tested is6
  · obtain ⟨b1,_,is8⟩ := bound is7
    obtain ⟨_,is9⟩ | ⟨_,is9⟩ := tested is8
    · obtain ⟨_,is10⟩ | ⟨_,is10⟩ := tested is9
      · obtain ⟨b2,_,is11⟩ := bound is10
        obtain ⟨_,is12⟩ | ⟨_,is12⟩ := tested is11
        · obtain ⟨_,is13⟩ | ⟨_,is13⟩ := tested is12
          · cases ok_inj is13
          · obtain ⟨_,_,is14⟩ := bound is13
            cases ok_inj is14
        · exact last rfl is12
      · exact last rfl is10
    · exact last rfl is9
  · exact last rfl is7

/-- `write` begins with the short form. -/
theorem quick_write {output : bald_parallel_write.SharedMut Std.U8} {inputs : relocations.RelocationInputs} {object : bald_coff.CoffObject} {machine : Std.U16}
    {site : relocations.FieldSite} {plan : relocations.Plan} {file : Slice Std.U8} {moves : FieldWrite.Moves} {k : Std.Usize} {out} (base : plan.unresolved_base = none)
    (at_ : k.val = site.reloc.virtual_address.val) (did : bald_pe_image_relocations.bald_pe_fast_reloc.apply_fast plan.fast file k site.rva moves = ok (true,out)) :
    relocations.write output inputs object machine file site plan moves = ok (.Ok (),out) := by
  have : k = UScalar.cast .Usize site.reloc.virtual_address := UScalar.eq_of_val_eq (by simp [at_])
  subst this
  unfold relocations.write
  simp only [lift,base,bind_ok,did,uncurry,ite_true]
  rfl

/-- What a section needs before its fields: the loader maps it, and the plans are made from the same inputs as the fields. -/
structure Loaded (f : relocations.Fields) : Prop where
  inputs : f.decide.inputs = f.inputs
  machine : f.decide.machine = f.machine
  mapped : f.decide.dwarf = false
  without : ∀ s p, relocations.Decide.without_target f.decide s ≠ ok (some (.Apply p))

def siteOf (f : relocations.Fields) (index : Std.Usize) (r : bald_coff_types.Reloc) (site : Std.U64) : relocations.FieldSite := ⟨f.job.input,index,r,site⟩

/-- Bald takes the symbol for a weak name that nothing defines. -/
def Falls (f : relocations.Fields) (r : bald_coff_types.Reloc) : Prop :=
  relocations.write.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once (f.inputs,f.object,f.job.input,r.symbol) () = ok true

/-- Before the field at `k` is the first byte of a call or a jump. -/
def Called (data : Slice Std.U8) (k : Nat) : Prop := 0 < k ∧ ∃ b, data.val[k-1]? = some b ∧ (b.val = 0xe8 ∨ b.val = 0xe9)

/-- **What one relocation owes.** Relocation `r`, the one with number `n` in its section, stands for `q`, and its symbol for `m`. -/
structure Ready (l : Link) (out : Output) (im : Image) (g at_ : Nat) (f : relocations.Fields) (data : Slice Std.U8) (n : Nat) (r : bald_coff_types.Reloc) (q : Fixup) (m : Meant) : Prop where
  /-- The symbol means something, so its fields are written from a plan. -/
  planned : ∃ plan, relocations.Decide.step f.decide r = ok (.Ok (.Apply plan))
  known : ∀ symbol target, Row f.decide r symbol → bald_pe_resolve_target.resolve_target f.decide.object symbol r.symbol f.decide.context f.decide.discarded_local = ok (.Ok target) →
    PlanRun.Known target
  /-- GNU ld has rules of its own for SECTION and SECREL to a number. -/
  plain : f.inputs.opts.gnu = true → PlanRun.inSection r.rtype → ∀ symbol target,
    Row f.decide r symbol → bald_pe_resolve_target.resolve_target f.decide.object symbol r.symbol f.decide.context f.decide.discarded_local = ok (.Ok target) → PlanRun.Housed target
  /-- No thunk is needed, and no error turns into a success. -/
  direct : ∀ (site : Std.U64) (target : PlanRun.Target) place out, site.val = at_+r.virtual_address.val →
    bald_pe_relocation_routing.maybe_write_range_thunk {f.output with borrow := ()} f.inputs.prepared place r.rtype site target = ok (.Ok out) → out = (target.rva,PlanRun.fixed target)
  never : ∀ index site file i target moves e out, PlanRun.Known target → relocations.refused f.inputs file i (siteOf f index r site) target moves e ≠ ok (.Ok (),out)
  /-- The numbers fit the claim's. -/
  fits : ∀ index site plan, index.val = n → site.val = at_+r.virtual_address.val → relocations.Decide.step f.decide r = ok (.Ok (.Apply plan)) →
    let i := FieldWrite.got f.inputs f.machine (siteOf f index r site) plan
    PeRelocApply.Laid i ∧ site.val < 2^32 ∧ PeFieldMeant.For l out im g at_ q m i
  /-- A call through a weak name that nothing defines never runs. `data` is the section before any field is written. -/
  absent : Falls f r → r.rtype.val = 4 → Called data q.offset → l.absent g q.target = true ∧ m = .number 0 ∧
    ∀ t old, Field.calls? out at_ ⟨q.offset,⟨.relative 4,.bytes 4 .signed⟩,t,q.addend,old,none,true⟩ = some 4

/-- The target is the address or the number that `m` says. `Right` of [ResolveMeant](ResolveMeant.lean) is the same for `resolve_target`. -/
def Stands (t : bald_pe_write_types.RelocTarget) (m : Meant) : Prop :=
  match t.kind with
  | .Image _ => m = .address t.rva.val ∨ m = .corrected t.rva.val
  | .Absolute => m = .number t.rva.val
  | .Unresolved => False

theorem stands_goal (t : bald_pe_write_types.RelocTarget) (m : Meant) :
    Stands t m → t.rva.val = (match m with | .address v | .corrected v => v | .number n => n) ∧ PlanRun.fixed t = (m matches .number _) := by
  intro h
  obtain ⟨rva,kind⟩ := t
  cases kind with
  | Image => obtain rfl | rfl := h <;> exact ⟨rfl,rfl⟩
  | Absolute => obtain rfl := h; exact ⟨rfl,rfl⟩
  | Unresolved => cases h

/-- **When a relocation is ready:** Bald's record of it is that of the claim, `resolve_target` returns what its symbol means, and the program is an ordinary one. -/
theorem ready_of {l : Link} {out : Output} {im : Image} {g at_ : Nat} {f : relocations.Fields} {data : Slice Std.U8} {n : Nat} {r : bald_coff_types.Reloc} {q : Fixup} {m : Meant}
    (loaded : Loaded f) (planned : ∃ plan, relocations.Decide.step f.decide r = ok (.Ok (.Apply plan)))
    (kind : r.rtype.val = q.kind) (offset : r.virtual_address.val = q.offset) (addend : q.addend = 0) 
    (plain : f.inputs.opts.gnu = true → PlanRun.inSection r.rtype → ∀ symbol target,
      Row f.decide r symbol → bald_pe_resolve_target.resolve_target f.decide.object symbol r.symbol f.decide.context f.decide.discarded_local = ok (.Ok target) → PlanRun.Housed target)
    (stands : ∀ symbol target, Row f.decide r symbol → bald_pe_resolve_target.resolve_target f.decide.object symbol r.symbol f.decide.context f.decide.discarded_local = ok (.Ok target) →
      Stands target m ∧ target.rva.val < 2^32)
    (machine : (if f.machine.val = 0xaa64 then .arm64 else if f.machine.val = 0x14c then .i386 else .x64) = l.options.machine)
    (base : f.inputs.opts.image_base.val = out.view.base) (aligned : out.view.base % 4096 = 0) (low : out.view.base ≤ 2^61) (inside : at_+q.offset < 2^32)
    -- What `target_section` gives. Only some types use it.
    (sections : ∀ symbol target o k, Row f.decide r symbol →
      bald_pe_resolve_target.resolve_target f.decide.object symbol r.symbol f.decide.context f.decide.discarded_local = ok (.Ok target) → Stands target m →
      bald_pe_relocation_routing.target_section target f.inputs.prepared f.machine r.rtype = ok (.Ok (o,k)) →
      ∀ rule, l.rule? q = .ok (some rule) → sectional rule = true → ∀ u c, l.target out im g q = .ok (u,c) →
        (if PlanRun.fixed target then none else o.map fun v => (target.rva.val : Int)-v.val) = u.origin ∧ k.map (·.val) = u.number)
    -- ARM64 has thunks for branches that are too far.
    (direct : f.inputs.prepared.arm64 = false ∧ f.inputs.prepared.arm64ec = false)
    -- MinGW's startup code corrects narrow fields that name a DLL's data. No other error turns into a success.
    (narrow : f.inputs.opts.gnu = true ∨ ∀ file i at_ moves out, bald_pe_pseudo_reloc.Table.apply_narrow_address f.inputs.pseudo_relocs file i at_ moves ≠ ok (.Ok true,out))
    (absent : Falls f r → r.rtype.val = 4 → Called data q.offset → l.absent g q.target = true ∧ m = .number 0 ∧
      ∀ t old, Field.calls? out at_ ⟨q.offset,⟨.relative 4,.bytes 4 .signed⟩,t,q.addend,old,none,true⟩ = some 4) :
    Ready l out im g at_ f data n r q m where
  planned := planned
  known := fun symbol target row found => by
    obtain ⟨stands,_⟩ := stands symbol target row found
    intro no
    simp only [Stands,no] at stands
  plain := plain
  direct := fun _ _ _ _ _ run => FieldRouted.unrouted direct.1 direct.2 run
  never := fun _ _ _ i _ _ _ _ known => FieldRefused.refused_no known (narrow.imp_right fun h file at_ moves out => h file i at_ moves out)
  absent := absent
  fits := fun index site plan _ here is => by
    obtain ⟨symbol,target,row,found,made⟩ := step_plans loaded.without is
    obtain ⟨stands,small⟩ := stands symbol target row found
    have known : PlanRun.Known target := by intro no; simp only [Stands,no] at stands
    obtain ⟨_,_,_,_,home,_⟩ := PlanRun.plan_run loaded.mapped known made
    have plain := fun gnu kind => plain gnu kind _ _ row found
    rw [← loaded.inputs] at plain
    obtain ⟨rfl,routed⟩ := PlanRun.kept (PlanRun.plan_run loaded.mapped known made) plain
    rw [ite_eq_right (by simp [routed]),loaded.inputs,loaded.machine] at home
    have agree := sections _ _ _ _ row found stands home
    have field : (UScalar.cast .Usize r.virtual_address : Std.Usize).val = q.offset := by simp [offset]
    have near : site.val < 2^32 := by omega
    refine ⟨⟨by show f.inputs.opts.image_base.val % 4096 = 0; rw [base]; exact aligned,by show f.inputs.opts.image_base.val+site.val < _; omega,fun _ => by show plan.target.rva.val < _; omega,
      fun v is => by have := FieldRouted.offset_small home v is; omega⟩,near,?_⟩
    exact {
      base
      site := by show site.val = _; omega
      field
      kind
      machine
      addend
      goal := (stands_goal _ _ stands).1
      fixed := by have fixed := (stands_goal _ _ stands).2; cases m <;> exact fixed
      small := by show plan.target.rva.val < _; omega
      home := fun rule is counts u c there => by
        obtain ⟨origin,number⟩ := agree rule is counts u c there
        exact ⟨origin,number⟩ }

/-- What a relocation adds to the list of base relocations. -/
def needs (l : Link) (at_ : Nat) (q : Fixup) (m : Meant) : List (Nat × Nat) :=
  match l.rule? q with
  | .ok (some own) => match m.rebase own with | .ok (some k) => [(at_+q.offset,k)] | _ => []
  | _ => []

private theorem rebase_small {own : Reloc.Rule} {m : Meant} {k : Nat} (h : m.rebase own = .ok (some k)) : k < 2^16 := by
  unfold Meant.rebase at h
  generalize ({rva := 0,absolute := m matches .number _} : Target) = t at h
  unfold Rule.rebase at h
  repeat' split at h
  all_goals first | (injection h with h; injection h with h; omega) | cases h

theorem field_one {l : Link} {out : Output} {im : Image} {g at_ : Nat} {f : relocations.Fields} (loaded : Loaded f) (dialect : FieldWrite.dialect f.inputs = l.dialect)
    {data : Slice Std.U8} {n : Nat} {r : bald_coff_types.Reloc} {q : Fixup} {m : Meant} (ready : Ready l out im g at_ f data n r q m) {index : Std.Usize} (count : index.val = n) {site : Std.U64}
    (here : site.val = at_+r.virtual_address.val) {file file' : Slice Std.U8} {moves moves' : FieldWrite.Moves} (space : moves.val.length < Std.Usize.max)
    (room : ∀ own, l.rule? q = .ok (some own) → q.offset+own.field.width ≤ file.val.length)
    (kept : r.virtual_address.val = q.offset → Falls f r → r.rtype.val = 4 → file.val[q.offset-1]? = data.val[q.offset-1]?) (did : Did f n r site (file,moves) (file',moves')) :
    (∀ P : Fixup → Nat → Nat → Prop, (∀ old v, Computed l out im g at_ q m old v → P q old v) → ∀ qs d, CoreLink.Patch.Filled l.span P qs (bytes file'.val) d →
      CoreLink.Patch.Filled l.span P (q :: qs) (bytes file.val) d) ∧
    moves'.val.map (fun e => (e.1.val,e.2.val)) = moves.val.map (fun e => (e.1.val,e.2.val)) ++ needs l at_ q m ∧ file'.val.length = file.val.length ∧
    ∀ k, (∀ p n, l.span q = some (p,n) → k < p ∨ p+n ≤ k) → file'.val[k]? = file.val[k]? := by
  obtain ⟨plan,is⟩ := ready.planned
  obtain ⟨symbol,target,row,found,planned⟩ := step_plans loaded.without is
  have known := ready.known _ _ row found
  obtain ⟨laid,near,for_⟩ := ready.fits index site plan count here is
  have decided := PlanRun.plan_run loaded.mapped known planned
  have base := let ⟨_,_,base,_,_,_⟩ := decided; base
  have run : relocations.write {f.output with borrow := ()} f.inputs f.object f.machine file (siteOf f index r site) plan moves = ok (.Ok (),file',moves') := by
    cases did with
    | skip other => cases ok_inj (is.symm.trans other)
    | discarded other => cases ok_inj (is.symm.trans other)
    | quick other at_ did =>
      cases ok_inj (is.symm.trans other)
      exact quick_write base at_ did
    | field other count' did =>
      cases ok_inj (is.symm.trans other)
      cases UScalar.eq_of_val_eq (count.trans count'.symm)
      exact did
  obtain ⟨inputs,machine,mapped,without⟩ := loaded
  have direct := ready.direct
  have never := ready.never index site
  have absent := ready.absent
  have plain := fun gnu kind => ready.plain gnu kind _ _ row found
  clear ready
  rw [← inputs] at run never dialect direct plain
  rw [← machine] at run
  rw [← inputs,← machine] at laid for_
  have entry_ : entry (FieldWrite.dialect f.decide.inputs) (PeRelocApply.machine (FieldWrite.got f.decide.inputs f.decide.machine (siteOf f index r site) plan)) r.rtype.val =
      entry l.dialect l.options.machine q.kind := by
    rw [dialect,for_.machine,← for_.kind]; rfl
  have ruled : ∀ own, entry l.dialect l.options.machine q.kind = .rule own → l.rule? q = .ok (some own) := by
    intro own h; simp only [Link.rule?,h]
  have spans : ∀ own, l.rule? q = .ok (some own) → l.span q = some (q.offset,own.field.width) := by
    intro own h; simp [Link.span,Link.width,h,Except.toOption]
  have offset : r.virtual_address.val = q.offset := by
    rw [← for_.field]; show _ = (UScalar.cast .Usize r.virtual_address : Std.Usize).val; simp
  have same_site : at_+q.offset = site.val := by have := for_.site; exact this.symm
  obtain ⟨_,fills⟩ := FieldWrite.field_fills (site := siteOf f index r site) mapped known plain planned (fun place out h => direct site target place out here h)
    (fun file i b e out => never file i target b e out known) laid near space (fun u h => by have := room u (ruled u (entry_.symm.trans h)); rw [← offset] at this; exact this) run
  have list : ∀ {own used : Reloc.Rule}, l.rule? q = .ok (some own) → m.rebase used = m.rebase own →
      Fills (.rule used) (FieldWrite.got f.decide.inputs f.decide.machine (siteOf f index r site) plan) file file' moves moves' →
      moves'.val.map (fun e => (e.1.val,e.2.val)) = moves.val.map (fun e => (e.1.val,e.2.val)) ++ needs l at_ q m := by
    intro own used rule rebase fills
    rw [PeFieldMeant.moves for_ fills,rebase]
    simp only [needs,rule,same_site]
    rcases e : m.rebase own with _ | (_ | k)
    · simp
    · simp
    · have small := rebase_small e
      simp only [List.map_append,List.map_cons,List.map_nil]
      rw [show (⟨BitVec.ofNat 16 k⟩ : Std.U16).val = k from Nat.mod_eq_of_lt small]
      rfl
  have length_ : ∀ {used : Reloc.Rule}, Fills (.rule used) (FieldWrite.got f.decide.inputs f.decide.machine (siteOf f index r site) plan) file file' moves moves' →
      file'.val.length = file.val.length := by
    rintro used ⟨_,⟨v,_,stored⟩,_⟩
    exact stored.1
  have rest_ : ∀ {own used : Reloc.Rule}, l.rule? q = .ok (some own) → used.field.width = own.field.width →
      Fills (.rule used) (FieldWrite.got f.decide.inputs f.decide.machine (siteOf f index r site) plan) file file' moves moves' →
      ∀ k, (∀ p n, l.span q = some (p,n) → k < p ∨ p+n ≤ k) → file'.val[k]? = file.val[k]? := by
    rintro own used rule width ⟨_,⟨v,_,stored⟩,_⟩ k far
    have far := far _ _ (spans own rule)
    rw [for_.field,width] at stored
    exact stored.others k far
  rcases fills with fills | ⟨null,falls,fills⟩
  · rw [show (siteOf f index r site).reloc.rtype = r.rtype from rfl,entry_] at fills
    cases e : entry l.dialect l.options.machine q.kind with
    | none =>
      rw [e] at fills
      obtain ⟨rfl,rfl⟩ := fills
      have rule : l.rule? q = .ok none := by simp only [Link.rule?,e]
      refine ⟨fun P _ qs d rest => .skip (by simp [Link.span,Link.width,rule,Except.toOption]) rest,by simp [needs,rule],rfl,fun _ _ => rfl⟩
    | refused s => rw [e] at fills; cases fills
    | rule own =>
      rw [e] at fills
      have rule := ruled own e
      obtain ⟨v,put,is_⟩ := PeFieldMeant.computed for_ rule (.inl rfl) fills
      exact ⟨fun P right qs d rest => .field (spans own rule) put (right _ _ is_) rest,list rule rfl fills,length_ fills,rest_ rule rfl fills⟩
  · rw [inputs] at falls
    obtain ⟨_,_,amd,four,positive,b,byte,code⟩ := null_is null
    rw [for_.field] at positive byte
    obtain ⟨gone,rfl,calls⟩ := absent falls four ⟨positive,b,by rw [← kept offset falls four]; exact byte,code⟩
    have rule : l.rule? q = .ok (some ⟨.relative 4,.bytes 4 .signed⟩) := by
      refine ruled _ ?_
      rw [← for_.machine,← for_.kind,PeRelocApply.machine,ite_eq_right (by omega),ite_eq_right (by omega),four]
      rfl
    obtain ⟨v,put,is_⟩ := PeFieldMeant.computed for_ rule (.inr ⟨gone,rfl,rfl,rfl,fun old => calls _ old⟩) fills
    exact ⟨fun P right qs d rest => .field (spans _ rule) put (right _ _ is_) rest,list (used := ⟨.relative 4,.bytes 4 .wrap⟩) rule rfl fills,length_ fills,rest_ (used := ⟨.relative 4,.bytes 4 .wrap⟩) rule rfl fills⟩

/-- **A whole section.** Each relocation stands for a fixup of the part and leads to what `mean` says. Then the part is filled as `Wrote` asks
([PeLinkContents](../PeLinkContents.lean)), and the list of base relocations grows by exactly what the fields need. -/
theorem section_filled {R : Type} {it : core.iter.traits.iterator.Iterator R bald_coff_types.Reloc} (counts : ∀ i, it.enumerate i = ok ⟨i,0#usize⟩)
    {l : Link} {out : Output} {im : Image} {g : Nat} {f : relocations.Fields} (loaded : Loaded f) (dialect : FieldWrite.dialect f.inputs = l.dialect)
    {i : R} {rs : List bald_coff_types.Reloc} (reads : IteratorStream.Reads it.next i rs) {qs : List Fixup} (as_many : rs.length = qs.length) {rva : Std.U64} {mean : Fixup → Meant} {file file' : Slice Std.U8}
    (ready : ∀ n r q, rs[n]? = some r → qs[n]? = some q → Ready l out im g rva.val f file n r q (mean q))
    -- No other field reaches the first byte of such a call.
    (apart : ∀ r ∈ rs, ∀ q ∈ qs, ∀ q' ∈ qs, r.virtual_address.val = q.offset → Falls f r → r.rtype.val = 4 → ∀ p n, l.span q' = some (p,n) → q.offset-1 < p ∨ p+n ≤ q.offset-1)
    {s s' : relocations.State} (good : FieldSteps.Good f.decide f.generation s) {moves moves' : FieldWrite.Moves}
    (room : ∀ q ∈ qs, ∀ own, l.rule? q = .ok (some own) → q.offset+own.field.width ≤ file.val.length) (space : moves.val.length+rs.length ≤ Std.Usize.max)
    (run : relocations.section_fields it f s file i rva moves = ok (.Ok (),s',file',moves')) :
    CoreLink.Patch.Filled l.span (fun q old v => Computed l out im g rva.val q (mean q) old v) qs (bytes file.val) (bytes file'.val) ∧
    moves'.val.map (fun e => (e.1.val,e.2.val)) = moves.val.map (fun e => (e.1.val,e.2.val)) ++ qs.flatMap fun q => needs l rva.val q (mean q) := by
  have each := FieldSteps.section_did counts reads good run
  clear run good reads
  have all : ∀ {n : Nat} {rs : List bald_coff_types.Reloc} {a b : FieldLoop.State}, FieldLoop.Each (Did f) rva n rs a b → ∀ {qs : List Fixup}, rs.length = qs.length →
      (∀ k r q, rs[k]? = some r → qs[k]? = some q → Ready l out im g rva.val f file (n+k) r q (mean q)) → n+rs.length ≤ Std.Usize.max →
      (∀ r ∈ rs, ∀ q ∈ qs, r.virtual_address.val = q.offset → Falls f r → r.rtype.val = 4 →
        a.1.val[q.offset-1]? = file.val[q.offset-1]? ∧ ∀ q' ∈ qs, ∀ p n, l.span q' = some (p,n) → q.offset-1 < p ∨ p+n ≤ q.offset-1) →
      (∀ q ∈ qs, ∀ own, l.rule? q = .ok (some own) → q.offset+own.field.width ≤ a.1.val.length) → a.2.val.length+rs.length ≤ Std.Usize.max →
      CoreLink.Patch.Filled l.span (fun q old v => Computed l out im g rva.val q (mean q) old v) qs (bytes a.1.val) (bytes b.1.val) ∧
      b.2.val.map (fun e => (e.1.val,e.2.val)) = a.2.val.map (fun e => (e.1.val,e.2.val)) ++ qs.flatMap fun q => needs l rva.val q (mean q) := by
    intro n rs a b each
    induction each with
    | nil =>
      intro qs len _ _ _ _ _
      cases qs with
      | nil => exact ⟨.done,by simp⟩
      | cons => cases len
    | @cons n r rs site a b c at_ first rest ih =>
      intro qs len ready few apart room space
      cases qs with
      | nil => cases len
      | cons q qs =>
      obtain ⟨file0,moves⟩ := a
      obtain ⟨file1,moves1⟩ := b
      simp only [List.length_cons] at len few space
      obtain ⟨index,count⟩ : ∃ index : Std.Usize, index.val = n := ⟨Usize.ofNatCore n (by scalar_tac),by simp⟩
      obtain ⟨fill,list,size,others⟩ := field_one loaded dialect (ready 0 r q rfl rfl) count at_ (by omega) (room q (by simp)) (fun at_ falls kind => (apart r (by simp) q (by simp) at_ falls kind).1) first
      have grown : moves1.val.length ≤ moves.val.length+1 := by
        have := congrArg List.length list
        have one : (needs l rva.val q (mean q)).length ≤ 1 := by unfold needs; repeat' split <;> simp
        simp only [List.length_map,List.length_append] at this
        omega
      obtain ⟨filled,more⟩ := ih (qs := qs) (by omega) (fun k r' q' a b => by have := ready (k+1) r' q' a b; rwa [show n+(k+1) = n+1+k by omega] at this) (by omega)
        (fun r' hr q' hq at_ falls kind => by
          obtain ⟨same,far⟩ := apart r' (by simp [hr]) q' (by simp [hq]) at_ falls kind
          exact ⟨(others _ (far q (by simp))).trans same,fun q'' h => far q'' (by simp [h])⟩)
        (fun q' mem own rule => by have := room q' (by simp [mem]) own rule; simp only [size] at this ⊢; exact this) (by show moves1.val.length+rs.length ≤ _; omega)
      refine ⟨fill _ (fun _ _ h => h) qs _ filled,?_⟩
      rw [more,list]
      simp
  exact all each as_many (fun k r q a b => by simpa using ready k r q a b) (by omega) (fun r hr q hq at_ falls kind => ⟨rfl,fun q' h => apart r hr q hq q' h at_ falls kind⟩) room space

/-- What `Wrote` asks of the writer. -/
theorem section_wrote {l : Link} {out : Output} {im : Image} {x : Selected} {a : Assigned} {g at_ : Nat} {qs : List Fixup} {mean : Fixup → Meant} {b d : ByteArray}
    (leads : ∀ q ∈ qs, l.lists g q = true ∨ x.Leads a l g q (mean q))
    (filled : CoreLink.Patch.Filled l.span (fun q old v => Computed l out im g at_ q (mean q) old v) qs b d) :
    CoreLink.Patch.Filled l.span (fun q old v => l.lists g q = true ∨ ∃ m, x.Leads a l g q m ∧ Computed l out im g at_ q m old v) qs b d :=
  filled.weaken fun q mem _ _ h => (leads q mem).imp_right fun leads => ⟨_,leads,h⟩

#print axioms step_plans
#print axioms ready_of
#print axioms section_filled
#print axioms section_wrote
end FieldSection
