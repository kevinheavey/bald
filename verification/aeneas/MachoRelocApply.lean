import MachoRelocPairs
import MachoRelocAsks

/-! **`apply_relocs`**: the relocations of one section, given what Bald's tables have for each of them. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.Reloc (Context Site)
open MachoLink.InPlace (Want Apart Done)
namespace MachoRelocApply
open MachoRelocTable hiding Info
open MachoRelocBytes MachoRelocNames MachoRelocEach MachoRelocSection MachoRelocKinds MachoRelocSites MachoRelocAsks
open MachoTargets (Info Object at_vec at_slice)
set_option linter.unusedSimpArgs false
open MachoRelocLookups (Names)

/-- What Bald's tables have for one relocation, and what the claim wants of its field. It is an `Item` without what the link itself answers. -/
inductive Ready (arm : Bool) (C : RelocContext) (o : bald_macho_ids.ObjectId) (k : bald_macho_ids.InputSectionId) (routes : Bool) (place : section.Place)
    (data : Slice Std.U8) (x : PairedRelocation) : Want → Prop
  | arm {via : Int → Int} {a : Std.I64} {f : Fixup} {n : Option bald_macho_ids.SymbolId} {found : Found} {c : Context} {s : Site} {pcrel : Bool}
      {target : MachoLink.Target} {find' : bald_macho_reloc_field.Names bald_macho_reloc.Site anyhow.Error} (is : arm = true) (arch : c.arch ≠ .x64) (alone : x.pairing = .Single)
      (added : bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend x = ok a) (named : symbol x.reloc = ok n) (finds : seek C o x.reloc n = ok found)
      (placed : section.Place.fixup place x.reloc a = ok f) (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true)
      (room : f.at.val + f.width.val ≤ data.val.length)
      (asked : ∀ now v, arm64.apply Names (Sites arm) now f ⟨C,o,x.reloc,⟨n,found⟩⟩ x.index v =
        arm64.apply find' (Sites arm) now f ⟨C,o,x.reloc,⟨n,found⟩⟩ x.index v)
      (known : Arm find' ⟨C,o,x.reloc,⟨n,found⟩⟩ c s f pcrel data target) (sends : f.kind.val = 2 → Sends C o k routes x.index f.place via) :
      Ready arm C o k routes place data x (Wanted via c s (fixup f pcrel target))
  | x64 {f : Fixup} {n : Option bald_macho_ids.SymbolId} {found : Found} {c : Context} {s : Site} {pcrel : Bool}
      {target : MachoLink.Target} {find' : bald_macho_reloc_field.Names bald_macho_reloc.Site anyhow.Error} (is : arm = false) (arch : c.arch = .x64) (alone : x.pairing = .Single)
      (named : symbol x.reloc = ok n) (finds : seek C o x.reloc n = ok found)
      (placed : section.Place.fixup place x.reloc 0#i64 = ok f) (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true)
      (room : f.at.val + f.width.val ≤ data.val.length)
      (asked : ∀ now, Fresh c (fixup f pcrel target) now data →
        x86_64.apply Names now f ⟨C,o,x.reloc,⟨n,found⟩⟩ = x86_64.apply find' now f ⟨C,o,x.reloc,⟨n,found⟩⟩)
      (known : X64 find' ⟨C,o,x.reloc,⟨n,found⟩⟩ c s f pcrel data target) :
      Ready arm C o k routes place data x (Wanted id c s (fixup f pcrel target))
  /-- A difference to a symbol. -/
  | apart {a : Std.I64} {m : Info} {n : Option bald_macho_ids.SymbolId} {found : Found} {c : Context} {s : Site} {i : Nat} {from_ : MachoLink.Target}
      {ends : difference.Ends} {p w : Std.Usize} (paired : x.pairing = .Subtrahend (some m))
      (added : (if arm then bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend x else ok 0#i64) = ok a) (at_ : lift (IScalar.hcast .Usize x.reloc.r_address) = ok p)
      (wide : bald_macho_types.RelocationInfo.field_width x.reloc = ok w) (named : symbol m = ok n) (finds : seek C o m n = ok found)
      (known_ : (Link arm).ends ⟨C,o,k⟩ x.reloc m = ok (.Ok ends))
      (legal : MachoLink.Reloc.legal c.arch (MachoRelocDifference.pair p.val w.val from_ (.symbol i) a.val) = true)
      (room : p.val + w.val ≤ data.val.length) (from_is : MachoRelocDifference.Subtrahend c from_ ends.from ends.from_input)
      (to_is : MachoRelocDifference.Minuend Names ⟨C,o,m,⟨n,found⟩⟩ (Link arm) ⟨C,o,k⟩ x.reloc m c i ends.to)
      (near : ∀ h : Std.I64, h.val = MachoRelocDifference.held data p.val w.val →
        -2 ^ 63 ≤ MachoRelocDifference.sum h a ends ∧ MachoRelocDifference.sum h a ends < 2 ^ 63) :
      Ready arm C o k routes place data x (Wanted id c s (MachoRelocDifference.pair p.val w.val from_ (.symbol i) a.val))
  /-- A difference to a place in a section. -/
  | within {a : Std.I64} {m : Info} {n : Option bald_macho_ids.SymbolId} {found : Found} {c : Context} {s : Site} {i : Nat} {base : Std.U64}
      {from_ : MachoLink.Target} {ends : difference.Ends} {p w : Std.Usize} (paired : x.pairing = .Subtrahend (some m))
      (added : (if arm then bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend x else ok 0#i64) = ok a) (at_ : lift (IScalar.hcast .Usize x.reloc.r_address) = ok p)
      (wide : bald_macho_types.RelocationInfo.field_width x.reloc = ok w) (named : symbol m = ok n) (finds : seek C o m n = ok found)
      (known_ : (Link arm).ends ⟨C,o,k⟩ x.reloc m = ok (.Ok ends))
      (legal : MachoLink.Reloc.legal c.arch (MachoRelocDifference.pair p.val w.val from_ (.section_ i) a.val) = true)
      (room : p.val + w.val ≤ data.val.length) (from_is : MachoRelocDifference.Subtrahend c from_ ends.from ends.from_input)
      (to_is : Section Names ⟨C,o,m,⟨n,found⟩⟩ c i base)
      (run : bald_macho_reloc_field.Names.address Names ⟨C,o,m,⟨n,found⟩⟩ = ok (.Ok ends.to)) :
      Ready arm C o k routes place data x (Wanted id c s (MachoRelocDifference.pair p.val w.val from_ (.section_ i) a.val))

variable {arm : Bool} {C : RelocContext} {o : bald_macho_ids.ObjectId} {k : bald_macho_ids.InputSectionId} {x : Object} {s : MachoTargets.Sect}

/-- The second half of a pair is looked up on its own. -/
theorem second_is {m : Info} {n : Option bald_macho_ids.SymbolId} {found : Found} (named : symbol m = ok n) (finds : seek C o m n = ok found) :
    (Link arm).second ⟨C,o,k⟩ m = ok ⟨C,o,m,⟨n,found⟩⟩ := by
  change SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.second _ m = _
  simp only [SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.second,(new_is right_none named finds).1,bind_ok,uncurry]

theorem Ready.item {routes : Bool} {place : section.Place} {data : Slice Std.U8} {y : PairedRelocation} {w : Want} (object : C.objects.val[o.val]? = some x)
    (sect : x.sections.val[k.val]? = some s) (quiet : Quiet arm x y.reloc) (h : Ready arm C o k routes place data y w) :
    Item arm Names (Link arm) ⟨C,o,k⟩ (Sites arm) place (Kept arm C o k routes) (C.overflows = true) data y w := by
  cases h with
  | arm is arch alone added named finds placed legal room asked known sends =>
    exact .arm is arch alone added placed (check_is object sect _) (fun v kept => site_is kept named finds) (refuse_is object quiet _) legal room asked known
      fun call => route_is (sends call)
  | x64 is arch alone named finds placed legal room asked known =>
    exact .x64 is arch alone placed (check_is object sect _) (fun v kept => site_is kept named finds) (refuse_is object quiet _) legal room asked known
  | apart paired added at_ wide named finds known_ legal room from_is to_is near =>
    exact .apart paired added at_ wide (second_is named finds) (refuse_is object quiet _) known_ legal room from_is to_is near
  | within paired added at_ wide named finds known_ legal room from_is to_is run =>
    exact .within paired added at_ wide (second_is named finds) (refuse_is object quiet _) known_ legal room from_is to_is run

/-! ### From the tables

`known` is about the relocation alone: which instruction or pointer it is for, and that the claim's numbers are in range. -/

variable {routes : Bool} {place : section.Place} {data : Slice Std.U8} {z : PairedRelocation} {c : Context} {st : Site} {a : Std.I64} {f : Fixup} {pcrel : Bool}

/-- An instruction or a pointer on arm64 that names symbol `i`. -/
theorem arm_symbol (tidy : MachoRelocLookups.Tidy C) {i : Std.U32} {y : MachoTargets.Entry} {called : bald_macho_names.NameId}
    (row : MachoKnown.Row (MachoRelocLookups.targets C) o x i y) (goes_by : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok called)
    (ext : MachoTargets.external z.reloc) (is : MachoTargets.number z.reloc = i.val) {j : Nat} {d : MachoLink.Reloc.Resolved}
    {reach : MachoLink.Reloc.Reach} {addend : Int} (answers : MachoRelocLookups.Answers C o i y called z.reloc c j d reach addend) {via : Int → Int}
    (arch : c.arch ≠ .x64) (alone : z.pairing = .Single) (added : bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend z = ok a) (placed : section.Place.fixup place z.reloc a = ok f)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.symbol j)) = true) (room : f.at.val+f.width.val ≤ data.val.length)
    (known : ∀ names, Symbol Names names c j d reach addend → Arm Names names c st f pcrel data (.symbol j))
    (sends : f.kind.val = 2 → Sends C o k routes z.index f.place via) :
    Ready true C o k routes place data z (Wanted via c st (fixup f pcrel (.symbol j))) := by
  obtain ⟨found,named,finds,sym⟩ := MachoRelocLookups.symbol_law tidy row goes_by ext is answers
  exact .arm rfl arch alone added named finds placed legal room (fun _ _ => rfl) (known _ sym) sends

/-- A pointer on arm64 that names a section. -/
theorem arm_section (tidy : MachoRelocLookups.Tidy C) {q : bald_macho_ids.InputSectionId} {dest : MachoTargets.Sect} {j b : Nat}
    (put : MachoRelocLookups.Placed C o x q dest c j b) (ext : ¬MachoTargets.external z.reloc) (is : MachoTargets.number z.reloc = q.val+1) {via : Int → Int}
    (arch : c.arch ≠ .x64) (alone : z.pairing = .Single) (added : bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend z = ok a) (placed : section.Place.fixup place z.reloc a = ok f)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.section_ j)) = true) (room : f.at.val+f.width.val ≤ data.val.length)
    (known : ∀ names, Section Names names c j dest.addr → Arm Names names c st f pcrel data (.section_ j))
    (sends : f.kind.val = 2 → Sends C o k routes z.index f.place via) :
    Ready true C o k routes place data z (Wanted via c st (fixup f pcrel (.section_ j))) := by
  obtain ⟨found,named,finds,sec⟩ := MachoRelocLookups.section_law tidy put ext is
  exact .arm rfl arch alone added named finds placed legal room (fun _ _ => rfl) (known _ sec) sends

/-- The same on x86-64. -/
theorem x64_symbol (tidy : MachoRelocLookups.Tidy C) {i : Std.U32} {y : MachoTargets.Entry} {called : bald_macho_names.NameId}
    (row : MachoKnown.Row (MachoRelocLookups.targets C) o x i y) (goes_by : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok called)
    (ext : MachoTargets.external z.reloc) (is : MachoTargets.number z.reloc = i.val) {j : Nat} {d : MachoLink.Reloc.Resolved}
    {reach : MachoLink.Reloc.Reach} {addend : Int} (answers : MachoRelocLookups.Answers C o i y called z.reloc c j d reach addend)
    (arch : c.arch = .x64) (alone : z.pairing = .Single) (placed : section.Place.fixup place z.reloc 0#i64 = ok f)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.symbol j)) = true) (room : f.at.val+f.width.val ≤ data.val.length)
    (known : ∀ names, Symbol Names names c j d reach addend → X64 Names names c st f pcrel data (.symbol j)) :
    Ready false C o k routes place data z (Wanted id c st (fixup f pcrel (.symbol j))) := by
  obtain ⟨found,named,finds,sym⟩ := MachoRelocLookups.symbol_law tidy row goes_by ext is answers
  exact .x64 rfl arch alone named finds placed legal room (fun _ _ => rfl) (known _ sym)

theorem x64_section (tidy : MachoRelocLookups.Tidy C) {q : bald_macho_ids.InputSectionId} {dest : MachoTargets.Sect} {j b : Nat}
    (put : MachoRelocLookups.Placed C o x q dest c j b) (ext : ¬MachoTargets.external z.reloc) (is : MachoTargets.number z.reloc = q.val+1)
    (arch : c.arch = .x64) (alone : z.pairing = .Single) (placed : section.Place.fixup place z.reloc 0#i64 = ok f)
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel (.section_ j)) = true) (room : f.at.val+f.width.val ≤ data.val.length)
    (known : ∀ names, Section Names names c j dest.addr → X64 Names names c st f pcrel data (.section_ j)) :
    Ready false C o k routes place data z (Wanted id c st (fixup f pcrel (.section_ j))) := by
  obtain ⟨found,named,finds,sec⟩ := MachoRelocLookups.section_law tidy put ext is
  exact .x64 rfl arch alone named finds placed legal room (fun _ _ => rfl) (known _ sec)

/-- **The relocations of a section of Bald's.** `fs` are the fixups that the claim reads in its table, and `wants` what it wants of their fields. If
Bald ends without an error, and will not report one that was noted, the fields hold that. -/
theorem apply_is {arch : MachoLink.Arch} {routes : Bool} {n : MachoLink.Reloc.Numbering} {size : Nat} {fs : List MachoLink.Fixup} {wants : List Want}
    {pl : bald_macho_core.Placement} {out : bald_macho_core.OutSec} {data : Slice Std.U8} {base : Std.U64}
    (object : C.objects.val[o.val]? = some x) (cpu : x.cputype = MachoRelocPairs.cputype arch)
    (sect : x.sections.val[k.val]? = some s) (goes : C.out_secs.val[pl.out_sec.val]? = some out) (sum : base.val = out.addr.val+pl.offset.val)
    (reads : MachoLink.Reloc.fold arch n size .nothing (s.relocs.val.map MachoRelocPairs.row) = .ok fs)
    (ready : List.Forall₂ (fun f w => ∀ y, MachoRelocPairs.Says n (alloc.vec.Vec.deref s.relocs) y f →
      Quiet arm x y.reloc ∧ Ready arm C o k routes ⟨base,s.addr⟩ data y w) fs wants) (apart : wants.Pairwise Apart) :
    Unreached (C.overflows = true) (apply_relocs arm data routes C o k pl) ∨
    ∃ r after, apply_relocs arm data routes C o k pl = ok (r,after) ∧
      (r = .Ok () → ¬C.overflows = true → Done (bytes data.val) wants (bytes after.val)) := by
  have same : (alloc.vec.Vec.deref s.relocs).val = s.relocs.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨it,items,made,yields,told⟩ := MachoRelocPairs.pairs_exact (alloc.vec.Vec.deref s.relocs) arch n size fs (by rw [same]; exact reads)
  have each : List.Forall₂ (Item arm Names (Link arm) ⟨C,o,k⟩ (Sites arm) ⟨base,s.addr⟩ (Kept arm C o k routes) (C.overflows = true) data)
      (items.filter fun x => !second x) wants := by
    have flip : ∀ {ys : List PairedRelocation} {fs : List MachoLink.Fixup} {wants : List Want},
        List.Forall₂ (MachoRelocPairs.Says n (alloc.vec.Vec.deref s.relocs)) ys fs →
        List.Forall₂ (fun f w => ∀ y, MachoRelocPairs.Says n (alloc.vec.Vec.deref s.relocs) y f →
          Quiet arm x y.reloc ∧ Ready arm C o k routes ⟨base,s.addr⟩ data y w) fs wants →
        List.Forall₂ (Item arm Names (Link arm) ⟨C,o,k⟩ (Sites arm) ⟨base,s.addr⟩ (Kept arm C o k routes) (C.overflows = true) data) ys wants := by
      intro ys fs wants told ready
      induction told generalizing wants with
      | nil => cases ready; exact .nil
      | cons one _ ih =>
        cases ready with
        | cons here rest => exact .cons ((here _ one).2.item object sect (here _ one).1) (ih rest)
    exact flip told ready
  obtain ⟨u,add,add',vu⟩ := Straight.plus64 out.addr pl.offset (by rw [← sum]; scalar_tac)
  have : u = base := UScalar.eq_of_val_eq (vu.trans sum.symm)
  subst this
  have start : Kept arm C o k routes ⟨⟨C,o,k⟩,Last.NONE,routes⟩ := ⟨rfl,rfl,right_none⟩
  have goal : apply_relocs arm data routes C o k pl = (do
      let (r,out1,_) ← section.apply arm Names (Link arm) (Sites arm)
        bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation data ⟨C,o,k⟩ ⟨⟨C,o,k⟩,Last.NONE,routes⟩ it ⟨u,s.addr⟩
      ok (r,out1)) := by
    rw [← MachoTargets.wide] at object sect goes
    unfold apply_relocs
    simp only [bald_macho_ids.ObjectId.index,bald_macho_ids.InputSectionId.index,bald_macho_ids.OutputSectionId.index,bind_ok,at_slice object,at_vec sect,
      at_slice goes,add,add',lift,cpu,made]
  rw [goal]
  rcases table_is (it := bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation) yields each apart start with ⟨no,failed⟩ | ⟨r,after,v,run,_,done⟩
  · exact .inl ⟨no,by rw [failed]; simp⟩
  · exact .inr ⟨r,after,by rw [run]; simp,done⟩

#print axioms apply_is

end MachoRelocApply
