import MachoRelocTable
import MachoRelocPairs
import MachoTargets

/-! What the reader of a relocation table has checked about each fixup, and which field Bald sees for it. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.Reloc (Record Numbering Before fold check legal shape subtractor)
namespace MachoRelocShape
open MachoRelocNames MachoRelocTable
open MachoRelocPairs (row Says)
set_option linter.unusedSimpArgs false

/-- What `fold` checks. -/
structure Checked (arch : MachoLink.Arch) (size : Nat) (f : MachoLink.Fixup) : Prop where
  legal : legal arch f = true
  room : f.offset+f.kind.width ≤ size
  /-- Only arm64 has records that state an addend. -/
  alone : arch = .x64 → f.addend = 0
  /-- A SUBTRACTOR is half of a pair. -/
  whole : f.kind.code ≠ subtractor arch

theorem check_is {arch : MachoLink.Arch} {size : Nat} {r : Record} (h : check arch size r = .ok ()) :
    ∃ s, shape arch r.code = some s ∧ r.pcrel = s.pcrel ∧ s.widths.contains (2^r.length) = true ∧ (r.external = true ∨ s.symbol = false) ∧ r.offset+2^r.length ≤ size := by
  unfold check at h
  cases e : shape arch r.code with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h; dsimp only at h
    obtain ⟨a,h⟩ := MachoLink.Reloc.require_then h
    obtain ⟨b,h⟩ := MachoLink.Reloc.require_then h
    obtain ⟨c,h⟩ := MachoLink.Reloc.require_then h
    have d := CoreLink.require_ok.mp h
    exact ⟨s,rfl,by simpa using a,b,by simpa using c,by simpa using d⟩

private theorem legal_is {arch : MachoLink.Arch} {size : Nat} {n : Numbering} {r : Record} {t : MachoLink.Target} (h : check arch size r = .ok ()) (named : n.target r = .ok t)
    (minus : Option MachoLink.Target) (value : Int) (alone : arch = .x64 → value = 0) (whole : r.code ≠ subtractor arch) : Checked arch size ⟨r.offset,⟨r.code,2^r.length,r.pcrel,minus⟩,t,value⟩ := by
  obtain ⟨s,e,p,w,x,room⟩ := check_is h
  refine ⟨?_,room,alone,whole⟩
  unfold MachoLink.Reloc.legal
  simp only [e,p,w,beq_self_eq_true,Bool.true_and]
  rcases x with x | x
  · unfold Numbering.target at named
    rw [x] at named
    simp only [ite_true] at named
    split at named <;> cases named
    simp
  · simp [x]

/-- On x86-64 nothing before a record has an addend. -/
def Alone (arch : MachoLink.Arch) (before : Before) : Prop := arch = .x64 → match before with
  | .nothing => True
  | .addend _ v => v = 0
  | .minus _ _ v _ => v = 0

theorem fold_checked {arch : MachoLink.Arch} {n : Numbering} {size : Nat} : ∀ {rs : List Record} {before : Before} {fs : List MachoLink.Fixup}, Alone arch before →
    fold arch n size before rs = .ok fs → ∀ f ∈ fs, Checked arch size f
  | [], before, fs, _, h => by
    rw [fold.eq_def] at h
    cases before <;> cases h
    simp
  | r :: rest, before, fs, alone, h => by
    rw [fold.eq_def] at h
    split at h
    · cases h; simp
    · cases h
    rename_i same
    cases same
    split at h
    · rename_i add
      split at h
      · split at h
        · cases h
        · exact fold_checked (fun x => absurd x add.1) h
      · cases h
    · obtain ⟨_,ok,h⟩ := CoreLink.bind_ok.mp h
      obtain ⟨t,named,h⟩ := CoreLink.bind_ok.mp h
      have cons {minus : Option MachoLink.Target} {value : Int} {code : Nat} {pcrel : Bool} (alone : arch = .x64 → value = 0) (c : code = r.code) (p : pcrel = r.pcrel) (whole : r.code ≠ subtractor arch)
          (h : (do let tail ← fold arch n size .nothing rest; return ⟨r.offset,⟨code,2^r.length,pcrel,minus⟩,t,value⟩ :: tail : CoreLink.Result _) = .ok fs) :
          ∀ f ∈ fs, Checked arch size f := by
        obtain ⟨tail,more,h⟩ := CoreLink.bind_ok.mp h
        cases h
        subst c p
        intro f mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact legal_is ok named _ _ alone whole
        · exact fold_checked (fun _ => trivial) more f mem
      split at h
      · obtain ⟨test,h⟩ := MachoLink.Reloc.require_then h
        simp only [Bool.and_eq_true,beq_iff_eq] at test
        have code := test.1.1
        obtain ⟨s,e,p,_⟩ := check_is ok
        refine cons (fun x => alone x) code.symm ?_ (by rw [code]; cases arch <;> decide) h
        rw [p]
        rw [code] at e
        cases arch <;> cases e <;> rfl
      · obtain ⟨_,h⟩ := MachoLink.Reloc.require_then h
        split at h
        · exact fold_checked (fun x => alone x) h
        · rename_i whole; exact cons (fun x => alone x) rfl rfl whole h
      · split at h
        · exact fold_checked (fun _ => rfl) h
        · rename_i whole; exact cons (fun _ => rfl) rfl rfl whole h

variable {arch : MachoLink.Arch} {n : Numbering} {relocs : Slice Info} {z : PairedRelocation} {fx : MachoLink.Fixup} {place : section.Place}

/-- **The field of a record on its own.** `a` is the addend that Bald takes: on x86-64, zero. -/
theorem single_is (told : Says n relocs z fx) (alone : z.pairing = .Single) (low : 0 ≤ z.reloc.r_address.val) (fits : place.output.val+fx.offset < 2^64)
    (x64 : arch = .x64 → fx.addend = 0) : ∃ (a : Std.I64) (f : Fixup), (arch ≠ .x64 → bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend z = ok a) ∧ (arch = .x64 → a = 0#i64) ∧
      section.Place.fixup place z.reloc a = ok f ∧ fixup f fx.kind.pcrel fx.target = fx ∧ f.at.val = fx.offset ∧ f.kind.val = fx.kind.code ∧ f.width.val = fx.kind.width ∧
      f.addend.val = fx.addend ∧ f.place.val = place.output.val+fx.offset ∧ f.input.val = (place.input.val+fx.offset) % 2^64 ∧ n.target (row z.reloc) = .ok fx.target := by
  obtain ⟨-,t,named,is⟩ := told
  rw [alone] at is
  subst is
  obtain ⟨a,run,va⟩ := MachoRelocSection.addend_is z
  have at_ : (⟨(row z.reloc).offset,⟨(row z.reloc).code,2^(row z.reloc).length,(row z.reloc).pcrel,none⟩,t,MachoRelocPairs.addend z⟩ : MachoLink.Fixup).offset = offset z.reloc := rfl
  rw [at_] at fits ⊢
  have picked : ∃ b : Std.I64, b.val = MachoRelocPairs.addend z ∧ (arch ≠ .x64 → bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend z = ok b) ∧ (arch = .x64 → b = 0#i64) := by
    by_cases x : arch = .x64
    · exact ⟨0#i64,(x64 x).symm,fun h => absurd x h,fun _ => rfl⟩
    · exact ⟨a,va,fun _ => run,fun h => absurd h x⟩
  obtain ⟨b,vb,arm,zero⟩ := picked
  obtain ⟨f,placed,kind,width,here,add,out,input⟩ := placed_is place z.reloc b low fits
  refine ⟨b,f,arm,zero,placed,?_,here,kind,width,by rw [add,vb],out,input,named⟩
  unfold fixup
  rw [here,kind,width,add,vb]
  rfl

/-- **The field of a difference.** -/
theorem pair_is (told : Says n relocs z fx) {m : Info} (paired : z.pairing = .Subtrahend (some m)) (low : 0 ≤ z.reloc.r_address.val)
    (x64 : arch = .x64 → fx.addend = 0) : ∃ (a : Std.I64) (p w : Std.Usize) (t : MachoLink.Target), (arch ≠ .x64 → bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend z = ok a) ∧ (arch = .x64 → a = 0#i64) ∧
      lift (IScalar.hcast .Usize z.reloc.r_address) = ok p ∧ bald_macho_types.RelocationInfo.field_width z.reloc = ok w ∧
      fx = MachoRelocDifference.pair p.val w.val t fx.target a.val ∧ n.target (row z.reloc) = .ok t ∧ n.target (row m) = .ok fx.target := by
  obtain ⟨-,t,named,is⟩ := told
  rw [paired] at is
  obtain ⟨u,named',rfl⟩ := is
  obtain ⟨a,run,va⟩ := MachoRelocSection.addend_is z
  obtain ⟨w,wide,vw⟩ := width_is z.reloc
  obtain ⟨here,-⟩ := offset_is z.reloc low
  have shape (b : Std.I64) (vb : b.val = MachoRelocPairs.addend z) : (⟨(row z.reloc).offset,⟨0,2^(row z.reloc).length,false,some t⟩,u,MachoRelocPairs.addend z⟩ : MachoLink.Fixup) =
      MachoRelocDifference.pair (IScalar.hcast .Usize z.reloc.r_address).val w.val t u b.val := by
    unfold MachoRelocDifference.pair
    rw [here,vw,vb]; rfl
  by_cases x : arch = .x64
  · exact ⟨0#i64,_,w,t,fun h => absurd x h,fun _ => rfl,rfl,wide,shape _ (x64 x).symm,named,named'⟩
  · exact ⟨a,_,w,t,fun _ => run,fun h => absurd h x,rfl,wide,shape _ va,named,named'⟩

/-- Which number a record states. -/
theorem names_is {r : Info} {t : MachoLink.Target} (h : n.target (row r) = .ok t) : match t with
    | .symbol i => MachoTargets.external r ∧ n.symbol (MachoTargets.number r) = some i
    | .section_ q => ¬MachoTargets.external r ∧ MachoTargets.number r = q+1 := by
  unfold Numbering.target at h
  have ext : (row r).external = true ↔ MachoTargets.external r := by simp [row,MachoTargets.external]
  have num : (row r).number = MachoTargets.number r := rfl
  split at h
  · rename_i e
    split at h <;> cases h
    rename_i i has
    exact ⟨ext.mp e,has⟩
  · rename_i e
    split at h <;> cases h
    rename_i test
    exact ⟨fun x => e (ext.mpr x),by rw [← num]; omega⟩

#print axioms fold_checked
#print axioms single_is
#print axioms pair_is
#print axioms names_is

end MachoRelocShape
