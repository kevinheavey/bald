import DriverReadRanksIndexed
import DriverProductionObserveInput
import LiteralText

/-! Join the two borrowed workers before any population reordering.
The raw list is computed from the scan and the two actual calls to one.
No injectivity of the path list, disk reads or parser is required. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverOriginPair
open DriverProductionRoot DriverReadRanks DriverGnuDomain
open DirectInputOrder (Index)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {τ ρ : Type} [bald_output_apply_types.Foreign τ] [bald_input_rank.Foreign ρ]
  (c : Context Sample.World τ) {disk : CoreLink.Files} {p q : String}
  {xs : Groups.InputsOf ρ} {strip : Bool}

abbrev ranks := [1024#u32,2048#u32]

/-- The direct serial projection. Missing arguments, failed scans and
declined workers all have no successful pair. -/
noncomputable def workers (disk : CoreLink.Files) (xs : Groups.InputsOf ρ)
    (time : Index [p,q] → Time) : Option (Inputs (BaldStage.Parsed τ)) :=
  match (bald_input_rank.scan_ranks xs 0#u32).match with
  | .ok v => do
    let a ← one c disk time ⟨0,by simp⟩ (← xs.val[0]?) (← v.val[0]?)
    let b ← one c disk time ⟨1,by simp⟩ (← xs.val[1]?) (← v.val[1]?)
    return [a,b]
  | _ => none

/-- Read the name and packed bits from the output file, keeping the
setter calls and the expanded parser payload in Written. -/
structure Slot (rank : Std.U32) (path : String) (b : ByteArray) (u : BaldStage.Parsed τ) : Prop where
  written : Written c rank path b u
  data : BaldStage.bytesOf u.file.data = b
  spelling : ∃ h, u.file.name = toStr path h
  origin : ∃ native, bald_input_storage.native_names.LinkStorage.has_native_name
    c.storage u.file.name = ok native ∧
    u.file.origin = ⟨if native then 2147483648#u32 else 0#u32,rank,0#u32⟩
  load : u.file.origin.load_order = ok 0#u32

variable {c} {a b : ByteArray} {u v : BaldStage.Parsed τ}

theorem slot {r} (w : Written c r p a u) (data : BaldStage.bytesOf u.file.data = a) :
    Slot c r p a u := by
  have keep := w
  obtain ⟨short,_,_,native,_,_,_,_,_,_,_,_,_,query,_,_,_,_,_,_,_,_,nm,tag,load,_⟩ := w
  exact ⟨keep,data,⟨short,nm⟩,⟨native,by rw [nm]; exact query,tag⟩,load⟩

theorem identities (left : Slot c 1024#u32 p a u) (right : Slot c 2048#u32 q b v) :
    (u.file.name = v.file.name ↔ p = q) ∧ u.file.origin ≠ v.file.origin := by
  obtain ⟨_,l⟩ := left.spelling
  obtain ⟨_,r⟩ := right.spelling
  obtain ⟨_,_,x⟩ := left.origin
  obtain ⟨_,_,y⟩ := right.origin
  refine ⟨by rw [l,r,LiteralText.toStr_inj],fun eq => ?_⟩
  rw [x,y] at eq
  exact (by decide +kernel : (1024#u32 : Std.U32) ≠ 2048#u32) (congrArg (·.rank) eq)

abbrev raw (p q : String) (a b : ByteArray) (u v : BaldStage.Parsed τ) :
    Inputs (BaldStage.Parsed τ) := [⟨p,a,u⟩,⟨q,b,v⟩]

variable (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls (i.types τ))

structure Pair (c : Context Sample.World τ) (disk : CoreLink.Files) (strip : Bool)
    (p q : String) (xs : Groups.InputsOf ρ) (a b : ByteArray) (u v : BaldStage.Parsed τ)
    (keys : bald_input_name.NameHashKeys) : Prop where
  readA : disk.read p = some a
  readB : disk.read q = some b
  domain : Domain disk (argv strip [p,q])
  laws : DriverReadJoin.Contracts (reader c ranks)
  ordered : Ordered c settings i tail disk strip [p,q] xs ranks (raw p q a b u v)
  calls : ∀ time : Index [p,q] → Time, workers c disk xs time = some (raw p q a b u v)
  left : Slot c 1024#u32 p a u
  right : Slot c 2048#u32 q b v
  small : ∀ item ∈ raw p q a b u v, item.bytes.size < 2^32
  hash : KeysOf (σ := Sample.World) c.storage keys
  tables : BaldStage.Tabled (lookOf keys) [u,v] [a,b]

def Direct (x : bald_input_rank.bald_args_common.Input (σ := ρ)) (s : String) : Prop :=
  (∃ h, x.kind = .File (.Borrowed (toStr s h))) ∧ x.group = 0#u32

theorem pair (c : Context Sample.World τ) (wide : System.Platform.numBits = 64)
    (gnu : c.storage.parse.lld.1 = false) (domain : Domain disk (argv strip [p,q]))
    (ready : DriverReadJoin.Ready disk [p,q]) (args : List.Forall₂ Direct xs.val [p,q])
    (ra : disk.read p = some a) (rb : disk.read q = some b) :
    ∃ u v keys, Pair settings i tail c disk strip p q xs a b u v keys := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  have laws : DriverReadJoin.Contracts (reader c []) :=
    ⟨wide,gnu,Sample.layouts,Sample.relas,Sample.ids,Sample.blames wide⟩
  obtain ⟨rs,us,done⟩ := ordered c settings i tail laws domain ready xs args
  obtain ⟨keys,hash,ids⟩ := tabled wide domain done
  obtain ⟨x,r,d,u,hx,hr,vr,_,readA,rowA,wa,_,ca,_⟩ := done.each ⟨0,by simp⟩
  obtain ⟨y,s,e,v,hy,hs,vs,_,readB,rowB,wb,_,cb,_⟩ := done.each ⟨1,by simp⟩
  cases Option.some.inj (ra.symm.trans readA)
  cases Option.some.inj (rb.symm.trans readB)
  have er : r = 1024#u32 := UScalar.eq_of_val_eq vr
  have es : s = 2048#u32 := UScalar.eq_of_val_eq vs
  subst er es
  have size := done.size
  have count := (expand_iff.mp done.batch.run).1
  have seq : rs = ranks := by
    apply List.ext_getElem size
    rintro (_ | _ | j) h _
    · exact (List.getElem?_eq_some_iff.mp hr).2
    · exact (List.getElem?_eq_some_iff.mp hs).2
    · simp at size; omega
  have rows : us = raw p q a b u v := by
    apply List.ext_getElem count
    rintro (_ | _ | j) h _
    · exact (List.getElem?_eq_some_iff.mp rowA).2
    · exact (List.getElem?_eq_some_iff.mp rowB).2
    · change us.length = 2 at count; omega
  subst rs us
  obtain ⟨_,_,_,_,_,hereA,givenA⟩ := done.batch.each 0 (by simp)
  obtain ⟨_,_,_,_,_,hereB,givenB⟩ := done.batch.each 1 (by simp)
  simp only [raw,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,
    Raw.mk.injEq] at hereA hereB
  obtain ⟨_,rfl,rfl⟩ := hereA
  obtain ⟨_,rfl,rfl⟩ := hereB
  refine ⟨_,_,keys,ra,rb,domain,⟨wide,gnu,laws.layouts,laws.relas,laws.ids,laws.blames⟩,
    done,?_,slot wa givenA.1.bytes,slot wb givenB.1.bytes,?_,hash,ids⟩
  · intro time
    obtain ⟨vec,scan,values⟩ := done.scan
    change xs.val[0]? = some x at hx
    change xs.val[1]? = some y at hy
    simp only [workers,scan,Result.match.ok,values,hx,hy,ranks,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.bind_eq_bind,Option.bind_some,ca time,cb time]
    rfl
  · have files := (Groups.limit domain).2.2
    obtain ⟨_,sa,_,ha,_⟩ := (files p (by simp)).openFile
    obtain ⟨_,sb,_,hb,_⟩ := (files q (by simp)).openFile
    cases Option.some.inj (ha.symm.trans ra)
    cases Option.some.inj (hb.symm.trans rb)
    intro item mem
    simp only [raw,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> dsimp <;> omega

#print axioms slot
#print axioms identities
#print axioms pair
end LinkReference.Equivalence.DriverOriginPair
