import DriverProductionObserveInput
import DriverUnifiedScope
import DriverFreshExitsObjects

/-! Facts about the raw invocation, independent of either resolution
outcome. In particular no successful System.program or archive-exclusion
proof is needed for the renamed caller. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open CoreLink (Files)
open DriverFreshExits (argv driver Fresh plain)
open DriverRouteEvidence.Witness (j1 job_ stateOf plugged given)
open DriverPositiveExample.PC (first)
open DriverUnifiedScope (Scope)
open LinkShared (second)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

-- Decode each little-endian field once, using the checked bytes of either caller.
private theorem field {file : ByteArray} {whole : Nat}
    (file_bytes : ∀ p, Relr.Elf.bytes file p = whole >>> (8*p) % 256) (p n : Nat) :
    Relr.Elf.number file p n = whole >>> (8*p) % 256^n := by
  induction n generalizing p with
  | zero => simp [Relr.Elf.number,Relr.Store.read,Relr.value,Nat.mod_one]
  | succ n ih =>
    have step : Relr.Elf.number file p (n+1) =
        Relr.Elf.bytes file p + 256 * Relr.Elf.number file (p+1) n := by
      simp only [Relr.Elf.number,Relr.Store.read,List.range_succ_eq_map,List.map_cons,
        List.map_map,Function.comp_def,Relr.value,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
    rw [step,file_bytes,ih,Nat.mul_add,Nat.mul_one,Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow (whole >>> (8*p)) 8,Nat.pow_succ]
    have e := Nat.mod_add_div ((whole >>> (8*p)) % (256^n * 256)) 256
    rw [Nat.mod_mul_left_mod,Nat.mod_mul_left_div_self] at e
    exact e

private theorem callerField (p n : Nat) :
    Relr.Elf.number DriverPositiveExample.PC.one p n =
      DriverPositiveExample.PC.oneNumber >>> (8*p) % 256^n :=
  field DriverPositiveExample.PC.one_bytes p n

private theorem renamedField (p n : Nat) :
    Relr.Elf.number DriverGnuDomain.MissingPair.one p n =
      DriverGnuDomain.MissingPair.packed >>> (8*p) % 256^n :=
  field DriverGnuDomain.MissingPair.one_bytes p n

attribute [local cbv_eval] callerField renamedField

private theorem callerPlain : plain first := by
  unfold plain
  rw [← DriverPositiveExample.PC.one_is]
  decide_cbv

private theorem renamedPlain : plain DriverGnuDomain.MissingPair.first := by
  unfold plain
  rw [← DriverGnuDomain.MissingPair.one_is]
  decide_cbv

variable {fs : Files}

theorem hands (h : Scope fs argv) : HandsFor driver fs argv j1 := by
  rcases (DriverUnifiedScope.casesOf fs argv).mp h with ⟨_,rfl | rfl | rfl⟩
  · change HandsFor DriverGnuDomain.inv DriverPositiveExample.PC.files argv j1
    have domain : DriverGnuDomain.Domain DriverPositiveExample.PC.files argv := DriverGnuDomain.pc
    have parsed := DriverStripParity.parsed (strip := true) (paths := ["a.o","b.o"]) domain
    rw [← job_]
    exact .intro (words := argv) (by rw [DriverGnuDomain.expansion domain]; rfl) plugged
      (s := stateOf) (congrArg (fun x : CoreLink.Snapshot _ =>
        x.run DriverPositiveExample.PC.files) parsed) given rfl
      ((DriverGnuDomain.gnuMatches domain _).mpr rfl) (.inr (by rw [job_]; kernel_rfl))
  · exact DriverGnuDomain.Clash.hands
  · exact DriverGnuDomain.MissingPair.hands

theorem operands (h : Scope fs argv) :
    (∃ a, fs.read "a.o" = some a ∧ plain a) ∧ fs.read "b.o" = some second ∧
    fs.read "out" = none ∧
    ∀ path ∈ paths, ∀ b, fs.read path = some b → Relr.Elf.number b 18 2 = 62 := by
  have a : Relr.Elf.number first 18 2 = 62 := by kernel_rfl
  have b : Relr.Elf.number second 18 2 = 62 := by kernel_rfl
  have g : Relr.Elf.number DriverGnuDomain.MissingPair.first 18 2 = 62 := by kernel_rfl
  obtain ⟨_,x,mem,rfl⟩ := h
  have good : plain x ∧ Relr.Elf.number x 18 2 = 62 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨callerPlain,a⟩
    · exact ⟨DriverFreshExits.Cases.right,b⟩
    · exact ⟨renamedPlain,g⟩
  refine ⟨⟨x,rfl,good.1⟩,rfl,rfl,?_⟩
  intro path member z read
  simp only [paths,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · cases Option.some.inj (show some x = some z from read); exact good.2
  · cases Option.some.inj (show some second = some z from read); exact b

theorem fresh (h : Scope fs argv) (s : DriverFreshExits.State)
    (miss : s.cache.bind fs.read = none) :
    Fresh fs s ∧ ∀ pool, DriverFreshExits.branch fs s j1 pool = .proceed false := by
  obtain ⟨a,b,out,_⟩ := operands h
  have f : Fresh fs s := ⟨miss,out,a,second,b,DriverFreshExits.Cases.right⟩
  exact ⟨f,DriverFreshExits.proceeds (DriverFreshExits.ordinary_guards f (hands h))⟩

/-- This applies to the prefix state before either error, without
assuming any final state of the linker or a successful replay. -/
theorem materialized {T : LinkRoutes.Types} {front : DriverProductionRoot.Front T}
    {x : T.Settings} {bytes : T.Object → ByteArray}
    (tail : LinkRoutes.Calls T) (h : Scope fs argv) (reads : Reads front fs x bytes) :
    let c := DriverProductionRoot.calls front tail
    ∃ s, LinkRoutes.Does c serial fs argv (LinkRoutes.start c)
        [.call .openInputs true,.call .select true,.call .parse true] s ∧
      DriverRouteFresh.Materialized (i := DriverProductionRoot.between T) fs bytes s ∧
      ∀ d : DriverRouteFresh.Checks, DriverRouteFresh.DirectOrder d.extracted →
        DriverRouteFresh.DirectOrder d.visits →
        DriverRouteFresh.risk j1 d (DriverRouteFresh.machines
          (i := DriverProductionRoot.between T) bytes s) = DriverRouteFresh.clear := by
  obtain ⟨⟨a,left,_⟩,right,_,target⟩ := operands h
  obtain ⟨u,v,one,two,made⟩ := batch reads left right
  refine ⟨_,DriverProductionRoot.prefixRun tail serial reads.command made,?_⟩
  have rows : fs.read "a.o" = some (bytes u) ∧ fs.read "b.o" = some (bytes v) := by
    rw [one,two]; exact ⟨left,right⟩
  have use : ∀ s : LinkRoutes.State (DriverProductionRoot.between T).types,
      s.objects = some [u,v] →
      DriverRouteFresh.Materialized (i := DriverProductionRoot.between T) fs bytes s :=
    fun _ eq => ⟨⟨u,v,eq,rows.1,rows.2⟩,target⟩
  exact ⟨use _ rfl,fun _ e v' => DriverRouteFresh.safe (hands h) (use _ rfl) e v'⟩

/-- The two counts used by bald-layout-bin-classify::classify_all.
For force=false these lie below PRODUCTION.parallel_bin_min_sections.
The parser adapter supplies the two section array lengths. Rust's
Ok(None) must then project to some none in Calls.classify. -/
theorem belowCutoff {α : Type} {u v : α} (sections : α → Nat)
    (h : Scope fs argv) (bytes : α → ByteArray)
    (left : fs.read "a.o" = some (bytes u)) (right : fs.read "b.o" = some (bytes v))
    (counts : ∀ w ∈ [u,v], sections w = Relr.Elf.number (bytes w) 60 2) :
    ([u,v].map sections).sum < 8192 := by
  have rightCount : Relr.Elf.number second 60 2 = 6 := by kernel_rfl
  obtain ⟨_,a,member,rfl⟩ := h
  have one := Option.some.inj (show some a = some (bytes u) from left)
  have two := Option.some.inj (show some second = some (bytes v) from right)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    counts u (by simp),counts v (by simp),← one,← two,rightCount]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · decide +kernel
  · rw [rightCount]; decide
  · decide +kernel

#print axioms belowCutoff
#print axioms hands
#print axioms operands
#print axioms fresh
#print axioms materialized
end LinkReference.Equivalence.DriverProductionObserve
