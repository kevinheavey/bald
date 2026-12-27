import DriverScanDirectStep
import ScanEnd

/-! Derive the bit consumed by bald-layout-dyn-inputs::collect from
translated scans. A chunk can have many loaded sections and a file
can have many chunks. The caller still has to identify the sections
visited, the initially zero flag and the copies between translations. -/
open Aeneas Aeneas.Std Result
namespace DriverProductionRetry
namespace PC
open bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
open Scan.Static bald_reloc_scan_x86_64.bald_reloc_scan_loop bald_reloc_scan_x86_64.bald_reloc_records
open LinkReference.Equivalence.DriverScanDirect (step)

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Use the real static class lookup at every row, including compact
relocations. No assumption about what the scan returns is needed. -/
theorem unchanged (x : X86 (σ := σ)) (absolute : Bool)
    (table : _root_.bald_reloc_scan_x86_64_classes.build_rclass false false false false absolute = ok x.classes)
    (cx : FileCx (σ := σ)) (direct : cx.common.gnu_hidden_calls = false)
    (once : cx.common.all_errors = false) (j : Std.Usize) (head : SharedTypes.bald_elf_abi.Shdr)
    (found : cx.obj.sections.val[j.val]? = some head) (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (rows : Relocations) (pc : ∀ i r, Relocations.get rows i = ok (some r) → (row r).code = 2)
    (text : X86Section) (out : demands.Demands) :
    scan_relocations false (target (σ := σ)) x cx j rows true text out = ok (.Ok (),x,text,out) := by
  obtain ⟨_,_,_,run,rfl,rfl,rfl⟩ := scan_keeps false (target (σ := σ)) cx j rows true head found loaded once
    (fun _ y t d => y = x ∧ t = text ∧ d = out) (by
      rintro _ _ _ i lt ⟨rfl,rfl,rfl⟩
      obtain ⟨r,get,_⟩ := read rows i lt
      exact ⟨_,_,_,_,step _ absolute table _ direct j _ _ get (pc i r get),
        Nat.le_refl 1,lt,rfl,rfl,rfl⟩) x text out ⟨rfl,rfl,rfl⟩
  exact run

structure Input where
  index : Std.Usize
  text : X86Section
  rows : Relocations

structure Loaded (cx : FileCx (σ := σ)) (t : Input) : Prop where
  alloc : ∃ head, cx.obj.sections.val[t.index.val]? = some head ∧ head.sh_flags &&& 2#u64 ≠ 0#u64
  pc : ∀ i r, Relocations.get t.rows i = ok (some r) → (row r).code = 2

/-- Compose the translated section calls, threading both outputs.
Section selection and the supply of text and tables are external. -/
def visit (cx : FileCx (σ := σ)) (x : X86 (σ := σ)) (out : demands.Demands) :
    List Input → Result (Option demands.Demands)
  | [] => ok (some out)
  | t :: ts => do
    let (result,y,_,d) ← scan_relocations false (target (σ := σ)) x cx t.index t.rows true t.text out
    match result with
    | .Err _ => ok none
    | .Ok _ => visit cx y d ts

theorem visited (x : X86 (σ := σ)) (absolute : Bool)
    (table : _root_.bald_reloc_scan_x86_64_classes.build_rclass false false false false absolute = ok x.classes)
    (cx : FileCx (σ := σ)) (direct : cx.common.gnu_hidden_calls = false)
    (once : cx.common.all_errors = false) (ts : List Input) (raw : ∀ t ∈ ts, Loaded cx t)
    (out : demands.Demands) : visit cx x out ts = ok (some out) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨⟨head,found,loaded⟩,pc⟩ := raw t (.head _)
    rw [visit,unchanged x absolute table cx direct once t.index head found loaded t.rows pc t.text out,bind_ok]
    exact ih fun u m => raw u (.tail _ m)

end PC

open ScanRepeats bald_reloc_scan_loop bald_reloc_scan_loop.demands
abbrev ScanResult := bald_reloc_scan.ScanResult

/-- The scan-loop translation and the X86 translation have separate
types for imports and errors. Only the bit read by collect crosses here. -/
inductive Chunk {τ : Type} [Foreign τ] : Demands (σ := τ) → Prop where
  | part {σ : Type} [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ]
      (x : bald_reloc_scan_x86_64.X86 (σ := σ)) (absolute : Bool)
      (table : bald_reloc_scan_x86_64_classes.build_rclass false false false false absolute = ok x.classes)
      (cx : bald_reloc_scan_x86_64.bald_reloc_scan_loop.FileCx (σ := σ))
      (direct : cx.common.gnu_hidden_calls = false) (once : cx.common.all_errors = false)
      (ts : List PC.Input) (raw : ∀ t ∈ ts, PC.Loaded cx t)
      (before after : bald_reloc_scan_x86_64.bald_reloc_scan_loop.demands.Demands)
      (d : Demands (σ := τ))
      (initial : before.relaxable_got = false)
      (run : PC.visit cx x before ts = ok (some after))
      (copy : d.relaxable_got = after.relaxable_got) : Chunk d
  | join (a b c : Demands (σ := τ)) (left : Chunk a) (right : Chunk b)
      (small : Halves a) (few : Halves b) (run : Demands.extend a b = ok c) : Chunk c

theorem Chunk.clear {τ : Type} [Foreign τ] {d : Demands (σ := τ)} (h : Chunk d) :
    d.relaxable_got = false := by
  induction h with
  | part x abs table cx direct once ts raw a b d initial run copy =>
    rw [PC.visited x abs table cx direct once ts raw a,ok.injEq,Option.some.injEq] at run
    rw [copy,← run,initial]
  | join a b c _ _ small few run left right =>
    have eq := congrArg Prod.fst (extended small few c run).flags
    change c.relaxable_got = (a.relaxable_got || b.relaxable_got) at eq
    rw [eq,left,right]; rfl

/-- Both finish paths preserve the bit even if slot deduplication is
deferred until GOT merge. -/
inductive File : ScanResult → Prop where
  | plain {σ : Type} [Foreign σ] (d : Demands (σ := σ)) (s : bald_reloc_scan.ScanResult)
      (chunk : Chunk d) (few : Half d.got.val)
      (run : Demands.finish d = ok s) : File s
  | deferred {σ : Type} [Foreign σ] [ForeignCalls σ] (d : Demands (σ := σ)) (n : Std.Usize)
      (s : bald_reloc_scan.ScanResult) (chunk : Chunk d) (few : Half d.got.val)
      (run : Demands.finish_for_got_merge d n = ok s) : File s

theorem File.clear {result : ScanResult} (h : File result) : result.relaxable_got = false := by
  cases h with
  | plain d s chunk few run =>
    obtain ⟨t,go,done_,_⟩ := finished d few 0
    rw [go,ok.injEq] at run
    subst result
    exact (congrArg Prod.fst done_.flags).trans chunk.clear
  | deferred d n s chunk few run =>
    exact (congrArg Prod.fst (finished_for_merge d few n result run).flags).trans chunk.clear

/-- A successful file result exists without postulating a value for
the flag or a successful finish call. -/
theorem finish {τ : Type} [Foreign τ] {d : Demands (σ := τ)}
    (chunk : Chunk d) (few : Half d.got.val) :
    ∃ s, Demands.finish d = ok s ∧ File s ∧ s.relaxable_got = false := by
  obtain ⟨s,run,_,_⟩ := finished d few 0
  have file := File.plain d s chunk few run
  exact ⟨s,run,file,file.clear⟩

/-- Output flags in the order visited by collect. -/
structure Collected (rs : List ScanResult) (bits : List Bool) : Prop where
  written : bits = rs.map (·.relaxable_got)
  valid : ∀ r ∈ rs, File r

theorem Collected.clear {rs : List ScanResult} {bits : List Bool} (h : Collected rs bits) : ∀ b ∈ bits, b = false := by
  obtain ⟨rfl,valid⟩ := h
  intro b m
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
  exact (valid r mem).clear

#print axioms PC.unchanged
#print axioms PC.visited
#print axioms Collected.clear
#print axioms Chunk.clear
#print axioms File.clear
#print axioms finish
end DriverProductionRetry
