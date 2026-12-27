import DriverStaticProtection

namespace SystemLink.Meaning.DriverStaticProtection.Tests
open Relr.Elf

/- Three program headers, one R_X86_64_IRELATIVE record, and a ret.
The target is in a separate zero-fill load. The third header is normally
PT_NULL, so changing its type leaves every address and size unchanged. -/
def image (third flags size : Nat) : ByteArray :=
  let base := 0x400000
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 (base+256) ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 3 ++
    digits 2 64 ++ digits 4 0
  let segment := fun kind bits off file mem align =>
    digits 4 kind ++ digits 4 bits ++ digits 8 off ++ digits 8 (base+off) ++ digits 8 (base+off) ++
    digits 8 file ++ digits 8 mem ++ digits 8 align
  ⟨(header ++ segment 1 5 0 257 257 4096 ++ segment 1 flags 4096 0 size 4096 ++
    segment third 4 4096 0 0 1 ++ digits 8 0x401000 ++ digits 8 37 ++ digits 8 0x400100 ++ [0xc3]).toArray⟩

def places : Places :=
  { startup := some (0x4000e8,0x400100)
    edge := (∅ : Std.HashMap String Nat).insert "__rela_iplt_start" 0x4000e8 |>.insert "__rela_iplt_end" 0x400100 }

def sample (f : File) : Case :=
  ⟨{options := {relro := false}, link := ⟨{},#[]⟩, atoms := #[]},places,f⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def opened := File.open (image 0 6 8) places.startup
def good := sample (opened.toOption.get (by decide +kernel))

theorem witness : opened = .ok good.file ∧ good.view.entries.length = 1 ∧
    good.guarded = true ∧ good.applied = true ∧ good.fillable = true := by
  have eq : ∀ (x : Except String File) (h : x.toOption.isSome), x = .ok (x.toOption.get h) := by
    intro x h
    cases x with
    | error => cases h
    | ok => rfl
  -- Check the fields of the same parsed image in one kernel reduction.
  have facts : good.view.entries.length = 1 ∧ good.view.kind = 2 ∧ good.view.interp = none ∧
      good.view.machine = .x86 ∧ good.view.segments.all (fun s => s.kind != 0x6474e552) = true ∧
      good.view.entries = [⟨0x401000,37,0,0x400100⟩] := by decide +kernel
  obtain ⟨count,fixed,bare,arch,absent,entries⟩ := facts
  refine ⟨eq opened (by decide +kernel), count, protection (first := 0x4000e8) (stop := 0x400100)
    ⟨rfl, by rw [count],
      fun _ => by simp only [good, sample, places, Std.HashMap.getElem?_insert]; simp,
      fun _ => by simp [good, sample, places]⟩
    rfl fixed bare arch rfl ?_ ?_⟩
  · simpa using absent
  · intro e mem
    rw [entries, List.mem_singleton] at mem
    subst e
    exact ⟨rfl, ⟨1,4096,0x401000,0,8⟩, 6, 4096, by decide +kernel, rfl, rfl, by decide, by decide⟩

def checks (third flags size : Nat) : Option (Bool × Bool) := do
  let c := sample (← (File.open (image third flags size) places.startup).toOption)
  return (c.guarded,c.fillable)

theorem unexpectedRelro : checks 0x6474e552 6 8 = some (false,true) := by decide +kernel
theorem readOnly : checks 0 4 8 = some (true,false) := by decide +kernel
theorem shortLoad : checks 0 6 7 = some (true,false) := by decide +kernel

end SystemLink.Meaning.DriverStaticProtection.Tests
