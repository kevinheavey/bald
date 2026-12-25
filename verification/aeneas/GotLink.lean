import GotMerge
/-! The table of the GOT for a whole link: what every file asks for, in the order of the files. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases bald_layout_ifunc_aliases.bald_got_types FirstUses SlotPlaces AllPaths
set_option linter.unusedSimpArgs false
namespace GotTables
variable {σ : Type} [Foreign σ] [ForeignCalls σ]
open bald_got_key (GotEntry GotTarget)

/-- What these files ask for, without the addresses that are in the slots of the IFUNCs. -/
def asked (may : GotTarget → Bool) (scans : List bald_reloc_scan.ScanResult) : List GotEntry := (scans.flatMap fun s => s.got.val).filter (stays may)

theorem asked_more (may) (a b : List bald_reloc_scan.ScanResult) : asked may (a ++ b) = asked may a ++ asked may b := by simp [asked]

/-- **The GOT of a link holds what its files ask for**, each entry once, at its first use, if no slot needs the addend of one relocation. -/
theorem link_merged {T : Type} {inst : core.ops.function.Fn T bald_input_types.GlobalId Bool} {files : Slice (bald_input_types.ObjectFile (σ := σ))} {res : bald_resolve_types.Resolution (σ := σ)}
    {flags : Slice Std.U8} {iplt : bald_iplt_table.IpltTable} {arch : bald_elf_types.Arch} {lld pic canonical has_ifuncs : Bool} {imported : T} {t : GotTable} {l : List GotEntry}
    (h : Holds t l) (scans : Slice bald_reloc_scan.ScanResult) (simple : ∀ s ∈ scans.val, ∀ e ∈ s.got.val, plain e = true)
    (room : Room t.word.val (l ++ asked (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported) scans.val))
    (flagged : ∀ slots, t.global_addr = some (.Global slots) → slots.val.length ≤ flags.val.length) :
    Every (got.merge_files inst t scans (files,res,flags,iplt) (arch,lld,pic,canonical,has_ifuncs) imported) fun r =>
      r.1 = .Ok () ∧ Kept t r.2 ∧ Holds r.2 (l ++ asked (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported) scans.val) := by
  sorry
#print axioms link_merged
end GotTables
