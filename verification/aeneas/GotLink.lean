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

/-- The rounds of the loop, with the fields of the resolution that it takes apart. -/
abbrev files_ {T : Type} (inst : core.ops.function.Fn T bald_input_types.GlobalId Bool) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (r : bald_resolve_types.Resolution (σ := σ))
    (flags : Slice Std.U8) (iplt : bald_iplt_table.IpltTable) (policy : bald_elf_types.Arch × Bool × Bool × Bool × Bool) (imported : T) (it : core.slice.iter.Iter bald_reloc_scan.ScanResult) (t : GotTable) :=
  got.merge_files_loop (σ := σ) inst r it t files r.lld_symbol_ranks r.lazy_definitions r.lazy_default_versions r.globals r.values r.file_globals r.shards.maps r.shards.keyed r.start_stop_defined r.start_stop_renamed r.linker_aliases r.defsym_aliases r.has_common r.mixed_tls r.undefined r.undefined_tail r.positional_history r.strong_dynamic_references r.absolute_assigned r.fixed_assigned r.moving_absolute_assigned r.script_symbols r.dso_name_globals r.rejected_symbols r.active_script_provides r.script_locals r.inherited_version_nodes r.original_script_defs r.discarded_dynamic_sizes r.excluded_visibility r.gc_parents r.gc_dead_globals r.undefined_assigned r.script_sections r.cross_ref_sections r.debug_unwraps flags iplt policy imported

/-- **The GOT of a link holds what its files ask for**, each entry once, at its first use, if no slot needs the addend of one relocation. -/
theorem link_merged {T : Type} {inst : core.ops.function.Fn T bald_input_types.GlobalId Bool} {files : Slice (bald_input_types.ObjectFile (σ := σ))} {res : bald_resolve_types.Resolution (σ := σ)}
    {flags : Slice Std.U8} {iplt : bald_iplt_table.IpltTable} {arch : bald_elf_types.Arch} {lld pic canonical has_ifuncs : Bool} {imported : T} {t : GotTable} {l : List GotEntry}
    (h : Holds t l) (scans : Slice bald_reloc_scan.ScanResult) (simple : ∀ s ∈ scans.val, ∀ e ∈ s.got.val, plain e = true)
    (room : Room t.word.val (l ++ asked (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported) scans.val))
    (flagged : ∀ slots, t.global_addr = some (.Global slots) → slots.val.length ≤ flags.val.length) :
    Every (got.merge_files inst t scans (files,res,flags,iplt) (arch,lld,pic,canonical,has_ifuncs) imported) fun r =>
      r.1 = .Ok () ∧ Kept t r.2 ∧ Holds r.2 (l ++ asked (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported) scans.val) := by
  -- `merge` gets the test for imports by reference.
  have by_ref : retained (core.ops.function.FnShared inst) files flags iplt (arch,lld,pic,canonical) has_ifuncs imported = retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported := by
    funext g
    unfold retained
    rfl
  have rounds : ∀ (todo : List bald_reloc_scan.ScanResult) (i : Nat) (l : List GotEntry) (t : GotTable), scans.val.drop i = todo → Holds t l →
      Room t.word.val (l ++ asked (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported) todo) → (∀ n, span t.global_addr = some n → n ≤ flags.val.length) →
      Every (files_ inst files res flags iplt (arch,lld,pic,canonical,has_ifuncs) imported ⟨scans,i⟩ t) fun r =>
        r.1 = .Ok () ∧ Kept t r.2 ∧ Holds r.2 (l ++ asked (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported) todo) := by
    intro todo
    induction todo with
    | nil =>
      intro i l t rest h _ _
      unfold files_ got.merge_files_loop
      refine looped ?_
      simp only [got.merge_files_loop.body,LoopRounds.noItem scans i rest,bind_ok,uncurry]
      exact Every.value ⟨rfl,Kept.rfl t,by simpa [asked] using h⟩
    | cons s todo ih =>
      intro i l t rest h room flagged
      obtain ⟨next,rest',mem⟩ := LoopRounds.item scans i s todo rest
      have split_ : l ++ asked (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported) (s :: todo) =
          l ++ s.got.val.filter (stays (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported)) ++
            asked (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported) todo := by simp [asked]
      rw [split_] at room ⊢
      unfold files_ got.merge_files_loop
      refine looped ?_
      simp only [got.merge_files_loop.body,next,bind_ok,uncurry]
      refine Every.known (x := decide (s.got.length = 0)) rfl ?_
      by_cases none_ : s.got.val = []
      · -- A file that asks for nothing is left out.
        rw [ite_eq_left (by simpa using none_)]
        refine Every.value ?_
        have same_ : l ++ s.got.val.filter (stays (retained inst files flags iplt (arch,lld,pic,canonical) has_ifuncs imported)) = l := by simp [none_]
        rw [same_] at room ⊢
        exact ih (i+1) l t rest' h room flagged
      rw [ite_eq_right (by simpa using none_)]
      refine Every.step fun q run => ?_
      obtain ⟨fine,kept,h'⟩ := merged (inst := core.ops.function.FnShared inst) (files := files) (res := res) h (alloc.vec.Vec.deref s.got) (by simpa [alloc.vec.Vec.deref] using simple s mem)
        (by rw [by_ref]; simpa [alloc.vec.Vec.deref] using room.before) (fun slots is => flagged _ (by rw [is]; rfl)) q run
      obtain ⟨e,u⟩ := q
      simp only at fine kept h'
      subst fine
      rw [by_ref] at h'
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine Every.known rfl (Every.value ?_)
      have := (ih (i+1) _ u rest' h' (by rw [kept.word]; simpa [alloc.vec.Vec.deref] using room) (fun n is => flagged n (by rw [← kept.span]; exact is))).imp
        fun r (x : r.1 = .Ok () ∧ _) => (⟨x.1,kept.trans x.2.1,x.2.2⟩ : r.1 = .Ok () ∧ Kept t r.2 ∧ _)
      have same_ : (alloc.vec.Vec.deref s.got).val = s.got.val := by simp [alloc.vec.Vec.deref]
      rw [same_] at this
      exact this
  have := rounds scans.val 0 l t (by simp) h room (fun n is => by
    cases a : t.global_addr with
    | none => rw [a] at is; cases is
    | some x => cases x <;> rw [a] at is <;> simp [span] at is; rw [← is]; exact flagged _ a)
  unfold got.merge_files
  exact Every.known rfl this

/-- Every entry that a file asks for has a slot in the table of the link, unless it is the address of an IFUNC that has a slot of its own. -/
theorem Holds.has {t : GotTable} {may : GotTarget → Bool} {scans : List bald_reloc_scan.ScanResult} (h : Holds t (asked may scans)) {s : bald_reloc_scan.ScanResult} (mem : s ∈ scans)
    {e : GotEntry} (wants : e ∈ s.got.val) (stay : stays may e = true) : ∃ w, GotTable.get t e = ok (some w) := by
  have known : found t e ≠ none := fun no => (h.known e).1 no (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨s,mem,wants⟩,stay⟩)
  obtain ⟨w,is⟩ := Option.ne_none_iff_exists'.1 known
  exact ⟨w,by rw [get_exact,is]⟩
#print axioms link_merged
#print axioms Holds.has
end GotTables
