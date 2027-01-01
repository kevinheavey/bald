import DroppedSites
/-! Words in sections that load nothing. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_inputs AllPaths
set_option linter.unusedSimpArgs false
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DroppedSites
open bald_input_types (ObjectFile SectionRelocationId FileId SectionId InputSymbolId)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- The section is one without contents, or a script leaves out its relocations. -/
def Silent (o : ObjectFile (σ := σ)) (script : Option bald_script_sections.Sections) (i : Std.Usize) : Prop :=
  ∃ header, Slice.index_usize o.sections i = ok header ∧ (header.sh_type = bald_elf_types.SHT_NOBITS ∨
    core.option.Option.is_some_and bald_layout_dyn_scan_noload.filter_sites.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared8SectionsBool script (o,header) = ok true)

/-- The rounds, with the fields of the resolution and the file that the loop takes apart. -/
abbrev passes_ (res : bald_resolve_types.Resolution (σ := σ)) (it : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec SectionRelocationId) (script : Option bald_script_sections.Sections)
    (files : Slice (ObjectFile (σ := σ))) (file : FileId) (flags : Slice Std.U8) (exports : Slice InputSymbolId) (arch : bald_elf_types.Arch) (pack : Bool) (o : ObjectFile (σ := σ))
    (last : Option (Std.Usize × Bool)) (w : Std.Usize) :=
  bald_layout_dyn_scan_noload.filter_sites_loop res it v script files res.lld_symbol_ranks res.lazy_definitions res.lazy_default_versions res.globals res.values
    res.file_globals res.shards.maps res.shards.keyed res.start_stop_defined res.start_stop_renamed res.linker_aliases res.defsym_aliases res.has_common res.mixed_tls
    res.undefined res.undefined_tail res.positional_history res.strong_dynamic_references res.absolute_assigned res.fixed_assigned res.moving_absolute_assigned
    res.script_symbols res.dso_name_globals res.rejected_symbols res.active_script_provides res.script_locals res.inherited_version_nodes res.original_script_defs
    res.discarded_dynamic_sizes res.excluded_visibility res.gc_parents res.gc_dead_globals res.undefined_assigned res.script_sections res.cross_ref_sections res.debug_unwraps
    file flags exports arch pack o.name o.cache_record o.data o.e_machine o.elf32 o.big_endian o.e_flags o.origin o.name_flags o.section_features o.common_storage
    o.has_deplibs o.attributes_section o.sections o.shstrtab o.symbols o.strtab o.shndx_ext o.first_global o.local_frames o.relas o.lazy_relas o.storage o.alloc_rela_count o.comdat_groups
    o.comdat_order o.comdat_offsets o.comdat_bytes o.gsym_meta o.sec_name_lens o.sec_class o.copied_bytes o.section_sizes o.merge_bytes o.versioned_globals o.symbol_features
    o.has_merge_symbol o.may_have_link_order o.unknown_alloc_type o.nonalloc_relocations o.link_order_sections o.version_codes o.place_hints o.decompressed last w

/-- What holds of the words after a round. -/
structure Left (o : ObjectFile (σ := σ)) (script : Option bald_script_sections.Sections) (sites left : List SectionRelocationId) : Prop where
  order : left.Sublist sites
  /-- Only a word of a silent section is left out. -/
  out : ∀ s ∈ sites, s ∉ left → Silent o script (UScalar.cast .Usize s.section)

theorem Left.more {o : ObjectFile (σ := σ)} {script : Option bald_script_sections.Sections} {a l : List SectionRelocationId} (h : Left o script a l) (s : SectionRelocationId) : Left o script (a ++ [s]) (l ++ [s]) :=
  ⟨h.order.append (List.Sublist.refl _),fun x m no => by
    rcases List.mem_append.1 m with m | m
    · exact h.out x m fun y => no (List.mem_append_left _ y)
    · exact absurd (List.mem_append_right _ m) no⟩

theorem Left.less {o : ObjectFile (σ := σ)} {script : Option bald_script_sections.Sections} {a l : List SectionRelocationId} (h : Left o script a l) {s : SectionRelocationId}
    (silent : Silent o script (UScalar.cast .Usize s.section)) : Left o script (a ++ [s]) l :=
  ⟨h.order.trans (List.sublist_append_left _ _),fun x m no => by
    rcases List.mem_append.1 m with m | m
    · exact h.out x m no
    · rw [List.mem_singleton.1 m]; exact silent⟩

/-- **`filter_sites` leaves out only words of sections that load nothing**, and changes nothing else of the notes. -/
theorem silent_sites (result : bald_reloc_scan.ScanResult) (script : Option bald_script_sections.Sections) (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ))
    (flags : Slice Std.U8) (exports : Slice InputSymbolId) (file : FileId) (arch : bald_elf_types.Arch) (pack : Bool) :
    Every (bald_layout_dyn_scan_noload.filter_sites result script files res (flags,exports) file (arch,pack)) fun r => r.1 = .Ok () →
      ∃ i o left, FileId.index file = ok i ∧ Slice.index_usize files i = ok o ∧ r.2 = { result with absolute_sites := left } ∧ Left o script result.absolute_sites.val left.val := by
  unfold bald_layout_dyn_scan_noload.filter_sites
  refine Every.step fun i e1 => Every.step fun o e2 => Every.step fun (r,left) run => Every.value fun fine => ⟨i,o,left,e1,e2,rfl,?_⟩
  revert run
  generalize result.absolute_sites = sites
  intro run
  have round : ∀ (left : Nat) (a : Std.Usize) (v : alloc.vec.Vec SectionRelocationId) (last : Option (Std.Usize × Bool)) (w : Std.Usize),
      a.val + left = sites.val.length → v.val.length = sites.val.length → w.val ≤ a.val → v.val.drop a.val = sites.val.drop a.val →
      Left o script (sites.val.take a.val) (v.val.take w.val) → (∀ i b, last = some (i,b) → b = true → Silent o script i) →
      Every (passes_ res ⟨a,alloc.vec.Vec.len sites⟩ v script files file flags exports arch pack o last w) fun r => r.1 = .Ok () → Left o script sites.val r.2.val := by
    intro left
    induction left with
    | zero =>
      intro a v last w here long before rest done_ cache
      have all : a.val = sites.val.length := by omega
      unfold passes_ bald_layout_dyn_scan_noload.filter_sites_loop
      refine looped_ ?_
      simp only [bald_layout_dyn_scan_noload.filter_sites_loop.body]
      refine Every.known (LoopRounds.noNumber a _ (by simp; omega)) ?_
      obtain ⟨z,cut,vz⟩ := Straight.result (alloc.vec.Vec.truncate_spec v w)
      refine Every.known cut (Every.value fun _ => ?_)
      rw [all,List.take_length] at done_
      simpa [vz] using done_
    | succ left ih =>
      intro a v last w here long before rest done_ cache
      have at_ : a.val < sites.val.length := by omega
      obtain ⟨a',next_,step⟩ := LoopRounds.number a (alloc.vec.Vec.len sites) (by simpa using at_)
      have split_ : sites.val.take a'.val = sites.val.take a.val ++ [sites.val[a.val]] := by rw [next_,List.take_succ_eq_append_getElem at_]
      have still : v.val[a.val]'(by omega) = sites.val[a.val] := by
        have := congrArg (·[0]?) rest
        simpa [List.getElem?_drop,List.getElem?_eq_getElem,at_,long] using this
      have moved : v.val.drop a'.val = sites.val.drop a'.val := by
        rw [next_,← List.drop_drop,← List.drop_drop,rest]
      have read_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SectionRelocationId) v a = ok sites.val[a.val] := by
        rw [alloc.vec.Vec.index_slice_index]
        obtain ⟨x,run,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v a (by show a.val < v.val.length; omega))
        rw [run,is]; simp [still]
      -- The word stays, or it is of a silent section.
      have keep : ∀ last', (∀ i b, last' = some (i,b) → b = true → Silent o script i) → ∀ w1 : Std.Usize, w1.val = w.val + 1 →
          Every (passes_ res ⟨a',alloc.vec.Vec.len sites⟩ (v.set w sites.val[a.val]) script files file flags exports arch pack o last' w1) fun r => r.1 = .Ok () → Left o script sites.val r.2.val := by
        intro last' cache' w1 wv
        refine ih a' _ last' w1 (by omega) (by simpa using long) (by omega) ?_ ?_ cache'
        · rw [← moved]; simp only [alloc.vec.Vec.set_val_eq]; exact List.drop_set_of_lt (by omega)
        · rw [split_,wv]
          simp only [alloc.vec.Vec.set_val_eq]
          rw [List.take_succ_eq_append_getElem (by simp; omega),List.take_set_of_le (by omega),List.getElem_set_self]
          exact done_.more sites.val[a.val]
      have drop_ : ∀ last', (∀ i b, last' = some (i,b) → b = true → Silent o script i) → Silent o script (UScalar.cast .Usize sites.val[a.val].section) →
          Every (passes_ res ⟨a',alloc.vec.Vec.len sites⟩ v script files file flags exports arch pack o last' w) fun r => r.1 = .Ok () → Left o script sites.val r.2.val :=
        fun last' cache' silent => ih a' v last' w (by omega) long (by omega) moved (by rw [split_]; exact done_.less silent) cache'
      unfold passes_ bald_layout_dyn_scan_noload.filter_sites_loop
      refine looped_ ?_
      simp only [bald_layout_dyn_scan_noload.filter_sites_loop.body]
      refine Every.known step (Every.known read_ (Every.known rfl (Every.known rfl ?_)))
      obtain ⟨w1,plus1,plus2,wv⟩ := Straight.plusSize w 1#usize (by have := sites.property; scalar_tac)
      have wv : w1.val = w.val + 1 := by simpa using wv
      obtain ⟨e,put⟩ := written_ v w (by omega)
      generalize sites.val[a.val] = s at *
      refine Every.step fun fresh e3 => Every.step fun (last1,it1) e4 => ?_
      -- What is known of the section after the look at it.
      obtain ⟨rfl,b,rfl,known⟩ : it1 = ⟨a',alloc.vec.Vec.len sites⟩ ∧ ∃ b, last1 = some (UScalar.cast .Usize s.section,b) ∧ (b = true → Silent o script (UScalar.cast .Usize s.section)) := by
        refine (fun (h : Every _ fun r : Option (Std.Usize × Bool) × core.ops.range.Range Std.Usize => r.2 = ⟨a',alloc.vec.Vec.len sites⟩ ∧
          ∃ b, r.1 = some (UScalar.cast .Usize s.section,b) ∧ (b = true → Silent o script (UScalar.cast .Usize s.section))) => h _ e4) ?_
        refine Every.either (fun _ => ?_) (fun no => Every.value ⟨rfl,?_⟩)
        rotate_left
        · cases last with
          | none => simp [core.option.Option.is_none_or] at e3; exact absurd e3 no
          | some q =>
            obtain ⟨i,b⟩ := q
            simp [core.option.Option.is_none_or,bald_layout_dyn_scan_noload.filter_sites.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeBoolBool.call_once] at e3
            have : i = UScalar.cast .Usize s.section := by
              by_contra other
              exact no (by rw [← e3]; simpa using fun h => other (UScalar.eq_of_val_eq (by simpa using h)))
            subst this
            exact ⟨b,rfl,cache _ b rfl⟩
        · refine Every.step fun header f1 => Every.step fun b f2 => Every.value ⟨rfl,b,rfl,fun yes => ⟨header,f1,?_⟩⟩
          subst yes
          split at f2
          · exact .inl (by assumption)
          · exact .inr f2
      have cache1 : ∀ i b', some ((UScalar.cast .Usize s.section : Std.Usize),b) = some (i,b') → b' = true → Silent o script i := by
        intro i b' h yes
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact known yes
      refine Every.known (x := (UScalar.cast .Usize s.section,b)) rfl ?_
      refine Every.either (fun no => ?_) (fun yes => ?_)
      · refine Every.either (fun _ => ?_) (fun no' => absurd no no')
        exact Every.known put (Every.known (x := w1) (by first | exact plus1 | simp only [lift,plus2]) (Every.value (keep _ cache1 w1 wv)))
      · have silent := known (by simpa using yes)
        refine Every.either (fun _ => ?_) (fun _ => ?_)
        · refine Every.step fun q _ => Every.step fun cf _ => ?_
          cases cf with
          | Continue rows =>
            refine Every.step fun _ _ => Every.step fun _ _ => Every.step fun row _ => Every.step fun _ _ => Every.step fun (_,_) _ => Every.step fun stays _ => ?_
            refine Every.either (fun _ => ?_) (fun _ => Every.value (drop_ _ cache1 silent))
            exact Every.known put (Every.known (x := w1) (by first | exact plus1 | simp only [lift,plus2]) (Every.value (keep _ cache1 w1 wv)))
          | Break e =>
            refine Every.step fun x run => Every.value fun no => ?_
            simp only at no
            subst no
            cases e with
            | Ok never => exact nomatch never
            | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at run
        · exact Every.either (fun no => absurd no yes) (fun _ => Every.value (drop_ _ cache1 silent))
  exact round sites.val.length 0#usize sites none 0#usize (by simp) rfl (by simp) rfl ⟨by simp,by simp⟩ (by simp) _ run fine
#print axioms silent_sites
end DroppedSites
