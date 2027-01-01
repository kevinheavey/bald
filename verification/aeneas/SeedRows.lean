import SymbolKinds
import ClaimRows
import PartialLoop
import ParLaws
import ParseRun

/-! The strong references that `collect_object_seed` queues before the scan of the archives: one for each undefined global symbol of an object
whose name is in the table. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_elf_abi (Sym)
open bald_resolve_extract_pipeline.bald_input_types (ObjectFile)
open bald_resolve_extract_pipeline.bald_input_facts.member (GsymMeta)
open bald_resolve_extract_pipeline.bald_resolve_lazy_table (LazyTable EntryRef)
open bald_resolve_extract_pipeline.bald_resolve_extract_queue (QueueEntry)
namespace SeedRows
open PartialLoop (bound)
open AppendRows (Gives)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Seed := bald_resolve_extract_seed_inputs.FileSeed
private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- What a symbol with the entry `e` adds to the queue: a strong undefined one adds its reference. -/
def Adds (t : LazyTable) (file : Std.Usize) (s : Sym) (e : EntryRef) (qs : List QueueEntry) : Prop :=
  if s.st_shndx.val = 0 ∧ s.st_info.val / 16 ≠ 2 then ∃ q, QueueEntry.reference_from t e file = ok q ∧ qs = [{ q with «local» := s.st_other &&& 3#u8 != 0#u8 }] else qs = []

abbrev DefinitionSeed := bald_resolve_extract_seed_inputs.DefinitionSeed

/-- How strong the definition of a symbol is. -/
def strength (s : Sym) : bald_resolve_lazy_table.Definition := if s.st_info.val / 16 = 2 then .Weak else .Real

/-- What a definition with the entry `e` adds. If the file comes before the first archive member with the name, it is one of the definitions that Bald
puts into the table before the scan (`ds`). Otherwise its name is one of those behind archives (`es`). -/
def Marks (t : LazyTable) (file : Std.Usize) (s : Sym) (e : EntryRef) (es : List EntryRef) (ds : List DefinitionSeed) : Prop :=
  if s.st_shndx.val = 0 then es = [] ∧ ds = [] else ∃ found m d, e.as_match t = ok found ∧ found.member.index = ok m ∧
    bald_resolve_extract_seed_inputs.DefinitionSeed.new found (strength s) = ok d ∧ es = (if file.val < m.val then [] else [e]) ∧ ds = if file.val < m.val then [d] else []

/-- What symbols add to the queue, to the names behind archives, and to the definitions for the table. -/
structure Added where
  queue : List QueueEntry
  names : List EntryRef
  raises : List DefinitionSeed

/-- One after the other. -/
def Added.all (l : List Added) : Added := ⟨(l.map (·.queue)).flatten, (l.map (·.names)).flatten, (l.map (·.raises)).flatten⟩

theorem Added.all_nil : Added.all [] = ⟨[], [], []⟩ := rfl
theorem Added.all_cons (a : Added) (l : List Added) : Added.all (a :: l) = ⟨a.queue ++ (Added.all l).queue, a.names ++ (Added.all l).names, a.raises ++ (Added.all l).raises⟩ := by simp [Added.all]
theorem Added.all_append (a b : List Added) : Added.all (a ++ b) = ⟨(Added.all a).queue ++ (Added.all b).queue, (Added.all a).names ++ (Added.all b).names, (Added.all a).raises ++ (Added.all b).raises⟩ := by simp [Added.all]

/-- The seed gets this. The names of the reports stay. -/
structure Gets (seed seed' : Seed) (a : Added) : Prop where
  trace : seed'.trace = seed.trace
  queue : seed'.queue.val = seed.queue.val ++ a.queue
  names : seed'.shadows.val = seed.shadows.val ++ a.names
  raises : seed'.definitions.val = seed.definitions.val ++ a.raises

/-- Nothing but the queue, the names behind archives, the definitions and the names of the reports is looked at here. -/
def Kept (seed seed' : Seed) : Prop := seed'.queue = seed.queue ∧ seed'.trace = seed.trace ∧ seed'.shadows = seed.shadows ∧ seed'.definitions = seed.definitions

theorem weak_keeps {t : LazyTable} {file : Std.Usize} {e : EntryRef} {l : Bool} {seed seed' : Seed} (run : bald_resolve_extract_seed_inputs.weak_reference t file e l seed = ok seed') : Kept seed seed' := by
  unfold bald_resolve_extract_seed_inputs.weak_reference at run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    split at run
    · obtain ⟨_, _, run⟩ := bound run
      cases ok_inj run; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases ok_inj run; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases ok_inj run; exact ⟨rfl, rfl, rfl, rfl⟩

/-- What a definition adds. -/
theorem define_marks {t : LazyTable} {file : Std.Usize} {e : EntryRef} {d} {seed seed' : Seed} (run : bald_resolve_extract_seed_inputs.define t file e d seed = ok seed') :
    ∃ found m r, e.as_match t = ok found ∧ found.member.index = ok m ∧ bald_resolve_extract_seed_inputs.DefinitionSeed.new found d = ok r ∧
      Gets seed seed' ⟨[], if file.val < m.val then [] else [e], if file.val < m.val then [r] else []⟩ := by
  unfold bald_resolve_extract_seed_inputs.define at run
  obtain ⟨found, h1, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨m, h2, run⟩ := bound run
  refine ⟨found, m, _, h1, h2, rfl, ?_⟩
  split at run
  · rename_i before
    obtain ⟨_, made, run⟩ := bound run
    cases ok_inj made
    obtain ⟨_, pushed, run⟩ := bound run
    cases ok_inj run
    exact ⟨rfl, by simp, by rw [ite_eq_left (show file.val < m.val from before)]; simp, (PartialLoop.pushed _ pushed).trans (by simp [show file.val < m.val from before])⟩
  · rename_i behind
    obtain ⟨_, pushed, run⟩ := bound run
    cases ok_inj run
    exact ⟨rfl, by simp, by rw [ite_eq_right (show ¬ file.val < m.val from behind)]; exact PartialLoop.pushed _ pushed,
      by simp [show ¬ file.val < m.val from behind]⟩

theorem push_adds {q : QueueEntry} {n : Slice Std.U8} {seed seed' : Seed} (run : bald_resolve_extract_seed_inputs.FileSeed.push seed q n = ok seed') :
    Gets seed seed' ⟨[q], [], []⟩ := by
  unfold bald_resolve_extract_seed_inputs.FileSeed.push at run
  obtain ⟨v, pushed, run⟩ := bound run
  have is := PartialLoop.pushed _ pushed
  split at run
  · obtain ⟨_, _, run⟩ := bound run
    cases ok_inj run; exact ⟨rfl, is, by simp, by simp⟩
  · cases ok_inj run; exact ⟨rfl, is, by simp, by simp⟩

/-- **One symbol adds its reference to the queue, or its name to those behind archives.** It is no COMMON symbol. -/
theorem record_exact {t : LazyTable} {file : Std.Usize} {s : Sym} {n : Slice Std.U8} {e : EntryRef} {seed seed' : Seed} (plain : s.st_shndx.val ≠ 0xfff2)
    (run : bald_resolve_extract_seed_inputs.record_object_hit false t file s n e seed = ok seed') :
    ∃ a, Gets seed seed' a ∧ Adds t file s e a.queue ∧ Marks t file s e a.names a.raises := by
  obtain ⟨b, bind_, weak⟩ := SymbolKinds.binding_exact s
  unfold bald_resolve_extract_seed_inputs.record_object_hit at run
  have run := (ite_eq_right (by decide)).symm.trans run
  have run := (Straight.pass (SymbolKinds.undef_exact s) _).symm.trans run
  by_cases u : s.st_shndx.val = 0
  · have run := (ite_eq_left (by simpa using u)).symm.trans run
    have run := (Straight.pass bind_ _).symm.trans run
    by_cases w : s.st_info.val / 16 = 2
    · have run := (ite_eq_right (by rw [weak.mpr w]; simp)).symm.trans run
      obtain ⟨_, _, run⟩ := bound run
      have kept := weak_keeps run
      exact ⟨⟨[], [], []⟩, ⟨kept.2.1, by simp [kept.1], by simp [kept.2.2.1], by simp [kept.2.2.2]⟩, by unfold Adds; rw [ite_eq_right fun h => h.2 w], by unfold Marks; rw [ite_eq_left u]; exact ⟨rfl, rfl⟩⟩
    · have run := (ite_eq_left (by have : b ≠ bald_elf_types.STB_WEAK := fun h => w (weak.mp h); simpa [bne_iff_ne] using this)).symm.trans run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨i, other, run⟩ := bound run
      cases ok_inj other
      obtain ⟨q, made, run⟩ := bound run
      have pushed := push_adds run
      refine ⟨⟨[_], [], []⟩, ⟨pushed.trace, pushed.queue, pushed.names, pushed.raises⟩, ?_, by unfold Marks; rw [ite_eq_left u]; exact ⟨rfl, rfl⟩⟩
      unfold Adds
      rw [ite_eq_left ⟨u, w⟩]
      exact ⟨q, made, rfl⟩
  · have run := (ite_eq_right (by simpa using u)).symm.trans run
    have run := (Straight.pass (SymbolKinds.common_exact s) _).symm.trans run
    have run := (ite_eq_right (by simpa using plain)).symm.trans run
    obtain ⟨b', bind', run⟩ := bound run
    cases ok_inj (bind_.symm.trans bind')
    obtain ⟨d, which, run⟩ := bound run
    have is : d = strength s := by
      unfold strength
      split at which <;> rename_i w <;> cases ok_inj which
      · rw [ite_eq_left (weak.mp (by simpa using w))]
      · rw [ite_eq_right fun h => w (by simpa using weak.mpr h)]
    subst is
    obtain ⟨found, m, r, h1, h2, h3, gets⟩ := define_marks run
    exact ⟨_, gets, by unfold Adds; rw [ite_eq_right fun h => u h.1], by unfold Marks; rw [ite_eq_right u]; exact ⟨found, m, r, h1, h2, h3, rfl, rfl⟩⟩

/-! ### The global symbols of an object -/
abbrev Keys := bald_input_name.NameHashKeys

/-- Global symbol `i` of the object: its name, and what it adds. A name without an entry adds nothing. -/
def Global (t : LazyTable) (keys : Keys) (obj : ObjectFile (σ := σ)) (file : Std.Usize) (fg i : Nat) (a : Added) : Prop :=
  ∃ (j : Std.Usize) (s : Sym) (n : Slice Std.U8) (h c : Std.U64), j.val = fg + i ∧ obj.symbols.val[j.val]? = some s ∧ ObjectFile.sym_name_hashed2_at (σ := σ) obj keys j = ok (n, h, c) ∧
    ((LazyTable.may_contain t h = ok false ∧ a = ⟨[], [], []⟩) ∨ (∃ o, t.entry h c n.len = ok o ∧ match o with | none => a = ⟨[], [], []⟩ | some e => Adds t file s e a.queue ∧ Marks t file s e a.names a.raises))

/-- The metadata of an object has the hashes of its global names. -/
def Hashed (keys : Keys) (obj : ObjectFile (σ := σ)) (fg : Std.Usize) (metadata : Slice GsymMeta) : Prop :=
  ∀ (i j : Std.Usize) m, metadata.val[i.val]? = some m → j.val = fg.val + i.val → ∀ s, obj.symbols.val[j.val]? = some s → ∃ n c, ObjectFile.sym_name_hashed2_at (σ := σ) obj keys j = ok (n, m.h, c)

theorem scan_loop {t : LazyTable} {keys : Keys} {obj : ObjectFile (σ := σ)} {file fg : Std.Usize} {metadata : Slice GsymMeta} (hashed : Hashed keys obj fg metadata)
    (plain : ∀ s ∈ obj.symbols.val, s.st_shndx.val ≠ 0xfff2) {it : core.ops.range.Range Std.Usize} {is : List Std.Usize} (gives : Gives ServeStep.range it is)
    (inside : ∀ i ∈ is, fg.val + i.val < obj.symbols.val.length) :
    ∀ {v v1 v2 o b b1 v3 v4 v5 v6 v7 b2 b3 b4 v8 v9 v10 r}, bald_resolve_extract_seed_inputs.scan_symbols_loop (σ := σ) false obj it keys file obj.cache_record obj.e_machine
      obj.elf32 obj.big_endian obj.e_flags obj.origin obj.name_flags obj.section_features obj.common_storage obj.has_deplibs obj.attributes_section obj.first_global
      obj.local_frames obj.relas obj.alloc_rela_count obj.copied_bytes obj.section_sizes obj.merge_bytes obj.versioned_globals obj.symbol_features obj.has_merge_symbol obj.may_have_link_order
      obj.unknown_alloc_type obj.nonalloc_relocations obj.decompressed t v v1 v2 o b b1 v3 v4 v5 v6 v7 b2 b3 b4 v8 v9 v10 fg metadata = ok r →
      r.2.2.2.2.2.1 = b1 ∧ ∃ qss, r.2.2.2.2.2.2.1.val = v3.val ++ (Added.all qss).queue ∧ r.2.2.2.2.2.2.2.2.1.val = v5.val ++ (Added.all qss).names ∧ r.2.1.val = v1.val ++ (Added.all qss).raises ∧ List.Forall₂ (Global t keys obj file fg.val) (is.map (·.val)) qss := by
  induction gives with
  | none stop =>
    intro v v1 v2 o b b1 v3 v4 v5 v6 v7 b2 b3 b4 v8 v9 v10 r run
    unfold bald_resolve_extract_seed_inputs.scan_symbols_loop at run
    obtain ⟨c, one, rest⟩ := AppendRows.loop_ok run
    dsimp only at one
    unfold bald_resolve_extract_seed_inputs.scan_symbols_loop.body at one
    have one := (Straight.pass stop _).symm.trans one
    cases ok_inj one
    have rest : _ = r := rest
    subst rest
    exact ⟨rfl, [], by simp [Added.all_nil], by simp [Added.all_nil], by simp [Added.all_nil], .nil⟩
  | @some it it' i is step _ ih =>
    intro v v1 v2 o b b1 v3 v4 v5 v6 v7 b2 b3 b4 v8 v9 v10 r run
    unfold bald_resolve_extract_seed_inputs.scan_symbols_loop at run
    obtain ⟨c, one, rest⟩ := AppendRows.loop_ok run
    dsimp only at one
    unfold bald_resolve_extract_seed_inputs.scan_symbols_loop.body at one
    have one := (Straight.pass step _).symm.trans one
    have lt := inside i (by simp)
    have next := @ih fun i h => inside i (by simp [h])
    unfold bald_resolve_extract_seed_inputs.scan_symbols_loop at next
    obtain ⟨meta_, got, one⟩ := bound one
    have got : metadata.val[i.val]? = meta_ := ok_inj got
    obtain ⟨hash, hs, one⟩ := bound one
    have called : ∃ (j : Std.Usize) (s : Sym) (n : Slice Std.U8) (c : Std.U64), j.val = fg.val + i.val ∧ obj.symbols.val[j.val]? = some s ∧ ObjectFile.sym_name_hashed2_at (σ := σ) obj keys j = ok (n, hash, c) := by
      obtain ⟨j, ej⟩ : ∃ j : Std.Usize, j.val = fg.val + i.val := by
        obtain ⟨j, _, h2⟩ := Straight.result (Std.Usize.add_spec (x := fg) (y := i) (by have := obj.symbols.property; scalar_tac))
        exact ⟨j, by scalar_tac⟩
      have here : obj.symbols.val[j.val]? = some (obj.symbols.val[j.val]'(by omega)) := List.getElem?_eq_getElem _
      cases meta_ with
      | none =>
        obtain ⟨j', add', hs⟩ := bound hs
        have : j' = j := UScalar.eq_of_val_eq ((show j'.val = fg.val + i.val by sum add' under (Slice.len obj.symbols)).trans ej.symm)
        subst this
        obtain ⟨⟨n, h, c⟩, read, hs⟩ := bound hs
        cases ok_inj hs
        exact ⟨j', _, n, c, ej, here, read⟩
      | some m =>
        cases ok_inj hs
        obtain ⟨n, c, read⟩ := hashed i j m got ej _ here
        exact ⟨j, _, n, c, ej, here, read⟩
    obtain ⟨j, s, n, cf, ej, here, read⟩ := called
    obtain ⟨maybe, bloom, one⟩ := bound one
    cases maybe with
    | false =>
      cases ok_inj one
      obtain ⟨h1, qss, h2, h3, h4, each⟩ := next rest
      exact ⟨h1, ⟨[], [], []⟩ :: qss, by rw [h2, Added.all_cons]; simp, by rw [h3, Added.all_cons]; simp, by rw [h4, Added.all_cons]; simp, .cons ⟨j, s, n, hash, cf, ej, here, read, .inl ⟨bloom, rfl⟩⟩ each⟩
    | true =>
      have one := (ite_eq_left rfl).symm.trans one
      obtain ⟨j1, add, one⟩ := bound one
      have : j1 = j := UScalar.eq_of_val_eq ((show j1.val = fg.val + i.val by sum add under (Slice.len obj.symbols)).trans ej.symm)
      subst this
      obtain ⟨s', at_, one⟩ := bound one
      have : s' = s := by
        have own : Slice.index_usize obj.symbols j1 = ok s := by
          unfold Slice.index_usize
          rw [show obj.symbols[j1]? = some s from here]
        exact ok_inj (at_.symm.trans own)
      subst this
      first
        | replace one := (Straight.pass read _).symm.trans one
        | (obtain ⟨j2, add2, one2⟩ := bound one
           have : j2 = j1 := UScalar.eq_of_val_eq ((show j2.val = fg.val + i.val by sum add2 under (Slice.len obj.symbols)).trans ej.symm)
           subst this
           replace one := (Straight.pass read _).symm.trans one2)
      obtain ⟨found, look, one⟩ := bound one
      cases found with
      | none =>
        cases ok_inj one
        obtain ⟨h1, qss, h2, h3, h4, each⟩ := next rest
        exact ⟨h1, ⟨[], [], []⟩ :: qss, by rw [h2, Added.all_cons]; simp, by rw [h3, Added.all_cons]; simp, by rw [h4, Added.all_cons]; simp, .cons ⟨_, s', n, hash, cf, ej, here, read, .inr ⟨none, look, rfl⟩⟩ each⟩
      | some e =>
        obtain ⟨seed, added, one⟩ := bound one
        cases ok_inj one
        obtain ⟨a, ⟨t1, t2, t3, t4⟩, adds⟩ := record_exact (plain _ (List.mem_of_getElem? here)) added
        obtain ⟨h1, qss, h2, h3, h4, each⟩ := next rest
        exact ⟨h1.trans t1, a :: qss, by rw [h2, t2, Added.all_cons]; simp, by rw [h3, t3, Added.all_cons]; simp, by rw [h4, t4, Added.all_cons]; simp, .cons ⟨_, s', n, hash, cf, ej, here, read, .inr ⟨some e, look, adds⟩⟩ each⟩

/-- The first global symbol. -/
def first (obj : ObjectFile (σ := σ)) : Nat := min obj.first_global.val obj.symbols.val.length

omit [Calls σ] in
theorem first_exact (obj : ObjectFile (σ := σ)) : (core.cmp.impls.OrdUsize.min obj.first_global (Slice.len obj.symbols)).val = first obj := by
  simp only [core.cmp.impls.OrdUsize.min, first]
  (split <;> simp_all [Slice.len]); omega

/-- What is known of an object: no COMMON symbols, its metadata has the hashes of its names, and the bounds of the chunks of its symbols don't wrap. -/
structure Object_ (keys : Keys) (obj : ObjectFile (σ := σ)) : Prop where
  plain : ∀ s ∈ obj.symbols.val, s.st_shndx.val ≠ 0xfff2
  room : obj.symbols.val.length + 2^15 ≤ Std.Usize.max
  hashed : ∀ metadata, ObjectFile.gsym_meta_all (σ := σ) obj = ok metadata → ∀ fg : Std.Usize, fg.val = first obj → Hashed keys obj fg metadata

theorem scanned {t : LazyTable} {keys : Keys} {obj : ObjectFile (σ := σ)} (known : Object_ keys obj) {file lo hi : Std.Usize} (order : lo.val ≤ hi.val) (inside : first obj + hi.val ≤ obj.symbols.val.length)
    {seed seed' : Seed} (run : bald_resolve_extract_seed_inputs.scan_symbols (σ := σ) false keys file obj t ⟨lo, hi⟩ seed = ok seed') :
    ∃ qss, Gets seed seed' (Added.all qss) ∧ List.Forall₂ (Global t keys obj file (first obj)) (List.range' lo.val (hi.val - lo.val)) qss := by
  unfold bald_resolve_extract_seed_inputs.scan_symbols at run
  have run := (Straight.pass rfl _).symm.trans run
  obtain ⟨metadata, read, run⟩ := bound run
  obtain ⟨r, loop_, run⟩ := bound run
  have fg := first_exact obj
  obtain ⟨is, gives, vals⟩ := ClaimRows.range_gives hi (hi.val - lo.val) lo (by omega)
  obtain ⟨h1, qss, h2, h3, h4, each⟩ := scan_loop (known.hashed _ read _ fg) known.plain gives (fun i hi' => by
    have : i.val ∈ List.range' lo.val (hi.val - lo.val) := vals ▸ List.mem_map_of_mem hi'
    rw [List.mem_range'_1] at this
    omega) loop_
  cases ok_inj run
  rw [vals, fg] at each
  exact ⟨qss, ⟨h1, h2, h3, h4⟩, each⟩
#print axioms scanned
end SeedRows
