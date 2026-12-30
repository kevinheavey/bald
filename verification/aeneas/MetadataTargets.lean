import ExportedSection
import ScanSection
import PartialLoop

/-! What kept metadata names, in the last marking of a GNU link: the section of each symbol that its relocations use. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure SymbolEdge
open PartialLoop
namespace MetadataTargets
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The section that a symbol of file `file` leads to, by the numbers of file and section. A global leads to the section of its definition. -/
def leads (files : List bald_input_types.ObjectFile) (names : bald_gc_state.Names (σ := σ)) (file : Nat) (obj : bald_input_types.ObjectFile) (sym : Nat) :
    Option (Nat × Nat) :=
  if obj.symbols.val.length ≤ sym then none else if sym < obj.first_global.val then (homeOf obj sym).map (file,·)
  else names.ids.val[sym - obj.first_global.val]?.bind fun id => names.globals.val[id.val]?.bind fun g => ExportedSection.sectionOf files g.def

/-- The link drops the section. -/
def Dropped (discarded : List (Option (alloc.vec.Vec Bool))) (n : Nat × Nat) : Prop :=
  ∃ mask, discarded[n.1]? = some (some mask) ∧ mask.val[n.2]? = some true

def spot (s : bald_input_types.InputSectionId) : Nat × Nat := (s.file.val,s.section.val)

/-- What parsing and the binding of names have checked. -/
structure Known (files : List bald_input_types.ObjectFile) (globals : List (bald_resolve_types.Global (σ := σ))) (obj : bald_input_types.ObjectFile) : Prop where
  sound : ScanRows.Sound obj
  symbols : ∀ g ∈ globals, ∀ r, g.def = .Section r → ∃ obj s, files[r.file.val]? = some obj ∧ obj.symbols.val[r.sym.val]? = some s ∧
    (s.st_shndx.val = 0xffff → r.sym.val < obj.shndx_ext.val.length)

private theorem wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp

private theorem narrow {n : Std.Usize} (h : n.val < 2^32) : (UScalar.cast .U32 n : Std.U32).val = n.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h

private theorem element {α : Type} {s : Slice α} {i : Std.Usize} : Gives (Slice.index_usize s i) fun x => s.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

private theorem numbered {a b : Std.Usize} (ha : a.val < 2^32) (hb : b.val < 2^32) :
    Gives (bald_input_types.InputSectionId.from_usize_unchecked a b) fun s => spot s = (a.val,b.val) := by
  have low {n : Std.Usize} (h : n.val < 2^32) : n ≤ UScalar.cast .Usize core.num.U32.MAX := by
    have : n.val ≤ Std.U32.max := by rw [U32.max_eq]; omega
    simp
    exact this.trans_eq (by rw [U32.max_eq,U32.rMax])
  simp only [bald_input_types.InputSectionId.from_usize_unchecked,bald_input_types.FileId.from_usize_unchecked,
    bald_input_types.SectionId.from_usize_unchecked,bald_input_types.InputSectionId.new,lift,bind_ok,Straight.holds _ (low ha),Straight.holds _ (low hb)]
  exact .ret (Prod.ext (narrow ha) (narrow hb))

theorem target_exact {files : Slice bald_input_types.ObjectFile} {names : bald_gc_state.Names (σ := σ)} {file : Std.Usize} {obj : bald_input_types.ObjectFile}
    (few : file.val < 2^32) (known : Known files.val names.globals.val obj) (sym : Std.Usize) :
    Gives (bald_gc_state.relocation_target files names (file,obj) sym) fun o => o.map spot = leads files.val names file.val obj sym.val := by
  have length : (Slice.len obj.symbols).val = obj.symbols.val.length := by simp
  unfold bald_gc_state.relocation_target leads
  dsimp only [uncurry]
  simp only [ge_iff_le,UScalar.le_equiv,UScalar.lt_equiv,length]
  by_cases out : obj.symbols.val.length ≤ sym.val
  · simp only [out,ite_true]; exact .ret rfl
  simp only [out,ite_false]
  by_cases own : sym.val < obj.first_global.val
  · simp only [own,ite_true]
    obtain ⟨o,run,is⟩ := home_exact obj sym (by omega) (known.sound.row _ _ (List.getElem?_eq_getElem (by omega)))
    rw [run,bind_ok,← is]
    cases o with
    | none => simp only [core.option.Try.branch,bind_ok]; exact fun o ran => by cases ok_injective ran; rfl
    | some n =>
      simp only [core.option.Try.branch,bind_ok,bald_input_types.SectionId.index]
      refine .step fun s made => .ret ?_
      have := numbered few (by rw [wide]; exact n.hBounds) s made
      simp only [Option.map_some,this,wide]
  · simp only [own,ite_false]
    refine .step fun i less => ?_
    have less : i.val = sym.val - obj.first_global.val := by
      obtain ⟨j,run,wraps,is⟩ := Straight.minusSize sym obj.first_global (by omega)
      have : j = i := by simpa only [run,lift,wraps,ok.injEq] using less
      exact this ▸ is
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId) names.ids i = ok names.ids.val[i.val]? := rfl
    rw [get,bind_ok,less]
    cases names.ids.val[sym.val - obj.first_global.val]? with
    | none => simp only [core.option.Try.branch,bind_ok]; exact fun o ran => by cases ok_injective ran; rfl
    | some id =>
      simp only [core.option.Try.branch,bind_ok,bald_input_types.GlobalId.index,Option.bind_some]
      refine .step fun g here => ?_
      have here := element g here
      rw [wide] at here
      rw [here,Option.bind_some]
      have named := known.symbols g (List.mem_of_getElem? here)
      obtain ⟨o,run,is⟩ := definition_exact files g.def named
      intro o' ran
      rw [run] at ran
      cases ok_injective ran
      refine Eq.trans is ?_
      clear is run ran here
      revert named
      generalize g.def = d
      intro named
      cases d <;> rfl

private theorem dropped_exact {discarded : Slice (Option (alloc.vec.Vec Bool))} {s : bald_input_types.InputSectionId} :
    Gives (bald_gc_state.is_dropped discarded s) fun b => b = true ↔ Dropped discarded.val (spot s) := by
  unfold bald_gc_state.is_dropped
  simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,bald_input_types.FileId.index,
    bald_input_types.SectionId.index,bind_ok]
  refine .step fun o here => ?_
  have here := element o here
  rw [wide] at here
  cases o with
  | none =>
    refine .ret ⟨fun h => Bool.noConfusion h,?_⟩
    rintro ⟨_,at_,_⟩
    cases (show discarded.val[(spot s).1]? = _ from here).symm.trans at_
  | some mask =>
    refine got.imp fun b there => ?_
    rw [wide] at there
    constructor
    · rintro rfl; exact ⟨mask,here,there⟩
    · rintro ⟨mask',at_,yes⟩
      cases (show discarded.val[(spot s).1]? = _ from here).symm.trans at_
      exact Option.some.inj (there.symm.trans yes)

private theorem rows_at {α : Type} {row : bald_gc_section_scan.Row α} {rows : List α} {rs : List bald_elf_abi.Rela}
    (read : List.Forall₂ (fun x r => row.rela x = ok r) rows rs) {i : Nat} {x : α} (here : rows[i]? = some x) {r} (is : row.rela x = ok r) : rs[i]? = some r := by
  induction read generalizing i with
  | nil => simp at here
  | cons one _ ih =>
    cases i with
    | zero => cases (show some _ = some _ from here); rw [is] at one; rw [ok_injective one]; rfl
    | succ i => exact ih here

private theorem row_at {table : bald_reloc_records.Relocations} {rs} (reads : ScanSection.Reads table rs) (i : Std.Usize) :
    Gives (bald_reloc_records.Relocations.at table i) fun r => rs[i.val]? = some r := by
  unfold bald_reloc_records.Relocations.at bald_reloc_records.Relocations.get
  cases table with
  | Full rows =>
    simp only [show core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) rows i = ok rows.val[i.val]? from rfl,bind_ok]
    cases h : rows.val[i.val]? with
    | none => intro r ran; simp [core.option.Option.copied,core.option.Option.expect] at ran
    | some x =>
      intro r ran
      have : x = r := by simpa [core.option.Option.copied,core.option.Option.expect] using ran
      exact rows_at reads h (this ▸ rfl)
  | Compact rows =>
    simp only [show core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_reloc_records.CompactRela) rows i = ok rows.val[i.val]? from rfl,bind_ok]
    cases h : rows.val[i.val]? with
    | none => intro r ran; simp [core.option.Option.map,core.option.Option.expect] at ran
    | some x =>
      intro r ran
      simp only [core.option.Option.map] at ran
      obtain ⟨o,one,two⟩ := bound ran
      obtain ⟨y,decode,rest⟩ := bound one
      cases ok_injective rest
      have : y = r := by simpa [core.option.Option.expect] using two
      exact rows_at reads h (this ▸ decode)

private theorem count {table : bald_reloc_records.Relocations} {rs} (reads : ScanSection.Reads table rs) :
    ∃ n, bald_reloc_records.Relocations.len table = ok n ∧ n.val = rs.length := by
  cases table with
  | Full rows => exact ⟨_,rfl,by simpa using List.Forall₂.length_eq reads⟩
  | Compact rows => exact ⟨_,rfl,by simpa using List.Forall₂.length_eq reads⟩

private theorem kept_exact {files : Slice bald_input_types.ObjectFile} {names : bald_gc_state.Names (σ := σ)} {file : Std.Usize} {obj : bald_input_types.ObjectFile}
    (few : file.val < 2^32) (known : Known files.val names.globals.val obj) (r : bald_elf_abi.Rela) (discarded : Slice (Option (alloc.vec.Vec Bool))) :
    Gives (bald_gc_state.kept_target files names (file,obj) r discarded) fun o => ∀ n, (∃ s, o = some s ∧ spot s = n) ↔
      leads files.val names file.val obj (ScanRows.symbolOf r) = some n ∧ ¬Dropped discarded.val n := by
  unfold bald_gc_state.kept_target
  obtain ⟨i,run,is⟩ := ScanRows.sym_exact r
  simp only [run,bind_ok,lift]
  refine .step fun o found => ?_
  have found := target_exact few known _ o found
  rw [wide,is] at found
  rw [← found]
  cases o with
  | none =>
    simp only [core.option.Try.branch,bind_ok]
    intro o ran
    cases ok_injective ran
    simp
  | some t =>
    simp only [core.option.Try.branch,bind_ok]
    refine .step fun b drop => ?_
    have drop := dropped_exact b drop
    cases b with
    | true => exact .ret fun n => ⟨fun ⟨_,no,_⟩ => (by cases no),fun ⟨eq,no⟩ => absurd (Option.some.inj eq ▸ drop.mp rfl) no⟩
    | false =>
      refine .ret fun n => ⟨?_,fun ⟨eq,_⟩ => ⟨t,rfl,Option.some.inj eq⟩⟩
      rintro ⟨_,eq,rfl⟩
      cases eq
      exact ⟨rfl,fun yes => by cases drop.mpr yes⟩

/-- The section of each symbol that the relocations use is added, but for those that the link drops, and nothing else. -/
theorem metadata_exact {files : Slice bald_input_types.ObjectFile} {names : bald_gc_state.Names (σ := σ)} {file : Std.Usize} {obj : bald_input_types.ObjectFile}
    (few : file.val < 2^32) (known : Known files.val names.globals.val obj) {table : bald_reloc_records.Relocations} {rs} (reads : ScanSection.Reads table rs)
    (discarded : Slice (Option (alloc.vec.Vec Bool))) (roots : alloc.vec.Vec bald_input_types.InputSectionId) :
    Gives (bald_gc_state.metadata_targets files names (file,obj) table discarded roots) fun w => ∀ n, (∃ s ∈ w.val, spot s = n) ↔
      (∃ s ∈ roots.val, spot s = n) ∨ (∃ r ∈ rs, leads files.val names file.val obj (ScanRows.symbolOf r) = some n) ∧ ¬Dropped discarded.val n := by
  obtain ⟨total,run,length⟩ := count reads
  unfold bald_gc_state.metadata_targets bald_gc_state.metadata_targets_loop
  simp only [run,bind_ok]
  refine .loops (fun x => x.1.end = total ∧ x.1.start.val ≤ rs.length ∧ ∀ n, (∃ s ∈ x.2.val, spot s = n) ↔
    (∃ s ∈ roots.val, spot s = n) ∨ (∃ r ∈ rs.take x.1.start.val, leads files.val names file.val obj (ScanRows.symbolOf r) = some n) ∧ ¬Dropped discarded.val n)
    (fun x here => ?_) ⟨rfl,Nat.zero_le _,by simp⟩
  obtain ⟨⟨a,e⟩,w⟩ := x
  obtain ⟨rfl,inside,so_far⟩ := here
  dsimp only at inside so_far length
  unfold bald_gc_state.metadata_targets_loop.body
  by_cases more : a.val < e.val
  · obtain ⟨next,one,step⟩ := LoopRounds.number a e more
    simp only [step,bind_ok,uncurry]
    refine .step fun r read => ?_
    have here := row_at reads a r read
    have grown : rs.take next.val = rs.take a.val ++ [r] := by rw [one,List.take_add_one,here]; rfl
    refine .step fun o kept => ?_
    have kept := kept_exact few known r discarded o kept
    have joined (w' : List bald_input_types.InputSectionId) (is : ∀ n, (∃ s ∈ w', spot s = n) ↔ (∃ s ∈ w.val, spot s = n) ∨ ∃ s, o = some s ∧ spot s = n) :
        ∀ n, (∃ s ∈ w', spot s = n) ↔ (∃ s ∈ roots.val, spot s = n) ∨
          (∃ r ∈ rs.take next.val, leads files.val names file.val obj (ScanRows.symbolOf r) = some n) ∧ ¬Dropped discarded.val n := by
      intro n
      rw [is,so_far,kept,grown]
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left,or_assoc]
    cases o with
    | none => exact .ret ⟨rfl,by dsimp only; omega,joined _ fun n => by simp⟩
    | some t =>
      refine .step fun w' push => .ret ⟨rfl,by dsimp only; omega,joined _ fun n => ?_⟩
      rw [pushed w' push]
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left,Option.some.injEq]
      constructor
      · rintro (h | h); exacts [.inl h,.inr ⟨t,rfl,h⟩]
      · rintro (h | ⟨_,rfl,h⟩); exacts [.inl h,.inr h]
  · simp only [LoopRounds.noNumber a e more,bind_ok,uncurry]
    refine .ret ?_
    dsimp only
    rwa [List.take_of_length_le (by omega)] at so_far

#print axioms target_exact
#print axioms metadata_exact
end MetadataTargets
