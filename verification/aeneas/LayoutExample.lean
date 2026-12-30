import LayoutOrdinary
import DefaultPlacesExample
/-! The assumptions of `LayoutOrdinary.claimed` about the sections of a link hold together: here they are for a small program with a note, code, thread-local
data, other data and `.bss`. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
set_option maxRecDepth 4000
namespace LayoutExample
export Sample (made note text tdata data bss outs outs_ each names no_slots asked no_header plain plains short)
export DefaultOrderExample (inputs names_ link ranks)
export DefaultPlacesExample (options grouping ready)
open LoadStage LayoutStage LayoutOrdinary OrdinaryStage
open LayoutPlaces (Use Suits)
open SystemLink.Stages (LayoutImage Setting)

/-- What the sections are for. -/
def uses : Nat → Use
  | 2 => { change := .early, head := 0 }
  | 3 | 4 => { change := .always, head := 0 }
  | _ => { change := .never, head := 0 }

theorem used (now : Bool) : Uses now (options now) uses outs := by
  obtain ⟨a,b,c,d,e⟩ := names
  -- Each of the five sections with its number.
  have pick {P : Nat → Step.Section → Prop} (p0 : P 0 note) (p1 : P 1 text) (p2 : P 2 tdata) (p3 : P 3 data) (p4 : P 4 bss) : ∀ (k : Nat) s, outs.val[k]? = some s → P k s := by
    rw [outs_]
    intro k s f
    match k,f with
    | 0,f => cases f; exact p0
    | 1,f => cases f; exact p1
    | 2,f => cases f; exact p2
    | 3,f => cases f; exact p3
    | 4,f => cases f; exact p4
    | k+5,f => simp at f
  refine ⟨pick ?_ ?_ ?_ ?_ ?_,⟨fun k o f => ?_,fun k o f => ?_⟩,each ?_ ?_ ?_ ?_ ?_⟩
  · exact fun _ _ => ⟨false,no_slots rfl,.still (.inl rfl)⟩
  · exact fun _ _ => ⟨false,no_slots rfl,.still (.inl rfl)⟩
  · exact fun _ _ => ⟨false,no_slots rfl,.early rfl (by decide) (.inr rfl) (.inl ⟨by decide,by rw [c]; decide⟩)⟩
  · exact fun _ _ => ⟨false,no_slots rfl,.data rfl (by decide) (by rw [d]; decide)⟩
  · exact fun _ _ => ⟨false,no_slots rfl,.data rfl (by decide) (by rw [e]; decide)⟩
  · obtain ⟨s,g,rfl⟩ : ∃ s, outs.val[k]? = some s ∧ staged s = o := by simpa using f
    exact pick (P := fun k s => (staged s).flags.val.testBit 1 → (uses k).change ≠ .never → (staged s).flags.val.testBit 0) (by decide) (by decide) (by decide) (by decide) (by decide) k s g
  · obtain ⟨s,g,rfl⟩ : ∃ s, outs.val[k]? = some s ∧ staged s = o := by simpa using f
    exact pick (P := fun k s => (staged s).flags.val.testBit 1 → (uses k).change = .never → (staged s).sh_type.val ≠ 8 → ¬(staged s).flags.val.testBit 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) k s g
  · rw [a]; exact fun h => absurd h (by decide)
  · rw [b]; exact fun h => absurd h (by decide)
  · rw [c]; exact fun h => absurd h (by decide)
  · rw [d]; exact fun h => absurd h (by decide)
  · exact fun _ => rfl

/-! ## The runs

The rest of the assumptions are about what the functions return, so here they run. -/

def value {α : Type} (r : Result α) : Option α := match r.match with
  | .ok x => some x
  | _ => none

def sectionOf (s : Step.Section) : bald_output_program_headers.bald_layout_merge_types.OutputSection :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma
    offset := s.offset, rank := s.rank, mbind_node := s.mbind_node, inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata
    script_input_policy := s.script_input_policy }

/-- All runs one after the other, as the drivers of an ordinary link call them. The result says for each assumption about the runs, and then for each condition of
the claim, whether it holds. -/
def image (now : Bool) : Option (List (String × Bool)) := do
  let o := options now
  let (order,sorted) : alloc.vec.Vec OrderCalls.Given.Id × Slice OrderCalls.Given.Section ← value (bald_layout_default_order.arrange (σ := Unit) ranks (over OrderCalls.given outs) (link now) 62#u16 false ())
  let outs' : Slice Step.Section := over OrderCalls.taken sorted
  let v : alloc.vec.Vec Seg.Segment ← value (bald_layout_segments.default_segments (over grouped outs') order.slice grouping)
  let (loads,relaxed) ← value (bald_layout_segments.build_load_segments () (over grouped outs') order.slice (.Normal,.X86_64,false) true 4096#u64 (.from [] (by scalar_tac)) (false,false,false) (false,none,true,o.base))
  let (r,outs₂) ← value (bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given outs') order.slice (DefaultCalls.vec DefaultCalls.back v) o)
  let A ← match r with
    | .Ok (a : bald_layout_default_addresses.Addresses) => some a
    | .Err _ => none
  let final_ : Slice Step.Section := over DefaultCalls.taken outs₂
  let (thread,pointer) : Option bald_layout_segments.bald_layout_types.TlsInfo × Std.U64 ← value (bald_layout_segments.tls_layout_in (over grouped final_) .X86_64 4096#u64 (false,.from [] (by scalar_tac)))
  let has ← value (bald_layout_segments.has_tls_sections_in (over grouped outs') false)
  let groups : alloc.vec.Vec NoteGroups.Group ← value (bald_layout_note_groups.note_groups (over grouped_ outs') order.slice (none,.from [] (by scalar_tac)) (.from [] (by scalar_tac)))
  let notes ← groups.val.mapM fun g => value (bald_layout_note_groups.note_segment (over grouped_ final_) order.slice g)
  let segments := A.segments.slice
  let l : bald_output_program_headers.ElfHeaderLayout := {
    paged := true, arch := .X86_64, output_machine := 62#u16, osabi := 0#u8, abi_version := 0#u8, lld := false, pie := false, gnu_pie_executable := false, entry_addr := 0#u64, e_flags := 0#u32
    phnum := 0#u64, spare_program_headers := 0#u64, script_phdrs := none, dynamic := none, base := A.base, outsecs := over sectionOf final_
    segments := over (fun g => ⟨g.flags,g.first,g.last,g.vaddr,g.paddr,g.offset,g.filesz,g.memsz,g.align⟩) segments
    load_align := 4096#u64, phdr := false, relro := if A.relro.size.val = 0 then none else some ⟨A.relro.offset,A.relro.address,A.relro.size⟩, gnu_property_sec := none
    note_segments := if h : notes.length ≤ Std.Usize.max then .from (notes.map fun n => ⟨n.offset,n.address,n.size,n.align⟩) (by simpa using h) else .from [] (by scalar_tac)
    eh_hdr_sec := none, sframe_sec := none, tls := thread.map fun t => ⟨t.vaddr,t.paddr,t.offset,t.filesz,t.memsz,t.align⟩, stack_exec := false, gnu_stack := some 0#u64, openbsd_nobtcfi := false
    openbsd_wxneeded := false, s390_pgste := false }
  let l := { l with phnum := ⟨BitVec.ofNat 64 (HeaderKinds.total l)⟩ }
  let rows : List HeaderRows.Phdr ← match ← value (bald_output_program_headers.program_headers l) with
    | .Ok rows => some rows.val
    | .Err _ => none
  let i : LayoutImage := { places := (final_.val.map fun s => LayoutPlaces.place (staged s)).toArray, headers := rows.map LayoutHeaders.shown, finish := A.file.val, pointer := pointer.val }
  let q : Setting := { shared := false, moves := false, page := 4096, relro := true, now, stack := some false }
  let top := A.memory.val + ((outs'.val.map LoadCosts.hang).sum + o.word.val)
  let shape (g : Seg.Segment) := (g.flags.val,g.first.val,g.last.val)
  some ([("the driver's LOADs",loads.val.map shape == v.val.map shape && !relaxed),("memory",decide (A.memory.val < 2^47)),("threads",outs'.val.all fun s => s.flags.val &&& 1024 == 0 || decide (top + s.align.val ≤ 2^47)),
    ("thread-local block",has == thread.isSome),("thread-local inputs",outs.val.all fun s => s.flags.val &&& 1024 == 0 || (TlsStage.view (staged s)).inputs || decide (s.sh_type.val = 8)),
    ("protected zeros",outs'.val.all fun s => !RelroNames.kept (bytes s.name) s.flags.val s.sh_type.val s.rank.val now false || !decide (s.sh_type.val = 8)),
    ("room for headers",decide (64 + 56 * i.headers.length ≤ o.headers.val)),("segments",!segments.val.isEmpty),("rows",rows.length == l.phnum.val),("kinds",rows.length == 7)] ++ i.parts q (LayoutPlaces.rooms uses (outs.val.map staged)) [])

-- All of it holds, for a program with lazy binding and for `-z now`.
#guard (image false).any fun l => l.length == 27 && l.all (·.2)
#guard (image true).any fun l => l.length == 27 && l.all (·.2)

/-- **`claimed` applies to this link**: its assumptions about the sections, the options and the functions behind them hold together. -/
theorem applies (now : Bool) : ∃ T : Step.Section → bald_layout_builtin_step.plain.Traits,
    ∃ (order : alloc.vec.Vec OrderCalls.Given.Id) (outs' : Slice Step.Section),
      bald_layout_default_order.arrange (σ := Unit) ranks (over OrderCalls.given outs) (link now) 62#u16 false () = ok (order,over OrderCalls.given outs') ∧
      ∀ (v : alloc.vec.Vec Seg.Segment) (g : alloc.vec.Vec DefaultCalls.Given.Segment) A outs₂,
        bald_layout_segments.default_segments (over grouped outs') order.slice grouping = ok v → g.val = v.val.map DefaultCalls.back →
        bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given outs') order.slice g (options now) = ok (.Ok A,outs₂) → A.memory.val < 2^47 →
        ∃ (final_ : Slice Step.Section) (finish : Std.U64) (ss : List Step.Section), outs₂ = over DefaultCalls.given final_ ∧
          (Plain (options now) T ss → Threaded outs ss (A.memory.val + ((ss.map LoadCosts.hang).sum + (options now).word.val)) →
          ∀ (a : BaldStage.Addresses) l rows i q lead, a.outputs = final_.val.map staged → a.segments = A.segments.val.map (fun g => final (DefaultCalls.mapped g)) →
            a.finish = finish.val → Paged a (UScalar.val (ty := .U64) (options now).pages.load) → a.headers ≤ (options now).headers.val →
            Passed q (options now) A.relro outs' final_ order.slice l a rows i lead → ∀ c ∈ i.parts q (LayoutPlaces.rooms uses (outs.val.map staged)) lead, c.2 = true) := by
  obtain ⟨T,-,tests⟩ := RelroTests.tests now
  obtain ⟨order,outs',run,rest⟩ := claimed (σ := Unit) ⟨⟨_,rfl⟩⟩ (link := link now) ⟨rfl,rfl,rfl,rfl,rfl⟩ tests (ready now) ranks () ⟨_,rfl⟩ false (by exact (by decide : 4096 ∣ 4096)) (used now)
  refine ⟨T,order,outs',run,fun v g A outs₂ a b c d => ?_⟩
  obtain ⟨final_,finish,ss,out,-,-,all_⟩ := rest v g A outs₂ a b c d
  exact ⟨final_,finish,ss,out,all_⟩

#print axioms used
#print axioms applies
end LayoutExample
