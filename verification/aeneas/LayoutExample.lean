import LayoutOrdinary
/-! The assumptions of `LayoutOrdinary.claimed` about the sections of a link hold together: here they are for a small program with a note, code, thread-local
data, other data and `.bss`. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
set_option maxRecDepth 4000
namespace LayoutExample
open LoadStage LayoutStage LayoutOrdinary OrdinaryStage
open LayoutPlaces (Use Suits)
open SystemLink.Stages (LayoutImage Setting)

/-- A section before layout, whose rank and places are zero. -/
def made (n : Slice Std.U8) (flags : Std.U64) (sh_type : Std.U32) (size align : Std.U64) : Step.Section :=
  { «name» := n, flags, sh_type, script_command := none, align, size, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16
    inputs := 1#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def note : Step.Section := made (.from [46#u8,110#u8,111#u8,116#u8,101#u8] (by scalar_tac)) 2#u64 7#u32 32#u64 4#u64
def text : Step.Section := made (.from [46#u8,116#u8,101#u8,120#u8,116#u8] (by scalar_tac)) 6#u64 1#u32 100#u64 16#u64
def tdata : Step.Section := made (.from [46#u8,116#u8,100#u8,97#u8,116#u8,97#u8] (by scalar_tac)) 1027#u64 1#u32 8#u64 8#u64
def data : Step.Section := made (.from [46#u8,100#u8,97#u8,116#u8,97#u8] (by scalar_tac)) 3#u64 1#u32 24#u64 8#u64
def bss : Step.Section := made (.from [46#u8,98#u8,115#u8,115#u8] (by scalar_tac)) 3#u64 8#u32 4096#u64 32#u64

def outs : Slice Step.Section := .from [note,text,tdata,data,bss] (by scalar_tac)

theorem outs_ : outs.val = [note,text,tdata,data,bss] := Slice.from_val _ _

theorem each {P : Step.Section → Prop} (a : P note) (b : P text) (c : P tdata) (d : P data) (e : P bss) : ∀ s ∈ outs.val, P s := by
  rw [outs_]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  exact ⟨a,b,c,d,e⟩

theorem names : bytes note.name = str ".note" ∧ bytes text.name = str ".text" ∧ bytes tdata.name = str ".tdata" ∧ bytes data.name = str ".data" ∧ bytes bss.name = str ".bss" := by
  simp only [bytes,note,text,tdata,data,bss,made,Slice.from_val]
  decide

/-- No slots of the linker. -/
theorem no_slots {s : Step.Section} (h : s.inputs = 1#u8) : bald_layout_builtin_step.bald_output_section_bits.HostedInputs.lazy_binding_slots s.inputs = ok false := by
  rw [h]
  unfold bald_layout_builtin_step.bald_output_section_bits.HostedInputs.lazy_binding_slots
  simp only [global_simps,lift,bind_ok]
  exact congrArg ok (by decide)

/-- What the two tests about RELRO say of such a section. -/
theorem asked {s : Step.Section} (h : s.inputs = 1#u8) (now : Bool) :
    bald_layout_builtin_step.relro.in_relro_for s now false = ok (RelroNames.kept (bytes s.name) s.flags.val s.sh_type.val s.rank.val now false) := by
  obtain ⟨lazy,is,b,run,rfl⟩ := RelroNames.kept_exact s now
  obtain rfl : lazy = false := by simpa using is.symm.trans (no_slots h)
  exact run

theorem no_header {s : Step.Section} (h : s.inputs = 1#u8) (plain : s.script_command = none) : bald_layout_builtin_step.relro.has_lazy_header s = ok false := by
  obtain ⟨lazy,is,b,run,rfl⟩ := RelroNames.header_exact s plain
  obtain rfl : lazy = false := by simpa using is.symm.trans (no_slots h)
  simpa using run

theorem plain {s : Step.Section} (h : s.inputs = 1#u8) (none_ : s.script_command = none) (now : Bool)
    (small : s.flags.val.testBit 0 = true → s.flags.val.testBit 1 = true ∧ s.flags.val.testBit 28 = false)
    (filled : ∀ r, RelroNames.kept (bytes s.name) s.flags.val s.sh_type.val r now false = true → s.flags.val.testBit 0 = true ∧ s.sh_type.val ≠ 8)
    (free : bytes s.name ∉ RelroNames.tables ∧ bytes s.name ∉ RelroNames.got ∧ bytes s.name ∉ RankLink.slots ∧ bytes s.name ∉ RelroNames.plts ∧ bytes s.name ∉ [str ".plt.got",str ".plt.sec"]) (r : Std.U16) :
    RankFits.Plain now {s with rank := r} := by
  have asked_ := asked (s := {s with rank := r}) h now
  have header := no_header (s := {s with rank := r}) h none_
  obtain ⟨a,b,c,d,e⟩ := free
  refine ⟨none_,fun x => ?_,fun x => ?_,fun _ => ⟨a,b⟩,fun _ => c,fun _ x => absurd x d,fun x => ?_,fun x => absurd x e⟩
  · rcases x with x | x
    · have := (filled r.val (by simpa using asked_.symm.trans x)).1
      exact ⟨(small this).1,this,fun y => absurd ((small this).2.symm.trans y) (by decide)⟩
    · rw [header] at x; simp at x
  · exact fun y => absurd y (filled r.val (by simpa using asked_.symm.trans x)).2
  · rw [show ({s with rank := r} : Step.Section).inputs = s.inputs from rfl,no_slots h] at x; simp at x

theorem plains (now : Bool) : ∀ s ∈ outs.val, ∀ r : Std.U16, RankFits.Plain now {s with rank := r} := by
  obtain ⟨a,b,c,d,e⟩ := names
  refine each (fun r => ?_) (fun r => ?_) (fun r => ?_) (fun r => ?_) fun r => ?_
  · refine plain rfl rfl now (by decide) (fun r => ?_) (by rw [a]; decide) r
    rw [a,show note.flags.val = 2 from rfl]
    simp [RelroNames.kept]
  · refine plain rfl rfl now (by decide) (fun r => ?_) (by rw [b]; decide) r
    rw [b,show text.flags.val = 6 from rfl]
    simp [RelroNames.kept]
  · exact plain rfl rfl now (by decide) (fun r _ => by decide) (by rw [c]; decide) r
  · exact plain rfl rfl now (by decide) (fun r _ => by decide) (by rw [d]; decide) r
  · refine plain rfl rfl now (by decide) (fun r => ?_) (by rw [e]; decide) r
    rw [e,show bss.flags.val = 3 from rfl,show bss.sh_type.val = 8 from rfl]
    have : ∀ l ∈ [RelroNames.always,RelroNames.got,RelroNames.plts,RelroNames.tables,RelroNames.ifuncs,RelroNames.others], l.contains (str ".bss") = false := by decide
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at this
    obtain ⟨a,b,c,d,e,f⟩ := this
    unfold RelroNames.kept RelroNames.named
    rw [a,b,c,d,e,f]
    simp

/-- No name of five letters is that of an unwind table. -/
theorem short {n : Slice Std.U8} (h : n.val.length = 5) : bald_layout_builtin_order.unwind_place false n = ok none := by
  have len {m : Std.Usize} (x : m.val ≠ 5) : ¬Slice.len n = m := fun e => x (by rw [← e]; simpa using h)
  have no {s : Slice Std.U8} (x : 5 < s.val.length) :
      bald_layout_builtin_order.unwind_place.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call false n s = ok false := by
    unfold bald_layout_builtin_order.unwind_place.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call core.slice.Slice.starts_with
    exact ite_eq_right (by show ¬s.val.length ≤ n.val.length; omega)
  unfold bald_layout_builtin_order.unwind_place
  rw [ite_eq_right (len (by decide)),ite_eq_right (len (by decide)),ite_eq_right Bool.false_ne_true,ite_eq_right (len (by decide))]
  simp only [lift,bind_ok]
  rw [no (by simp),bind_ok,ite_eq_right Bool.false_ne_true,no (by simp),bind_ok,ite_eq_right Bool.false_ne_true,no (by simp),bind_ok,ite_eq_right Bool.false_ne_true]

/-- **The sections are what `Ready` asks for.** -/
theorem inputs (now : Bool) : DefaultOrder.Inputs now outs := by
  obtain ⟨a,b,c,d,e⟩ := names
  have few : outs.val.length = 5 := by rw [outs_]; rfl
  refine ⟨by rw [few]; scalar_tac,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,fun s m r _ => plains now s m r,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_⟩
  all_goals first
    | decide
    | exact fun _ h => absurd h (by decide)
    | exact fun _ => by decide
    | exact ⟨fun _ => by decide,fun _ => by decide⟩
    | exact fun _ _ h => absurd (short (by simp [note,text,made])) h

/-- A link at the usual address, with RELRO and pages of 4096 bytes. -/
def options (now : Bool) : bald_layout_default_addresses.Options :=
  { base := 4194304#u64, headers := 568#u64, pages := ⟨4096#u64,4096#u64⟩, separate := .Code, relro := true, lazy := if now then 0#u64 else 24#u64, word := 8#u64
    apart := false, now }
def grouping : bald_layout_segments.Grouping := { lld := false, scriptless := true, rosegment := true, xosegment := false, inserted := false }

theorem ready (now : Bool) : Ready now outs (options now) grouping := by
  obtain ⟨a,b,c,d,e⟩ := names
  have few : outs.val.length = 5 := by rw [outs_]; rfl
  refine ⟨inputs now,by rw [outs_]; simp,by rw [few]; scalar_tac,fun i j s t _ f _ n => ?_,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,rfl,⟨rfl,rfl⟩,by exact (by decide : valid 4096 ∧ valid 4096 ∧ valid 8),by exact (by decide : 4096 ∣ 4096)⟩
  · revert n
    refine each (P := fun s => bytes s.name = str ".got.plt" → _) ?_ ?_ ?_ ?_ ?_ s (List.mem_of_getElem? f)
    · rw [a]; exact fun h => absurd h (by decide)
    · rw [b]; exact fun h => absurd h (by decide)
    · rw [c]; exact fun h => absurd h (by decide)
    · rw [d]; exact fun h => absurd h (by decide)
    · rw [e]; exact fun h => absurd h (by decide)
  · exact fun _ => by decide
  · exact fun _ => by decide
  · rw [c]; exact fun h => absurd h (by decide)
  · rw [d]; exact fun h => absurd h (by decide)
  · rw [e]; exact fun h => absurd h (by decide)
  all_goals first
    | exact fun _ => by decide
    | (rw [c]; exact fun h => absurd h (by decide))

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

/-- The names in GNU ld's script do not matter here, as every section has memory. -/
instance names_ : bald_layout_builtin_order.Foreign Unit where
  function0 := ok (Array.make 94#usize (List.replicate 94 (Slice.new _)) (by simp))

def link (now : Bool) : OrderCalls.Given.Rules := { lld := false, now, scripted := false, ppc64 := false, ppc32 := false, aarch64 := false }
def ranks : core.ops.function.FnOnce Unit Unit (alloc.vec.Vec Std.Usize) := ⟨fun _ _ => ok (alloc.vec.Vec.new _)⟩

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

#print axioms ready
#print axioms used
#print axioms applies
end LayoutExample
