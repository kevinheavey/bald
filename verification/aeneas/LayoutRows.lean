import HeaderImage
import LayoutStage
import RelroPlace

/-! The rows of the program header table describe what stage 85 placed. This joins the proof of the layout to that of the
header writer, which has types of its own for the same Rust structures. -/
open Aeneas Aeneas.Std Result
namespace LayoutRows
open LoadStage LayoutStage

/-- An output section of the header writer. -/
def out (s : HeaderRows.Section) : Out.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

theorem bit {f : Std.U64} {m : Std.U64} (k : Nat) (is : m.val = 2^k) : f &&& m ≠ 0#u64 ↔ f.val.testBit k := by
  have e := Nat.and_two_pow f.val k
  rw [← is] at e
  have : (f &&& m).val = f.val &&& m.val := by simp
  constructor
  · intro h
    cases b : f.val.testBit k
    · exact absurd (UScalar.eq_of_val_eq (by rw [this,e,b]; simp)) h
    · rfl
  · intro h z
    rw [z] at this
    rw [← this,h,is] at e
    simp at e

variable {l : bald_output_program_headers.ElfHeaderLayout} {a : BaldStage.Addresses} {n : Nat}

/-- What RELRO asks of the layout. `LayoutRows.relro` gives it for the shipped code. -/
def Protected (l : bald_output_program_headers.ElfHeaderLayout) (a : BaldStage.Addresses) : Prop := ∀ r, l.relro = some r →
  (∀ o ∈ a.outputs, Lives o → o.addr.val < r.addr.val → o.addr.val + o.size.val ≤ r.addr.val / a.page * a.page) ∧
  (∃ h ∈ a.loads, h.segment.vaddr ≤ r.addr.val ∧ r.addr.val < h.segment.vaddr + h.segment.memsz) ∧
  ∀ h ∈ a.loads, h.segment.vaddr ≤ r.addr.val → r.addr.val < h.segment.vaddr + h.segment.filesz →
    r.offset.val + h.segment.vaddr = h.segment.offset + r.addr.val

/-- `RelroPlace` proves this for the start that the layout gives and the place that `file_offset` finds. -/
theorem relro {rules : bald_layout_builtin_step.plain.Rules} {T : Step.Section → bald_layout_builtin_step.plain.Traits}
    {outs outs' : Slice Step.Section} {order : Slice LoadBody.Id} {ss ss' : List Step.Section}
    {c c' : bald_layout_builtin_step.plain.Cursor} {start : Nat} {base : Std.U64}
    (N : Numbered outs outs' order ss ss') (L : Laid (ss.map staged) (ss'.map staged) a start)
    (is : a.outputs = outs'.val.map staged)
    (ahead : RelroPlace.Ahead rules T ss ss') (starts : Starts rules T ss ss' c c') (none_ : c.relro_start = none)
    (page : 0 < a.page) (wide : a.finish ≤ Std.U64.max)
    (made : ∀ r, l.relro = some r → c'.relro_start = some r.addr ∧
      ∀ p, bald_layout_builtin_step.relro.file_offset outs' r.addr base = ok p → UScalar.val (ty := .U64) p = r.offset.val) :
    Protected l a := by
  have listed : RelroPlace.Listed outs' ss' := fun s mem lives => by
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem
    by_cases here : k ∈ order.val.map LoadBody.number
    · obtain ⟨i,-,-,q⟩ := N.at here
      exact List.mem_of_getElem? (q.trans f)
    · exact absurd (N.whole k s (by rw [← N.others.2 k here]; exact f) lives.1) here
  have among : ∀ s ∈ ss', s ∈ outs'.val := fun s mem => by
    have m : some s ∈ order.val.map fun id => outs'.val[LoadBody.number id]? := by rw [N.after.row]; exact List.mem_map_of_mem mem
    obtain ⟨id,-,e⟩ := List.mem_map.mp m
    exact List.mem_of_getElem? e
  intro r there
  obtain ⟨from_,offset⟩ := made r there
  obtain ⟨k,s,s',-,at',live,e,-⟩ := starts none_ _ from_
  obtain ⟨p,run,held,all_⟩ := RelroPlace.placed outs' ss' listed among L wide r.addr base (staged s')
    (List.mem_map_of_mem (List.mem_of_getElem? at')) live e
  refine ⟨fun o mem lives below => ?_,held,fun h mem lo hi => by rw [← offset p run]; exact all_ h mem lo hi⟩
  rw [is] at mem
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mem
  exact RelroPlace.alone ahead starts none_ from_ L page (staged t) (List.mem_map_of_mem (listed t mt lives)) lives below

#print axioms relro

/-- What the header proof assumes about the rows. `NoteStage.inside` bounds the notes. -/
theorem rowed (d : HeaderStage.Described l a) (outputs : a.outputs = l.outsecs.val.map out) (guard : Protected l a)
    (stored : ∀ (id : Std.U32) x, l.gnu_property_sec = some id ∨ l.eh_hdr_sec = some id ∨ l.sframe_sec = some id →
      l.outsecs.val[id.val]? = some x → x.sh_type.val ≠ 8 ∧ x.flags.val &&& 2 ≠ 0 ∧ 0 < x.size.val)
    (nodes : ∀ x ∈ l.outsecs.val, HeaderRows.bound l.paged x → x.flags.val &&& 2 ≠ 0)
    (notes : ∀ x ∈ l.note_segments.val, x.offset.val + x.size.val ≤ a.finish)
    (tls : ∀ t, l.tls = some t → t.offset.val + t.filesz.val ≤ a.finish) (room : a.finish ≤ n) : HeaderImage.Rowed l a n := by
  refine ⟨fun k x at_ => ⟨out x,by rw [outputs]; simp [at_],rfl,rfl,rfl,rfl⟩,stored,nodes,fun x mem => Nat.le_trans (notes x mem) room,
    fun t mem => Nat.le_trans (tls t mem) room,fun r there => ?_⟩
  obtain ⟨early,⟨h,mh,lo,hi⟩,all_⟩ := guard r there
  have row (s : HeaderRows.Segment) (mem : s ∈ l.segments.val) : a.program (HeaderStage.segment s) ∈ a.loads :=
    List.mem_map_of_mem (by rw [d.segments]; exact List.mem_map_of_mem mem)
  refine ⟨fun x mem mem2 _ thread size below => ?_,?_,fun s mem low high => ?_⟩
  · rw [← d.page]
    refine early (out x) (by rw [outputs]; exact List.mem_map_of_mem mem) ⟨(bit 1 rfl).mp mem2,fun t => thread ⟨(bit 10 rfl).mpr t.1,?_⟩,?_⟩ below
    · exact UScalar.eq_of_val_eq t.2
    · exact Nat.pos_of_ne_zero fun z => size (UScalar.eq_of_val_eq z)
  · obtain ⟨g,mg,rfl⟩ := List.mem_map.mp mh
    rw [d.segments] at mg
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mg
    exact ⟨s,ms,lo,hi⟩
  · have := all_ _ (row s mem) low high
    have start : a.start (HeaderStage.segment s) = s.offset.val := by rw [HeaderStage.same_start d,ite_eq_left (by omega)]
    change _ = a.start (HeaderStage.segment s) + _ at this
    rw [start] at this
    exact this

#print axioms rowed
end LayoutRows
