import DriverStaticRowsRelations

/-! The catalog abstracts exactly two calls. Direct supplies the extracted
bodies. Bound supplies the same bodies with the two invariants of the caller
restored at their boundary. This makes the stronger quantifiers in Returns
usable. The headers and write equalities below justify this change of
arguments on *all* paths on a static ordered tail, including failures. -/
namespace DriverStaticRows
open Aeneas Aeneas.Std Result bald_output_section_headers SectionNames
open bald_output_section_links (SectionNumbering)
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

inductive Direct | calls
inductive Bound | calls

@[instance_reducible] def direct : Foreign Direct where
  function0 := Raw.dynamic_links
  function1 := Raw.relations

def numbered (l : TailLayout) (n : SectionNumbering) : SectionNumbering :=
  { n with output_count := Slice.len l.order }

def fixed (l : TailLayout) (d : DynamicLinks) : DynamicLinks :=
  { d with numbering := numbered l d.numbering, plt_links := none }

scoped instance : Foreign Bound where
  function0 l n := Raw.dynamic_links l (numbered l n)
  function1 l d := Raw.relations l (fixed l d)

variable {l : TailLayout}

theorem returns (st : Static l) (ord : Ordered l) (arch : l.arch = .X86_64) :
    SectionRows.Returns Bound l where
  dynamic n := by
    obtain ⟨d,run,_⟩ := dynamic st ord (n := numbered l n) rfl
    exact ⟨d,run⟩
  relations d k s := relations ord arch (d := fixed l d) rfl rfl k s

/-- The construction inside SectionRows.table, retaining the numbering. -/
theorem numbering (ord : Ordered l) :
    ∃ n, bald_output_section_links.SectionNumbering.new (Slice.len l.order) = ok (.Ok n) ∧
      n.output_count = Slice.len l.order := by
  have few := ord.few
  have five : ∃ z, Usize.checked_add (Slice.len l.order) 5#usize = some z ∧ z.val = l.order.val.length + 5 := by
    have spec := Usize.checked_add_bv_spec (Slice.len l.order) 5#usize
    cases h : Usize.checked_add (Slice.len l.order) 5#usize with
    | none => rw [h] at spec; simp at spec; scalar_tac
    | some z => rw [h] at spec; exact ⟨z,rfl,by simpa using spec.2.1⟩
  obtain ⟨z,add_,vz⟩ := five
  obtain ⟨w,run,wide⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec z)
  obtain ⟨y,is,vy⟩ := wide.1 (by scalar_tac)
  subst is
  clear wide
  obtain ⟨a,one_,one',_⟩ := Straight.minus32 y 4#u32 (by simp; omega)
  obtain ⟨b,two,two',_⟩ := Straight.minus32 y 3#u32 (by simp; omega)
  exact ⟨⟨Slice.len l.order,a,b⟩,by simp only [bald_output_section_links.SectionNumbering.new,lift,bind_ok,add_,
    core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,run,
    core.result.Result.map_err,one_,one',two,two'],rfl⟩

/-- The actual calls agree on the very same DynamicLinks, even for
an arbitrary output index, since the PLT-specific numbering is skipped. -/
theorem reached (st : Static l) (ord : Ordered l) (arch : l.arch = .X86_64) :
    ∃ n d, bald_output_section_links.SectionNumbering.new (Slice.len l.order) = ok (.Ok n) ∧
      n.output_count = Slice.len l.order ∧ numbered l n = n ∧
      Raw.dynamic_links l n = ok (.Ok d) ∧ fixed l d = d ∧
      ∀ k s, ∃ r, Raw.relations l d k s = ok r := by
  obtain ⟨n,run,count⟩ := numbering ord
  obtain ⟨d,got,num,plt,_⟩ := dynamic st ord count
  have exactN : numbered l n = n := by simp [numbered,← count]
  refine ⟨n,d,run,count,exactN,got,?_,relations ord arch (num ▸ count) plt⟩
  have h : numbered l d.numbering = d.numbering := by rw [num,exactN]
  simp [fixed,h,← plt]

private theorem pushes {d : DynamicLinks} (same : fixed l d = d)
    (links : Slice SectionRows.Links) (v : alloc.vec.Vec SectionRows.Shdr) (names : Slice Std.U32) :
    push_outputs (σ := Bound) v l (d,links) names =
      @push_outputs Direct direct v l (d,links) names := by
  have row (k o) : output_row (σ := Bound) l (d,links) k o =
      @output_row Direct direct l (d,links) k o := by
    have call : bald_output_section_headers.relations (σ := Bound) l d =
        @bald_output_section_headers.relations Direct direct l d := by
      change Raw.relations l (fixed l d) = Raw.relations l d
      rw [same]
    simp [output_row,call]
  cases l
  simp [push_outputs,push_outputs_loop,push_outputs_loop.body,row]

theorem directory (st : Static l) (ord : Ordered l) (arch : l.arch = .X86_64)
    (p : SectionHeaderPlan) (t : SymbolTables) :
    headers (σ := Bound) l p t = @headers Direct direct l p t := by
  obtain ⟨n,d,run,_,same,got,stable,_⟩ := reached st ord arch
  have first : dynamic_links (σ := Bound) l n = ok (.Ok d) := by
    change Raw.dynamic_links l (numbered l n) = _
    rw [same,got]
  have second : @dynamic_links Direct direct l n = ok (.Ok d) := got
  simp only [bald_output_section_headers.headers,run,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,first,second,pushes stable]

theorem writer (st : Static l) (ord : Ordered l) (arch : l.arch = .X86_64)
    (bytes : Slice Std.U8) (base : Std.U64) (p : SectionHeaderPlan) (t : SymbolTables) :
    write (σ := Bound) bytes base l p t = @write Direct direct bytes base l p t := by
  simp only [write,directory st ord arch]

theorem table (st : Static l) (ord : Ordered l) (arch : l.arch = .X86_64)
    (p : SectionHeaderPlan) (t : SymbolTables)
    (size : p.name_offsets.val.length = l.order.val.length)
    (sources : l.emit_relocs.val.length + l.link_order_targets.val.length ≤ Std.Usize.max) :
    ∃ rows, @headers Direct direct l p t = ok (.Ok rows) ∧ SectionRows.Table l p rows.val := by
  rw [← directory st ord arch]
  exact SectionRows.table l p t (returns st ord arch) size ord.valid ord.few sources

#print axioms returns
#print axioms numbering
#print axioms reached
#print axioms directory
#print axioms writer
#print axioms table
end DriverStaticRows
