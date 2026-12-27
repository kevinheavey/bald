import DriverProductionExtentPlan
import LayoutStage
import DriverPcWritableInputs

/-! The order witness used by DriverPcWritable.Pass.batch.row is from
before assignment. LayoutStage.Sited is from the same pass after assignment.
It preserves the section kind and flags, but does not specify names. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderShape
open DriverProductionExtent LoadStage
open LinkReference.Equivalence.DriverPositiveExample.PC (program)
open DriverPcWritable (total)

/-- Copy between the output-apply and output-section-headers translations. -/
def asHeader (s : Out.Section) : SectionNames.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command,
    align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset,
    rank := s.rank, mbind_node := s.mbind_node, inputs := s.inputs, script_name_primary := s.script_name_primary,
    backend_metadata := s.backend_metadata, script_input_policy := s.script_input_policy }

def fields (s : Step.Section) :=
  (s.name.val.length, s.sh_type.val, s.flags.val, s.size.val)

/-- The four fields used below, in the retained PC order (including
the empty NOBITS host). The sizes are from the selected contributions. -/
noncomputable def pcFields :=
  [(5,1,6,total program ".text" 1 6), (5,1,3,total program ".data" 1 3),
    (4,8,3,total program ".bss" 8 3)]

theorem pcSizes : pcFields = [(5,1,6,9),(5,1,3,2),(4,8,3,0)] := by
  unfold pcFields
  rw [DriverPcWritable.sizes.1, DriverPcWritable.sizes.2.1, DriverPcWritable.sizes.2.2]

variable {r : Request} {a : BaldStage.Addresses} {xs : Slice Step.Section} {ss : List Step.Section}

/-- No layout or file-size call is assumed. Only the order, name copy,
and raw symbol gathering statistics enter the arithmetic. The small PC
budgets also suffice on a 32-bit usize host. -/
theorem limits (arch : r.tail.arch = .X86_64) (plain : r.tail.emit_relocs.val = [])
    (order : r.tail.order.val.length ≤ 3)
    (names : SectionNames.room r.tail.outsecs.val r.tail.order.val ≤ 17)
    (data : r.dataEnd.val ≤ 2^30)
    (gather : r.strip = false → r.locals + r.globals ≤ 2^24 ∧ r.localGlobals ≤ r.globals ∧
      r.localNames.sum + r.globalNames.sum ≤ 2^30) : r.Limits := by
  have space : 2^32 - 1 ≤ Std.Usize.max := by
    rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h|h <;> rw [h]
    omega
  have start : r.start < r.dataEnd.val + 8 := (RunPacking.up_spec (by decide : 0 < 8) _).2.2
  have bounds : r.symbols ≤ 1 + 2^24 ∧ r.strings ≤ 1 + 2^30 ∧ r.first ≤ 1 + 2^24 := by
    cases e : r.strip
    · obtain ⟨_,_,_⟩ := gather e
      simp [Request.symbols,Request.strings,Request.first,e]
      omega
    · simp [Request.symbols,Request.strings,Request.first,e]
  refine ⟨arch,by omega,by simp [plain],by omega,?_,?_,by omega⟩
  · unfold Request.last; omega
  · unfold Request.budget Request.last; omega

/-- Project the two facts of SegmentNumbers.emptied onto the final
outputs. Sited allows growth, so neither positive-size host can leave
the order. No assumption about retaining a zero-sized .bss is needed. -/
theorem filtered {before after : Slice LoadBody.Id}
    (row : LoadBody.Ordered xs before ss) (pc : ss.map fields = pcFields)
    (sites : LayoutStage.Sited (xs.val.map staged) a)
    (retain : ∃ f : LoadBody.Id → Bool, after.val = before.val.filter f ∧
      ∀ i ∈ before.val, f i = false →
        ∃ o, a.outputs[LoadBody.number i]? = some o ∧ o.size.val = 0) :
    ∃ ts, LoadBody.Ordered xs after ts ∧
      (ts.map fields = pcFields ∨ ts.map fields = pcFields.take 2) := by
  obtain ⟨f,filtered,gone⟩ := retain
  have kept (i) (mem : i ∈ before.val) (s : Step.Section)
      (at_ : xs.val[LoadBody.number i]? = some s) (pos : 0 < s.size.val) : f i = true := by
    cases e : f i with
    | true => rfl
    | false =>
      obtain ⟨o,found,zero⟩ := gone i mem e
      have size := (sites.same.2 _ (staged s) o (by rw [List.getElem?_map,at_]; rfl) found).2.2.1
      change s.size.val ≤ o.size.val at size
      omega
  have once : (after.val.map LoadBody.number).Nodup := by
    rw [filtered]
    exact row.once.sublist (List.filter_sublist.map _)
  rw [pcSizes] at pc ⊢
  have n : before.val.length = 3 := by rw [row.length]; simpa using congrArg List.length pc
  have lookup := row.row
  rcases h : before.val with _|⟨i,_|⟨j,_|⟨k,_|⟨_,_⟩⟩⟩⟩ <;> simp [h] at n
  rw [h] at lookup filtered
  rcases ss with _|⟨x,_|⟨y,_|⟨z,_|⟨_,_⟩⟩⟩⟩ <;> simp at pc lookup
  have hi := kept i (by simp [h]) x lookup.1 (by
    have := congrArg (fun v => v.2.2.2) pc.1
    change x.size.val = 9 at this
    omega)
  have hj := kept j (by simp [h]) y lookup.2.1 (by
    have := congrArg (fun v => v.2.2.2) pc.2.1
    change y.size.val = 2 at this
    omega)
  cases e : f k
  · exact ⟨[x,y],⟨by simp [filtered,hi,hj,e,lookup],once⟩,.inr (by simp [pc])⟩
  · exact ⟨[x,y,z],⟨by simp [filtered,hi,hj,e,lookup],once⟩,.inl (by simp [pc])⟩

/-- Valid indexing and file bounds for any permutation of the storage
vector. Use the final byte of each positive-size file section in Zone.
The third host needs no byte, regardless of its file offset. -/
theorem layout (row : LoadBody.Ordered xs r.tail.order ss)
    (pc : ss.map fields = pcFields ∨ ss.map fields = pcFields.take 2)
    (sites : LayoutStage.Sited (xs.val.map staged) a)
    (keep : a.outputs.map (·.name) = xs.val.map (·.name))
    (copy : r.tail.outsecs.val = a.outputs.map asHeader)
    (arch : r.tail.arch = .X86_64) (plain : r.tail.emit_relocs.val = [])
    (loaded : a.finish ≤ r.dataEnd.val) (data : r.dataEnd.val ≤ 2^30)
    (gather : r.strip = false → r.locals + r.globals ≤ 2^24 ∧ r.localGlobals ≤ r.globals ∧
      r.localNames.sum + r.globalNames.sum ≤ 2^30) :
    r.Ready a ∧ (r.tail.order.val.length = 3 ∨ r.tail.order.val.length = 2) ∧
      SectionNames.room r.tail.outsecs.val r.tail.order.val =
        if r.tail.order.val.length = 3 then 17 else 12 := by
  rw [pcSizes] at pc
  have count : r.tail.order.val.length = (ss.map fields).length := by
    rw [row.length,List.length_map]
  have two : r.tail.order.val.length = 3 ∨ r.tail.order.val.length = 2 := by
    rcases pc with pc|pc <;> rw [count,pc] <;> decide
  have fetch (id) (mem : id ∈ r.tail.order.val) :
      ∃ s ∈ ss, ∃ o, xs.val[SectionRows.number id]? = some s ∧
        a.outputs[SectionRows.number id]? = some o ∧ o.name = s.name := by
    have m := List.mem_map_of_mem (f := fun j => xs.val[LoadBody.number j]?) mem
    rw [row.row] at m
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp m
    have same := congrArg (fun l => l[SectionRows.number id]?) keep
    change some s = xs.val[SectionRows.number id]? at eq
    simp only [List.getElem?_map,← eq,Option.map_some] at same
    cases e : a.outputs[SectionRows.number id]? with
    | none => simp [e] at same
    | some o => exact ⟨s,hs,o,eq.symm,rfl,by simpa [e] using same⟩
  have names : SectionNames.room r.tail.outsecs.val r.tail.order.val =
      if r.tail.order.val.length = 3 then 17 else 12 := by
    let cost := fun s : Option Step.Section => ((s.map fun t => t.name.val.length).getD 0) + 1
    have sum : (r.tail.order.val.map (fun id =>
        ((r.tail.outsecs.val[SectionRows.number id]?.map fun s => s.name.val.length).getD 0) + 1)) =
        (ss.map fields).map (fun p => p.1 + 1) := by
      calc
        _ = (r.tail.order.val.map (fun id => xs.val[LoadBody.number id]?)).map cost := by
          rw [List.map_map]
          apply List.map_congr_left
          intro id mem
          obtain ⟨s,_,o,old,new,same⟩ := fetch id mem
          change _ = cost xs.val[SectionRows.number id]?
          rw [copy,List.getElem?_map,new,old]
          simp [cost,asHeader,same]
        _ = _ := by rw [row.row,List.map_map,List.map_map]; rfl
    refine (congrArg List.sum sum).trans ?_
    rcases pc with pc|pc <;> rw [count,pc] <;> rfl
  refine ⟨⟨limits arch plain (by omega) (by rw [names]; split <;> decide) data gather,
    loaded,?_,?_⟩,two,names⟩
  · intro id mem
    obtain ⟨_,_,_,_,new,_⟩ := fetch id mem
    rw [copy,List.length_map]
    exact (List.getElem?_eq_some_iff.mp new).1
  · intro id mem t at_ file
    obtain ⟨s,member,o,old,new,_⟩ := fetch id mem
    rw [copy,List.getElem?_map,new,Option.map_some] at at_
    obtain rfl := Option.some.inj at_
    have kind : o.sh_type.val ≠ 8 := file.resolve_right (by simp [plain])
    obtain ⟨flags,ty,size,_⟩ := sites.same.2 _ (staged s) o
      (by rw [List.getElem?_map,old]; rfl) new
    change o.flags = s.flags at flags
    change o.sh_type = s.sh_type at ty
    change s.size.val ≤ o.size.val at size
    have facts : fields s ∈ ss.map fields := List.mem_map_of_mem member
    have all : fields s ∈ [(5,1,6,9),(5,1,3,2),(4,8,3,0)] := by
      rcases pc with pc|pc <;> rw [pc] at facts
      · exact facts
      · exact List.mem_of_mem_take facts
    clear facts

    simp only [fields,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at all
    have pos : 0 < o.size.val := by rw [ty] at kind; rcases all with h|h|h <;> omega
    have alloc : o.flags.val &&& 2 ≠ 0 := by
      rw [flags]
      rcases all with h|h|h <;> rw [h.2.2.1] <;> decide
    have fileEnd := (sites.files (SectionRows.number id) (o.offset.val + o.size.val - 1)
      ⟨o,new,kind,alloc,by omega,by omega⟩).2.1
    exact ⟨o,new,rfl,rfl,by omega⟩

#print axioms pcSizes
#print axioms limits
#print axioms filtered
#print axioms layout
end DriverHeaderShape
