import DriverPcRetentionHost

/-! The two zero-sized input sections both have real placement targets.
The nonscript .bss decision does not need to force the deferred bitmap.
We check its input rows and the translated target decoder here. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcRetentionFed
open DriverPcHosts LoadStage
open scoped DriverAddressPass.Route

/-- For the given file occurrence and original ELF section number,
the input is an empty .bss and its row decodes to output ID 2. -/
def Input (rows : List (Slice bald_layout_bin_serial.bald_layout_placement.Placement))
    (file index : Nat) : Prop :=
  (file,index,LinkReserved.ascii ".bss",3,8,0,1,0) ∈ PC.program.atoms.toList.map source ∧
  ∃ table p, rows[file]? = some table ∧ table.val[index]? = some p ∧
    p.offset = 0#u64 ∧
    bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section p.out_sec = ok (some 2#u32)

def Fed (rows : List (Slice bald_layout_bin_serial.bald_layout_placement.Placement)) : Prop :=
  Input rows 0 4 ∧ Input rows 1 3

open bald_output_apply_types in
private theorem decode {p} (s : SerialRows.Says p 2#u32 0#u64) :
    bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section p.out_sec = ok (some 2#u32) := by
  have encoded : p.out_sec = 4294967293#u32 := by
    apply UScalar.eq_of_val_eq
    have h : p.out_sec.val + 2 = 4294967295 := s.1
    change p.out_sec.val = 4294967293
    omega
  rw [encoded]
  unfold bald_layout_placement.PlacementTarget.output_section bald_layout_placement.PlacementTarget.MERGE
  have large : 4294967293#u32 > 2#u32 := by decide
  simp [large,lift,bald_layout_merge_types.OutputSectionId.from_u32]
  decide

/-- The two placements are visible even when both sizes and offsets are zero. -/
theorem feeds {out rows} (run : Run PC.program out rows) : Fed rows := by
  have at_ := run.exact.2.2.2
  constructor
  · obtain ⟨table,p,here,pos,encoded⟩ := at_ 0 left rfl 4#usize bss 2#u32 0#u64 (by simp [left])
    exact ⟨by rw [feed]; decide +kernel,table,p,here,pos,encoded.2,decode encoded⟩
  · obtain ⟨table,p,here,pos,encoded⟩ := at_ 1 right rfl 3#usize bss 2#u32 0#u64 (by simp [right])
    exact ⟨by rw [feed]; decide +kernel,table,p,here,pos,encoded.2,decode encoded⟩

private theorem emptyIndex {k : Nat} {s : Step.Section}
    (e : [Actual.code,Actual.datum,Actual.tail][k]? = some s) (zero : s.size = 0#u64) : k = 2 := by
  have lt : k < 3 := (List.getElem?_eq_some_iff.mp e).1
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl
  · have eq : Actual.code = s := Option.some.inj e
    exact absurd ((congrArg (fun u : Step.Section => u.size) eq).trans zero) (by decide)
  · have eq : Actual.datum = s := Option.some.inj e
    exact absurd ((congrArg (fun u : Step.Section => u.size) eq).trans zero) (by decide)
  · rfl

/-- The last order entry refers to the same output as the placement
targets. Use preservation of size by arrange, rather than identifying
storage and order positions by convention. -/
theorem third {out rows} {ids : alloc.vec.Vec OrderCalls.Given.Id} {xs ys after v n o a scan last}
    (run : Run PC.program out rows)
    (sorted : bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks
      (over OrderCalls.given (vector out)) (LayoutExample.link false) 62#u16 false () =
        ok (ids,over OrderCalls.given xs))
    (pass : DriverPcWritable.Pass PC.program (DriverPcWritable.site ids.slice) xs ys Actual.ordered
      after v n o a scan last)
    (id : LoadBody.Id) (e : ids.val[2]? = some id) : id = 2#u32 := by
  have raw : (vector out).val = [Actual.code,Actual.datum,Actual.tail] := by
    rw [(projected run).1,DriverPcWritable.concrete]; rfl
  obtain ⟨_,_,tests⟩ := RelroTests.tests false
  let traits : DefaultCalls.Rules :=
    { pages := ⟨4096#u64,4096#u64⟩, separate := .Loadable, relro := true, lazy := 0#u64,
      bss := none, word := 8#u64, apart := true }
  obtain ⟨_,ranked,_,result,_,len,each,_⟩ :=
    DefaultOrder.arranged (σ := Unit) ⟨⟨_,rfl⟩⟩ (link := LayoutExample.link false) ⟨rfl,rfl,rfl,rfl,rfl⟩
      (traits := traits) rfl tests (Actual.ready (List.Perm.of_eq raw)) LayoutExample.ranks () ⟨_,rfl⟩ false
  have same := congrArg (over OrderCalls.taken) (Prod.mk.inj (DefaultStage.inj (result.symm.trans sorted))).2
  have back (z : Slice Step.Section) : over OrderCalls.taken (over OrderCalls.given z) = z :=
    DefaultCalls.over_over (fun _ => rfl) z
  rw [back,back] at same
  subst ranked
  have row := pass.batch.row.row
  change ids.val.map (fun j => xs.val[LoadBody.number j]?) = _ at row
  have get := congrArg (·[2]?) row
  rw [List.getElem?_map,e] at get
  have slot : xs.val[LoadBody.number id]? = some (DriverPcWritable.ranked false Actual.tail) :=
    Option.some.inj get
  have lt := (List.getElem?_eq_some_iff.mp slot).1
  rw [len] at lt
  have src := List.getElem?_eq_getElem lt
  obtain ⟨s,at_,kept⟩ := each _ _ src
  have zero := congrArg (fun t : Step.Section => t.size) ((Option.some.inj (slot.symm.trans at_)).trans kept.same)
  have original : ∃ t, (vector out).val[LoadBody.number id]? = some t ∧ t.size = 0#u64 :=
    ⟨_,src,zero.symm⟩
  rw [raw] at original
  obtain ⟨_,here,size⟩ := original
  exact UScalar.eq_of_val_eq (emptyIndex here size)

#print axioms feeds
#print axioms third
end DriverPcRetentionFed
