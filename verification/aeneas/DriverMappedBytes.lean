import DriverMappedBytesFile
import DriverMappedBytesSize
import DriverProductionObserveCalls

/-! The mapping fields of DriverProductionObserve.Output, before
constructing Output. Use the six job results and the serial
store order already carried by Writers. No hypothesis on Sites.fresh,
the returned image, or the success of the whole link. -/
namespace DriverMappedBytes
open LinkReference.Equivalence.DriverProductionObserve
open DriverMapSettled DriverMapReturn LinkRoutes

variable {T : Types} {ε G P R D L F : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {b : T.Binding}
  {shape : T.Shape} {addr : T.Addresses}

local instance (s : Source) : Decidable (Fits s) := by
  unfold Fits
  infer_instance

/-- Install the actual projected computation at the fresh site. Only
the error payload is external. The computation retains all refusals. -/
def mappedSites (sites : Sites T ε G P R D L) (input : L → Source)
    (ops : Ops F) (handle : L → F) (failure : L → ε) : Sites T ε G P R D L :=
  {sites with fresh := fun l =>
    if h : Fits (input l) then
      match bytes (run (input l) h ops (handle l)) with
      | none => .error (failure l)
      | some mem => .ok mem
    else .error (failure l)}

theorem projected (sites : Sites T ε G P R D L) (input : L → Source)
    (ops : Ops F) (handle : L → F) (failure : L → ε) (native : L)
    {s : Source} (args : input native = s) (fit : Fits s) :
    ((mappedSites sites input ops handle failure).fresh native).toOption =
      bytes (run s fit ops (handle native)) := by
  subst s
  simp only [mappedSites,dite_eq_left fit]
  cases bytes (run (input native) fit ops (handle native)) <;> rfl

def stores (w : Writers c x us b shape addr) :=
  [w.one.inputs ++ w.one.notes,w.two,w.three,w.four,w.five].flatten

/-- Use the measured extent at the same Writers call. Finish success
is only used for the conditional File.complete conclusion. No inference
of bounded stores from length preservation is made. -/
theorem output (w : Writers c x us b shape addr)
    (sites : Sites T ε G P R D L) (input : L → Source)
    (ops : Ops F) (handle : L → F) (failure : L → ε) (native : L)
    {r : DriverProductionExtent.Request} {a : BaldStage.Addresses}
    (wire : c.extent x us b (c.sections shape) addr = DriverProductionExtent.extent r)
    (ready : r.Ready a) (plain : r.tail.emit_relocs.val = [])
    (order : r.tail.order.val.length = 3 ∨ r.tail.order.val.length = 2)
    (room : SectionNames.room r.tail.outsecs.val r.tail.order.val =
      if r.tail.order.val.length = 3 then 17 else 12)
    (small : budget r) (sections : Aeneas.Std.U64)
    (arguments : ∀ z names, DriverProductionExtent.run r = .ok z →
      bald_output_section_headers.section_names r.tail.outsecs r.tail.order (!r.strip) = .ok names →
      (input native) = source r z names sections)
    (fresh : Fresh ops (handle native)) (emptyFile : ops.metadata (handle native) = .ok 0)
    {disk mem : ByteArray}
    (ext : ops.extend (handle native) w.size = some disk)
    (map : ops.mmap (handle native) disk = some mem) (spans : mem.size = disk.size) :
    let site := mappedSites sites input ops handle failure
    ∃ z ts, DriverProductionExtent.run r = .ok z ∧ DriverProductionExtent.Exact r z ∧
      w.size = z.size.val ∧ a.finish ≤ w.size ∧ 0 < w.size ∧ w.size < 65536 ∧
      z.tables.symtab_off.val ≤ w.size ∧ disk.size = w.size ∧
      settled ops (handle native) w.size = some (false,.ok (handle native,none,0)) ∧
      (project (request (input native) w.size) (some mem) >>= touches) = some ts ∧
      ts = [] ∧ mem.size = w.size ∧ w.size ≤ mem.size ∧ (∀ i ∈ ts, i < mem.size) ∧
      (site.fresh native).toOption = DriverFreshZeros.mapped mem.size w.size ts ∧
      (returned mem ts true).initial z.tables.symtab_off.val w.size = (site.fresh native).toOption ∧
      w.image.size = w.size ∧
      ∀ finished before after, stores w = before ++ after →
        (returned mem ts finished).complete z.tables.symtab_off.val w.size before after =
          if finished then some w.image else none := by
  obtain ⟨z,names,call,ex,len,lo,rn,fit,size,offset⟩ :=
    measured ready plain order room small sections
  have eq := Option.some.inj (w.extent.symm.trans (wire.trans len))
  have args := arguments z names call rn
  rw [eq] at ext
  obtain ⟨st,cap,splitAt,worker,mapped,init,done⟩ := whole size fresh emptyFile ext map spans
  rw [offset] at splitAt init done
  obtain ⟨_,bounds,_,diskSize,_⟩ := DriverMappedBytes.classify size fresh emptyFile ext map
  have pos : 0 < z.size.val := bounds.1.1
  have under : z.size.val < 65536 := bounds.2.2
  have image : w.image.size = w.size := by
    rw [← w.serial,DriverExtent.write_size]
    exact Array.size_replicate ..
  dsimp only
  rw [projected sites input ops handle failure native args fit,args]
  refine ⟨z,[],call,ex,eq,eq.symm ▸ lo,eq.symm ▸ pos,eq.symm ▸ under,
    splitAt.trans eq.ge,diskSize.trans eq.symm,?_,?_,rfl,cap.trans eq.symm,
    (cap.trans eq.symm).ge,by simp,?_,?_,image,?_⟩
  · rw [eq]; exact st
  · rw [eq]; exact worker
  · rw [eq]; exact mapped
  · rw [eq]; exact init
  · intro finished before after cut
    cases finished
    · unfold DriverProductionExtent.File.complete
      cases (returned mem [] false).prepare z.tables.symtab_off.val w.size <;> rfl
    · rw [eq,done,← cut,← eq]
      exact congrArg some w.serial

#print axioms projected
#print axioms output
end DriverMappedBytes
