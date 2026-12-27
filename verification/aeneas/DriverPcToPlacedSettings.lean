import DriverPcPlacedHosts

/-! The ordinary route's actual settings and checks on the image read
back from the emitted program headers. The setting for read-only dynamic
data and the writer's protection switch are independent. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcToPlaced
open DriverPcPlaced DriverPcWritable DriverPcHosts LoadStage DriverAddressPass
open LayoutFinished LayoutOrdinary
open SystemLink.Stages (Setting)
open scoped DriverAddressPass.Route

variable {σ : Type} [bald_output_header_layout.Foreign σ]
  {x : HeaderHandover.Layout (σ := σ)} {seed : BaldStage.Addresses} {still protect : Bool}
  {before : Slice Step.Section} {ids : alloc.vec.Vec OrderCalls.Given.Id}
  {xs ys : Slice Step.Section} {after : Slice LoadBody.Id} {v : alloc.vec.Vec Seg.Segment}
  {n : Std.Usize} {o : bald_layout_default_addresses.Options} {a : bald_layout_default_addresses.Addresses}
  {s : Scans} {last : Slice FinishPages.Segment}
  {r : bald_layout_assign_addresses.AssignedAddresses (σ := Unit)}

/-- The reference leaves stack permission unspecified for silent objects.
The explicit command still supplies the non-executable stack to the writer. -/
theorem settings
    (p : Pass PC.program (site ids.slice) xs ys Actual.ordered after v n o a s last)
    (d : Delivered x seed still protect before ids xs ys after v n o a s last r) :
    let q := Setting.of PC.program still
    let y := finish x ys after r s last protect
    let data := placedAt seed o ys a a.file.val
    q.shared = false ∧ q.moves = false ∧ q.stack = none ∧
    q.page = UScalar.val (ty := .U64) o.pages.load ∧ q.page = data.page ∧
    q.now = o.now ∧ q.relro = o.relro ∧ o.relro = true ∧ o.now = false ∧
    o.lazy = 24#u64 ∧ o.separate = .Loadable ∧ o.word = 8#u64 ∧ o.apart = true ∧
    o.base = 4194304#u64 ∧ o.headers = 288#u64 ∧
    UScalar.val (ty := .U64) o.pages.relro = 4096 ∧
    y.image.gnu_stack = some 0#u64 ∧ y.image.stack_exec = false ∧
    y.image.phnum.val = 4 ∧ y.image.file_data_end.val = data.finish ∧
    data.headers = 288 ∧ (writer y none).relro = none := by
  have cmd := DriverPcRelro.enabled
  have opts := p.calls.options
  rw [cmd.later,cmd.on_] at opts
  obtain ⟨_,made,g,_⟩ := DriverPcRelro.configured p.input.simple
    (site ids.slice).base (site ids.slice).headers_size (site ids.slice).headers_apart
  obtain rfl := Option.some.inj (DefaultStage.inj (opts.symm.trans made))
  obtain ⟨_,c,_,_,_,_,_,_,_,_,_,file,_,_,_,on_,now_,lazy_,_,_,_,none_,_⟩ := d
  obtain ⟨_,_,_,_,count,_⟩ := DriverPcPlaced.copies x protect p c
  exact ⟨by simp [Setting.of,cmd.kind],by simp [Setting.of,cmd.kind],(show (Setting.of PC.program false).stack = none from by kernel_rfl),
    cmd.page.trans g.load.symm,cmd.page,cmd.later.trans now_.symm,cmd.on_.trans on_.symm,
    on_,now_,lazy_,g.separate,g.word,g.apart,g.base,g.headers,g.relroPage,
    rfl,rfl,count,file,congrArg UScalar.val g.headers,none_⟩

/-- Actual returned rows viewed as an image. The stronger stack check
asks for a non-executable stack even though silent objects leave the
reference setting open. Room labels and uses need no assumptions. -/
theorem imageChecks
    (p : Pass PC.program (site ids.slice) xs ys Actual.ordered after v n o a s last)
    (d : Delivered x seed still protect before ids xs ys after v n o a s last r) :
    let q := Setting.of PC.program still
    let l := writer (finish x ys after r s last protect) none
    let data := placedAt seed o ys a a.file.val
    ∃ rows, bald_output_program_headers.program_headers l = ok (.Ok rows) ∧
      let i := image data s rows.val
      Passed q o a.relro xs ys ids.slice l data rows.val i [] ∧
      LayoutPlaces.Drawn data i ∧ i.headers.length = 4 ∧ i.loads.length = 3 ∧
      i.described q = true ∧ i.modest = true ∧ i.stacked q = true ∧
      i.stacked {q with stack := some false} = true ∧ i.paged = true ∧ i.single = true ∧
      ∀ uses, let rooms := LayoutPlaces.rooms uses (before.val.map staged)
        i.aligned rooms = true ∧ i.mapped rooms = true ∧ i.cleared rooms = true ∧
        i.files rooms = true ∧ i.stepped q rooms = true := by
  intro q l data
  have fixed : q.moves = false := (settings p d).2.1
  obtain ⟨_,c,_,_,_,_,_,_,_,_,_,_,heads,loc,alone,_,_,_,_,_,_,off,_,rows,run,h⟩ := d
  obtain ⟨_,_,_,_,count,_⟩ := DriverPcPlaced.copies x protect p c
  have w := h.written
  have draw := LayoutImages.drawn w alone loc
  have nums : rows.val.length = 4 := h.size.trans count
  have loads : data.loads.length = 3 := by
    have three : a.segments.val.length = 3 := by simpa using congrArg List.length p.shape
    simp [data,BaldStage.Addresses.loads,placedAt,addresses,three]
  have owns : q.shared = false → ∃ g ∈ l.segments.val,
      g.offset.val ≤ 64 ∧ 64 + 56 * l.phnum.val ≤ g.offset.val + g.filesz.val := by
    intro _
    obtain ⟨g,m,z,fits⟩ := alone.front h.loaded
    rw [w.segments] at m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    change u.offset.val = 0 at z
    change data.headers ≤ u.filesz.val at fits
    exact ⟨u,mu,by rw [z]; decide,by rw [z,Nat.zero_add]; exact le_trans heads.le fits⟩
  have settled := LayoutImages.settled w (fun _ e => by rw [off] at e; contradiction)
    owns h.told (fun _ m => by cases m) (fun _ e => by rw [off] at e; contradiction)
  refine ⟨rows,run,h,draw,?_,draw.loads.length_eq.symm.trans loads,
    LayoutHeaders.described w.shows_ w.kinds h.size settled,LayoutPlaces.modest loc draw,
    LayoutHeaders.stacked w.shows_ w.kinds h.stack,LayoutHeaders.stacked w.shows_ w.kinds ?_,
    LayoutPlaces.paged loc draw w.whole w.pos alone.pages alone.extent,LayoutHeaders.single w.shows_ w.kinds,?_⟩
  · rw [w.shows_,List.length_map,nums]
  · intro code e
    exact ⟨rfl,Option.some.inj e⟩
  · intro uses
    exact ⟨LayoutPlaces.aligned loc draw alone.level,LayoutPlaces.mapped loc draw,
      LayoutPlaces.cleared loc draw,LayoutPlaces.files loc draw h.heads,
      LayoutPlaces.stepped loc draw (LayoutImages.steps w alone loc)
        (fun m => absurd m (by rw [fixed]; decide))⟩

#print axioms settings
#print axioms imageChecks

end DriverPcToPlaced
