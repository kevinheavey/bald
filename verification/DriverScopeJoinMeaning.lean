import DriverFramesPairExample
import DriverTraceOwes
import DriverOwesJoinStatic
import DriverStaticTableJoin

/-! Residual writer facts for the stripped PC32 command. The witness may
choose its own growth and places. All reads are of the writer's image. -/
namespace LinkReference.Equivalence.DriverScopeJoin
open SystemLink.Meaning DriverPositiveExample
open DriverOwesJoin (assemble)
open DriverFramesPair.Example (anyOutput regularPair)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure Image (b : ByteArray) where
  extra : List Section
  places : SystemLink.Meaning.Places
  startup : Nat
  allowed : PC.program.allows extra = true
  empty : places.startup = some (startup,startup)
  headers : DriverOpenStatic.Headers b
  kind : Relr.Elf.number b 16 2 = 2
  interp : DriverNoInterpreter.NoInterp b
  count : places.count = 0
  bare : DriverTraceOwes.noHeader b = true
  fields : ∀ f, File.open b places.startup = .ok f →
    let c : Case := ⟨PC.program.grown extra,places,f⟩
    DriverOwesJoin.Layout c ∧ DriverOwesJoin.Contents c ∧ c.startsAndStops = true

theorem Image.shows {b} (h : Image b) : Shows PC.program b := by
  obtain ⟨f,read,_,_⟩ := h.headers.opened h.startup
  rw [← h.empty] at read
  obtain ⟨layout,contents,ctors⟩ := h.fields f read
  let c : Case := ⟨PC.program.grown h.extra,h.places,f⟩
  have fixed : c.options.static = true := by
    change PC.program.options.static = true
    kernel_rfl
  have tables : Delivers .tables c := (DriverStaticTableJoin.tables_iff fixed read h.empty).mpr
    ⟨h.kind,h.interp,h.count,by simp [DriverStaticTableJoin.records],ctors⟩
  have traces := (DriverTraceOwes.delivers PC.bfd.1 regularPair h.extra
    (w := h.places) (by rw [h.empty]; rfl) h.bare read).2.2
  exact ⟨b,.inl rfl,Means.tells h.allowed read (delivered (assemble layout.delivers
    tables (contents.delivers read h.empty) (anyOutput h.allowed h.places f) traces)) (by rw [h.empty]; rfl)⟩

#print axioms Image.shows
end LinkReference.Equivalence.DriverScopeJoin
