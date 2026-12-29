/-! Projection from finish_link_expanded after the two joined results.
capture takes &[u8]. The mapping teardown and settle calls are assumed
to preserve coherent page-cache contents. The effect of each potentially
active branch on the working file, including failure, is left arbitrary.
No cache, side files, concurrent writers or process failures here. -/
namespace LinkReference.Equivalence.DriverWriterFinal

structure Flags where
  raw : Bool
  noHeaders : Bool
  gdbIndex : Bool
  debugNames : Bool
  separate : Bool
  inImplib : Bool
  outImplib : Bool
  plugin : Bool

/-- bald-elf-link-options::output_final_at_write -/
def Flags.finalAtWrite (f : Flags) :=
  !f.raw && !f.gdbIndex && !f.debugNames && !f.separate

/-- bald-elf-post::requested. A separate file bypasses the section test. -/
def Flags.requested (f : Flags) :=
  (!f.noHeaders && !f.raw && (f.gdbIndex || f.debugNames)) || f.separate

structure Effects where
  convert : ByteArray → Option ByteArray
  debug : ByteArray → Option ByteArray
  library : ByteArray → Option ByteArray
  cleanup : ByteArray → Option ByteArray

def afterWrite (f : Flags) (ops : Effects) (written : Option ByteArray) : Option ByteArray := do
  let b ← written
  let b ← if f.raw then ops.convert b else some b
  let b ← if f.requested then ops.debug b else some b
  let b ← if f.inImplib || f.outImplib then ops.library b else some b
  if f.plugin then ops.cleanup b else some b

/-- final_bytes alone leaves the CMSE and plugin branches open. -/
theorem unchanged {f : Flags} (finalBytes : f.finalAtWrite = true)
    (libraries : (f.inImplib || f.outImplib) = false) (native : f.plugin = false)
    (ops : Effects) (written : Option ByteArray) :
    afterWrite f ops written = written := by
  simp [Flags.finalAtWrite] at finalBytes
  obtain ⟨⟨⟨raw,gdb⟩,names⟩,separate⟩ := finalBytes
  cases written <;>
    simp [afterWrite,Flags.requested,raw,gdb,names,separate,libraries,native]

#print axioms unchanged
end LinkReference.Equivalence.DriverWriterFinal
