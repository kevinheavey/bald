import DriverPairFront

namespace LinkReference.Equivalence.DriverPairFront.Controls
open DriverImageOpen LinkRoutes SystemLink SystemLink.Meaning
open DriverPositiveExample
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def load (flags : Nat) : LinkReference.Program :=
  ⟨⟨1,0,0x400000,176,176⟩,flags,4096,0x400000⟩

private def site (flags : Nat) : DriverImageOpen.Placement := ⟨0x400000,176,[load flags]⟩

private def stack : Segment := ⟨0x6474e551,6,0,0,0,0,16,0⟩

private def head_ (flags : Nat) : Front :=
  ⟨false,62,0,0,0x400000,0,176,1,[loadRow (load flags),stack]⟩

private def image (flags : Nat) := write (zeros 240) (DriverWriters.emit 0 (head_ flags).front)

private theorem sites (flags : Nat) : Sited (site flags) := by
  constructor <;> simp [site,load]

private theorem produced (flags : Nat) (small : flags < 256^4) :
    Produced (site flags) (head_ flags) 240 := by
  refine ⟨rfl,rfl,rfl,by simp [site],by simp [head_],?_,?_,by simp [site,head_],
    by simp [site,head_],by simp [head_],rfl,by decide⟩
  · simp [head_,DriverReadPages.Fits,loadRow,load,small,stack]
  · exact ⟨by simp [site,load],[],[stack],by simp [Other],by simp [Other,stack],rfl⟩

private theorem actual (flags : Nat) (small : flags < 256^4) :
    ∃ f, File.open (image flags) (some (0,0)) = .ok f ∧ f.bytes = image flags ∧
      DriverReadPages.Readback f.view (head_ flags).rows := by
  obtain ⟨rest,installed⟩ := (head_ flags).installed (zeros 240) (by change 64 + 56*2 ≤ 240; decide)
  exact (DriverPairFront.opened (sites flags) (produced flags small)
    (DriverOpenStatic.write_size _ _ |>.trans (Array.size_replicate ..)) installed 0).2


/-- Change only PF_W on an executable LOAD. The reader still succeeds,
but the very file it returns fails the header field of layout. -/
theorem writable :
    ∃ f, File.open (image 7) (some (0,0)) = .ok f ∧ f.bytes = image 7 ∧
      let c := Case.mk (PC.program.grown []) {startup := some (0,0)} f
      c.headers = false ∧ ¬ DriverOwesJoin.Layout c := by
  obtain ⟨f,ok,bytes,read⟩ := actual 7 (by decide)
  let c := Case.mk (PC.program.grown []) {startup := some (0,0)} f
  have access : c.view.access = _ := read.access
  have bad : c.headers = false := by
    unfold Case.headers
    rw [access]
    apply Bool.and_eq_false_iff.mpr
    exact .inr (by rfl)
  exact ⟨f,ok,bytes,bad,fun valid => Bool.false_ne_true (bad.symm.trans valid.headers)⟩

private theorem allowed : Policy (site 5) (head_ 5) := by
  refine ⟨by simp [native,site,load,loadRow],⟨loadRow (load 5),by simp [native,site],
    rfl,by decide⟩,⟨stack,rfl,rfl,.inl rfl⟩⟩

theorem executable :
    ∃ f, File.open (image 5) (some (0,0)) = .ok f ∧
      (Case.mk (PC.program.grown []) {startup := some (0,0)} f).headers = true := by
  obtain ⟨f,ok,_,_⟩ := actual 5 (by decide)
  have prod := produced 5 (by decide)
  obtain ⟨rest,installed⟩ := (head_ 5).installed (zeros 240) (by decide)
  have read := DriverImageOpen.readback (sites 5) prod (zeros 240) (Array.size_replicate ..)
  refine ⟨f,ok,DriverImageHeaders.headers (placement prod allowed)
    (serializedRows installed) read.kind ?_ ok⟩
  change PC.program.options.execStack = false
  kernel_rfl

example : ¬ Policy (site 7) (head_ 7) := by
  intro h
  have := h.permissions (loadRow (load 7)) (by simp [native,site])
  simp [loadRow,load] at this

example : ¬ Produced (site 5) (head_ 5) 239 := by
  intro h
  exact (by decide : (head_ 5).shoff + 64*(head_ 5).shnum ≠ 239) h.directory

#print axioms writable
#print axioms executable
end LinkReference.Equivalence.DriverPairFront.Controls
