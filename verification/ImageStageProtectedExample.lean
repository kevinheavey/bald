import ImageStageEdgesExample
import ImageStageProtected

/-! A dynamic program with RELRO for which all assumptions of `protection` hold: it has a function that the loader binds late, a word for the address of a symbol, and a variable
that the loader copies from a library, next to code, data and `.bss` of its own. -/
namespace SystemLink.Stages.ProtectedExample
open Std SystemLink SystemLink.Meaning SystemLink.Stages EdgesExample

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1000
set_option cbv.maxSteps 12000000

private def late : Selection := program {relro := true}

private def extras : List Extra := [⟨.symbols,48,8⟩,⟨.relocations,48,8⟩,⟨.callRelocations,24,8⟩,⟨.dynamic,144,8⟩,⟨.words,8,8⟩,⟨.callWords,32,8⟩,⟨.copy,8,8⟩]

private def input : LayoutInput := .of late kept false extras []

private def result : LayoutResult :=
  {rooms := #[{name := ".text",size := 2,align := 1,code := true},{name := ".dynsym",size := 48,align := 8},{name := ".rela.dyn",size := 48,align := 8},
     {name := ".rela.plt",size := 24,align := 8},{name := ".dynamic",size := 144,align := 8,change := .early},{name := ".got",size := 8,align := 8,change := .early},
     {name := ".got.plt",size := 32,align := 8,change := .always,head := 24},{name := ".data",size := 8,align := 8,change := .always},
     {name := ".bss",size := 16,align := 8,zero := true,change := .always}]
   pieces := [⟨.of late 0,0,0⟩,⟨.of late 1,7,0⟩,⟨.of late 2,8,8⟩],seats := [(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(8,0)],names := []
   image := {
     places := #[⟨0x400158,344,2⟩,⟨0x400160,352,48⟩,⟨0x400190,400,48⟩,⟨0x4001c0,448,24⟩,⟨0x4011d8,472,144⟩,⟨0x401268,616,8⟩,⟨0x402270,624,32⟩,⟨0x402290,656,8⟩,⟨0x402298,664,16⟩]
     headers := [(⟨1,0,0x400000,472,472⟩,5,4096),(⟨1,472,0x4011d8,152,152⟩,6,4096),(⟨1,624,0x402270,40,56⟩,6,4096),(⟨2,472,0x4011d8,144,144⟩,6,8),
       (⟨0x6474e552,472,0x4011d8,152,0xe28⟩,4,1)]
     finish := 664,pointer := 0}}

private def bytes : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,2,0,62,0,1,0,0,0,88,1,64,0,0,0,0,0,64,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,5,0,64,0,0,0,0,0,1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,
  0,0,64,0,0,0,0,0,0,0,64,0,0,0,0,0,216,1,0,0,0,0,0,0,216,1,0,0,0,0,0,0,0,16,0,0,0,0,0,0,
  1,0,0,0,6,0,0,0,216,1,0,0,0,0,0,0,216,17,64,0,0,0,0,0,216,17,64,0,0,0,0,0,152,0,0,0,0,0,0,0,
  152,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,1,0,0,0,6,0,0,0,112,2,0,0,0,0,0,0,112,34,64,0,0,0,0,0,
  112,34,64,0,0,0,0,0,40,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,
  216,1,0,0,0,0,0,0,216,17,64,0,0,0,0,0,216,17,64,0,0,0,0,0,144,0,0,0,0,0,0,0,144,0,0,0,0,0,0,0,
  8,0,0,0,0,0,0,0,82,229,116,100,4,0,0,0,216,1,0,0,0,0,0,0,216,17,64,0,0,0,0,0,216,17,64,0,0,0,0,0,
  152,0,0,0,0,0,0,0,40,14,0,0,0,0,0,0,1,0,0,0,0,0,0,0,235,254,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,6,0,152,34,64,0,0,0,0,0,8,0,0,0,0,0,0,0,
  104,18,64,0,0,0,0,0,6,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,152,34,64,0,0,0,0,0,5,0,0,0,1,0,0,0,
  0,0,0,0,0,0,0,0,136,34,64,0,0,0,0,0,7,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,
  96,1,64,0,0,0,0,0,7,0,0,0,0,0,0,0,144,1,64,0,0,0,0,0,8,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,
  9,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,192,1,64,0,0,0,0,0,2,0,0,0,0,0,0,0,
  24,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,112,34,64,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,216,17,64,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,88,1,64,0,0,0,0,0,7,0,0,0,0,0,0,0]⟩

private theorem laid (f : File) : Laid ⟨late,places late result none,f⟩ kept input result [] := by
  refine ⟨?_,rfl,rfl,by simp,rfl,?_⟩
  · unfold LayoutResult.Serves
    decide_cbv
  · dsimp only
    decide +kernel

/-- What the file asks of the loader: the place, the kind and the size of each relocation. -/
private def asked (b : ByteArray) : Option (Bool × List (Nat × Option LoaderRequest × Nat)) :=
  (View.read b .x86 none).toOption.map fun v => (v.eager,v.entries.map fun e => (e.site,v.machine.request e.code,v.written b e))

private theorem facts : (heads bytes none).map (fun v => (v.1,v.2.1,v.2.2.2.1)) = some (result.image.headers,result.image.headers.map (·.1),none) := by decide_cbv
private theorem rows : asked bytes = some (false,[(0x401268,some .slot,8),(0x402298,some .copy,8),(0x402288,some .jump,8)]) := by decide_cbv

/-- RELRO protects the dynamic section and the word of the GOT. The data, the copied variable and the word of the late function stay writable. -/
theorem guards : ∃ f, File.open bytes none = .ok f ∧ Shown ⟨late,places late result none,f⟩ input.setting result.image ∧ Case.guarded ⟨late,places late result none,f⟩ = true := by
  obtain ⟨want,has,few⟩ := Option.map_eq_some_iff.mp facts
  obtain ⟨f,opened,same,has⟩ := opens has
  subst has
  simp only [Prod.mk.injEq] at few
  obtain ⟨access,segments,interp⟩ := few
  have asks : (f.view.eager,f.view.entries.map fun e => (e.site,f.view.machine.request e.code,f.view.written f.bytes e)) =
      (false,[(0x401268,some .slot,8),(0x402298,some .copy,8),(0x402288,some .jump,8)]) := by
    have := rows
    unfold asked at this
    have read := f.view
    unfold File.open at opened
    split at opened
    · next v e =>
      rw [e] at this
      cases opened
      exact Option.some.inj this
    · cases opened
  simp only [Prod.mk.injEq] at asks
  obtain ⟨eager,asks⟩ := asks
  have shown : Shown ⟨late,places late result none,f⟩ input.setting result.image :=
    {heads := access,segments
     table := by show Relr.Elf.number f.bytes 32 8 = 64 ∧ Relr.Elf.number f.bytes 56 2 = _; rw [same]; decide +kernel
     size := by show _ ≤ f.bytes.size; rw [same]; decide +kernel
     shared := rfl
     stack := by decide_cbv
     loader := .inl interp}
  have each : ∀ e ∈ f.view.entries, (e.site = 0x401268 ∧ f.view.machine.request e.code = some .slot ∧ f.view.written f.bytes e = 8) ∨
      (e.site = 0x402298 ∧ f.view.machine.request e.code = some .copy ∧ f.view.written f.bytes e = 8) ∨
      (e.site = 0x402288 ∧ f.view.machine.request e.code = some .jump ∧ f.view.written f.bytes e = 8) := by
    intro e me
    have := List.mem_map_of_mem (f := fun e => (e.site,f.view.machine.request e.code,f.view.written f.bytes e)) me
    rw [asks] at this
    simpa using this
  refine ⟨f,opened,shown,protection (laid f) shown ?_⟩
  refine {relro := rfl,now := eager.symm,still := rfl,full := by decide +kernel,calls := ?_,words := ?_,copies := ?_}
  · intro e me is
    change f.view.machine.request e.code = _ at is
    rcases each e me with ⟨at_,kind,-⟩|⟨at_,kind,-⟩|⟨at_,kind,-⟩ <;> rw [kind] at is <;> cases is
    exact ⟨by decide,(⟨.callWords,32,8⟩,6,0),by decide,rfl,⟨0x402270,624,32⟩,rfl,by rw [at_]; decide,by rw [at_]; decide⟩
  · intro e me is
    change f.view.machine.request e.code = _ at is
    rcases each e me with ⟨at_,kind,-⟩|⟨at_,kind,-⟩|⟨at_,kind,-⟩ <;> rw [kind] at is <;> cases is
    exact ⟨by decide,(⟨.words,8,8⟩,5,0),by decide,rfl,⟨0x401268,616,8⟩,rfl,by rw [at_]; decide,by rw [at_]; decide⟩
  · intro e me is
    change f.view.machine.request e.code = _ at is
    refine .inl ?_
    show Inside input result .copy e.site (f.view.written f.bytes e)
    rcases each e me with ⟨at_,kind,-⟩|⟨at_,kind,size⟩|⟨at_,kind,-⟩ <;> rw [kind] at is <;> cases is
    rw [size]
    exact ⟨by decide,(⟨.copy,8,8⟩,8,0),by decide,rfl,⟨0x402298,664,16⟩,rfl,by rw [at_]; decide,by rw [at_]; decide⟩

#print axioms guards
end SystemLink.Stages.ProtectedExample
