import SystemImportMeans
import ShortLoaderExample
import ShortCopyProofs

/-! A real program that meets all premises of `copied_` at once. It reads the variable `v` of a shared library directly, so it has a copy:

```
_start: movq v(%rip),%rax
        ret
```

The library is that of `SystemImport`. The Lean linker made the file from the command `args`. The evaluation in Lean starts at the names that this linker settled. -/
namespace CopyExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
open SystemLink.Meaning
open SystemImport (so library shared word_bytes word_size extract_bytes)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- `m.o`, from GNU as without the empty sections. -/
def objectWords : List Nat := [
  0x10102464c457f,0x0,0x1003e0001,0x0,0x0,0xe0,0x4000000000,0x5000600400000,0xc300000000058b48,0x0,0x0,0x0,0x1001000000001,0x0,0x0,0x1000000008,0x0,
  0x0,0x74726174735f00,0x76,0x3,0x200000002,0xfffffffffffffffc,0x6261746d79732e00,0x6261747274732e00,0x7472747368732e00,0x616c65722e006261,
  0x747865742e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x100000020,0x6,0x0,0x40,0x8,0x0,0x1,0x0,0x40000001b,0x40,0x0,0xa0,0x18,0x100000003,0x8,0x18,
  0x200000001,0x0,0x0,0x48,0x48,0x100000004,0x8,0x18,0x300000009,0x0,0x0,0x90,0xa,0x0,0x1,0x0,0x300000011,0x0,0x0,0xb8,0x26,0x0,0x1,0x0]
def objectFile : ByteArray := LinkShared.bytesOf objectWords
def files : CoreLink.Files where
  read p := if p = "m.o" then some objectFile else if p = "l.so" then some library else none
def args : List String := ["-pie","--dynamic-linker","/ld.so","-z","now","-z","noexecstack","-z","noseparate-code","-z","norelro","-s","-o","out","m.o","l.so"]
noncomputable opaque pack : {b : ByteArray // b = objectFile} := ⟨objectFile,rfl⟩
/-- The object, as a name that is not unfolded. -/
noncomputable def mo : ByteArray := pack.1
theorem mo_is : mo = objectFile := pack.2
theorem mo_size : mo.size = 608 := by rw [mo_is]; exact word_size objectWords
theorem mo_bytes (p : Nat) : bytes mo p = objectWords.getD (p/8) 0 / 256^(p%8) % 256 := by rw [mo_is]; exact word_bytes objectWords p
theorem mo_extract (i j : Nat) : mo.extract i j = ⟨((List.range (min j mo.size - i)).map fun k => UInt8.ofNat (bytes mo (i+k))).toArray⟩ := extract_bytes mo i j

/-- The words of the file, which has three parts with zeros between them. -/
def front : List Nat := [
  0x10102464c457f,0x0,0x1003e0003,0x1000,0x40,0x2168,0x38004000000000,0xb000c00400007,0x400000006,0x40,0x40,0x40,0x188,0x188,0x8,0x400000003,0x1c8,
  0x1c8,0x1c8,0x7,0x7,0x1,0x400000001,0x0,0x0,0x0,0x258,0x258,0x1000,0x500000001,0x1000,0x1000,0x1000,0x8,0x8,0x1000,0x600000001,0x2000,0x2000,0x2000,
  0x108,0x148,0x1000,0x600000002,0x2018,0x2018,0x2018,0xf0,0xf0,0x8,0x66474e551,0x0,0x0,0x0,0x0,0x0,0x10,0x6f732e646c2f,0x100000001,0x600000001,
  0x9000000,0x2b61b00000001,0x200000001,0x1,0x0,0x0,0x0,0x0,0xa001100000001,0x2140,0x8,0x6f732e6c007600,0x2140,0x100000005]
def back : List Nat := [
  0x2018,0x0,0x0,0x1,0x3,0x4,0x1f0,0x6ffffef5,0x1d0,0x5,0x238,0x6,0x208,0xa,0x8,0xb,0x18,0x15,0x0,0x3,0x2000,0x7,0x240,0x8,0x18,0x9,0x18,0x1e,0x8,
  0x6ffffffb,0x8000001,0x0,0x0,0x707265746e692e00,0x61682e756e672e00,0x687361682e006873,0x6d79736e79642e00,0x7274736e79642e00,0x642e616c65722e00,
  0x747865742e006e79,0x6c702e746f672e00,0x6d616e79642e0074,0x626e79642e006369,0x747368732e007373,0x62617472,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x100000001,0x2,0x1c8,0x1c8,0x7,0x0,0x1,0x0,0x6ffffff600000009,0x2,0x1d0,0x1d0,0x20,0x4,0x8,0x0,0x500000013,0x2,0x1f0,0x1f0,0x14,0x4,0x8,0x4,
  0xb00000019,0x2,0x208,0x208,0x30,0x100000005,0x8,0x18,0x300000021,0x2,0x238,0x238,0x8,0x0,0x1,0x0,0x400000029,0x2,0x240,0x240,0x18,0x4,0x8,0x18,
  0x100000033,0x6,0x1000,0x1000,0x8,0x0,0x1,0x0,0x100000039,0x3,0x2000,0x2000,0x18,0x0,0x8,0x8,0x600000042,0x3,0x2018,0x2018,0xf0,0x5,0x8,0x10,
  0x80000004b,0x3,0x2140,0x2140,0x8,0x0,0x40,0x0,0x300000053,0x0,0x0,0x2108,0x5d,0x0,0x1,0x0]
def fileWord (i : Nat) : Nat := if i < 512 then front.getD i 0 else if i = 512 then 0xc300001139058b48 else if i < 1024 then 0 else back.getD (i-1024) 0
def fileWords : List Nat := (List.range 1165).map fileWord
def out : ByteArray := LinkShared.bytesOf fileWords
noncomputable opaque outPack : {b : ByteArray // b = out} := ⟨out,rfl⟩
/-- The program. -/
noncomputable def file : ByteArray := outPack.1
theorem file_is : file = out := outPack.2
theorem file_size : file.size = 9320 := by rw [file_is]; exact (word_size fileWords).trans (by simp [fileWords])
theorem file_bytes (p : Nat) : bytes file p = (if p/8 < 1165 then fileWord (p/8) else 0) / 256^(p%8) % 256 := by
  rw [file_is]
  refine (word_bytes fileWords p).trans ?_
  rw [show fileWords.getD (p/8) 0 = if p/8 < 1165 then fileWord (p/8) else 0 from ?_]
  unfold fileWords
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases lt : p/8 < 1165
  · rw [List.getElem?_range lt,ite_eq_left lt]; rfl
  · rw [List.getElem?_eq_none (by simpa using lt),ite_eq_right lt]; rfl
theorem file_extract (i j : Nat) : file.extract i j = ⟨((List.range (min j file.size - i)).map fun k => UInt8.ofNat (bytes file (i+k))).toArray⟩ := extract_bytes file i j
attribute [cbv_opaque] mo file
attribute [cbv_eval] mo_size mo_bytes mo_extract file_size file_bytes file_extract

/-! ## The link -/

computed parsed : ResultOf Command.State := (Command.interpret args : Snapshot _).run files
computed j1 : Command.Job := SystemImport.jobOf parsed
computed src : ScriptSource.State := SystemImport.st ((j1.read : Snapshot _).run files)
computed o1 : SystemLink.Options := SystemImport.opt ((System.settings (System.yielding j1) .x86 none : Snapshot _).run files)
evaluated readObject : ResultOf SystemLink.ObjectFile := SystemLink.ObjectFile.read "m.o" mo
evaluated object : SystemLink.ObjectFile := SystemImport.objectOf readObject
noncomputable def inputs : List SystemLink.Input := [.object object,.shared shared false]
evaluated settled : ResultOf (SystemLink.Fate × Std.HashMap String Nat) := SystemLink.settleNames o1 inputs
evaluated fate : SystemLink.Fate := SystemImport.fateOf settled
evaluated index : Std.HashMap String Nat := SystemImport.indexOf settled
evaluated trimmed : ResultOf (SystemLink.Fate × List SystemLink.Atom) := SystemLink.trim inputs fate index
evaluated atoms : List SystemLink.Atom := SystemImport.atomsOf trimmed
evaluated viewed : ResultOf SystemLink.View := SystemLink.View.read file .x86 none
evaluated view : SystemLink.View := SystemImport.viewOf viewed
theorem views : SystemLink.View.read file .x86 none = .ok view := by rw [viewed_is,← view_is]; rfl

/-! ## The file -/

noncomputable def opened : SystemLink.Meaning.File := ⟨file,view,(SystemLink.View.read_sound views).1,view.spans file,rfl⟩
/-- The code is at 0x1000, and row 1 of the two names is `v`, which has the key 1. -/
noncomputable def places : Places := {base := Std.HashMap.emptyWithCapacity.insert (0,1) 0x1000,row := Std.HashMap.emptyWithCapacity.insert 1 1,count := 2}
noncomputable def case : Case := ⟨⟨fate.options,fate.link,atoms.toArray,.emptyWithCapacity,[]⟩,places,opened⟩

theorem ok_aliases : case.aliases = true := by decide_cbv
theorem ok_fillable : case.fillable = true := by decide_cbv
theorem ok_bindable : case.bindable = true := by decide_cbv
theorem ok_counted : case.counted = true := by decide_cbv
theorem ok_answerable : case.answerable = true := by decide_cbv
theorem ok_requests : case.requests = true := by decide_cbv
theorem ok_versioned : case.versioned = true := by decide_cbv
theorem ok_spelled : case.spelled = true := by decide_cbv
theorem ok_hashed : case.hashed = true := by decide_cbv
theorem ok_headers : case.headers = true := by decide_cbv
theorem ok_guarded : case.guarded = true := by decide_cbv
theorem ok_pages : case.pages = true := by decide_cbv
theorem is_loaded : case.loaded = true := by decide_cbv
theorem ordered_ : Short.OrderedCase case :=
  ⟨is_loaded,ok_aliases,ok_fillable,ok_bindable,ok_counted,ok_answerable,ok_requests,ok_versioned,ok_spelled,ok_hashed,ok_headers⟩

attribute [cbv_opaque] Short.byte
attribute [cbv_eval] SystemImport.short_byte
theorem tables_ : Short.PlainTables case := ⟨by decide_cbv,by decide_cbv,by decide_cbv⟩
evaluated segments_ : List Short.Header := Short.loads file
theorem elf_ : Short.num file 0 6 = 0x0102464c457f ∧ Short.num file 16 2 = 3 ∧ Short.num file 18 2 = 62 ∧ Short.num file 54 2 = 56 := by decide_cbv
theorem fits_ : (Short.loads file).all (fun h => decide (h.offset % Short.page = h.address % Short.page ∧ h.stored ≤ h.size ∧ (h.stored = 0 ∨ h.offset+h.stored ≤ file.size) ∧
    (true = true ∨ 0x10000 ≤ h.address) ∧ h.address+h.size ≤ 2^46)) = true := by decide_cbv
theorem apart_ : (Short.loads file).Pairwise fun g h => Short.up Short.page (g.address+g.size) ≤ h.address/Short.page*Short.page ∨
    Short.up Short.page (h.address+h.size) ≤ g.address/Short.page*Short.page := by rw [segments__is]; unfold segments_; decide
theorem loaded_ : Short.Loaded case true := ⟨views,⟨elf_,fun h mem => of_decide_eq_true (List.all_eq_true.mp fits_ h mem),apart_⟩⟩

/-! ## The copy -/

evaluated shortObject : Short.Object := Short.readObject mo false
noncomputable def shortInputs : Short.Inputs := #[shortObject,SystemImport.shortLibrary]
def shortRequest : Short.Request := {moves := true,lld := some false,loader := some (Short.ascii "/ld.so"),settings := ["now","noexecstack","noseparate-code","norelro"]}
-- What the test looks up, once for each. It would evaluate the inputs again for each symbol otherwise.
attribute [local cbv_eval] SystemImport.own_tests in
theorem own_v : Short.ownDefinition shortInputs [118] = none := by decide_cbv
evaluated lent : Option (Short.Object × Short.NameRow) := Short.supplied shortInputs [118]
theorem refers_v : Short.Agree.refers shortInputs [118] = true := by decide_cbv
attribute [local cbv_opaque] shortInputs Short.ownDefinition Short.supplied Short.Agree.refers in
attribute [local cbv_eval] own_v lent_is refers_v in
theorem agree_ : Short.Agree.copies (Short.Agree.exporting shortInputs shortRequest case) case (Short.Agree.refers shortInputs) = true := by decide_cbv

/-- The copy is right. -/
theorem copied_ : ∀ e ∈ Short.entries file, e.kind = 5 → Short.Copied shortInputs shortRequest file e :=
  loaded_.copied_ ordered_ tables_ ok_guarded ok_pages (by decide_cbv) agree_

/-- There is one, of `v`. -/
theorem copies_v : ∃ e ∈ Short.entries file, e.kind = 5 ∧ (Short.nameRow file e.symbol).name = Short.ascii "v" := by
  have : (Short.entries file).any (fun e => e.kind == 5 && (Short.nameRow file e.symbol).name == Short.ascii "v") = true := by decide_cbv
  obtain ⟨e,mem,ok⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨e,mem,ok⟩
end CopyExample
