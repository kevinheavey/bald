import LinkReferenceDynamicTlsLibraryProofs
import LinkReferenceTables
import LinkReferenceOrigin

/-! Both the ordinary and the resolver-aware provider decoders must
respect the role of the original file. A rejection by the first reader
cannot turn a PIE into a shared library via fallback. -/
namespace LinkReference.Dynamic
open Relr.Dynamic LinkObjects

theorem sharedLibrary {src : Source} {o : Dso} (ok : readLibrary src = .ok o) :
    o.src = src ∧ src.machine = 62 ∧ src.elfType = 3 ∧ o.dir.pie = false := by
  unfold readLibrary at ok
  obtain ⟨_,arch,ok⟩ := Dir.bound ok
  obtain ⟨⟨d,same⟩,_,ok⟩ := Dir.bound ok
  obtain ⟨_,role,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨same,by simpa [and_assoc] using And.intro (checked arch) (checked role)⟩

theorem Provider.admitted {src : Source} {lib : Provider.Library}
    (ok : Provider.read src = .ok lib) :
    lib.file.src = src ∧ src.machine = 62 ∧ src.elfType = 3 ∧ lib.file.dir.pie = false := by
  unfold Provider.read at ok
  split at ok
  · rename_i d read
    cases ok
    exact sharedLibrary read
  · obtain ⟨_,arch,ok⟩ := Dir.bound ok
    obtain ⟨o,opened,ok⟩ := Dir.bound ok
    obtain ⟨_,role,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    cases ok
    refine ⟨TlsUse.imageSource opened,?_⟩
    simpa [and_assoc] using And.intro (checked arch) (checked role)

/-- The physical occurrence fixes both the bytes and fallback identity
even when identical bytes occur at multiple command-line paths. -/
theorem InputFile.placed {ds rt : List InputFile} {i : Nat} {x : InputFile}
    (row : (ds ++ rt)[i]? = some x) :
    (place ds rt)[i]? = some (x.source ((i+1)*2^32)) := by
  simp [place,List.indexed,List.getElem?_indexedFrom,row]

theorem InputFile.identity {ds rt : List InputFile} {i : Nat} {x : InputFile}
    {libs : List Provider.Library} (read : (place ds rt).mapM Provider.read = .ok libs)
    (row : (ds ++ rt)[i]? = some x) :
    ∃ lib, libs[i]? = some lib ∧ lib.file.src.bytes = x.bytes ∧
      ((∃ idx, lib.file.dir.ts.lookup 14 = some idx ∧
        Dir.StringAt x.bytes lib.file.dir.strs idx lib.file.dir.soname) ∨
       (lib.file.dir.ts.lookup 14 = none ∧ x.path = some lib.file.dir.soname)) := by
  obtain ⟨lib,atSlot,ok⟩ := (read_slots read).2 i _ (placed row)
  have src := (Provider.admitted ok).1
  have name := (header_sound lib.file.directory).soname.2
  rw [src] at name
  exact ⟨lib,atSlot,by rw [src]; rfl,name⟩

end LinkReference.Dynamic
