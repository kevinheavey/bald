import LinkReferenceDynamicProvider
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
    src.machine = 62 ∧ src.elfType = 3 ∧ lib.file.dir.pie = false := by
  unfold Provider.read at ok
  split at ok
  · rename_i d read
    cases ok
    exact (sharedLibrary read).2
  · obtain ⟨_,arch,ok⟩ := Dir.bound ok
    obtain ⟨o,_,ok⟩ := Dir.bound ok
    obtain ⟨_,role,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    cases ok
    simpa [and_assoc] using And.intro (checked arch) (checked role)

end LinkReference.Dynamic
