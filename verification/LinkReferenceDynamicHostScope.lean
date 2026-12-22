import LinkReferenceDynamicExtended

/-! The executable and its startup dependencies precede a dlopen group.
Snapshots are the input universe. Only files reachable through DT_NEEDED
enter the global scope. A file reused by a plugin keeps its first position. -/
namespace LinkReference.Dynamic.Host
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)

def source (b : ByteArray) : Source :=
  ⟨b,if number b 16 2 == 3 then 2^45 else 0,some (ascii "<host>")⟩

/-- System libraries are external to the application name space, as
in libc startup. Their symbols cannot discharge host obligations. -/
def system (n : Name) :=
  ["libc.so.6","ld-linux-x86-64.so.2","libdl.so.2","libpthread.so.0"].any (ascii · == n)

def node (h : Image) : Node := ⟨h.dir.soname,h.dir.needed.filter (!system ·)⟩

def compatible (hs : List Image) (h : Image) :=
  h.ver.requirements.all (fun (name,v) => h.dir.needed.contains name &&
    (system name || hs.any (fun d => d.dir.soname == name && d.ver.definitions.contains v))) &&
  h.ver.weakRequirements.all (fun (name,_) => h.dir.needed.contains name)

def Startup (exe : Option ByteArray) (files hs : List Image) : Prop :=
  match exe with
  | none => hs = []
  | some b => ∃ o, Mixed.image (source b) = .ok o ∧
      hs = o :: Runtime.ordered files (hs.map (·.dir.soname)) ∧
      discover (node o) (files.map node) = .ok (hs.map (·.dir.soname)) ∧
      hs.all (compatible hs)

def host (exe : Option ByteArray) (files : List Image) :
    Except String {hs // Startup exe files hs} := do
  match h : exe with
  | none => return ⟨[],by rw [h]; rfl⟩
  | some b =>
    let ⟨o,read⟩ ← Extended.witness (Mixed.image (source b))
    immutableLookup o.src o.dir o.raw.length
    need (o.src.machine == 62 && o.dir.ss.any (·.kind == 3)) "expected a dynamic host executable"
    let ⟨order,disc⟩ ← Extended.witness (discover (node o) (files.map node))
    let ds := Runtime.ordered files order
    let hs := o::ds
    let ⟨names⟩ ← Extended.require (hs.map (·.dir.soname) = order) "invalid host order"
    let ⟨vers⟩ ← Extended.require (hs.all (compatible hs)) "unmet host version requirement"
    need (ds.all (fun d => d.src.machine == 62 && d.src.library d.dir && !system d.dir.soname))
      "expected application startup libraries"
    return ⟨hs,by
      rw [h]
      exact ⟨o,read,by rw [names],by rw [names]; exact disc,vers⟩⟩

def fresh (hs : List Image) (n : Name) := !hs.any (·.dir.soname == n)

theorem discovery {b : ByteArray} {files hs : List Image} (s : Startup (some b) files hs) :
    ∃ o, Mixed.image (source b) = .ok o ∧
      hs = o :: Runtime.ordered files (hs.map (·.dir.soname)) ∧
      Discovery (node o) (files.map node) (hs.map (·.dir.soname)) ∧ hs.all (compatible hs) := by
  obtain ⟨o,read,ord,d,v⟩ := s
  exact ⟨o,read,ord,discover_sound d,v⟩

end LinkReference.Dynamic.Host
