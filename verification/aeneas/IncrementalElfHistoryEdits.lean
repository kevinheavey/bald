import IncrementalElfHistoryImage
import IncrementalElfExample

/-! Two patches with stream 92 images between them. The only section tracked
here is the immediate of the exit syscall. Its placement and reference target
are read from the patch, independently of the hash in the manifest. -/
namespace IncrementalElf.Persisted.Sample
open CacheImage CacheClaims
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def key (n : Nat) : Option Nat := if n = 0 then none else some n

def note (d : Bytes) (a : Nat) (path : String) : RelinkAllowed.Note String :=
  ⟨path,num d (a+8) 8,num d (a+24) 8,⟨num d (a+16) 8,num d (a+4) 4⟩⟩

def placement (b : Bytes) : ReplacedLink.Layout Unit UInt8 :=
  let v := UInt8.ofNat (num b 0 1)
  let address := num b 4 4
  { Example.layout 0 with
    names := fun _ => address
    placed := [⟨(Example.part v).source,address,num b 3 1,num b 1 1,num b 2 1⟩] }

def names (b : Bytes) : ChangedNames.Patched Bool Unit :=
  let slotIndex := num b 10 1
  let owner := decide (num b 9 1 = 1)
  ⟨(· = decide (num b 8 1 = 1)),fun p => p.2 = slotIndex,
    fun _ _ => some (.place (owner,slotIndex) (Int.ofNat (num b 11 1)))⟩

/-- Accept the canonical two-path manifest and the single complete row only.
Check the row against the manifest and require the patch to fit this LOAD.
The writer-side link between the input, piece and name is specific to this example. -/
def project (w : View) : Option (Retained Bool Unit) := do
  guard (!w.notes.isEmpty)
  let [some k] := w.inputs | none
  let [size,mtime,ctime,inode,device] := w.output | none
  let b := k.input.patch
  let v := num b 0 1
  guard (k.names && k.tables && k.patch)
  guard (k.input.path = status ∧ k.input.entry.hash = v ∧ k.input.entry.size = 1 ∧
    k.input.entry.stamp = v+1 ∧ k.input.entry.mtime = 1)
  guard (w.notes = manifest v ∧ b = patch v)
  let cache : RelinkAllowed.Cached String := ⟨key w.strict,key w.rename,key w.churn,
    [note w.notes 16 "caller",note w.notes 56 "status"],[],false,
    size,inode,device,mtime,ctime,false,none⟩
  return ⟨cache,placement b,names b⟩

theorem fields {v : Nat} (h : Small v) :
    project (view (whole (contents v))) =
      some ⟨Example.cache (UInt8.ofNat v),Example.layout (UInt8.ofNat v),ChangedNames.Example.file (· = true)⟩ := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- Every stream 92 read, including an answer supplied by CacheStage.opened,
recovers both paths and all three components of the retained publication. -/
theorem readback {v : Nat} (h : Small v) {l : Loaded} (read : format.read (wire v) l) :
    NotesImage.NotesHold l.notes (notes v) ∧
    project (view l) = some ⟨Example.cache (UInt8.ofNat v),Example.layout (UInt8.ofNat v),
      ChangedNames.Example.file (· = true)⟩ := by
  have same := determined read (reads_back (image h))
  have manifest_eq : l.notes = manifest v := congrArg View.notes same
  rw [same,manifest_eq]
  exact ⟨recorded h,fields h⟩

/-- Row permission alone does not validate the meaning of the payload.
Change just the owner, preserving the contribution, location and input hash. -/
theorem wrong_owner :
    let changed := { object 2 with patch := (patch 2).set 9 ⟨0#8⟩ }
    project (view (whole { contents 2 with inputs := [changed] })) = none := by
  rfl

theorem withheld_patch :
    project { view (whole (contents 2)) with inputs := [some ⟨object 2,true,true,false⟩] } = none := by
  rfl

noncomputable def model := Example.model.reopen (reopen format project)
def rev (v : Nat) := (Example.rev (UInt8.ofNat v)).persist (pack (wire v))

def publication {v : Nat} (h : Small v) :
    Publication (reopen format project) (Example.rev (UInt8.ofNat v)) :=
  publish (f := format) (image h) (fields h)

theorem initial : Ready model (rev 1) :=
  (Example.full_ready 1).persist (publication (v := 1) (.inl rfl))

theorem edits : History model (rev 1) [rev 2,rev 3] [.patch,.patch] :=
  History.persist_two (Example.full_ready 1) Example.two_steps.1
    (publication (v := 1) (.inl rfl)) (publication (v := 2) (.inr (.inl rfl)))
    (publication (v := 3) (.inr (.inr rfl)))

theorem two_edits : Ready model (rev 2) ∧ Ready model (rev 3) ∧
    (rev 1).saved ≠ (rev 2).saved ∧ (rev 2).saved ≠ (rev 3).saved := by
  have ready := edits.ready (fun _ => initial)
  have different (u v : Nat) (a : Ready model (rev u)) (b : Ready model (rev v))
      (ne : UInt8.ofNat u ≠ UInt8.ofNat v) : (rev u).saved ≠ (rev v).saved := by
    intro same
    have eq := a.opens
    rw [same,b.opens] at eq
    have pieces := congrArg (fun r => r.layout.placed.map fun p => p.source.bytes) (Option.some.inj eq)
    exact ne (List.cons.inj (List.cons.inj pieces).1).1.symm
  have second := ready (rev 2) (by simp)
  have third := ready (rev 3) (by simp)
  exact ⟨second,third,different 1 2 initial second (by decide),different 2 3 second third (by decide)⟩

/-- Change just the low bit of the middle publication's notes checksum.
This field is outside the immutable header checksum. -/
def damaged : Bytes := front ((sum (manifest 2)).toNat ^^^ 1) ++ tailBytes 2

theorem refused : model.read (pack damaged) = none := by
  apply bad_seal (f := format) (project := project)
  · intro w empty
    simp [project,empty]
  · have data : part damaged (num damaged 72 8) (num damaged 80 8) = manifest 2 := by
      change part damaged (8456 + 152) 128 = _
      rw [damaged,region]
      rfl
    rw [data]
    decide +kernel

theorem no_second_patch :
    ¬ Step model ((rev 2).persist (pack damaged)) (rev 3) .patch := rejected refused

#print axioms readback
#print axioms wrong_owner
#print axioms withheld_patch
#print axioms fields
#print axioms edits
#print axioms two_edits
#print axioms no_second_patch
end IncrementalElf.Persisted.Sample
