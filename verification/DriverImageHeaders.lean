import DriverImageHeadersStores
import DriverImageHeadersRows
import DriverPositiveExampleCommand
import DriverOwesJoinStatic

/-! The stripped two-object call. The native header job supplies the
ELF fields and rows. The reader observes the result of those stores.
No reference image or fixed layout is used. -/
namespace LinkReference.Equivalence.DriverImageHeaders
open DriverProductionObserve DriverPositiveExample SystemLink SystemLink.Meaning
open Relr.Elf DriverReadPages

/-- The other ELF fields (including entry and section directory) can
vary independently. The program table starts immediately after e_shstrndx. -/
def Encoding (ws : LinkRoutes.Stores) (rows : List Segment) : Prop :=
  ∃ ident machine directory sections : List UInt8,
    ident.length = 16 ∧ machine.length = 14 ∧ directory.length = 14 ∧ sections.length = 6 ∧
    Writes ws (ident ++ digits 2 2 ++ machine ++ digits 8 64 ++ directory ++
      digits 2 56 ++ digits 2 rows.length ++ sections ++ rows.flatMap encoded)

/-- Split the last job at the two copies in the ELF64 put routine.
Stores to the directory can follow both copies. -/
theorem Encoding.put (pre post : LinkRoutes.Stores) (rows : List Segment)
    (ident machine directory sections : List UInt8)
    (i : ident.length = 16) (m : machine.length = 14)
    (d : directory.length = 14) (s : sections.length = 6)
    (away : ∀ y ∈ post, 64 + 56 * rows.length ≤ y.1) :
    let elf := ident ++ digits 2 2 ++ machine ++ digits 8 64 ++ directory ++
      digits 2 56 ++ digits 2 rows.length ++ sections
    Encoding (pre ++ DriverWriters.emit 0 elf ++
      DriverWriters.emit 64 (rows.flatMap encoded) ++ post) rows := by
  have len (rs : List Segment) : (rs.flatMap encoded).length = 56 * rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have one : (encoded r).length = 56 := by
        simp [encoded,program,DriverNoUnwindHeader.joined,Format.writeProgram,Format.encode,digits_length]
      rw [List.flatMap_cons,List.length_append,one,ih,List.length_cons]
      omega
  exact ⟨ident,machine,directory,sections,i,m,d,s,
    Writes.copies _ _ _ _ (by simp [digits_length,i,m,d,s]) (by rw [len]; exact away)⟩

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {calls : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : DriverProductionObserve.Prepared calls x us} {a : R} {d : D} (o : Output r p a d)

theorem serializedFront {rows} (stores : Encoding o.jobs.five rows) :
    Serialized o.jobs.image rows ∧ number o.jobs.image 16 2 = 2 := by
  obtain ⟨id,m,dir,sec,first,middle,ds,ss,writes⟩ := stores
  obtain ⟨rest,eq⟩ := front o writes
  refine ⟨⟨id ++ digits 2 2 ++ m,dir,sec,rest,by simp [digits_length,first,middle],ds,ss,eq⟩,?_⟩
  apply DriverNoUnwindHeader.field id
    (m ++ digits 8 64 ++ dir ++ digits 2 56 ++ digits 2 rows.length ++ sec ++
      rows.flatMap encoded ++ rest) first _ (by decide)
  simpa only [List.append_assoc] using eq

/-- The native writer ran on the result of the preceding tables call,
and its output is exactly the image to which the field applies. -/
theorem atCall :
    ∃ i t, r.content o.native (LinkRoutes.zeros o.jobs.size) = .ok i ∧
      r.tables o.native i = .ok t ∧ r.headers o.native t = .ok o.jobs.image := by
  have tables := o.tables _ o.content
  refine ⟨_,_,o.content,tables,?_⟩
  simpa only [Writers.image,o.staticImage,o.noFrames,LinkRoutes.write,List.foldl_nil]
    using o.headers _ _ o.content tables

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Exactly the field needed inside DriverScopeJoin.Image.fields,
for every growth, placement witness and successful open of these bytes. -/
theorem pilot (project : T.Addresses → List Segment) (rows : L → List Segment)
    (placed : Placement (project (r.addresses o.native)) (rows o.native))
    (stores : Encoding o.jobs.five (rows o.native))
    (extra : List Section) (w : SystemLink.Meaning.Places) {point : Nat} (empty : w.startup = some (point,point))
    {f : File} (ok : File.open o.jobs.image w.startup = .ok f) :
    (Case.mk (PC.program.grown extra) w f).headers = true := by
  obtain ⟨bytes,kind⟩ := serializedFront o stores
  rw [empty] at ok
  apply headers placed bytes kind _ ok
  change PC.program.options.execStack = false
  kernel_rfl

/-- Supply the missing field when the other layout checks are available.
The stage addresses used by the header call are the native ones. -/
theorem layout (project : T.Addresses → List Segment) (rows : L → List Segment)
    (placed : Placement (project o.plan.addresses) (rows o.native))
    (emit : ∀ ws, calls.headers x us (r.binding a) (calls.sections o.plan.frames)
      (r.addresses o.native) = some ws → Encoding ws (rows o.native))
    (extra : List Section) (w : SystemLink.Meaning.Places) {point : Nat} (empty : w.startup = some (point,point))
    {f : File} (ok : File.open o.jobs.image w.startup = .ok f) :
    let c := Case.mk (PC.program.grown extra) w f
    c.listed = true → c.apart = true → c.required = true → c.enters = true →
    c.ranges = true → c.walked = true → c.stepped = true → c.pages = true →
    DriverOwesJoin.Layout c := by
  intro c listed apart required enters ranges walked stepped pages
  rw [o.addresses] at emit
  rw [← o.addresses] at placed
  exact ⟨listed,apart,required,enters,ranges,walked,
    pilot o project rows placed (emit _ o.jobs.headers) extra w empty ok,stepped,pages⟩

#print axioms Encoding.put
#print axioms serializedFront
#print axioms atCall
#print axioms pilot
#print axioms layout
end LinkReference.Equivalence.DriverImageHeaders
