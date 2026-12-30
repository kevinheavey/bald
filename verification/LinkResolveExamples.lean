import LinkResolveContract
import LinkResolveShadows

namespace LinkResolve.Examples

def entry : Object := ⟨[], [], [⟨8, false⟩, ⟨1, false⟩], none, [], [], [], [],{}⟩
def optional : Object := ⟨[], [], [⟨8, true⟩, ⟨1, true⟩], none, [], [], [], [],{}⟩
def earlier : Object := ⟨[], [⟨1, 31, 100, 1, 0, 0, none⟩], [], none, [], [], [], [],{}⟩
def both : Object := ⟨[], [⟨1, 32, 200, 2, 0, 0, none⟩, ⟨8, 33, 300, 1, 0, 0, none⟩], [⟨4, false⟩], none, [], [], [], [],{}⟩
def helper : Object := ⟨[], [⟨4, 34, 400, 1, 0, 0, none⟩], [⟨8, false⟩], none, [], [], [], [],{}⟩
def archive := [helper, earlier, both]

-- Member order alone would have chosen 'earlier' for key 1. A request
-- for key 8 arrives first and the winning member provides both keys.
example : select ⟨[entry], archive, .lazy⟩ = [entry, both, helper] := by decide
example : address ⟨[entry], archive, .lazy⟩ 1 = 200 := by decide
example : valid ⟨[entry], archive, .lazy⟩ = true := by decide
example : valid ⟨[entry], [earlier, both], .lazy⟩ = false := by decide
example : select ⟨[optional], archive, .lazy⟩ = [optional] := by decide
example : address ⟨[optional], archive, .lazy⟩ 8 = 0 := by decide
example : valid ⟨[optional], archive, .lazy⟩ = true := by decide

-- A strong definition in a losing group cannot displace a surviving weak.
def initial : Object := ⟨[⟨42, [7,8]⟩], [⟨1, 7, 4, 2, 0, 0, none⟩], [], none, [], [], [], [],{}⟩
def edited : Object := ⟨[⟨42, [9,10]⟩], [⟨1, 9, 5, 1, 0, 0, none⟩, ⟨2, 10, 6, 1, 0, 0, none⟩], [], none, [], [], [], [],{}⟩
def use2 : Object := ⟨[], [], [⟨2, false⟩], none, [], [], [], [],{}⟩

example : discarded ⟨[initial, edited], [], .lazy⟩ = [9, 10] := by decide
example : address ⟨[initial, edited], [], .lazy⟩ 1 = 4 := by decide
example : valid ⟨[initial, edited, use2], [], .lazy⟩ = false := by decide
example : valid ⟨[edited, initial, use2], [], .lazy⟩ = true := by decide
example : valid ⟨[edited, earlier], [], .lazy⟩ = false := by decide

-- Deleting one edge can detach a cycle even though each node still has
-- a predecessor. Reusing the old retained set would be incorrect.
example : 3 ∈ live [1] [(1,2),(2,3),(3,2)] :=
  (live_exact ..).mpr (.step (.step (.root (.head _)) (.head _)) (.tail _ (.head _)))
example : 3 ∉ live [1] [(2,3),(3,2)] := fun h =>
  absurd (((live_exact ..).mp h).least (xs := [1]) (by simp [Contains])) (by decide)

def shared : Policy := ⟨true, .nonWeakFunctions, false, false⟩
def normal : Attributes := ⟨.ordinary, false, false, true⟩
example : bound shared normal ⟨[initial], [], .lazy⟩ 1 (some 999) = some 999 := by decide
example : bound shared normal ⟨[edited], [], .lazy⟩ 1 (some 999) = some 5 := by decide
example : bound shared {normal with visibility := .protectedVis}
    ⟨[initial], [], .lazy⟩ 1 (some 999) = some 4 := by decide

end LinkResolve.Examples

namespace LinkResolve.Shadows.Controls

private def lib (i : Nat) : Object :=
  ⟨[],[⟨7,0,0,2,0,0,none⟩],[],some i,[],[],[],[],{}⟩

private def user : Object := { lib 1 with defs := [], undefined := [⟨7,false⟩] }
private def offers := lib 2
private def pending : Seed := ⟨lib 3,seed true 3 2⟩

-- A conditional entry never writes the shared byte. Deferring to the
-- end of the group must not install a first-pass group shadow.
example : seed false 1 2 = .byte ∧ seed false 3 2 = .first ∧
    side (retain (fun _ => true) pending) = true ∧ first [retain (fun _ => true) pending] = none ∧
    side (retain (fun _ => false) pending) = false ∧
    first [pending] = none ∧ first [activate 3 4 false pending] = none ∧
    (activate 3 4 false pending).state = .afterGroup 4 ∧
    first [activate 3 4 true pending,⟨lib 2,.first⟩] = some (lib 2) := by decide

-- A backward offer, a wrapped offer and a later pass of the same group.
example : readFirst ⟨2,0,0⟩ ⟨1,0,0⟩ ⟨0,0,0⟩ := .inr (.inl (by decide))
example : readFirst ⟨0,3,0⟩ ⟨0,2,0⟩ ⟨0,1,0⟩ := .inr (.inr (.inl (by decide)))
example : groupShadow ⟨0,3,0⟩ ⟨0,1,0⟩ ⟨0,5,0,0⟩ := by
  simp [groupShadow,Place.Lt,Place.group,Place.time,Due.Lt]
example : ¬groupShadow ⟨0,3,0⟩ ⟨0,1,0⟩ ⟨0,1,0,0⟩ := by
  simp [groupShadow,Place.Lt,Place.group,Place.time,Due.Lt]

-- Mutation: binding just because the library is retained loses a load.
-- With the same definition already read, suppression is harmless.
example : ¬readFirst ⟨0,3,0⟩ ⟨0,1,0⟩ ⟨0,2,0⟩ := by
  simp [readFirst,Sooner,Place.Lt,Place.group]
example : pick (fun _ => true) [user] [offers] = none ∧
    next .gnu [user] [offers] = some offers ∧
    next .gnu [user,lib 3] [offers] = none := by decide

-- A provider before the library, and a source after both. On a rescan
-- the library is visible even though the two physical bytes are zero.
private def late := { user with fileSlot := some 4 }
private def request : Demand := ⟨late,⟨7,false⟩,false⟩
private def skipRow (d : Demand) := d == request
private def pos (o : Object) : Place := ⟨0,o.fileSlot.getD 0,0⟩
private def slots (k : Nat) : List Seed :=
  if k = 7 then [activate 3 4 true pending] else []
private def again : Cursor := ⟨0,2,true⟩

private theorem cut : Cut pos slots again skipRow [offers] := by
  apply of_picks (fun _ => offers)
  · intro d h
    have eq : d = request := beq_iff_eq.mp h
    subst d
    exact ⟨rfl,lib 3,rfl,.member (.inl (.inr ⟨rfl,.inl (by decide)⟩))⟩
  · intro d hd y m _
    cases List.mem_singleton.mp m
    exact .inl rfl
  · intro k g h _
    by_cases eq : k = 7
    · subst k
      change some (lib 3) = some g at h
      cases h
      decide
    · simp [slots,eq,first] at h

private theorem cell : Cell [lib 3,late] 7 0 0 (slots 7) := by
  constructor
  · simp [Provides,slots,side,activate,pending,seed,lib,late,user]
  · intro s m _
    change s ∈ [⟨lib 3,.first⟩] at m
    cases List.mem_singleton.mp m
    simp [Provides,lib]

/-- The group with this archive, the library, and the archive of the source. -/
private def around : Table :=
  ⟨[],[lib 3],[[⟨true,[]⟩,⟨false,[]⟩,⟨false,[offers]⟩,⟨true,[lib 3]⟩,⟨false,[late]⟩]],pos,fun _ => False,fun _ _ => offers⟩

-- The next pass reads the library before it comes to the archive again.
example (live : List Object) : Then around live ⟨0,4,0,0⟩ late request [] :=
  hidden (g := lib 3) ⟨rfl,rfl,rfl⟩ (by simp [around]) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl (.inr ⟨rfl,.inl (by decide)⟩))

example : scan skipRow 1 [lib 3,late] [offers] = drain .gnu 1 [lib 3,late] [offers] := by
  apply scan_eq cut
  constructor
  · intro p _
    exact .inr ⟨rfl,.inl rfl⟩
  · intro y m
    cases List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩
  · intro k s m _
    by_cases h : k = 7
    · subst k
      change s ∈ [⟨lib 3,.first⟩] at m
      cases List.mem_singleton.mp m
      simp [lib,Provides]
    · simp [slots,h] at m

-- Same key, but this time the source precedes the archive. As for
-- __udivti3 in the Rust example, the first offer beats the library.
private def table : Table :=
  ⟨[],[lib 3],[[⟨true,[]⟩,⟨false,[user]⟩,⟨false,[offers]⟩,⟨true,[lib 3]⟩]],pos,fun _ => False,fun _ _ => offers⟩

private def before : Demand := ⟨user,⟨7,false⟩,false⟩

example : Eligible .gnu [user] (before,offers) ∧
    Then table [user] ⟨0,1,0,0⟩ user before
      [⟨⟨user,before,offers⟩,(Due.mk 0 1 0 0).next (table.size 0) (pos offers)⟩] := by
  have c : Cell [lib 3,user] 7 0 0 (slots 7) := by
    constructor
    · simp [Provides,slots,side,activate,pending,seed,lib,user]
    · intro s m _
      change s ∈ [⟨lib 3,.first⟩] at m
      cases List.mem_singleton.mp m
      simp [Provides,lib]
  have p : Prefix pos ⟨0,2,false⟩ [lib 3,user] [user] 7 (slots 7) := by
    refine ⟨by simp,?_,?_⟩
    · intro o m has out
      have := c.hardware.mpr ⟨o,m,has,out⟩
      omega
    · intro s m _
      change s ∈ [⟨lib 3,.first⟩] at m
      cases List.mem_singleton.mp m
      simp [lib,user,pos,Cursor.seen]
  refine early_queue (t := table) (d := before) c p rfl rfl ?_ _ _ ?_ ?_ ?_ rfl (by decide)
  · intro s m _
    change s ∈ [⟨lib 3,.first⟩] at m
    cases List.mem_singleton.mp m
    simp [table,lib,pos,Cursor.seen]
  · exact ⟨_,List.mem_cons_self,⟨false,[offers]⟩,by simp,rfl,List.mem_cons_self⟩
  · simp [Offers,Answers,before,offers,lib]
  · rintro ⟨g,mg,_,which⟩
    cases List.mem_singleton.mp mg
    have lt := (which.resolve_left (by simp [table])) offers ⟨_,List.mem_cons_self,⟨false,[offers]⟩,by simp,rfl,List.mem_cons_self⟩
      (by simp [Offers,Answers,before,offers,lib])
    simp [Place.Lt,table,pos,offers,lib] at lt

end LinkResolve.Shadows.Controls
