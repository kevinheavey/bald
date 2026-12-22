import LinkResolveContract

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
