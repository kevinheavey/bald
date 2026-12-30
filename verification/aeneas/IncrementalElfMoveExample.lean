import IncrementalElfMoveDirect

/-! A loaded data owner moves from [1,3) to [4,6) in one segment.
A kept owner at 3 separates the ranges. The one-byte test stamp reads
the destination and its own cleared slot. -/
open Aeneas Aeneas.Std Result
open ReplacedLink (Layout Placed Clear Sound)
namespace IncrementalElf.Moving.Sample
set_option maxRecDepth 4096

def owner (start : Nat) (data : List UInt8) : Placed Unit UInt8 :=
  ⟨⟨data,[],fun _ _ _ => none,fun _ _ => rfl,1,true,true,false⟩,
    0x400000 + start,data.length,start,start + data.length⟩

def payload : List UInt8 := [17,34]
def stays := owner 3 [99]
def gone := owner 1 payload
def fresh := owner 4 payload

def stamp : PatchedLink.Stamp UInt8 :=
  ⟨6,7,fun m _ => (m 4).getD 0 + (m 6).getD 0⟩

def layout (p : Placed Unit UInt8) : Layout Unit UInt8 :=
  ⟨[⟨0x400000,7,0,7,true,false⟩],fun _ => p.address,[stays,p],
   fun i => if i < 7 then some (if i = 0 then 9 else 0) else none,
   fun _ _ _ => 0,0,some stamp⟩

def image := [9#u8,17#u8,34#u8,99#u8,0#u8,0#u8,0#u8]

theorem original : bytes (file image) = (layout gone).written.image := by
  funext i
  by_cases h : i < 7
  · interval_cases i <;> rfl
  rw [show bytes (file image) i = none from List.getElem?_eq_none
    (show (file image).data.toList.length ≤ i from Nat.le_of_not_lt h)]
  simp only [PatchedLink.Written.image,PatchedLink.stamped,ReplacedLink.Layout.written,layout,stamp]
  rw [ite_eq_right (by omega)]
  simp [PatchedLink.Written.plain,ReplacedLink.Placed.piece,PatchedLink.Piece.Has,
    owner,stays,gone,payload,h,show ¬ i < 4 by omega,show ¬ i < 3 by omega]

theorem placed : Sound (layout gone) where
  apart := by simp [layout,Clear,stays,gone,owner,payload]
  stamp := by simp [layout,stamp,stays,gone,owner,payload]
  suits p mem := by
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;>
      exact ⟨Nat.one_dvd _,fun _ => ⟨⟨0x400000,7,0,7,true,false⟩,by simp [layout],by decide⟩⟩

theorem moves : ReplacedLink.Moves (layout gone) (layout fresh) [stays] [gone] [fresh] :=
  ⟨.refl _,.refl _,fun _ h => h,⟨rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩

theorem free : ReplacedLink.Free (layout fresh) [stays] [fresh] where
  stays := by simp [Clear,stays,fresh,owner,payload]
  apart := by simp
  stamp := by simp [layout,stamp,fresh,owner,payload]
  suits p mem := by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨Nat.one_dvd _,fun _ => ⟨⟨0x400000,7,0,7,true,false⟩,by simp [layout],by decide⟩⟩

def clears (a n : Nat) : Bool := a == 0x400001 && n == 2

theorem plan : Plan (layout fresh) [gone] [fresh] 0xcc clears image.length := by
  refine ⟨by decide,by decide,?_,by decide,?_⟩
  · intro p mem j hit _
    obtain rfl := List.mem_singleton.mp mem
    change 1 ≤ j ∧ j < 3 at hit
    change (if j < 7 then some (if j = 0 then 9 else 0) else none) = some (0 : UInt8)
    rw [ite_eq_left (by omega),ite_eq_right (by omega)]
  · intro p mem k _
    obtain rfl := List.mem_singleton.mp mem
    rfl

def resolve (a : Std.U64) : Result (core.result.Result Std.U64 String) :=
  if a == 0x400001#u64 then ok (.Ok 1#u64)
  else if a == 0x400004#u64 then ok (.Ok 4#u64)
  else ok (.Err "unmapped")

def lookup : Resolver Unit :=
  ⟨⟨⟨fun _ a => resolve a⟩,fun _ a => do let k ← resolve a; ok (k,())⟩,fun _ a => resolve a⟩

def wipe : Slice Std.U8 := .from [0#u8,0#u8] (by simp; scalar_tac)
def copy : Slice Std.U8 := .from [17#u8,34#u8] (by simp; scalar_tac)
def calls : List Call := [(0x400001#u64,wipe),(0x400004#u64,copy)]

private theorem home {a o : Std.U64} (found : lookup.call () a = ok (.Ok o)) :
    ∀ k, PutBytes.Home lookup () [] a k → k = o.val := by
  rintro k (⟨before,r,after,eq,_⟩ | ⟨_,v,h,rfl⟩)
  · simp at eq
  · rw [core.result.Result.Ok.inj (ok_injective (h.symm.trans found))]

theorem matched : List.Forall₂ (Sends lookup () []) calls (requests 0xcc [gone] [fresh]) :=
  .cons ⟨rfl,rfl,home (o := 1#u64) rfl⟩ (.cons ⟨rfl,rfl,home (o := 4#u64) rfl⟩ .nil)

theorem ran : ∃ q, PutBytes.Puts lookup () calls ([],empty) ([],q) ∧
    bald_elf_replace_placed.finish noSegments q = ok q :=
  submit calls (by
    intro c m
    simp only [calls,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨by simp [wipe],1#u64,rfl⟩
    · exact ⟨by simp [copy],4#u64,rfl⟩) empty (by simp [empty,alloc.vec.Vec.new,calls]; scalar_tac)

theorem moved : ∃ q, PutBytes.Puts lookup () calls ([],empty) ([],q) ∧
    bald_elf_replace_placed.finish noSegments q = ok q ∧
    let result := Production.publish 0 (some stamp) (file (ordered image q))
    Writes (layout gone) (layout fresh) (file image) result ∧
    bytes result 0 = some 9 ∧ bytes result 1 = some 0 ∧ bytes result 2 = some 0 ∧
    bytes result 3 = some 99 ∧ bytes result 4 = some 17 ∧ bytes result 5 = some 34 ∧
    bytes result 6 = some 17 ∧ result ≠ file image := by
  obtain ⟨q,puts,finish⟩ := ran
  have alloc : Allocated lookup () [] image calls :=
    ⟨⟨by simp,by simp⟩,rfl,by simp⟩
  obtain ⟨_,_,writes,_⟩ := move (last := noSegments) moves free (by simp [ReplacedLink.Follows,stays,owner])
    plan (by simp [layout,stamp,image]) alloc matched puts finish .logical
  have exactFile := (writes.exact placed original).2
  refine ⟨q,puts,finish,writes,?_⟩
  change bytes (Production.publish 0 (some stamp) (file (ordered image q))) = _ at exactFile
  rw [exactFile]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun same => ?_⟩
  rw [same] at exactFile
  have impossible : some (17 : UInt8) = some 0 := congrFun exactFile 1
  contradiction

theorem unmapped_target : bald_elf_replace_placed.put lookup noRooms () empty 0x400007#u64 copy =
    ok (.Err "unmapped",noRooms,empty) :=
  refused _ _ _ (by simp [copy]) _ rfl

theorem short : ¬ Plan (layout fresh) [gone] [fresh] 0xcc clears 5 := by
  intro h
  have no : 6 ≤ 5 := (h.live fresh List.mem_cons_self).2.1
  omega

/-- Run the translated calls and reverse the isolated pieces before storing.
The outer option distinguishes a failed call from the sweep's refusal. -/
def replay (limit : Std.Usize) : Option (Option (List Nat)) :=
  match (do
    let (a,rs,q) ← bald_elf_replace_placed.put lookup noRooms () empty 0x400001#u64 wipe
    let (b,rs,q) ← bald_elf_replace_placed.put lookup rs () q 0x400004#u64 copy
    match a,b with
    | .Ok (),.Ok () =>
      let q ← bald_elf_replace_placed.finish (.from rs.val rs.property) q
      let alone ← bald_elf_replace_elf.alone q.bytes.slice limit
      match alone with
      | none => ok none
      | some marks =>
        let chunks ← bald_elf_replace_elf.pieces q.bytes.slice (alloc.vec.Vec.deref marks)
        let stored := StoredWrites.stored image q.bytes.val marks.val chunks.val.reverse
        ok (some (stored.map (·.val)))
    | _,_ => fail .panic : Result (Option (List Nat))).match with
  | .ok r => some r
  | _ => none

#guard replay 7#usize == some (some [9,0,0,99,17,34,0])
#guard replay 5#usize == some none

#print axioms original
#print axioms placed
#print axioms moves
#print axioms free
#print axioms plan
#print axioms matched
#print axioms ran
#print axioms moved
#print axioms unmapped_target
#print axioms short
end IncrementalElf.Moving.Sample
