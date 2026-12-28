import DriverLegacyWalk

/-! All four lists share a writable segment. The empty clone-table end marker
shares its address with the next list. The first two constructor words have
distinct addresses even though exchanging them preserves the occupied range. -/
namespace SystemLink.Stages.DriverLegacyWalk.Tests
open Meaning Relr.Elf LayoutRooms

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def entry := 0x4000b0
def start := 0x4010c0

def atom (i : Nat) (name : String) (bytes : List UInt8) : Atom :=
  ⟨0,⟨i,name,1,3,8,bytes.length,0,0,⟨bytes.toArray⟩,#[]⟩⟩

def program : Selection :=
  { options := {fixed := true}, link := default, named := .ofList [0]
    atoms := #[atom 1 ".ctors" (digits 8 (2^64-1)),atom 2 ".ctors" (digits 8 entry),atom 3 ".ctors" (digits 8 0),
      atom 4 ".dtors" (digits 8 entry),atom 5 ".dtors" (digits 8 0),
      atom 6 ".tm_clone_table" (digits 8 entry ++ digits 8 entry),atom 7 ".tm_clone_table" [],
      atom 8 ".jcr" (digits 8 0)] }

def image : ByteArray :=
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 entry ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 2 ++
    digits 2 64 ++ digits 4 0
  let load := fun flags off addr size =>
    digits 4 1 ++ digits 4 flags ++ digits 8 off ++ digits 8 addr ++ digits 8 addr ++
    digits 8 size ++ digits 8 size ++ digits 8 4096
  let code : List UInt8 := [0x31,0xff,0xb8,60,0,0,0,0x0f,0x05]
  ⟨(header ++ load 5 0 0x400000 185 ++ load 6 192 start 64 ++ code ++ digits 7 0 ++
    program.atoms.toList.flatMap fun (a : Atom) => a.data.data.data.toList).toArray⟩

def room : Stages.Place := ⟨start,192,64⟩
def piece (i off : Nat) : Piece := ⟨.of program i,0,off⟩
def ct := [piece 0 0,piece 1 8,piece 2 16]
def dt := [piece 3 24,piece 4 32]
def tm := [piece 5 40,piece 6 56]
def jc := [piece 7 56]

def layout : LayoutResult :=
  ⟨#[{name := ".data",size := 64,align := 8,change := .always}],ct ++ dt ++ tm ++ jc,[],⟨#[room],[],256,0⟩,[]⟩

def keep : Section → Bool := fun _ => true
def places : Places := {base := bases program (layout.rows program keep),startup := some (0,0)}
def exampleCase (f : File) : Case := ⟨program,places,f⟩

theorem packed : ∃ stop ≤ room.size, Chain 0 (layout.pieces.filter (·.room == 0)) stop := by
  refine ⟨64,by decide,?_⟩
  change Chain 0 [piece 0 0,piece 1 8,piece 2 16,piece 3 24,piece 4 32,piece 5 40,piece 6 56,piece 7 56] 64
  exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil _))))))))

private theorem placedIndices : placed program keep = [0,1,2,3,4,5,6,7] := by decide +kernel

theorem addresses (f : File) : Addresses (exampleCase f) layout keep := by
  refine ⟨rfl,?_⟩
  change ((layout.rows program keep).map fun (i,a) =>
    (((program.atoms[i]!.file,program.atoms[i]!.data.index) : Section),a)).Pairwise fun a b => (a.1 == b.1) = false
  rw [LayoutResult.rows,placedIndices]
  decide +kernel

theorem positive (f : File) : (exampleCase f).walked = true := by
  have pairs : layout.pairs (exampleCase f).program keep =
      [(0,piece 0 0),(1,piece 1 8),(2,piece 2 16),(3,piece 3 24),
       (4,piece 4 32),(5,piece 5 40),(6,piece 6 56),(7,piece 7 56)] := by
    change layout.pairs program keep = _
    unfold LayoutResult.pairs
    rw [placedIndices]
    rfl
  apply walked (addresses f)
  intro name mem
  right
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  refine ⟨0,room,[(5,piece 5 40),(6,piece 6 56)],rfl,rfl,⟨ct ++ dt,jc,rfl⟩,packed,?_⟩
  rotate_left
  refine ⟨0,room,[(0,piece 0 0),(1,piece 1 8),(2,piece 2 16)],rfl,rfl,⟨[],dt ++ tm ++ jc,rfl⟩,packed,?_⟩
  rotate_left
  refine ⟨0,room,[(3,piece 3 24),(4,piece 4 32)],rfl,rfl,⟨ct,tm ++ jc,rfl⟩,packed,?_⟩
  rotate_left
  refine ⟨0,room,[(7,piece 7 56)],rfl,rfl,⟨ct ++ dt ++ tm,[],rfl⟩,packed,?_⟩
  all_goals
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    repeat' apply And.intro
    all_goals first
      | rfl
      | exact Nat.succ_ne_zero 7
      | simp [pairs]

def swapped : Places :=
  { places with base := (places.base.insert (0,1) (start+8)).insert (0,2) start }

def missing : Places := { places with base := places.base.erase (0,7) }

def gap : Places := { places with base := places.base.insert (0,5) (start+40) }

def opens : Bool :=
  match File.open image places.startup with
  | .ok f => f.view.kind == 2 && f.view.interp.isNone
  | .error _ => false

theorem witness : ∃ f, File.open image places.startup = .ok f ∧
    f.view.kind = 2 ∧ f.view.interp = none ∧ (exampleCase f).walked = true ∧ (exampleCase f).present.length = 8 ∧
    (Case.mk program swapped f).walked = false ∧ (Case.mk program missing f).walked = false ∧
    (Case.mk program gap f).walked = false := by
  have ok : opens = true := by decide +kernel
  unfold opens at ok
  split at ok
  case h_2 => exact False.elim (Bool.false_ne_true ok)
  rename_i f opened
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  refine ⟨f,opened,ok.1,ok.2,positive f,?_⟩
  simp only [exampleCase,swapped,missing,gap,places,LayoutResult.rows,placedIndices]
  decide_cbv

#print axioms positive
#print axioms witness
end SystemLink.Stages.DriverLegacyWalk.Tests
