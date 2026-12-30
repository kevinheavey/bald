import ResolveExtractSeeds

/-! Four files behind an archive: a library with name 1, an object with the names 1 and 2, another object with name 1, and a library that comes with
`--as-needed` twice, with name 3. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_seeds
open bald_resolve_extract_seeds.bald_resolve_extract_seed_inputs (FileSeed)
open bald_resolve_extract_seeds.bald_resolve_lazy_table (EntryRef)
namespace SeedShadowsCases
set_option linter.unusedTactic false

def words {T : Type} (l : List T) (h : l.length ≤ 9 := by decide) : alloc.vec.Vec T := alloc.vec.Vec.from l (by scalar_tac)
def list {T : Type} (l : List T) (h : l.length ≤ 9 := by decide) : Slice T := Slice.from l (by scalar_tac)

instance : Foreign Unit := by constructor <;> intros <;> exact Unit
def member : bald_resolve_extract_seeds.bald_resolve_lazy_providers.MemberIndex := ⟨⟨1#u32,by decide⟩⟩
@[instance_reducible] instance : Calls Unit := by
  constructor <;> first
  | exact fun _ => ok (⟨words [],none,words [],words [],false,false,false,false⟩ : bald_resolve_extract_seeds.bald_resolve_scan_order.ScanOrder)
  | exact fun _ _ => ok member
  | (intros; first | exact ok false | exact ok none | exact fail .undef)

def named (k : Std.Usize) (h : k.val ≠ 0 := by decide) : EntryRef := ⟨⟨⟨k,by scalar_tac⟩⟩,()⟩
def seed (dso : Bool) (behind : List EntryRef) (maybe : List (EntryRef × Bool)) (h : behind.length ≤ 9 := by decide) (g : maybe.length ≤ 9 := by decide) : FileSeed (σ := Unit) :=
  ⟨words [],words [],words [],none,false,false,words [],words [],words behind h,words [],words maybe g,dso,false,false,words [],words [],words []⟩
def input : bald_resolve_extract_seeds.bald_resolve_extract_types.ExtractionInput Unit where
  is_plugin_input _ := ok false
  extraction_view _ := fail .undef
  extraction_queries_complete _ := ok false
def same : core.ops.function.Fn Unit (Slice Std.U8) (Option (Slice Std.U8)) := ⟨⟨⟨fun _ _ => ok none⟩,fun f _ => ok (none,f)⟩,fun _ _ => ok none⟩

def files : Slice Unit := list [(),(),(),(),()]
def seeds : Slice (FileSeed (σ := Unit)) := list [seed true [named 4#usize] [],seed false [named 4#usize,named 8#usize] [],seed false [named 4#usize] [],
  seed true [] [(named 12#usize,false)],seed true [] [(named 12#usize,false)]]

/-- For each name the first file, the first object, and the libraries that can be left out. -/
def gathered : Option (List (Option Nat × Option Nat × List Nat)) :=
  match (shadows.dso_shadows (σ := Unit) input same () () files seeds (⟨0#usize,0#usize⟩,list []) ()).match with
  | .ok s => some ([1#usize,2#usize,3#usize].map fun k =>
      ((s.first.entries.find? (·.1 == k)).map (·.2.val),(s.regular.entries.find? (·.1 == k)).map (·.2.val),
        ((s.needed.entries.find? (·.1 == k)).map (·.2.libraries.val.map (·.val))).getD []))
  | _ => none
def SeedsFirst := gathered
def SeedsObject := gathered
def SeedsNeeded := gathered
end SeedShadowsCases
