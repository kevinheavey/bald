import PeNameSort

/-! Three sections of `.CRT$XC` from two files. Two of their names are longer than a key and start alike. -/
open Aeneas Aeneas.Std Result bald_pe_section_order bald_par PartialLoop
open PeNameSort
namespace PeNameExample

def aa : List Std.U8 := [46#u8,67#u8,82#u8,84#u8,36#u8,88#u8,67#u8,65#u8,65#u8]
def ab : List Std.U8 := [46#u8,67#u8,82#u8,84#u8,36#u8,88#u8,67#u8,65#u8,66#u8]
def z : List Std.U8 := [46#u8,67#u8,82#u8,84#u8,36#u8,88#u8,67#u8,90#u8]

/-- Section 0 is `.CRT$XCAB`, section 1 `.CRT$XCAA`, and the others `.CRT$XCZ`. -/
def named (i : bald_pe_write_types.InputSectionRef) : List Std.U8 := if i.section = 0#u32 then ab else if i.section = 1#u32 then aa else z

theorem short (i : bald_pe_write_types.InputSectionRef) : (named i).length ≤ Std.Usize.max := by
  unfold named; split <;> [skip;split] <;> simp [aa,ab,z] <;> scalar_tac

def name_ : core.ops.function.Fn Unit bald_pe_write_types.InputSectionRef (Slice Std.U8) :=
  ⟨⟨⟨fun _ i => ok (.from (named i) (short i))⟩,fun f i => ok (.from (named i) (short i),f)⟩,fun _ i => ok (.from (named i) (short i))⟩

/-- The first eight bytes. -/
def ka : Std.U64 := 0x2e43525424584341#u64
def kz : Std.U64 := 0x2e4352542458435a#u64

def rows : alloc.vec.Vec Row := ⟨.from [(⟨0#u32,2#u32⟩,0#u32,kz),(⟨0#u32,0#u32⟩,0#u32,ka),(⟨1#u32,1#u32⟩,0#u32,ka)] (by simp; scalar_tac)⟩

theorem sorted (par : Par) : Gives (sort_names name_ par rows (.from [ka] (by simp; scalar_tac)) (.from [] (by simp)) ()) fun r =>
    r.val = StableLists.sorted (order [ka] [] named) rows.val := by
  have h := sort_names_ok name_ par rows (.from [ka] (by simp; scalar_tac)) (.from [] (by simp)) () named (fun a _ => ⟨_,rfl,by simp⟩) (by simp)
  simpa only [Slice.from_val] using h

/-- `.CRT$XCAA` comes before `.CRT$XCAB`, which has the same key. -/
theorem ordered : (compare (bytes aa) (bytes ab)).isLE = true := by
  have first : PeNameOrder.whole ka aa = aa := by decide
  have second : PeNameOrder.whole ka ab = ab := by decide
  have order_ : order [ka] [] named (⟨1#u32,1#u32⟩,0#u32,ka) (⟨0#u32,0#u32⟩,0#u32,ka) = .lt := by
    have place : byPlace (⟨1#u32,1#u32⟩,0#u32,ka) (⟨0#u32,0#u32⟩,0#u32,ka) = .eq := (place_eq _ _).mpr rfl
    unfold order compareLex
    rw [place]
    simp only [Ordering.eq_then,compareOn,within,List.mem_singleton,ite_true,show named ⟨1#u32,1#u32⟩ = aa from rfl,show named ⟨0#u32,0#u32⟩ = ab from rfl,first,second]
    decide
  have := names_ordered (long := [ka]) (ranks := []) (named := named) (a := (⟨1#u32,1#u32⟩,0#u32,ka)) (b := (⟨0#u32,0#u32⟩,0#u32,ka)) rfl (.inl (by decide)) (.inl (by decide))
    ⟨rfl,by decide⟩ (fun _ _ => by simp) (by decide) (by decide) (by rw [order_]; rfl)
  exact this

#print axioms sorted
#print axioms ordered
end PeNameExample
