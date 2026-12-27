import ImagePacking
import ImageStageJoin

/-! Legacy startup lists in ordinary static layouts. Work locally in the room containing
each list. Neither the other rooms nor the other conditions of the image claim are needed.
In particular the packing evidence below does not assume either startup-table check. -/
namespace SystemLink.Stages.DriverLegacyWalk
open Meaning LayoutRooms

def indices (c : Case) (name : String) : List Nat :=
  (List.range c.program.atoms.size).filter fun i => c.program.atoms[i]!.data.name == name

def key (c : Case) (i : Nat) : Section :=
  let a := c.program.atoms[i]!
  (a.file,a.data.index)

def lookup (c : Case) (i : Nat) : Option Nat := c.places.base[key c i]?

/-- An interval in a packed room. Keep even zero-sized boundary pieces in the
projection onto the input order. Other contents may precede or follow the list. -/
structure Interval (c : Case) (l : LayoutResult) (kept : Section → Bool) (name : String) (k : Nat) (r : Place)
    (zs : List (Nat × Piece)) : Prop where
  room : l.image.places[k]? = some r
  order : indices c name = zs.map Prod.fst
  block : ∃ before after, l.pieces.filter (·.room == k) = before ++ (zs.map Prod.snd ++ after)
  packed : ∃ stop ≤ r.size, Chain 0 (l.pieces.filter (·.room == k)) stop
  parts : ∀ z ∈ zs, z.2.toLayoutPart = LayoutPart.of c.program z.1 ∧
    z.2.align ≠ 0 ∧ r.addr % z.2.align = 0 ∧ z ∈ l.pairs c.program kept

variable {kept : Section → Bool} {c : Case} {l : LayoutResult} {name : String} {k : Nat} {r : Place} {zs : List (Nat × Piece)}

/-- Ordinary static placement needs no extra rows for merged or unwind sections. -/
structure Addresses (c : Case) (l : LayoutResult) (kept : Section → Bool) : Prop where
  base : c.places.base = bases c.program (l.rows c.program kept)
  distinct : ((l.rows c.program kept).map fun (i,a) =>
    (((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) : Section),a)).Pairwise fun a b => (a.1 == b.1) = false

theorem Addresses.missing (a : Addresses c l kept) {i : Nat}
    (absent : key c i ∉ (placed c.program kept).map (key c)) : lookup c i = none := by
  unfold lookup
  rw [a.base]
  unfold bases
  apply Std.HashMap.getElem?_ofList_of_contains_eq_false
  simp only [Bool.eq_false_iff,List.contains_eq_mem]
  intro mem
  obtain ⟨_,m,e⟩ := List.mem_map.mp (of_decide_eq_true mem)
  obtain ⟨_,row,rfl⟩ := List.mem_map.mp m
  obtain ⟨⟨j,p⟩,pair,rfl⟩ := List.mem_map.mp row
  exact absent (List.mem_map.mpr ⟨j,(List.of_mem_zip pair).1,e⟩)

theorem Addresses.lookup_eq (a : Addresses c l kept) {z : Nat × Piece} (mem : z ∈ l.pairs c.program kept) :
    lookup c z.1 = some (l.address z.2) := by
  have row : (z.1,l.address z.2) ∈ l.rows c.program kept := List.mem_map.mpr ⟨z,mem,rfl⟩
  unfold lookup
  rw [a.base]
  exact Std.HashMap.getElem?_ofList_of_mem (k := (c.program.atoms[z.1]!.file,c.program.atoms[z.1]!.data.index))
    (by simp [key]) a.distinct (List.mem_map.mpr ⟨_,row,rfl⟩)

private theorem rows (a : Addresses c l kept) (h : Interval c l kept name k r zs) :
    ((indices c name).filterMap fun i => (lookup c i).map (i,·)) =
      zs.map fun z => (z.1,l.address z.2) := by
  rw [h.order,List.filterMap_map]
  have aux : ∀ ys : List (Nat × Piece), ys ⊆ zs →
      ys.filterMap ((fun i => (lookup c i).map (i,·)) ∘ Prod.fst) =
        ys.map fun z => (z.1,l.address z.2) := by
    intro ys
    induction ys with
    | nil => simp
    | cons z ys ih =>
      intro sub
      rw [List.filterMap_cons]
      simp only [Function.comp_apply,a.lookup_eq (h.parts z (sub (by simp))).2.2.2,Option.map_some,List.map_cons]
      exact congrArg _ (ih (List.cons_subset.mp sub).2)
  exact aux zs (by simp)

/-- Transfer a nonempty interval from room offsets to the actual addresses. -/
theorem interval_fills {z : Nat × Piece} (h : Interval c l kept name k r (z::zs)) :
    let ps := (z::zs).map fun y => (y.1,l.address y.2)
    c.fills ps (l.address z.2) ((ps.getLast?.map fun (i,a) => a+(c.data i).size).getD 0) = true := by
  obtain ⟨before,after,block⟩ := h.block
  obtain ⟨stop,_,chain⟩ := h.packed
  rw [block] at chain
  obtain ⟨_,_,tail⟩ := chain.split
  obtain ⟨endOff,mid,_⟩ := tail.split
  have places : ∀ y ∈ z::zs, l.address y.2 = r.addr+y.2.offset ∧ r.addr % y.2.align = 0 ∧
      y.2.size = (c.data y.1).size ∧ y.2.align = (c.data y.1).align := by
    intro y my
    obtain ⟨part,_,aligned,_⟩ := h.parts y my
    have inside : y.2 ∈ l.pieces.filter (·.room == k) := by
      rw [block]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨y,my,rfl⟩))
    have same := beq_iff_eq.mp (List.mem_filter.mp inside).2
    obtain ⟨lt,atRoom⟩ := Array.getElem?_eq_some_iff.mp h.room
    rw [data_source]
    refine ⟨?_,aligned,congrArg LayoutPart.size part,congrArg LayoutPart.align part⟩
    unfold LayoutResult.address
    rw [same,getElem!_pos l.image.places k lt,atRoom]
  have zero := (h.parts z (by simp)).2.1
  have align := mid.aligned z.2 (by simp) zero
  have start : Chain z.2.offset ((z::zs).map Prod.snd) endOff := by
    cases mid with
    | cons _ rest => exact .cons (up_idem zero align).symm rest
  have run := filled (z::zs) z.2.offset endOff places (beq_iff_eq.mp start.run)
  dsimp only
  unfold Case.fills
  apply beq_iff_eq.mpr
  rw [(places z (by simp)).1]
  refine run.trans (congrArg some ?_)
  cases last : (z::zs).getLast? with
  | none => simp at last
  | some y =>
    have my := List.mem_of_getLast? last
    have stop := mid.last y.2 (by rw [List.getLast?_map,last]; rfl)
    rw [List.getLast?_map,last]
    simp only [Option.map_some,Option.getD_some,stop,(places y my).1,(places y my).2.2.1,Nat.add_assoc]

/-- Each legacy family is absent from the placed sections or has a packed interval.
The packing and order of unrelated sections outside those rooms are immaterial. -/
theorem walked (a : Addresses c l kept) (h : ∀ name ∈ [".tm_clone_table",".ctors",".dtors",".jcr"],
    (∀ i ∈ indices c name, key c i ∉ (placed c.program kept).map (key c)) ∨ ∃ k r zs, Interval c l kept name k r zs) :
    c.walked = true := by
  refine List.all_eq_true.mpr fun name mem => ?_
  let found := (indices c name).filterMap fun i => (lookup c i).map (i,·)
  change (found.isEmpty || found.length == (indices c name).length &&
    match found with
    | [] => true
    | (_,start)::_ => c.fills found start ((found.getLast?.map fun (i,a) => a+(c.data i).size).getD 0)) = true
  rcases h name mem with absent | ⟨k,r,zs,placed⟩
  · have empty : found = [] := List.filterMap_eq_nil_iff.mpr fun i m => by simp [a.missing (absent i m)]
    simp only [empty,List.isEmpty_nil,Bool.true_or]
  dsimp only [found]
  rw [rows a placed,placed.order]
  cases zs with
  | nil => rfl
  | cons z zs =>
    simp only [Bool.or_eq_true]
    exact .inr (Bool.and_eq_true_iff.mpr ⟨by simp,interval_fills placed⟩)

#print axioms walked
end SystemLink.Stages.DriverLegacyWalk
