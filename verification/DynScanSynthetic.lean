import IndexedList
import DynScanInput

/-! Production order of ordinary GOT, GLOB_DAT, COPY and resolver records.
Identifiers key the allocation. The independent dynamic index goes on wire. -/
namespace Relr.Dynamic.Scan
open Wire Order

structure Slot where
  key : Nat
  pos : Nat
  ref : Backend.Ref
  addend : Int := 0
  atOffset : Bool := false
  tagged : Bool := false

abbrev Demand := Nat × Backend.Ref

def distinct : List Demand → List Demand
  | [] => []
  | d::ds => d :: (distinct ds).filter (fun e => e.1 != d.1)

theorem firstSlot (ds : List Demand) (k : Nat) :
    (distinct ds).find? (fun d => d.1 == k) = ds.find? (fun d => d.1 == k) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [distinct,List.find?_cons,List.find?_cons]
    by_cases h : d.1 = k
    · simp [h]
    · have p : (fun e : Demand => decide ((e.1 != d.1) = true ∧ (e.1 == k) = true)) = fun e => e.1 == k := by
        funext e
        by_cases ec : e.1 = k
        · simp [ec,Ne.symm h]
        · simp [ec]
      rw [show (d.1 == k) = false by simp [h],List.find?_filter,p,ih]

theorem keys (ds : List Demand) : ((distinct ds).map Prod.fst).Nodup := by
  induction ds with
  | nil => simp [distinct]
  | cons d ds ih =>
    rw [distinct,List.map_cons,List.nodup_cons]
    refine ⟨?_,?_⟩
    · simp
    · rw [List.Nodup,List.pairwise_map] at ih ⊢
      exact ih.filter _

def allocate (a : Arch) (base : Nat) (ds : List Demand) :=
  (distinct ds).indexed.map fun (i,d) => Slot.mk d.1 (base+i*(layout a).t.width) d.2 0 false false

private theorem inj {xs : List Demand} (k : (xs.map Prod.fst).Nodup) {x y : Demand}
    (hx : x ∈ xs) (hy : y ∈ xs) (h : x.1 = y.1) : x = y := by
  induction xs with
  | nil => contradiction
  | cons d ds ih =>
    rw [List.map_cons,List.nodup_cons] at k
    rcases List.mem_cons.mp hx with rfl|hx2 <;> rcases List.mem_cons.mp hy with eq|hy2
    · exact eq.symm
    · exact False.elim (k.1 (List.mem_map.mpr ⟨y,hy2,h.symm⟩))
    · subst d; exact False.elim (k.1 (List.mem_map.mpr ⟨x,hx2,h⟩))
    · exact ih k.2 hx2 hy2

theorem position (a : Arch) (base i : Nat) (ds : List Demand) (s : Slot)
    (h : (allocate a base ds)[i]? = some s) :
    s.pos = base+i*(layout a).t.width ∧ ds.find? (fun d => d.1 == s.key) = some (s.key,s.ref) := by
  simp only [allocate,List.getElem?_map,List.indexed, List.getElem?_indexedFrom, Nat.zero_add,Option.map_map] at h
  cases hit : (distinct ds)[i]? with
  | none => simp [hit] at h
  | some d =>
    simp [hit] at h
    subst s
    refine ⟨rfl,?_⟩
    rw [← firstSlot]
    have mem := List.mem_iff_getElem?.mpr ⟨_,hit⟩
    have ex := (List.find?_isSome (p := fun t : Demand => t.1 == d.1)).mpr ⟨d,mem,by simp⟩
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ex
    obtain ⟨eq,pre,post,split,_⟩ := List.find?_eq_some_iff_append.mp hw
    have wm : w ∈ distinct ds := by rw [split]; simp
    have unique := (keys ds)
    have h' := inj unique wm mem (beq_iff_eq.mp eq)
    subst w; exact hw

structure Copy where
  site : Nat
  index : Nat
  duplicate : Bool

structure Alias where
  owner : Nat
  index : Nat
  selected : Bool

structure Frame where
  slots : List Slot := []
  loader : List Nat := []
  auth : List Nat := []
  addends : Bool := false
  pack : Bool := false
  copies : List Copy := []
  aliases : List Alias := []
  igot : Nat := 0
  inDyn : Bool := false
  resolvers : List Nat := []
  resolverWords : Bool := false

/-- For word slots, GNU PPC32 places the four-word header after up to
0x7ffc bytes. All other modes keep their ABI-specific leading words. -/
def placed (a : Arch) (lld : Bool) (base i : Nat) :=
  if a == .Ppc32 && !lld then base+4*i+(if 4*i ≥ 0x7ffc then 16 else 0)
  else base+(Mir.reserve a lld+i)*(layout a).t.width

theorem separated (a : Arch) (lld : Bool) (base i j : Nat) (h : i < j) :
    placed a lld base i + (layout a).t.width ≤ placed a lld base j := by
  unfold placed
  split
  · rename_i mode
    have eq := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp mode).1
    subst a
    change _ + 4 ≤ _
    split <;> split <;> omega
  · have advance := Nat.mul_le_mul_right (layout a).t.width
      (show Mir.reserve a lld + i + 1 ≤ Mir.reserve a lld + j by omega)
    rw [Nat.add_mul _ 1,Nat.one_mul] at advance
    omega

def prepare (a : Arch) (lld : Bool) (base : Nat) (gs : List (Group Row Use)) : Frame :=
  let ss := (allocate a base (gotUses gs)).indexed.map fun (i,s) => {s with pos := placed a lld base i}
  { slots := ss, loader := (ss.filter fun s => s.ref.dynamic || s.ref.preemptible).map Slot.key }

def symbolRow (kind site idx : Nat) (addend : Int) : Record :=
  ⟨site,idx <<< 32 ||| kind,Backend.signed addend⟩

def primary (f : Frame) (k : Nat) :=
  f.slots.find? (fun s => s.key == k && !s.atOffset)

def action (f : Frame) (k : Nat) :=
  Mir.importRoute (primary f k).isSome f.addends (f.auth.contains k)

def missing (f : Frame) := f.loader.find? (fun k => action f k == 2)

theorem needed (f : Frame) (k : Nat) :
    action f k = 2 ↔ primary f k = none ∧ f.addends = false ∧ k ∉ f.auth := by
  unfold action Mir.importRoute
  cases primary f k <;> cases f.addends <;> simp

def globalsAt (a : Arch) (f : Frame) :=
  f.loader.filterMap fun k =>
    if action f k == 1 then (primary f k).map (fun s => symbolRow (layout a).t.glob s.pos s.ref.index 0)
    else none

theorem glob (a : Arch) (f : Frame) (r : Record) :
    r ∈ globalsAt a f ↔ ∃ k ∈ f.loader, ∃ s, primary f k = some s ∧
      symbolRow (layout a).t.glob s.pos s.ref.index 0 = r := by
  rw [globalsAt,List.mem_filterMap]
  apply exists_congr
  intro k
  unfold action Mir.importRoute
  cases primary f k <;> simp

def specialAt (a : Arch) (f : Frame) :=
  if f.addends then f.slots.filterMap fun s =>
    if Mir.special s.atOffset true s.ref.isGlobal (f.loader.contains s.key) then
      some (symbolRow (layout a).t.glob s.pos s.ref.index s.addend) else none
  else []

theorem special (a : Arch) (f : Frame) (r : Record) :
    r ∈ specialAt a f ↔ f.addends ∧ ∃ s ∈ f.slots,
      s.atOffset ∧ s.ref.isGlobal ∧ s.key ∈ f.loader ∧
      symbolRow (layout a).t.glob s.pos s.ref.index s.addend = r := by
  unfold specialAt
  cases f.addends
  · simp
  · simp only [ite_true,List.mem_filterMap,true_and]
    apply exists_congr
    intro s
    cases s.atOffset <;> cases s.ref.isGlobal <;> simp [Mir.special]

def copyAt (a : Arch) (f : Frame) :=
  (f.copies.filter (fun c => !c.duplicate)).map (fun c => symbolRow (layout a).codes.copy c.site c.index 0) ++
  (f.aliases.filter Alias.selected).filterMap fun z =>
    f.copies[z.owner]?.map fun c => symbolRow (layout a).codes.copy c.site z.index 0

theorem copies (a : Arch) (f : Frame) (r : Record) :
    r ∈ copyAt a f ↔
      (∃ c ∈ f.copies, c.duplicate = false ∧ symbolRow (layout a).codes.copy c.site c.index 0 = r) ∨
      (∃ z ∈ f.aliases, z.selected ∧ ∃ c, f.copies[z.owner]? = some c ∧
        symbolRow (layout a).codes.copy c.site z.index 0 = r) := by
  simp [copyAt,List.mem_filterMap,and_assoc]

def localSlot (f : Frame) (s : Slot) :=
  !(s.addend == 0 && s.ref.resolver.isSome) && (!f.pack || s.tagged) &&
    if s.ref.isGlobal then !f.loader.contains s.key && s.ref.moving
    else !s.ref.absolute && !s.ref.undef

def localAt (a : Arch) (f : Frame) :=
  (f.slots.filter (localSlot f)).map fun s =>
    symbolRow (layout a).t.relative s.pos 0 (Int.ofNat s.ref.value + s.addend)

def width (a : Arch) := if a == .Ppc64V1 then 24 else (layout a).t.width

def descriptors (a : Arch) (f : Frame) :=
  if Mir.descriptors f.resolvers.isEmpty f.inDyn then
    f.resolvers.indexed.map fun (i,v) => symbolRow (layout a).codes.irel (f.igot+i*width a) 0 v
  else []

theorem descriptor (a : Arch) (f : Frame) (i v : Nat) (live : f.inDyn)
    (h : f.resolvers[i]? = some v) :
    (descriptors a f)[i]? = some (symbolRow (layout a).codes.irel (f.igot+i*width a) 0 v) := by
  have b : f.resolvers.isEmpty = false := by
    cases e : f.resolvers with
    | nil => simp [e] at h
    | cons => rfl
  simp [descriptors,b,live,Mir.descriptors,List.indexed, List.getElem?_indexedFrom, Nat.zero_add,h]

def extraAt (a : Arch) (f : Frame) :=
  if Mir.extra (a == .Ppc64V1) (a == .Ppc32) (!f.resolverWords) then
    f.slots.filterMap fun s =>
      if Mir.gotResolver true (s.addend == 0) s.ref.resolver.isSome s.ref.isGlobal
          (a == .Ppc32) (f.loader.contains s.key) then
        s.ref.resolver.map fun v => symbolRow (if a == .Ppc64V1 then 248 else (layout a).codes.irel)
          s.pos 0 v
      else none
  else []

theorem ppcRule (a : Arch) (f : Frame) (s : Slot) :
    Mir.gotResolver true (s.addend == 0) s.ref.resolver.isSome s.ref.isGlobal
          (a == .Ppc32) (f.loader.contains s.key) ↔
      s.addend = 0 ∧ s.ref.resolver.isSome ∧
        ¬(s.ref.isGlobal ∧ a = .Ppc32 ∧ s.key ∈ f.loader) := by
  by_cases h : s.addend = 0 <;> cases s.ref.isGlobal <;> by_cases e : a = .Ppc32 <;> simp [Mir.gotResolver,h,e]

def valid (f : Frame) :=
  (missing f).isNone && f.aliases.all (fun z => !z.selected || z.owner < f.copies.length)

def pool (a : Arch) (f : Frame) (files : Order.Runs) (inputOnly : Bool) : Pool :=
  { files, got := localAt a f, imports := globalsAt a f ++ specialAt a f ++ copyAt a f,
    ifuncs := descriptors a f ++ extraAt a f, inputOnly }

theorem complete (a : Arch) (f : Frame) (files : Order.Runs) (m : Mode) (syms : Symbols) :
    (Order.reorder a m syms (pool a f files false).records).Perm
      (files.flatten.map Prod.snd ++ (localAt a f ++ (globalsAt a f ++ specialAt a f ++ copyAt a f) ++
        (descriptors a f ++ extraAt a f))) := by
  simpa [pool,Pool.additional,List.append_assoc] using Order.exact_pool a (pool a f files false) m syms

end Relr.Dynamic.Scan
