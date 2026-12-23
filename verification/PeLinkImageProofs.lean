import PeLinkImageCheck

/-! What follows for a program from a checked file. `Sound` speaks about
tables, and these theorems about the loader that acts on them: sections do
not overlap, moving the image adjusts each pointer once, each import slot
receives its import, and searching for an exported name finds it. The
checker reads the finished bytes, so nothing here trusts the linker. -/
namespace PeLink
open CoreLink Relr

/-! ## One view for each file -/

private theorem store_get (f : Nat → Nat) (a n i : Nat) (h : i < n) :
    (Store.read f a n)[i]? = some (f (a+i)) := by
  simp [Store.read,h]

private theorem text_shorter {m : Mapped} {a : Nat} {s t : String} (hs : m.Text a s) (ht : m.Text a t) :
    t.length ≤ s.length := by
  obtain ⟨_,_,_,es⟩ := hs
  obtain ⟨_,_,free,et⟩ := ht
  refine Nat.le_of_not_lt fun lt => free ?_
  have zero := store_get m.byte a (s.length+1) s.length (by omega)
  have same := store_get m.byte a (t.length+1) s.length (by omega)
  rw [es,List.getElem?_append_right (by simp [String.length])] at zero
  rw [et,List.getElem?_append_left (by simpa [String.length] using lt)] at same
  simp only [List.length_map,String.length_toList,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at zero
  exact List.mem_of_getElem? (same.trans (by rw [← zero]))

theorem text_unique {m : Mapped} {a : Nat} {s t : String} (hs : m.Text a s) (ht : m.Text a t) : s = t := by
  have len : s.length = t.length := Nat.le_antisymm (text_shorter ht hs) (text_shorter hs ht)
  have e := hs.2.2.2.symm.trans ((congrArg (fun n => Store.read m.byte a (n+1)) len).trans ht.2.2.2)
  have e := List.append_cancel_right e
  apply String.toList_inj.mp
  exact (List.map_inj_right fun x y h => Char.toNat_inj.mp h).mp e

theorem rows_unique {one : Nat → α → Prop} {last : Nat → Prop} {stride : Nat}
    (single : ∀ a x y, one a x → one a y → x = y) :
    ∀ {xs ys : List α} {a : Nat}, Rows one last stride a xs → Rows one last stride a ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, k => absurd h k.1
  | _ :: _, [], _, h, k => absurd k h.1
  | _ :: _, _ :: _, a, h, k => by
    rw [single a _ _ h.2.1 k.2.1,rows_unique single h.2.2 k.2.2]

theorem wants_unique {m : Mapped} {w a : Nat} {x y : ImportName} (h : Wants m w a x) (k : Wants m w a y) :
    x = y := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  cases x <;> cases y <;> simp only at h k
  · congr 1; omega
  · omega
  · omega
  · rw [text_unique h.2.2.2 k.2.2.2,h.2.2.1,k.2.2.1]

private theorem slot_unique {m : Mapped} {w l t a : Nat} {r : Nat → Prop} {x y : Nat × ImportName}
    (h : Slot m w l t r a x) (k : Slot m w l t r a y) : x = y :=
  Prod.ext (h.1.trans k.1.symm) (wants_unique h.2.2 k.2.2)

private theorem import_ext {x y : Import} (a : x.library = y.library) (b : x.delayed = y.delayed)
    (c : x.slots.toList = y.slots.toList) : x = y := by
  cases x; cases y; simp_all [Array.toList_inj]

theorem startup_unique {m : Mapped} {w a : Nat} {t : Nat × Nat} {x y : Import}
    (h : Startup m w t a x) (k : Startup m w t a y) : x = y :=
  import_ext (text_unique h.library k.library) (h.now.trans k.now.symm)
    (rows_unique (one := Slot m w _ _ _) (fun _ _ _ a b => slot_unique a b) h.slots k.slots)

theorem delayed_unique {m : Mapped} {base w a : Nat} {x y : Import × Nat}
    (h : Delayed m base w a x) (k : Delayed m base w a y) : x = y :=
  Prod.ext (import_ext (text_unique h.library k.library) (h.later.trans k.later.symm)
    (rows_unique (one := Slot m w _ _ _) (fun _ _ _ a b => slot_unique a b) h.slots k.slots))
    (h.handle.trans k.handle.symm)

private theorem listed_unique {m : Mapped} {one : Nat → α → Prop} {n : Nat} {d : Nat × Nat}
    {xs ys : List α} (single : ∀ a x y, one a x → one a y → x = y)
    (h : Listed m one n d xs) (k : Listed m one n d ys) : xs = ys := by
  unfold Listed at h k
  split at h
  · simp_all
  · rw [ite_eq_right (by assumption)] at k
    exact rows_unique single h k

theorem leads_unique {m : Mapped} {d : Nat × Nat} {a : Nat} {x y : Option ExportTarget}
    (h : Leads m d a x) (k : Leads m d a y) : x = y := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp only at h k
  · rfl
  · exact absurd (k.1.trans h) k.2.1
  · exact absurd h k.2.1
  · exact absurd (h.1.trans k) h.2.1
  · rw [h.1,k.1]
  · exact absurd (h.1 ▸ k.1) h.2.2.1
  · exact absurd k h.2.1
  · exact absurd (k.1 ▸ h.1) k.2.2.1
  · rw [text_unique h.2.2.1 k.2.2.1]

theorem exported_unique {m : Mapped} {d : Nat × Nat} {s t : String} {xs ys : List Export}
    {f g : List (Option ExportTarget)} {p q : List (String × Nat)}
    (h : Exported m d s xs f p) (k : Exported m d t ys g q) : s = t ∧ xs = ys := by
  refine ⟨text_unique h.title k.title,?_⟩
  rw [h.joined,k.joined,rows_unique (one := Leads m d) (fun _ _ _ a b => leads_unique a b) h.addresses k.addresses,
    rows_unique (one := Titled m _ _) (fun _ _ _ a b => Prod.ext (text_unique a.2.1 b.2.1) (a.2.2.2.trans b.2.2.2.symm)) h.titles k.titles]

theorem blocks_unique {m : Mapped} {stop a : Nat} {xs ys : List (Nat × Nat)}
    (h : Blocks m stop a xs) (k : Blocks m stop a ys) : xs = ys := by
  induction h generalizing ys with
  | done =>
    cases k with
    | done => rfl
    | block page size more => omega
  | block page size more ih =>
    cases k with
    | done => omega
    | block _ _ more' => rw [ih more']

/-- The bytes determine everything the checker reports. A field that the
specification forgot would make this false. -/
theorem view_unique {b : ByteArray} {v u : View} (h : Sound b v) (k : Sound b u) :
    v.frame = u.frame ∧ v.imports = u.imports ∧ v.handles = u.handles ∧ v.exportName = u.exportName ∧
      v.exports = u.exports ∧ v.relocations = u.relocations := by
  have machine : v.machine = u.machine := by
    have e := h.framed.machine.symm.trans k.framed.machine
    revert e
    cases v.machine <;> cases u.machine <;> simp [Machine.code]
  have frame : v.frame = u.frame := by rw [h.framed.read,k.framed.read,machine]
  have directories : v.directories = u.directories := 
    show v.frame.directories = u.frame.directories by rw [frame]
  have base : v.base = u.base := 
    show v.frame.base = u.frame.base by rw [frame]
  have regions : v.regions = u.regions := 
    show v.frame.regions = u.frame.regions by rw [frame]
  have dir : v.directory = u.directory := by funext i; simp [View.directory,directories]
  have mem : v.mapped b = u.mapped b := by simp [View.mapped,regions]
  obtain ⟨now,later,e,f,ha,hc⟩ := h.imports
  obtain ⟨now',later',e',f',ha',hc'⟩ := k.imports
  rw [mem,dir,machine] at ha hc
  rw [base] at hc
  rw [listed_unique (one := Startup _ _ _) (fun _ _ _ a b => startup_unique a b) ha ha',
    listed_unique (one := Delayed _ _ _) (fun _ _ _ a b => delayed_unique a b) hc hc'] at e
  rw [listed_unique (one := Delayed _ _ _) (fun _ _ _ a b => delayed_unique a b) hc hc'] at f
  refine ⟨frame,Array.toList_inj.mp (e.trans e'.symm),Array.toList_inj.mp (f.trans f'.symm),?_⟩
  · have exports : v.exportName = u.exportName ∧ v.exports.toList = u.exports.toList := by
      have x := h.exports
      have y := k.exports
      unfold Exports at x y
      rw [mem,dir] at x
      cases hv : v.exportName <;> cases hu : u.exportName <;> simp only [hv,hu] at x y
      · exact ⟨rfl,x.2.trans y.2.symm⟩
      · exact absurd x.1 y.1
      · exact absurd y.1 x.1
      · obtain ⟨_,_,_,x⟩ := x
        obtain ⟨_,_,_,y⟩ := y
        exact ⟨congrArg some (exported_unique x y).1,(exported_unique x y).2⟩
    have relocations : v.relocations.toList = u.relocations.toList := by
      have x := h.relocations.blocks
      rw [mem,dir] at x
      exact blocks_unique x k.relocations.blocks
    exact ⟨exports.1,Array.toList_inj.mp exports.2,Array.toList_inj.mp relocations⟩

/-! ## Sections -/

private theorem up_le (a n : Nat) (h : 0 < a) : n ≤ up a n := by
  have := Nat.div_add_mod (n+a-1) a
  have := Nat.mod_lt (n+a-1) h
  rw [up,Nat.mul_comm]
  omega

private theorem adjacent_after {align : Nat} (pos : 0 < align) : ∀ {rs : List Region} {next stop : Nat},
    Adjacent align next rs stop → next ≤ stop ∧ (∀ r ∈ rs, next ≤ r.address ∧ r.address+r.size ≤ stop) ∧
      rs.Pairwise fun r s => r.address+r.size ≤ s.address
  | [], _, _, h => ⟨Nat.le_of_eq h,by simp,.nil⟩
  | r :: rs, next, stop, ⟨start,_,rest⟩ => by
    have ⟨low,each,pairs⟩ := adjacent_after pos rest
    have := up_le align (next+r.size) pos
    refine ⟨by omega,fun s hs => ?_,List.pairwise_cons.mpr ⟨fun s hs => ?_,pairs⟩⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · have := each s hs; omega
    · have := each s hs; omega

/-- Sections do not overlap in memory, and lie between the headers and
the end of the image. -/
theorem sections_apart {b : ByteArray} {v : View} (h : Sound b v) :
    (v.regions.toList.Pairwise fun r s => r.address+r.size ≤ s.address) ∧
      ∀ r ∈ v.regions.toList, v.headerSize ≤ r.address ∧ r.address+r.size ≤ v.imageSize := by
  have pos : 0 < v.sectionAlign := by have := h.placed.aligns.2.1.1; omega
  have ⟨_,each,pairs⟩ := adjacent_after pos h.placed.adjacent
  refine ⟨pairs,fun r hr => ?_⟩
  have := each r hr
  have := up_le v.sectionAlign v.headerSize pos
  omega

/-! ## What the loader writes -/

/-- Store the low `n` bytes of a number. -/
def put (f : Nat → Nat) (a n x : Nat) : Nat → Nat :=
  fun i => if a ≤ i ∧ i < a+n then x/256^(i-a)%256 else f i

/-- A write at an address. The new value depends on the old one. -/
structure Write where
  address : Nat
  update : Nat → Nat

def Write.run (n : Nat) (f : Nat → Nat) (w : Write) : Nat → Nat :=
  put f w.address n (w.update (value (Store.read f w.address n)))

theorem read_outside {f : Nat → Nat} {a n x c k : Nat} (h : Apart (a,n) (c,k)) :
    Store.read (put f a n x) c k = Store.read f c k := by
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  simp only [Apart] at h
  exact ite_eq_right (by omega)

private theorem value_digits (x : Nat) : ∀ n, value ((List.range n).map fun i => x/256^i%256) = x%256^n
  | 0 => by simp [value,Nat.mod_one]
  | n+1 => by
    have ih := value_digits (x/256) n
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,value]
    have shift : ((fun i => x/256^i%256) ∘ Nat.succ) = fun i => x/256/256^i%256 := by
      funext i
      simp [Nat.pow_succ',Nat.div_div_eq_div_mul]
    rw [shift,ih,Nat.pow_succ',Nat.mod_mul]
    simp

theorem read_inside (f : Nat → Nat) (a n x : Nat) :
    value (Store.read (put f a n x) a n) = x%256^n := by
  rw [← value_digits]
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  simp only [put]
  rw [ite_eq_left (by omega)]
  simp

private theorem runs_outside (n : Nat) {c k : Nat} : ∀ {ws : List Write} {f : Nat → Nat},
    (∀ w ∈ ws, Apart (w.address,n) (c,k)) → Store.read (ws.foldl (Write.run n) f) c k = Store.read f c k
  | [], _, _ => rfl
  | w :: ws, f, h => by
    rw [List.foldl_cons,runs_outside n fun u hu => h u (List.mem_cons_of_mem _ hu)]
    exact read_outside (h w List.mem_cons_self)

/-- Separate writes all take effect, each on the original value. -/
theorem runs_exact (n : Nat) : ∀ {ws : List Write} {f : Nat → Nat},
    (ws.map fun w => (w.address,n)).Pairwise Apart → ∀ w ∈ ws,
      value (Store.read (ws.foldl (Write.run n) f) w.address n) =
        w.update (value (Store.read f w.address n))%256^n
  | u :: ws, f, h, w, hw => by
    have ⟨first,rest⟩ := List.pairwise_cons.mp h
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [runs_outside n fun u hu => Or.symm (first _ (List.mem_map_of_mem hu))]
      exact read_inside ..
    · rw [runs_exact n rest w hw,show Store.read (u.run n f) w.address n = Store.read f w.address n from
        read_outside (first _ (List.mem_map_of_mem hw))]

/-- What the loader does to a mapped image: add the distance it moved to
each relocated field, then fill each slot. `found` gives the address of
an import. -/
def View.writes (v : View) (base : Nat) (found : String → ImportName → Nat) : List Write :=
  v.relocations.toList.map (fun r => ⟨r.1,fun x => x+base+(256^v.machine.width-v.base)⟩) ++
  (v.imports.toList.filter (·.delayed == false)).flatMap fun x =>
    x.slots.toList.map fun s => ⟨s.1,fun _ => found x.library s.2⟩

/-- Mapped once the image is loaded at `base` and its imports are bound. -/
def View.loaded (v : View) (b : ByteArray) (base : Nat) (found : String → ImportName → Nat) : Nat → Nat :=
  (v.writes base found).foldl (Write.run v.machine.width) (v.mapped b).byte

private theorem writes_places (v : View) (base : Nat) (found : String → ImportName → Nat) :
    (v.writes base found).map (·.address) = v.startupWrites := by
  simp [View.writes,View.startupWrites,View.slots,List.map_flatMap,List.map_map,Function.comp_def]

private theorem writes_apart {b : ByteArray} {v : View} (h : Sound b v) (base : Nat)
    (found : String → ImportName → Nat) :
    ((v.writes base found).map fun w => (w.address,v.machine.width)).Pairwise Apart := by
  have e : ((v.writes base found).map fun w => (w.address,v.machine.width)) =
      v.startupWrites.map (·,v.machine.width) := by
    rw [← writes_places v base found,List.map_map]; rfl
  rw [e]
  exact h.writes

theorem rebase_value {b : ByteArray} {v : View} (h : Sound b v) (base : Nat)
    (found : String → ImportName → Nat) {r : Nat × Nat} (hr : r ∈ v.relocations.toList) :
    value (Store.read (v.loaded b base found) r.1 v.machine.width) =
      ((v.mapped b).number r.1 v.machine.width+base+(256^v.machine.width-v.base))%256^v.machine.width :=
  runs_exact v.machine.width (f := (v.mapped b).byte) (writes_apart h base found)
    ⟨r.1,fun x => x+base+(256^v.machine.width-v.base)⟩ (List.mem_append_left _ (List.mem_map_of_mem hr))

/-- Each relocated field ends up with its stored address plus the distance
that the image moved. -/
theorem rebase_exact {b : ByteArray} {v : View} (h : Sound b v) (base : Nat)
    (found : String → ImportName → Nat) {r : Nat × Nat} (hr : r ∈ v.relocations.toList) :
    (value (Store.read (v.loaded b base found) r.1 v.machine.width)+v.base)%256^v.machine.width =
      ((v.mapped b).number r.1 v.machine.width+base)%256^v.machine.width := by
  have low : v.base ≤ 256^v.machine.width := by
    have := h.placed.base.2
    rw [Nat.pow_mul] at this
    exact Nat.le_trans (Nat.le_add_right ..) this
  rw [rebase_value h base found hr,Nat.mod_add_mod,Nat.add_assoc,Nat.sub_add_cancel low,Nat.add_mod_right]

/-- Each slot of a DLL loaded at startup receives the address of what the
lookup table asks for. -/
theorem import_exact {b : ByteArray} {v : View} (h : Sound b v) (base : Nat)
    (found : String → ImportName → Nat) {x : Import} (hx : x ∈ v.imports.toList) (now : x.delayed = false)
    {s : Nat × ImportName} (hs : s ∈ x.slots.toList) :
    value (Store.read (v.loaded b base found) s.1 v.machine.width) =
      found x.library s.2%256^v.machine.width := by
  refine runs_exact v.machine.width (f := (v.mapped b).byte) (writes_apart h base found)
    ⟨s.1,fun _ => found x.library s.2⟩ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp [now]⟩,List.mem_map_of_mem hs⟩

/-- Everything else keeps the contents that the file gives it. -/
theorem untouched {b : ByteArray} {v : View} (base : Nat) (found : String → ImportName → Nat)
    {c n : Nat} (away : ∀ a ∈ v.startupWrites, Apart (a,v.machine.width) (c,n)) :
    value (Store.read (v.loaded b base found) c n) = (v.mapped b).number c n := by
  rw [View.loaded,runs_outside]
  · rfl
  · intro w hw
    exact away _ (writes_places v base found ▸ List.mem_map_of_mem hw)

/-! ## Delayed imports -/

private theorem rows_mem {one : Nat → α → Prop} {last : Nat → Prop} {stride : Nat} :
    ∀ {xs : List α} {a : Nat}, Rows one last stride a xs → ∀ x ∈ xs, ∃ p, one p x
  | _::_, a, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a,h.2.1⟩
    · exact rows_mem h.2.2 x hx

/-- Until it is first called, the slot of a function in a delayed DLL holds
the address of code in the image, wherever the image is loaded. -/
theorem delayed_exact {b : ByteArray} {v : View} (h : Sound b v) (base : Nat) (found : String → ImportName → Nat)
    (allowed : v.fixed = true → base = v.base) {x : Import} (hx : x ∈ v.imports.toList) (later : x.delayed = true)
    {s : Nat × ImportName} (hs : s ∈ x.slots.toList) :
    ∃ stub, (v.mapped b).Allows (·.execute) stub 1 ∧
      value (Store.read (v.loaded b base found) s.1 v.machine.width)%256^v.machine.width = (base+stub)%256^v.machine.width := by
  have ready : Stubbed (v.mapped b) v.base v.machine.width s.1 := by
    obtain ⟨now,late,all,_,first,second⟩ := h.imports
    rw [all] at hx
    rcases List.mem_append.mp hx with hx | hx
    · unfold Listed at first
      split at first
      · rw [first] at hx; cases hx
      · obtain ⟨_,row⟩ := rows_mem first x hx
        rw [row.now] at later; cases later
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      unfold Listed at second
      split at second
      · rw [second] at hy; cases hy
      · obtain ⟨_,row⟩ := rows_mem second y hy
        obtain ⟨_,slot⟩ := rows_mem row.slots s hs
        exact slot.2.1
  obtain ⟨_,low,runs⟩ := ready
  have mem : s.1 ∈ v.slots true :=
    List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp [later]⟩,List.mem_map_of_mem hs⟩
  refine ⟨_,runs,?_⟩
  cases fixed : v.fixed with
  | false =>
    have := rebase_exact h base found (h.delayed fixed _ mem)
    dsimp only at this
    generalize value (Store.read (v.loaded b base found) s.1 v.machine.width) = n at *
    generalize (v.mapped b).number s.1 v.machine.width = k at *
    generalize 256^v.machine.width = w at *
    rw [show k+base = (base+(k-v.base))+v.base by omega] at this
    have e : ((n : Int)+v.base)%w = (((base+(k-v.base) : Nat) : Int)+v.base)%w := by exact_mod_cast this
    exact_mod_cast (Int.emod_add_cancel_right (v.base : Int)).mp e
  | true =>
    rw [untouched base found fun a ha => ?_,allowed fixed]
    · congr 1; omega
    · rcases List.mem_append.mp ha with ha | ha
      · rw [(h.relocations.fixed fixed).1] at ha; cases ha
      · have apart := h.slots
        simp only [View.pointers,List.map_append] at apart
        exact (List.pairwise_append.mp (List.pairwise_append.mp apart).1).2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem mem)

/-! ## Finding an export by name -/

/-- `GetProcAddress`: a binary search of the name table between two rows,
giving the row of the name. -/
def nameRow (names : List String) (s : String) : (fuel low high : Nat) → Option Nat
  | 0, _, _ => none
  | fuel+1, low, high =>
    if low < high then
      let mid := (low+high)/2
      match names[mid]? with
      | none => none
      | some t => if s = t then some mid else
        if s < t then nameRow names s fuel low mid else nameRow names s fuel (mid+1) high
    else none

private theorem nameRow_finds {names : List String} (sorted : names.Pairwise (· < ·)) {s : String} {i : Nat}
    (hi : names[i]? = some s) : ∀ {fuel low high : Nat}, low ≤ i → i < high → high ≤ names.length →
      high-low ≤ fuel → nameRow names s fuel low high = some i
  | 0, _, _, _, _, _, _ => by omega
  | fuel+1, low, high, h1, h2, h3, h4 => by
    have less : low < high := by omega
    have mid : (low+high)/2 < names.length := by omega
    have bound : i < names.length := by omega
    have get : names[i] = s := by simpa [bound] using hi
    rw [List.pairwise_iff_getElem] at sorted
    simp only [nameRow,less,ite_true,List.getElem?_eq_getElem mid]
    rcases Nat.lt_trichotomy i ((low+high)/2) with lt | eq | gt
    · have o := sorted i _ bound mid lt
      rw [get] at o
      rw [ite_eq_right (fun e => Std.lt_irrefl (α := String) (e ▸ o)),ite_eq_left o]
      exact nameRow_finds (List.pairwise_iff_getElem.mpr sorted) hi (by omega) lt (by omega) (by omega)
    · subst eq
      rw [ite_eq_left get.symm]
    · have o := sorted _ i mid bound gt
      rw [get] at o
      rw [ite_eq_right (fun e => Std.lt_irrefl (α := String) (e ▸ o)),ite_eq_right (fun e => Std.lt_irrefl (α := String) (Std.lt_trans o e))]
      exact nameRow_finds (List.pairwise_iff_getElem.mpr sorted) hi (by omega) h2 h3 (by omega)

/-- The loader's search for any name of any export ends at that name's
row, whose entry in the address table is the export's target. -/
theorem export_exact {m : Mapped} {d : Nat × Nat} {name : String} {xs : List Export}
    {targets : List (Option ExportTarget)} {names : List (String × Nat)}
    (h : Exported m d name xs targets names) {x : Export} (hx : x ∈ xs) {s : String} (hs : s ∈ x.names) :
    ∃ row place, nameRow (names.map (·.1)) s names.length 0 names.length = some row ∧
      names[row]? = some (s,place) ∧ targets[place]? = some (some x.target) ∧
      x.ordinal = m.number (d.1+16) 4+place := by
  rw [h.joined,exportsOf,List.mem_filterMap] at hx
  obtain ⟨⟨t,place⟩,mem,made⟩ := hx
  cases t with
  | none => simp at made
  | some t =>
    simp only [Option.map_some,Option.some.injEq] at made
    subst made
    simp only [List.mem_map,List.mem_filter,beq_iff_eq] at hs
    obtain ⟨⟨s',p⟩,⟨hp,rfl⟩,rfl⟩ := hs
    obtain ⟨row,hr⟩ := List.getElem?_of_mem hp
    have sorted : (names.map (·.1)).Pairwise (· < ·) := List.pairwise_map.mpr
      (Ascending.pairwise (before := fun p q : String × Nat => p.1 < q.1) (fun a b => Std.lt_trans a b) h.sorted)
    have bound : row < names.length := (List.getElem?_eq_some_iff.mp hr).1
    refine ⟨row,_,?_,hr,List.mk_mem_zipIdx_iff_getElem?.mp mem,rfl⟩
    exact nameRow_finds sorted (by simp [hr]) (Nat.zero_le _) bound (by simp) (by omega)

end PeLink
