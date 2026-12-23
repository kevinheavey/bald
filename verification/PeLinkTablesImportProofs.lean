import PeLinkTablesImports

/-! Reading written import tables gives back the imports. -/
namespace PeLink.Tables
open CoreLink Memory

theorem _root_.PeLink.Machine.width_pos (k : Machine) : 0 < k.width := by cases k <;> decide

theorem lookups_names (w q : Nat) (names : List ImportName) :
    (lookups w q names).map (·.1) = names := by
  induction names generalizing q with
  | nil => rfl
  | cons x r ih => cases x <;> simp [lookups,ih]

/-- What an import name needs to be written with a given value. -/
private def Sound (m : Memory) (w : Nat) (x : ImportName × Nat) : Prop :=
  match x with
  | (.ordinal n,v) => n < 65536 ∧ v = 2^(8*w-1)+n
  | (.named s hint,v) => 0 < v ∧ v < 2^31 ∧ m.number v 2 = .ok hint ∧ m.text (v+2) = .ok s

private theorem read_name {m : Memory} {w a : Nat} {x : ImportName × Nat} (hw : w = 4 ∨ w = 8)
    (s : Sound m w x) (h : m.Holds a (leBytes w x.2)) : m.importName w a = .ok (some x.1) := by
  obtain ⟨x,v⟩ := x
  cases x with
  | ordinal n =>
    obtain ⟨hn,rfl⟩ := s
    have : m.number a w = .ok (2^(8*w-1)+n) := number_leBytes h (by rcases hw with rfl | rfl <;> simp <;> omega)
    simp [importName,this,bind,Except.bind,pure,Except.pure,require,hn]
  | named s' hint =>
    obtain ⟨h0,h1,h2,h3⟩ := s
    have : m.number a w = .ok v := number_leBytes h (by rcases hw with rfl | rfl <;> simp <;> omega)
    have low : ¬ 2^(8*w-1) ≤ v := by rcases hw with rfl | rfl <;> simp <;> omega
    simp [importName,this,low,h2,h3,bind,Except.bind,pure,Except.pure,show v ≠ 0 by omega]

private theorem sound {m : Memory} {w q : Nat} {names : List ImportName}
    (hv : ∀ x ∈ names, match x with
      | .ordinal n => n < 65536
      | .named s hint => writable s = true ∧ hint < 65536)
    (hf : ∀ x ∈ lookups w q names, match x with
      | (.ordinal _,_) => True
      | (.named .., v) => 0 < v ∧ v < 2^31)
    (h : m.Holds q (names.flatMap hintedName)) : ∀ x ∈ lookups w q names, Sound m w x := by
  induction names generalizing q with
  | nil => simp [lookups]
  | cons x r ih =>
    simp only [List.flatMap_cons,holds_append] at h
    have hr := fun y hy => hv y (List.mem_cons_of_mem x hy)
    cases x with
    | ordinal n =>
      simp only [lookups,List.mem_cons,forall_eq_or_imp] at hf ⊢
      exact ⟨⟨hv (.ordinal n) (by simp),rfl⟩,ih hr hf.2 (by simpa [hintedName] using h.2)⟩
    | named s hint =>
      simp only [lookups,List.mem_cons,forall_eq_or_imp] at hf ⊢
      have ⟨hs,hh⟩ := hv (.named s hint) (by simp)
      have ⟨n,t⟩ := holds_append.mp (holds_padEven h.1)
      exact ⟨⟨hf.1.1,hf.1.2,number_leBytes n (by simpa using hh),
        text_ended hs (by simpa using t)⟩,ih hr hf.2 h.2⟩

private theorem read_names {m : Memory} {w q a : Nat} {names : List ImportName}
    (hw : w = 4 ∨ w = 8) (s : ∀ x ∈ lookups w q names, Sound m w x)
    (h : m.Holds a (lookupBytes w q names)) : m.list (m.importName w) w a = .ok names := by
  have := list_held (m := m) (read := m.importName w) (enc := fun x => leBytes w x.2) (out := (·.1))
    (last := leBytes w 0) (stride := w) (a := a) (xs := lookups w q names)
    (by omega) (by simp) (by rcases hw with rfl | rfl <;> simp [leBytes])
    (fun x hx a h => read_name hw (s x hx) h)
    (fun a h => by
      simp [importName,number_leBytes h (Nat.pow_pos (by decide)),bind,Except.bind,pure,Except.pure]) (by unfold lookupBytes at h; exact h)
  simpa [lookups_names] using this

/-- What reading one library's parts gives. -/
private structure Found (m : Memory) (w : Nat) (get : α → Import) (p : Placed α) : Prop where
  names : m.list (m.importName w) w p.lookup = .ok (get p.item).names
  library : m.text (p.name get) = .ok (get p.item).library
  sound : ∀ x ∈ lookups w p.strings (get p.item).names, Sound m w x

private theorem place_items (w : Nat) (get : α → Import) (l q : Nat) (xs : List α) :
    (place w get l q xs).map (·.item) = xs := by
  induction xs generalizing l q with
  | nil => rfl
  | cons x r ih => simp [place,ih]

private theorem lookups_length (w q : Nat) (names : List ImportName) :
    (lookupBytes w q names).length = w*(names.length+1) := by
  have e := congrArg List.length (lookups_names w q names)
  simp only [List.length_map] at e
  rw [lookupBytes,List.length_append,flatMap_length (n := w) (by simp),e]
  simp [Nat.mul_succ]

private theorem valid_names {w : Nat} {delayed : Bool} {i : Import} (h : i.valid w delayed = true) :
    ∀ x ∈ i.names, match x with
      | .ordinal n => n < 65536
      | .named s hint => writable s = true ∧ hint < 65536 := by
  simp only [Import.valid,Bool.and_eq_true,List.all_eq_true] at h
  intro x hx
  have := h.2 x hx
  cases x <;> simpa using this

private theorem found {m : Memory} {w l q : Nat} {get : α → Import} {delayed : Bool} {xs : List α}
    (hw : w = 4 ∨ w = 8) (hv : ∀ x ∈ xs, (get x).valid w delayed = true)
    (hf : ∀ p ∈ place w get l q xs, p.fits w get = true)
    (hl : m.Holds l ((place w get l q xs).flatMap fun p => lookupBytes w p.strings (get p.item).names))
    (hs : m.Holds q (xs.flatMap fun x => (get x).strings)) :
    ∀ p ∈ place w get l q xs, Found m w get p := by
  induction xs generalizing l q with
  | nil => simp [place]
  | cons x r ih =>
    simp only [place,List.mem_cons,forall_eq_or_imp,List.flatMap_cons,holds_append,
      lookups_length] at hf hl hs ⊢
    refine ⟨?_,ih (fun y hy => hv y (by simp [hy])) hf.2 hl.2 hs.2⟩
    have vx := hv x (by simp)
    have ⟨names,library⟩ := holds_append.mp hs.1
    have ok : ∀ y ∈ lookups w q (get x).names, Sound m w y := by
      refine sound (valid_names vx) (fun y hy => ?_) names
      have := hf.1
      simp only [Placed.fits,Bool.and_eq_true,List.all_eq_true] at this
      have := this.2 y hy
      obtain ⟨y,v⟩ := y
      cases y <;> simp_all
    refine ⟨read_names hw ok hl.1,text_ended ?_ (holds_padEven library),ok⟩
    simp only [Import.valid,Bool.and_eq_true] at vx
    exact vx.1.1.1.1.2

private theorem parts {m : Memory} {w stride address directory : Nat} {get : α → Import}
    {row : Placed α → List UInt8} {delayed : Bool} {xs : List α} {placed : List (Placed α)}
    {bytes : List UInt8} {u : Unit} (hw : w = 4 ∨ w = 8) (size : ∀ p, (row p).length = stride)
    (e : importBytes w stride get row address xs = (directory,placed,bytes))
    (c : checkImports w delayed get address xs placed = .ok u) (h : m.Holds address bytes) :
    m.Holds directory (placed.flatMap row ++ leBytes stride 0) ∧ placed.map (·.item) = xs
    ∧ (∀ p ∈ placed, Found m w get p) ∧ (∀ x ∈ xs, (get x).valid w delayed = true)
    ∧ ∀ p ∈ placed, p.fits w get = true := by
  simp only [importBytes,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  simp only [checkImports,bind,Except.bind] at c
  split at c
  · cases c
  split at c
  · cases c
  rename_i valid
  have valid := each_ok valid
  have fits := each_ok c
  have first (l q : Nat) (xs : List α) :
      ((place w get l q xs).flatMap fun p => lookupBytes w p.strings (get p.item).names).length
        = (xs.map fun x => w*((get x).names.length+1)).sum := by
    induction xs generalizing l q with
    | nil => rfl
    | cons x r ih => simp only [place,List.flatMap_cons,List.length_append,ih,lookups_length,
        List.map_cons,List.sum_cons]
  have second (ps : List (Placed α)) : (ps.flatMap row ++ leBytes stride 0).length = stride*(ps.length+1) := by
    simp [flatMap_length (n := stride) (fun p _ => size p),Nat.mul_succ]
  have count := congrArg List.length
    (place_items w get address (address+(xs.map fun x => w*((get x).names.length+1)).sum+stride*(xs.length+1)) xs)
  simp only [List.length_map] at count
  rw [holds_append,holds_append,List.length_append,first,second,count,← Nat.add_assoc] at h
  exact ⟨h.1.2,place_items ..,found hw valid fits h.1.1 h.2,valid,fits⟩

private theorem first_range {w : Nat} {delayed : Bool} {i : Import} (h : i.valid w delayed = true) :
    0 < i.first ∧ i.first < 2^32 ∧ slotsAt w i.first i.names = i.slots ∧ i.delayed = delayed := by
  simp only [Import.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1.1.1.2,h.1.1.2,h.1.2.symm,h.1.1.1.1.1⟩

private theorem fits_range {w : Nat} {get : α → Import} {p : Placed α} (h : p.fits w get = true) :
    0 < p.lookup ∧ p.lookup < 2^32 ∧ 0 < p.name get ∧ p.name get < 2^32 := by
  simp only [Placed.fits,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Placed.name] at *
  omega

private theorem width_cases (k : Machine) : k.width = 4 ∨ k.width = 8 := by
  cases k <;> simp [Machine.width]

/-- Reading a written import directory gives back its imports, wherever
it is and whatever else is in the image. -/
theorem read_imports {machine : Machine} {address : Nat} {imports : List Import} {t : Table}
    {m : Memory} (ok : writeImports machine address imports = .ok t) (h : t.In m) :
    m.imports machine t.directory.1 = .ok imports := by
  simp only [writeImports,bind,Except.bind] at ok
  split at ok
  · cases ok
  rename_i c
  cases ok
  have ⟨rows,items,found,valid,fits⟩ := parts (row := importRowBytes) (width_cases machine)
    (by simp [importRowBytes]) rfl c (Piece.ofList_in.mp (h _ List.mem_cons_self))
  have := list_held (m := m) (read := m.importRow machine.width) (out := (·.item))
    (last := leBytes 20 0) (stride := 20) (by decide) (by simp [importRowBytes]) (by simp [leBytes])
    (fun p hp a h => ?_) (fun a h => ?_) rows
  · rw [items] at this; exact this
  · have f := found p hp
    have ⟨l0,l1,n0,n1⟩ := fits_range (fits p hp)
    have ⟨s0,s1,s2,s3⟩ := first_range (valid p.item (items ▸ List.mem_map_of_mem hp))
    simp only [importRowBytes,holds_append,List.length_append,leBytes_length] at h
    have e0 := number_leBytes h.1.1.1 (by simpa using l1)
    have e1 := number_leBytes (n := 4) h.1.2 (by simpa using n1)
    have e2 := number_leBytes h.2 (by simpa using s1)
    have names := f.names
    have library := f.library
    simp only [id] at *
    simp [importRow,e0,e1,e2,names,library,s2,← s3,show p.lookup ≠ 0 by omega,
      show p.name id ≠ 0 by omega,show p.item.first ≠ 0 by omega,
      bind,Except.bind,pure,Except.pure]
  · have split : leBytes 20 0 = leBytes 4 0 ++ leBytes 8 0 ++ leBytes 4 0 ++ leBytes 4 0 := by decide
    simp only [split,holds_append,List.length_append,leBytes_length] at h
    have e0 := number_leBytes h.1.1.1 (by decide)
    have e1 := number_leBytes h.1.2 (by decide)
    have e2 := number_leBytes h.2 (by decide)
    simp [importRow,e0,e1,e2,bind,Except.bind,pure,Except.pure]

/-- The slots start with the same names, for loaders that ignore the
lookup tables. -/
theorem read_import_slots {machine : Machine} {address : Nat} {imports : List Import} {t : Table}
    {m : Memory} (ok : writeImports machine address imports = .ok t) (h : t.In m) :
    ∀ i ∈ imports, m.list (m.importName machine.width) machine.width i.first = .ok i.names := by
  simp only [writeImports,bind,Except.bind] at ok
  split at ok
  · cases ok
  rename_i c
  cases ok
  have ⟨_,items,found,_,_⟩ := parts (row := importRowBytes) (width_cases machine)
    (by simp [importRowBytes]) rfl c (Piece.ofList_in.mp (h _ List.mem_cons_self))
  intro i hi
  rw [← items] at hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  refine read_names (width_cases machine) (found p hp).sound ?_
  simpa using h (.ofList p.item.first _) (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))

/-- As `read_imports`, with the stub that each slot points to. -/
theorem read_delay_imports {machine : Machine} {base address : Nat} {imports : List DelayImport}
    {t : Table} {m : Memory} (ok : writeDelayImports machine base address imports = .ok t)
    (h : t.In m) : m.delayImports machine base t.directory.1 = .ok imports := by
  simp only [writeDelayImports,bind,Except.bind] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i c _ _ s
  cases ok
  have stubs := each_ok s
  have ⟨rows,items,found,valid,fits⟩ := parts (row := delayRowBytes) (width_cases machine)
    (by simp [delayRowBytes]) rfl c (Piece.ofList_in.mp (h _ List.mem_cons_self))
  have := list_held (m := m) (read := m.delayRow machine.width base) (out := (·.item))
    (last := leBytes 32 0) (stride := 32) (by decide) (by simp [delayRowBytes]) (by simp [leBytes])
    (fun p hp a h' => ?_) (fun a h => ?_) rows
  · rw [items] at this; exact this
  · have f := found p hp
    have hd : p.item ∈ imports := items ▸ List.mem_map_of_mem hp
    have ⟨l0,l1,n0,n1⟩ := fits_range (fits p hp)
    have ⟨s0,s1,s2,s3⟩ := first_range (valid p.item hd)
    have sv := stubs p.item hd
    simp only [DelayImport.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at sv
    simp only [delayRowBytes,holds_append,List.length_append,leBytes_length] at h'
    have e0 := number_leBytes h'.1.1.1.1.1 (by decide)
    have e1 := number_leBytes (n := 4) h'.1.1.1.1.2 (by simpa using n1)
    have e2 := number_leBytes (n := 4) h'.1.1.1.2 (by simpa using sv.1.1)
    have e3 := number_leBytes (n := 4) h'.1.1.2 (by simpa using s1)
    have e4 := number_leBytes (n := 4) h'.1.2 (by simpa using l1)
    have slots := h (.ofList p.item.imports.first
      (p.item.stubs.flatMap fun s => leBytes machine.width (base+s)))
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hd))
    have code := rows_ok (m := m) (read := m.pointer machine.width base) (stride := machine.width)
      (by simp) (fun s hs a h => by
        simp [pointer,number_leBytes h (sv.2 s hs),bind,Except.bind,pure,Except.pure,require])
      (Piece.ofList_in.mp slots)
    rw [sv.1.2] at code
    have names := f.names
    have library := f.library
    simp [delayRow,e0,e1,e2,e3,e4,names,library,code,s2,← s3,
      show p.name (·.imports) ≠ 0 by omega,bind,Except.bind,pure,Except.pure,require]
  · have split : leBytes 32 0 = leBytes 4 0 ++ leBytes 4 0 ++ leBytes 24 0 := by decide
    simp only [split,holds_append,leBytes_length] at h
    have e0 := number_leBytes h.1.1 (by decide)
    have e1 := number_leBytes h.1.2 (by decide)
    simp [delayRow,e0,e1,bind,Except.bind,pure,Except.pure]

/-- The space an import table needs is known before its address is. -/
theorem write_imports_size {machine : Machine} {address : Nat} {imports : List Import} {t : Table}
    (ok : writeImports machine address imports = .ok t) :
    (t.pieces.head?.map (·.data.size)) = some (importSize machine imports) := by
  simp only [writeImports,bind,Except.bind] at ok
  split at ok
  · cases ok
  cases ok
  have size (l q : Nat) : ((place machine.width id l q imports).flatMap fun p =>
      lookupBytes machine.width p.strings (id p.item).names).length
      = (imports.map fun x => machine.width*((id x).names.length+1)).sum := by
    generalize imports = xs
    induction xs generalizing l q with
    | nil => rfl
    | cons x r ih => simp only [place,List.flatMap_cons,List.length_append,ih,lookups_length,
        List.map_cons,List.sum_cons]
  have rows (l q : Nat) : ((place machine.width id l q imports).flatMap importRowBytes).length
      = 20*imports.length := by
    have e := congrArg List.length (place_items machine.width id l q imports)
    simp only [List.length_map] at e
    rw [flatMap_length (n := 20) (by simp [importRowBytes]),e]
  simp only [importSize,importBytes,Piece.ofList,ByteArray.size,List.head?_cons,Option.map_some,
    List.size_toArray,List.length_append,size,rows]

end PeLink.Tables
