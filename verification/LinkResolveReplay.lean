import LinkResolveClaims

/-! Bald's second way to load archive members. If a name is contested, it
starts again and takes the references in the order in which GNU ld visits
their providers. This follows `settle_in_scan_order` in
`bald-resolve-extract-drain`, compared by reading. Such a run goes in step
with the searches of the reference, so the members also have the same order.
Members of one archive can have the same name (`later_provider`).
Three rules are left out. `Skipped` remembers the names that were defined
when the scan passed them. In random links that mattered only for a name with a
weak, a COMMON and a strong definition. `GroupPasses::allows` skips a pass over a group if the
one before added no new undefined name, as GNU ld does. A linker script can
also change the visits (`map_walk`). -/
namespace LinkResolve

/-- When a member is looked at: the unit, the visit of an archive in it
(counted over all passes), the sweep over the archive, and the row. -/
structure Due where
  unit : Nat
  visit : Nat
  sweep : Nat
  row : Nat
  deriving DecidableEq

def Due.Lt (a b : Due) : Prop :=
  a.unit < b.unit ∨ (a.unit = b.unit ∧ (a.visit < b.visit ∨ (a.visit = b.visit ∧
    (a.sweep < b.sweep ∨ (a.sweep = b.sweep ∧ a.row < b.row)))))

/-- A time at which the visits look at this place, in a unit of `size` shelves. -/
def Due.At (size : Nat) (t : Due) (x : Place) : Prop := t.unit = x.unit ∧ t.visit % size = x.shelf ∧ t.row = x.row

/-- The next time after `now` at which the visits reach `x` (`ScanOrder::next_sweep`). -/
def Due.next (size : Nat) (now : Due) (x : Place) : Due :=
  if x.unit = now.unit then
    if x.shelf = now.visit % size then ⟨x.unit,now.visit,if now.row < x.row then now.sweep else now.sweep+1,x.row⟩
    else ⟨x.unit,now.visit + (x.shelf + size - now.visit % size) % size,0,x.row⟩
  else ⟨x.unit,x.shelf,0,x.row⟩

private theorem turn {size n k : Nat} (pos : k < size) (other : k ≠ n % size) :
    (n + (k + size - n % size) % size) % size = k ∧ 0 < (k + size - n % size) % size ∧
      (k + size - n % size) % size = (if n % size < k then k - n % size else k + size - n % size) := by
  have small := Nat.mod_lt n (show 0 < size by omega)
  have e : (k + size - n % size) % size = if n % size < k then k - n % size else k + size - n % size := by
    split
    · rw [show k + size - n % size = (k - n % size) + size by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_,by rw [e]; split <;> omega,e⟩
  rw [e,Nat.add_mod]
  split
  · rw [Nat.mod_eq_of_lt (show k - n % size < size by omega),show n % size + (k - n % size) = k by omega,Nat.mod_eq_of_lt pos]
  · have : (k + size - n % size) % size = k + size - n % size := Nat.mod_eq_of_lt (by omega)
    rw [this,show n % size + (k + size - n % size) = k + size by omega,Nat.add_mod_right,Nat.mod_eq_of_lt pos]

/-- The next time does reach the place, and not before now. -/
theorem Due.next_at {size : Nat} {now : Due} {x : Place} (pos : x.shelf < size) (ahead : now.unit ≤ x.unit) :
    (now.next size x).At size x ∧ ¬(now.next size x).Lt now := by
  unfold Due.next
  split
  · split
    · refine ⟨⟨rfl,by simp_all,rfl⟩,?_⟩
      unfold Due.Lt
      dsimp only
      split <;> omega
    · rename_i h1 h2
      obtain ⟨a,b,_⟩ := turn pos h2
      refine ⟨⟨rfl,a,rfl⟩,?_⟩
      unfold Due.Lt
      dsimp only
      omega
  · refine ⟨⟨rfl,Nat.mod_eq_of_lt pos,rfl⟩,?_⟩
    unfold Due.Lt
    dsimp only
    omega

/-- Two visits of one shelf in a unit are a whole number of passes apart. -/
private theorem visits_apart {size m n : Nat} (same : m % size = n % size) (lt : m < n) : m + size ≤ n := by
  have a := Nat.div_add_mod m size
  have b := Nat.div_add_mod n size
  rcases Nat.lt_or_ge (m / size) (n / size) with h | h
  · have := Nat.mul_le_mul_left size (show m / size + 1 ≤ n / size from h)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  · have := Nat.mul_le_mul_left size h
    omega

/-- If the visits reach `x` before `y` from a file at `now`, no later look at `y` comes before the next one at `x`. -/
theorem Due.next_first {size : Nat} {now t : Due} {p x y : Place} (at_ : now.At size p) (hx : x.shelf < size) (hy : y.shelf < size)
    (soon : Sooner (some p) x y) (later : ¬t.Lt now) (reach : t.At size y)
    (lone : x.unit = y.unit → x.shelf ≠ y.shelf) : ¬t.Lt (now.next size x) := by
  obtain ⟨a1,a2,a3⟩ := at_
  obtain ⟨r1,r2,r3⟩ := reach
  have low := Nat.mod_le t.visit size
  simp only [Sooner,Place.group,Place.Lt] at soon
  unfold Due.Lt at later
  by_cases uy : y.unit = p.unit
  · have ux : x.unit = p.unit := by
      split at soon <;> split at soon <;> (try split at soon) <;> (try split at soon) <;> omega
    have diff := lone (ux.trans uy.symm)
    simp only [ux,uy,ite_true] at soon
    have from_ : now.visit ≤ t.visit := by omega
    unfold Due.next
    rw [ite_eq_left (ux.trans a1.symm)]
    split
    · rename_i cur
      have : t.visit ≠ now.visit := fun e => diff (by rw [cur,← r2,e])
      unfold Due.Lt
      dsimp only
      omega
    · rename_i cur
      obtain ⟨_,_,dx⟩ := turn hx cur
      have back : ¬t.visit < now.visit + (x.shelf + size - now.visit % size) % size := by
        rw [dx]
        have small := Nat.mod_lt now.visit (show 0 < size by omega)
        by_cases cy : y.shelf = now.visit % size
        · exfalso
          rw [cy,← a2] at soon
          split at soon <;> split at soon <;> omega
        · obtain ⟨ey,_,dy⟩ := turn hy cy
          have wait : now.visit + (y.shelf + size - now.visit % size) % size ≤ t.visit := by
            refine Nat.le_of_not_lt fun lt => ?_
            have := visits_apart (r2.trans ey.symm) lt
            have := Nat.mod_lt (y.shelf + size - now.visit % size) (show 0 < size by omega)
            omega
          rw [dy] at wait
          rw [a2] at wait ⊢
          split at soon <;> split at soon <;> split at wait <;> split <;> omega
      have differ : t.visit ≠ now.visit + (x.shelf + size - now.visit % size) % size := fun e => by
        obtain ⟨ex,_,_⟩ := turn hx cur
        rw [e,ex] at r2
        exact diff r2
      unfold Due.Lt
      dsimp only
      omega
  · have up : p.unit < y.unit := by omega
    have xu : x.unit < y.unit ∨ (x.unit = y.unit ∧ x.shelf < y.shelf) := by
      split at soon <;> split at soon <;> (try split at soon) <;> (try split at soon) <;> omega
    unfold Due.next
    split
    · split <;> (unfold Due.Lt; dsimp only; omega)
    · unfold Due.Lt; dsimp only; omega

/-- The same for a reference from before the command. -/
theorem Due.start_first {size : Nat} {t : Due} {x y : Place} (soon : Sooner none x y) (reach : t.At size y)
    (lone : x.unit = y.unit → x.shelf ≠ y.shelf) : ¬t.Lt ⟨x.unit,x.shelf,0,x.row⟩ := by
  obtain ⟨r1,r2,r3⟩ := reach
  have low := Nat.mod_le t.visit size
  simp only [Sooner,Place.Lt] at soon
  unfold Due.Lt
  dsimp only
  omega

/-- A member that has just been searched for is looked at again only after the next time. -/
theorem Due.next_self {size : Nat} {now t : Due} {x : Place} (hx : x.shelf < size) (later : now.Lt t) (reach : t.At size x) : ¬t.Lt (now.next size x) := by
  obtain ⟨r1,r2,r3⟩ := reach
  have low := Nat.mod_le t.visit size
  unfold Due.Lt at later
  unfold Due.next
  split
  · split
    · unfold Due.Lt; dsimp only; split <;> omega
    · rename_i cur
      obtain ⟨ex,_,_⟩ := turn hx cur
      have : now.visit + (x.shelf + size - now.visit % size) % size ≤ t.visit := by
        refine Nat.le_of_not_lt fun lt => ?_
        have := visits_apart (r2.trans ex.symm) lt
        have := Nat.mod_lt (x.shelf + size - now.visit % size) (show 0 < size by omega)
        omega
      unfold Due.Lt; dsimp only; omega
  · unfold Due.Lt; dsimp only; omega

/-- Two members of one archive. The scan goes on behind the member that it has loaded, and then around. -/
def Place.Turn (p : Option Place) (a b : Place) : Prop :=
  match p with
  | none => a.row < b.row
  | some p => if a.unit = p.unit ∧ a.shelf = p.shelf then
      (p.row < a.row ∧ (b.row ≤ p.row ∨ a.row < b.row)) ∨ (a.row ≤ p.row ∧ b.row ≤ p.row ∧ a.row < b.row)
    else a.row < b.row

/-- The scan reaches member `a` before `b`. -/
def Ahead (p : Option Place) (a b : Place) : Prop :=
  if a.unit = b.unit ∧ a.shelf = b.shelf then Place.Turn p a b else Sooner p a b

/-- `Due.next_first` for two members of one archive. -/
theorem Due.next_turn {size : Nat} {now t : Due} {p x y : Place} (at_ : now.At size p) (hx : x.shelf < size)
    (soon : Place.Turn (some p) x y) (later : now.Lt t) (reach : t.At size y) (unit : x.unit = y.unit) (shelf : x.shelf = y.shelf) :
    ¬t.Lt (now.next size x) := by
  obtain ⟨a1,a2,a3⟩ := at_
  obtain ⟨r1,r2,r3⟩ := reach
  have low := Nat.mod_le t.visit size
  unfold Due.Lt at later
  simp only [Place.Turn] at soon
  unfold Due.next
  split
  · split
    · rename_i u cur
      rw [ite_eq_left ⟨by omega,by omega⟩] at soon
      unfold Due.Lt; dsimp only; split <;> omega
    · rename_i u cur
      rw [ite_eq_right (by omega)] at soon
      obtain ⟨ex,_,_⟩ := turn hx cur
      have : now.visit + (x.shelf + size - now.visit % size) % size ≤ t.visit := by
        refine Nat.le_of_not_lt fun lt => ?_
        have := visits_apart (r2.trans (shelf.symm.trans ex.symm)) lt
        have := Nat.mod_lt (x.shelf + size - now.visit % size) (show 0 < size by omega)
        omega
      unfold Due.Lt; dsimp only; omega
  · rename_i u
    rw [ite_eq_right (by omega)] at soon
    unfold Due.Lt; dsimp only; omega

/-- A reference in the queue, with the time of the look at its provider. -/
structure Item where
  wait : Wait
  due : Due

variable (t : Table)

def Table.size (u : Nat) : Nat := (t.units[u]?.getD []).length

/-- When a named file is read. -/
def Place.time (p : Place) : Due := ⟨p.unit,p.shelf,0,p.row⟩

/-- The file is there from the start, or its shelf comes before this visit. -/
def Here (now : Due) (p : Object) : Prop :=
  p ∈ t.start ∨ (t.place p).unit < now.unit ∨ ((t.place p).unit = now.unit ∧ (t.place p).shelf < now.visit)

/-- A loaded file defines the name at this time. A named file does so once it is read: a library or an object behind an archive
says nothing yet when the link comes to the archive. -/
def Met (now : Due) (live : List Object) (d : Demand) : Prop := ∃ o ∈ live, (o ∈ t.reg → Here t now o) ∧ ∃ x ∈ o.defs, Answers d x

/-- A named file has the name before every archive that offers it, or is there from the start. Bald's table says so from the beginning,
even if the file comes behind the one that asks. -/
def Early (d : Demand) : Prop := ∃ g ∈ t.reg, (∃ x ∈ g.defs, Answers d x) ∧
  (g ∈ t.start ∨ ∀ y, Lazy t.units y → Offers .gnu d y → (t.place g).Lt (t.place y))

/-- What the replay does with one name of a member that is loaded at `now`. -/
inductive Then (live : List Object) (now : Due) (o : Object) (d : Demand) : List Item → Prop
  | absent : (∀ y, Lazy t.units y → ¬Offers .gnu d y) → Then live now o d []
  | defined : Met t now live d → Then live now o d []
  | early : Early t d → Then live now o d []
  /-- GNU ld has passed all archives with the name for good. -/
  | passed : (t.place (t.pick o d)).unit < (t.place o).unit → Then live now o d []
  /-- A named file is read before the provider has its turn. -/
  | hidden : (t.place o).unit ≤ (t.place (t.pick o d)).unit → Met t (now.next (t.size (t.place (t.pick o d)).unit) (t.place (t.pick o d))) t.reg d →
      Then live now o d []
  | queued : ¬Met t now live d → ¬Early t d → (∃ y, Lazy t.units y ∧ Offers .gnu d y) → (t.place o).unit ≤ (t.place (t.pick o d)).unit →
      Then live now o d [⟨⟨o,d,t.pick o d⟩,now.next (t.size (t.place (t.pick o d)).unit) (t.place (t.pick o d))⟩]

inductive ThenAll (live : List Object) (now : Due) (o : Object) : List Demand → List Item → Prop
  | nil : ThenAll live now o [] []
  | cons {d ds ws more} : Then t live now o d ws → ThenAll live now o ds more → ThenAll live now o (d :: ds) (ws ++ more)

/-- The replay takes the earliest reference first. -/
inductive Replay : List Object → List Item → List Object → Prop
  | done {live} : Replay live [] live
  | order {live queue again result} : queue.Perm again → Replay live again result → Replay live queue result
  /-- The member is loaded, or another one has the name. A COMMON symbol waits for a strong definition. -/
  | drop {live e queue result} : (∀ f ∈ queue, ¬f.due.Lt e.due) → (e.wait.provider ∈ live ∨ Met t e.due live e.wait.demand) →
      Replay live queue result → Replay live (e :: queue) result
  /-- If a loaded member has the name already, only two checks keep the provider from being loaded too: a named file that comes
  after the provider finds the name defined (`after_provider`), and so does everyone if that member comes before the provider (`admits`).
  A named file that is read by then does not define it (`hides`). -/
  | load {live e queue more result} : (∀ f ∈ queue, ¬f.due.Lt e.due) → e.wait.provider ∉ live → ¬Met t e.due t.reg e.wait.demand →
      (e.wait.demand.upgrade = true → ¬Met t e.due live e.wait.demand) →
      (e.wait.demand.upgrade = false → e.wait.user ∈ t.reg → e.wait.user ∉ t.start → (t.place e.wait.provider).Lt (t.place e.wait.user) →
        ¬Met t e.due live e.wait.demand) →
      (e.wait.demand.upgrade = false → t.several e.wait.demand.ref.key → ∀ m ∈ live, m ∉ t.reg → Provides e.wait.demand.ref.key m →
        (t.place e.wait.provider).Lt (t.place m)) →
      ThenAll t (live ++ [e.wait.provider]) e.due e.wait.provider ((demands .gnu [e.wait.provider]).filter fun d => !d.ref.weak) more →
      Replay (live ++ [e.wait.provider]) (queue ++ more) result → Replay live (e :: queue) result

variable {t}

/-- The table is that of the command, as in `Table.Right`, but members of one archive can have the same name.
Such a name counts as one that several members have. -/
structure Table.Ordered (t : Table) (xs : List Object) : Prop where
  distinct : (t.units.flatten.flatMap Shelf.rows).Nodup ∧ ∀ o ∈ t.start, o ∉ t.units.flatten.flatMap Shelf.rows
  named : ∀ o, o ∈ t.reg ↔ o ∈ t.start ∨ ∃ u ∈ t.units, ∃ b ∈ u, b.required = true ∧ o ∈ b.rows
  placed : ∀ (k : Nat) u (j : Nat) (b : Shelf) (r : Nat) o, t.units[k]? = some u → u[j]? = some b → b.rows[r]? = some o → t.place o = ⟨k,j,r⟩
  /-- `ScanOrder::key` and `later_provider` put the provider first. -/
  sooner : ∀ p ∈ t.reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Early t d → ∀ y, Lazy t.units y → Offers .gnu d y →
    Lazy t.units (t.pick p d) ∧ Offers .gnu d (t.pick p d) ∧ (y = t.pick p d ∨
      (p ∈ t.start ∧ Ahead none (t.place (t.pick p d)) (t.place y)) ∨ (p ∉ t.start ∧ Ahead (some (t.place p)) (t.place (t.pick p d)) (t.place y)))
  /-- A name of one member has one provider. -/
  single : ∀ p ∈ t.reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Early t d → d.upgrade = false → ¬t.several d.ref.key → ∀ y, Lazy t.units y → Offers .gnu d y → y = t.pick p d

/-- This includes archives in which every name has one member. -/
theorem Table.Right.ordered {xs : List Object} (right : t.Right xs) : t.Ordered xs := by
  have open_ {p} (mp : p ∈ t.reg ++ xs) {d} (ask : d ∈ demands .gnu [p]) (hard : d.ref.weak = false) (late : ¬Early t d) : ¬Served t.reg d :=
    fun served => late (right.early p mp d ask hard served)
  refine ⟨right.distinct,right.named,right.placed,fun p mp d ask hard late y z offer => ?_,fun p mp d ask hard late _ => right.single p mp d ask hard (open_ mp ask hard late)⟩
  have missing := open_ mp ask hard late
  obtain ⟨zx,ox,order⟩ := right.sooner p mp d ask hard missing y z offer
  refine ⟨zx,ox,?_⟩
  by_cases same : y = t.pick p d
  · exact .inl same
  have apart : ¬((t.place (t.pick p d)).unit = (t.place y).unit ∧ (t.place (t.pick p d)).shelf = (t.place y).shelf) := by
    rintro ⟨unit,shelf⟩
    have at_ {o : Object} (h : Lazy t.units o) : ∃ u b, b.required = false ∧ t.units[(t.place o).unit]? = some u ∧ u[(t.place o).shelf]? = some b ∧ o ∈ b.rows := by
      obtain ⟨u,mu,b,mb,kind,mo⟩ := h
      obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp mu
      obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mb
      obtain ⟨r,hr,er⟩ := List.mem_iff_getElem.mp mo
      rw [right.placed k u j b r o (List.getElem?_eq_some_iff.mpr ⟨hk,ek⟩) (List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩) (List.getElem?_eq_some_iff.mpr ⟨hr,er⟩)]
      exact ⟨u,b,kind,List.getElem?_eq_some_iff.mpr ⟨hk,ek⟩,List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩,mo⟩
    obtain ⟨u,b,kind,h1,h2,h3⟩ := at_ zx
    obtain ⟨v,c,_,h4,h5,h6⟩ := at_ z
    rw [unit,h4] at h1; cases h1
    rw [shelf,h5] at h2; cases h2
    exact same (right.lone u (List.mem_of_getElem? h4) b (List.mem_of_getElem? h5) kind p mp d ask _ h3 ox y h6 offer)
  have e {q} : Ahead q (t.place (t.pick p d)) (t.place y) = Sooner q (t.place (t.pick p d)) (t.place y) := by
    unfold Ahead; exact ite_eq_right apart
  rw [e,e]
  exact order

private theorem has_of {d : Demand} (plain : d.upgrade = false) {o : Object} : Has o d ↔ Offers .gnu d o :=
  ⟨fun ⟨x,row,hit⟩ => ⟨.inl (by decide),x,row,hit,.inl plain⟩,fun h => h.answers⟩

private theorem provides_of {d : Demand} (plain : d.upgrade = false) {o : Object} : Provides d.ref.key o ↔ Has o d :=
  ⟨fun ⟨x,row,key⟩ => ⟨x,row,key,.inl plain⟩,fun ⟨x,row,key,_⟩ => ⟨x,row,key⟩⟩

private theorem Table.Ordered.lazy_start {xs : List Object} (right : t.Ordered xs) {o : Object} (z : Lazy t.units o) : o ∉ t.start := by
  obtain ⟨u,mu,b,mb,_,row⟩ := z
  exact fun s => right.distinct.2 o s (List.mem_flatMap.mpr ⟨b,List.mem_flatten.mpr ⟨u,mu,mb⟩,row⟩)

/-- A time counts for a named file once the file is read. -/
private def Seen (t : Table) (p : Object) (at_ : Due) : Prop := p ∈ t.reg → p ∈ t.start ∨ ¬at_.Lt (t.place p).time

/-- What holds for the queue when the visits have come to `now`. -/
private structure Now (t : Table) (now : Due) (live ys : List Object) (queue : List Item) : Prop where
  parts : live = t.reg ++ ys
  members : ∀ y ∈ ys, Lazy t.units y
  waits : ∀ e ∈ queue, e.wait.user ∈ live ∧ e.wait.demand ∈ demands .gnu [e.wait.user] ∧ e.wait.demand.ref.weak = false ∧
    e.wait.provider = t.pick e.wait.user e.wait.demand ∧ Lazy t.units e.wait.provider ∧
    Offers .gnu e.wait.demand e.wait.provider ∧ e.due.At (t.size (t.place e.wait.provider).unit) (t.place e.wait.provider)
  /-- A named file is read before the look at the provider. -/
  read : ∀ e ∈ queue, e.wait.user ∈ t.reg → e.wait.user ∈ t.start ∨ (t.place e.wait.user).unit < e.due.unit ∨
    ((t.place e.wait.user).unit = e.due.unit ∧ (t.place e.wait.user).shelf < e.due.visit)
  /-- References that are still open have their turn in this sweep, in the next one, or at a later visit. -/
  turns : ∀ e ∈ queue, ¬Met t e.due live e.wait.demand → (now.unit < e.due.unit ∧ e.due.sweep = 0) ∨ (now.unit = e.due.unit ∧
    ((now.visit < e.due.visit ∧ e.due.sweep = 0) ∨ (now.visit = e.due.visit ∧
      ((e.due.sweep = now.sweep ∧ now.row ≤ e.due.row) ∨ (e.due.sweep = now.sweep + 1 ∧ e.due.row < now.row)))))
  /-- No look at a member that has an open name comes before the turn of a reference to it, or a named file has the name by then. -/
  ahead : ∀ p ∈ live, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Met t now live d → ∀ y, Lazy t.units y → Offers .gnu d y →
    (p ∉ t.start ∧ (t.place y).unit < (t.place p).unit) ∨
    (∀ at_ : Due, at_.At (t.size (t.place y).unit) (t.place y) → ¬at_.Lt now → Seen t p at_ → Met t at_ t.reg d) ∨ ∃ e ∈ queue, e.wait.user = p ∧ e.wait.demand = d ∧
      ∀ at_ : Due, at_.At (t.size (t.place y).unit) (t.place y) → ¬at_.Lt now → Seen t p at_ → ¬at_.Lt e.due
  past : ∀ y ∈ ys, (t.place y).unit ≤ now.unit
  /-- A name that got a definition while the reference waited has it from the provider, from a member before the file that asks, or from a named file. -/
  late : ∀ e ∈ queue, e.wait.demand.upgrade = false → Served ys e.wait.demand → e.wait.provider ∈ live ∨ Met t e.due t.reg e.wait.demand ∨
    (e.wait.user ∈ t.reg ∧ e.wait.user ∉ t.start ∧ ∃ m ∈ ys, Provides e.wait.demand.ref.key m ∧ (t.place m).Lt (t.place e.wait.user))

/-- What the reference has loaded when it comes to visit `n` of unit `u`. -/
private structure Read (t : Table) (u n : Nat) (have_ ys : List Object) : Prop where
  members : ∀ y ∈ ys, y ∈ have_
  named : ∀ p ∈ t.reg, p ∈ have_ ↔ p ∈ t.start ∨ (t.place p).unit < u ∨ ((t.place p).unit = u ∧ (t.place p).shelf < n)
  only : ∀ o ∈ have_, o ∈ t.reg ∨ o ∈ ys
  past : ∀ y ∈ ys, (t.place y).unit ≤ u

theorem Here.mono {now later : Due} {p : Object} (h : Here t now p) (up : now.unit < later.unit ∨ (now.unit = later.unit ∧ now.visit ≤ later.visit)) : Here t later p := by
  unfold Here at *
  rcases h with h | h
  · exact .inl h
  · exact .inr (by omega)

theorem Met.mono {now later : Due} {live more : List Object} {d : Demand} (h : Met t now live d) (sub : ∀ o ∈ live, o ∈ more)
    (up : now.unit < later.unit ∨ (now.unit = later.unit ∧ now.visit ≤ later.visit)) : Met t later more d :=
  let ⟨o,mo,here,has⟩ := h
  ⟨o,sub o mo,fun r => (here r).mono up,has⟩

theorem Due.up {a b : Due} (h : ¬b.Lt a) : a.unit < b.unit ∨ (a.unit = b.unit ∧ a.visit ≤ b.visit) := by
  unfold Due.Lt at h; omega

private theorem Pull.of_split {live front back : List Object} {o : Object} (hit : ∃ d ∈ demands .gnu live, Eligible .gnu live (d,o))
    (idle : ∀ y ∈ front, ∀ d ∈ demands .gnu live, ¬Eligible .gnu live (d,y)) : Pull .gnu live (front ++ o :: back) o := by
  refine (next_iff _ _ _ _).mp ?_
  have quiet : front.findSome? (fun x => ((demands .gnu live).find? fun d => eligible .gnu live (d,x)).map (·,x)) = none := by
    refine List.findSome?_eq_none_iff.mpr fun x m => ?_
    rw [Option.map_eq_none_iff,List.find?_eq_none]
    exact fun e ask ok => idle x m e ask ((eligible_iff _ _ _).mp ok)
  obtain ⟨d,ask,ok⟩ := hit
  obtain ⟨e,found⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨d,ask,(eligible_iff _ _ _).mpr ok⟩ : ((demands .gnu live).find? fun d => eligible .gnu live (d,o)).isSome)
  unfold next choose
  rw [ite_eq_right (by decide),List.findSome?_append,quiet,Option.none_or,List.findSome?_cons,found]
  rfl

section
variable {xs : List Object}

theorem spot (right : t.Ordered xs) {P : Shelf → Prop} {o : Object} (h : ∃ u ∈ t.units, ∃ b ∈ u, P b ∧ o ∈ b.rows) :
    ∃ u b, P b ∧ t.units[(t.place o).unit]? = some u ∧ u[(t.place o).shelf]? = some b ∧ b.rows[(t.place o).row]? = some o ∧
      u.length = t.size (t.place o).unit ∧ (t.place o).shelf < t.size (t.place o).unit := by
  obtain ⟨u,mu,b,mb,yes,mo⟩ := h
  obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp mu
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mb
  obtain ⟨r,hr,er⟩ := List.mem_iff_getElem.mp mo
  have h1 := List.getElem?_eq_some_iff.mpr ⟨hk,ek⟩
  have h2 := List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩
  have h3 := List.getElem?_eq_some_iff.mpr ⟨hr,er⟩
  have e := right.placed k u j b r o h1 h2 h3
  rw [e]
  refine ⟨u,b,yes,h1,h2,h3,?_,?_⟩ <;> simp only [Table.size,h1,Option.getD_some]
  exact hj

/-- A named file and a member are not on one shelf. -/
theorem apart (right : t.Ordered xs) {g y : Object} (mg : g ∈ t.reg) (out : g ∉ t.start) (z : Lazy t.units y)
    (same : (t.place g).unit = (t.place y).unit) : (t.place g).shelf ≠ (t.place y).shelf := by
  intro e
  obtain ⟨u,b,kind,h1,h2,_⟩ := spot right (P := fun b => b.required = true) (((right.named g).mp mg).resolve_left out)
  obtain ⟨v,c,kind',h3,h4,_⟩ := spot right (P := fun b => b.required = false) z
  rw [same,h3] at h1
  cases h1
  rw [e,h4] at h2
  cases h2
  rw [kind] at kind'
  cases kind'

/-- Such a name has its definition before any look at a member that offers it. -/
theorem Early.met (right : t.Ordered xs) {d : Demand} (h : Early t d) {y : Object} (z : Lazy t.units y) (offer : Offers .gnu d y) {at_ : Due}
    (look : at_.At (t.size (t.place y).unit) (t.place y)) : Met t at_ t.reg d := by
  obtain ⟨g,mg,has,which⟩ := h
  refine ⟨g,mg,fun _ => ?_,has⟩
  by_cases out : g ∈ t.start
  · exact .inl out
  have before := which.resolve_left out y z offer
  have differ := apart right mg out z
  obtain ⟨u,v,_⟩ := look
  have low := Nat.mod_le at_.visit (t.size (t.place y).unit)
  unfold Place.Lt at before
  exact .inr (by omega)

/-- The reference has the names that are defined at this visit. -/
private theorem Read.met {now : Due} {have_ live ys : List Object} (r : Read t now.unit now.visit have_ ys) (parts : live = t.reg ++ ys) {d : Demand} :
    Served have_ d ↔ Met t now live d := by
  constructor
  · rintro ⟨o,mo,has⟩
    exact ⟨o,by rw [parts]; exact List.mem_append.mpr (r.only o mo),fun m => (r.named o m).mp mo,has⟩
  · rintro ⟨o,mo,here,has⟩
    rw [parts] at mo
    refine ⟨o,?_,has⟩
    rcases List.mem_append.mp mo with m | m
    · exact (r.named o m).mpr (here m)
    · exact r.members o m

/-- When the rows of a shelf are looked at from here: those behind `c` in this sweep, the others in the next. -/
private def turnOf (now : Due) (r : Nat) : Due := ⟨now.unit,now.visit,if now.row ≤ r then now.sweep else now.sweep + 1,r⟩

open Classical in
/-- What is left to look at in this visit, in order. -/
private noncomputable def left_ (rows have_ : List Object) (c : Nat) : List Object := (rows.drop c ++ rows.take c).filter (· ∉ have_)

private theorem left_order {rows : List Object} {row : Object → Nat} (at_ : ∀ (r : Nat) o, rows[r]? = some o → row o = r) (have_ : List Object)
    (now : Due) : (left_ rows have_ now.row).Pairwise fun a b => (turnOf now (row a)).Lt (turnOf now (row b)) := by
  classical
  refine List.Pairwise.filter _ (List.pairwise_append.mpr ⟨?_,?_,?_⟩)
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
    rw [List.length_drop] at hi hj
    rw [List.getElem_drop,List.getElem_drop,at_ _ _ (List.getElem?_eq_getElem _),at_ _ _ (List.getElem?_eq_getElem _)]
    unfold turnOf Due.Lt; dsimp only
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]; omega
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
    rw [List.length_take] at hi hj
    rw [List.getElem_take,List.getElem_take,at_ _ _ (List.getElem?_eq_getElem _),at_ _ _ (List.getElem?_eq_getElem _)]
    unfold turnOf Due.Lt; dsimp only
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]; omega
  · intro a ha b hb
    obtain ⟨i,hi,ea⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j,hj,eb⟩ := List.mem_iff_getElem.mp hb
    rw [List.length_drop] at hi
    rw [List.length_take] at hj
    rw [List.getElem_drop] at ea
    rw [List.getElem_take] at eb
    rw [← ea,← eb,at_ _ _ (List.getElem?_eq_getElem _),at_ _ _ (List.getElem?_eq_getElem _)]
    unfold turnOf Due.Lt; dsimp only
    rw [ite_eq_left (by omega),ite_eq_right (by omega)]; omega

private theorem order_nodup {rows have_ : List Object} {c : Nat} (once : rows.Nodup) : (left_ rows have_ c).Nodup := by
  classical
  refine List.Pairwise.filter _ ?_
  refine (List.perm_append_comm.nodup_iff).mp ?_
  rw [List.take_append_drop]
  exact once

private theorem left_next {rows have_ : List Object} (once : rows.Nodup) {r c : Nat} {x : Object} (at_ : rows[r]? = some x) {front back : List Object}
    (split : left_ rows have_ c = front ++ x :: back) : back ++ front = left_ rows (have_ ++ [x]) (r+1) := by
  classical
  have shape : Left rows have_ (front ++ x :: back) := ⟨rows.take c,rows.drop c,by simp,by rw [← split]; exact List.filter_congr fun _ _ => by simp⟩
  obtain ⟨_,_,e⟩ := shape.step once
  rw [e]
  obtain ⟨lt,ex⟩ := List.getElem?_eq_some_iff.mp at_
  have cutRows : rows = rows.take r ++ x :: rows.drop (r+1) := by
    rw [← ex,List.getElem_cons_drop,List.take_append_drop]
  have fresh : x ∉ rows.take r := by
    have n := once
    rw [cutRows] at n
    exact fun m => (List.nodup_append.mp n).2.2 x m x (by simp) rfl
  have turned : remainder .gnu rows x = rows.drop (r+1) ++ rows.take r := by
    conv => lhs; rw [cutRows]
    exact remainder_at fresh
  have more : rows.take (r+1) = rows.take r ++ [x] := by rw [List.take_add_one,at_]; rfl
  unfold left_
  rw [turned,more,← List.append_assoc,List.filter_append (l₂ := [x])]
  have : [x].filter (fun o => decide (o ∉ have_ ++ [x])) = [] := by simp
  rw [this,List.append_nil]

private theorem Now.weaken {now later : Due} {live ys : List Object} {queue : List Item} (h : Now t now live ys queue)
    (order : ∀ at_ : Due, ¬at_.Lt later → ¬at_.Lt now) (up : now.unit < later.unit ∨ (now.unit = later.unit ∧ now.visit ≤ later.visit))
    (turns : ∀ e ∈ queue, ¬Met t e.due live e.wait.demand → (later.unit < e.due.unit ∧ e.due.sweep = 0) ∨ (later.unit = e.due.unit ∧
    ((later.visit < e.due.visit ∧ e.due.sweep = 0) ∨ (later.visit = e.due.visit ∧
      ((e.due.sweep = later.sweep ∧ later.row ≤ e.due.row) ∨ (e.due.sweep = later.sweep + 1 ∧ e.due.row < later.row)))))) :
    Now t later live ys queue :=
  {h with
    turns := turns
    past := fun y m => Nat.le_trans (h.past y m) (by omega)
    ahead := fun p mp d ask hard missing y z offer => (h.ahead p mp d ask hard (fun s => missing (s.mono (fun _ m => m) up)) y z offer).imp id
      (Or.imp (fun h3 at_ a b c => h3 at_ a (order at_ b) c) fun ⟨e,me,h1,h2,h3⟩ => ⟨e,me,h1,h2,fun at_ a b c => h3 at_ a (order at_ b) c⟩)}

private theorem Now.perm {now : Due} {live ys : List Object} {queue again : List Item} (h : Now t now live ys queue)
    (same : queue.Perm again) : Now t now live ys again :=
  {h with
    waits := fun e m => h.waits e (same.mem_iff.mpr m)
    read := fun e m => h.read e (same.mem_iff.mpr m)
    turns := fun e m => h.turns e (same.mem_iff.mpr m)
    late := fun e m => h.late e (same.mem_iff.mpr m)
    ahead := fun p mp d ask hard missing y z offer => (h.ahead p mp d ask hard missing y z offer).imp id
      (Or.imp id fun ⟨e,me,h⟩ => ⟨e,same.mem_iff.mp me,h⟩)}

theorem not_named (right : t.Ordered xs) {x : Object} (z : Lazy t.units x) : x ∉ t.reg :=
  fun m => apart right m (right.lazy_start z) z rfl rfl

private theorem Now.drop {now : Due} {live ys : List Object} {e : Item} {queue : List Item} (h : Now t now live ys (e :: queue)) (right : t.Ordered xs)
    (gone : e.wait.provider ∈ live ∨ Met t e.due live e.wait.demand) : Now t now live ys queue := by
  obtain ⟨user,ask,_,_,lazy,offer,_⟩ := h.waits e (by simp)
  -- A member has the name now. A named file has it when the reference has its turn.
  have served : Met t now live e.wait.demand ∨ Met t e.due t.reg e.wait.demand := by
    rcases gone with m | ⟨o,mo,here,has⟩
    · exact .inl ⟨_,m,fun r => (not_named right lazy r).elim,offer.answers⟩
    · rw [h.parts] at mo
      rcases List.mem_append.mp mo with m | m
      · exact .inr ⟨o,m,here,has⟩
      · exact .inl ⟨o,by rw [h.parts]; simp [m],fun r => (not_named right (h.members o m) r).elim,has⟩
  refine {h with
    waits := fun f m => h.waits f (by simp [m])
    read := fun f m => h.read f (by simp [m])
    turns := fun f m => h.turns f (by simp [m])
    late := fun f m => h.late f (by simp [m])
    ahead := fun p mp d ask hard missing y z offer => (h.ahead p mp d ask hard missing y z offer).imp id ?_}
  rintro (h3 | ⟨f,m,h1,h2,h3⟩)
  · exact .inl h3
  rcases List.mem_cons.mp m with rfl | m
  · subst h2
    exact .inl fun at_ a b c => (served.resolve_left missing).mono (fun _ m => m) (Due.up (h3 at_ a b c))
  · exact .inr ⟨f,m,h1,h2,h3⟩

/-- An open name that the reference can still load a member for has its turn no later than that member. -/
private theorem Now.waiting {now : Due} {live ys have_ : List Object} {queue : List Item} (h : Now t now live ys queue)
    (r : Read t now.unit now.visit have_ ys)
    {d : Demand} (ask : d ∈ demands .gnu have_) (hard : d.ref.weak = false) (missing : ¬Served have_ d) {y : Object} (z : Lazy t.units y)
    (offer : Offers .gnu d y) (unit : (t.place y).unit = now.unit) (shelf : now.visit % t.size now.unit = (t.place y).shelf) :
    ∃ e ∈ queue, ¬(turnOf now (t.place y).row).Lt e.due := by
  obtain ⟨p,mp,one⟩ := demands_of.mp ask
  have sub : ∀ o ∈ have_, o ∈ live := fun o m => by rw [h.parts]; exact List.mem_append.mpr (r.only o m)
  have open_ : ¬Met t now live d := fun s => missing ((r.met h.parts).mpr s)
  -- A file that is loaded is not in a later unit.
  have upTo : p ∈ t.start ∨ (t.place p).unit ≤ now.unit := by
    rcases r.only p mp with m | m
    · exact ((r.named p m).mp mp).imp id (by omega)
    · exact .inr (r.past p m)
  rcases h.ahead p (sub p mp) d one hard open_ y z offer with ⟨out,back⟩ | rest
  · have := upTo.resolve_left out
    omega
  have look : (turnOf now (t.place y).row).At (t.size (t.place y).unit) (t.place y) := ⟨unit.symm,by rw [unit]; exact shelf,rfl⟩
  have since : ¬(turnOf now (t.place y).row).Lt now := by unfold turnOf Due.Lt; dsimp only; split <;> omega
  have seen : Seen t p (turnOf now (t.place y).row) := fun reg => by
    refine ((r.named p reg).mp mp).imp id fun h => ?_
    unfold turnOf Due.Lt Place.time; dsimp only; omega
  rcases rest with named | ⟨e,me,_,_,first⟩
  · refine (open_ ((named _ look since seen).mono (fun o m => by rw [h.parts]; simp [m]) (.inr ⟨rfl,Nat.le_refl _⟩))).elim
  · exact ⟨e,me,first _ look since seen⟩

/-- Two members at one place are the same. -/
theorem same_place (right : t.Ordered xs) {x y : Object} (zx : Lazy t.units x) (zy : Lazy t.units y) (e : t.place x = t.place y) : x = y := by
  obtain ⟨u,b,_,h1,h2,h3,_⟩ := spot right (P := fun b => b.required = false) zx
  obtain ⟨v,c,_,h4,h5,h6,_⟩ := spot right (P := fun b => b.required = false) zy
  rw [e] at h1 h2 h3
  rw [h1] at h4; cases h4
  rw [h2] at h5; cases h5
  exact Option.some.inj (h3.symm.trans h6)

/-- `Due.next` finds the first provider before any other, from a member that is loaded at `now`. -/
private theorem next_ok (right : t.Ordered xs) {p : Object} (mp : p ∈ t.reg ++ xs) (out : p ∉ t.start) {d : Demand} (ask : d ∈ demands .gnu [p])
    (hard : d.ref.weak = false) (late : ¬Early t d) {now at_ : Due} (here : now.At (t.size (t.place p).unit) (t.place p))
    {y : Object} (z : Lazy t.units y) (offer : Offers .gnu d y) (up : (t.place p).unit ≤ (t.place y).unit)
    (up' : (t.place p).unit ≤ (t.place (t.pick p d)).unit) (later : now.Lt at_) (reach : at_.At (t.size (t.place y).unit) (t.place y)) :
    ¬at_.Lt (now.next (t.size (t.place (t.pick p d)).unit) (t.place (t.pick p d))) := by
  obtain ⟨zx,ox,order⟩ := right.sooner p mp d ask hard late y z offer
  have sx := (spot right (P := fun b => b.required = false) zx).choose_spec.choose_spec.2.2.2.2.2
  have sy := (spot right (P := fun b => b.required = false) z).choose_spec.choose_spec.2.2.2.2.2
  have since : ¬at_.Lt now := by unfold Due.Lt at *; omega
  by_cases same : y = t.pick p d
  · subst same
    exact Due.next_self sx later reach
  have soon := ((order.resolve_left same).resolve_left fun h => out h.1).2
  unfold Ahead at soon
  by_cases shelf : (t.place (t.pick p d)).unit = (t.place y).unit ∧ (t.place (t.pick p d)).shelf = (t.place y).shelf
  · rw [ite_eq_left shelf] at soon
    rw [shelf.1] at sx ⊢
    by_cases own : (t.place p).unit = (t.place y).unit
    · rw [own] at here
      exact Due.next_turn here sx soon later reach shelf.1 shelf.2
    · have e : now.next (t.size (t.place y).unit) (t.place (t.pick p d)) = (t.place (t.pick p d)).time := by
        unfold Due.next; exact ite_eq_right (by rw [here.1]; omega)
      rw [e]
      obtain ⟨r1,r2,r3⟩ := reach
      have low := Nat.mod_le at_.visit (t.size (t.place y).unit)
      simp only [Place.Turn] at soon
      rw [ite_eq_right (by omega)] at soon
      unfold Due.Lt Place.time; dsimp only; omega
  rw [ite_eq_right shelf] at soon
  have lone : (t.place (t.pick p d)).unit = (t.place y).unit → (t.place (t.pick p d)).shelf ≠ (t.place y).shelf := fun u e => shelf ⟨u,e⟩
  by_cases units : (t.place (t.pick p d)).unit = (t.place y).unit
  · by_cases own : (t.place p).unit = (t.place y).unit
    · rw [units]
      rw [own] at here
      rw [units] at sx
      exact Due.next_first here sx sy soon since reach lone
    · have e : now.next (t.size (t.place (t.pick p d)).unit) (t.place (t.pick p d)) =
          ⟨(t.place (t.pick p d)).unit,(t.place (t.pick p d)).shelf,0,(t.place (t.pick p d)).row⟩ := by
        unfold Due.next; exact ite_eq_right (by rw [here.1]; omega)
      rw [e]
      refine Due.start_first ?_ reach lone
      simp only [Sooner,Place.group,Place.Lt] at soon ⊢
      split at soon <;> split at soon <;> (try split at soon) <;> (try split at soon) <;> omega
  · have : (t.place (t.pick p d)).unit < (t.place y).unit := by
      simp only [Sooner,Place.group,Place.Lt] at soon
      split at soon <;> split at soon <;> (try split at soon) <;> (try split at soon) <;> omega
    have e := (Due.next_at (now := now) sx (by rw [here.1]; exact up')).1.1
    unfold Due.Lt
    rw [e,reach.1]
    omega

private theorem ThenAll.each {live : List Object} {now : Due} {o : Object} {ds : List Demand} {more : List Item} (h : ThenAll t live now o ds more) :
    (∀ d ∈ ds, ∃ ws, Then t live now o d ws ∧ ∀ w ∈ ws, w ∈ more) ∧ ∀ w ∈ more, ∃ d ∈ ds, ∃ ws, Then t live now o d ws ∧ w ∈ ws := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    refine ⟨fun d m => ?_,fun w m => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,one,fun w h => by simp [h]⟩
      · obtain ⟨ws,a,b⟩ := ih.1 d m
        exact ⟨ws,a,fun w h => by simp [b w h]⟩
    · rcases List.mem_append.mp m with m | m
      · exact ⟨_,by simp,_,one,m⟩
      · obtain ⟨d,md,ws,a,b⟩ := ih.2 w m
        exact ⟨d,by simp [md],ws,a,b⟩

/-- A member that has its turn before the file that asks has been read, or that comes at the time of the first provider. -/
private theorem Now.sooner {now : Due} {live ys : List Object} {queue : List Item} (h : Now t now live ys queue)
    (right : t.Ordered xs) {f : Item} (mf : f ∈ queue) {x : Object} (z : Lazy t.units x) (offer : Offers .gnu f.wait.demand x)
    (open_ : ¬Met t now live f.wait.demand) {at_ : Due} (here : at_.At (t.size (t.place x).unit) (t.place x)) (since : ¬at_.Lt now) (unit : at_.unit = now.unit)
    (first : ∀ g ∈ queue, ¬g.due.Lt at_) :
    f.wait.provider = x ∨ Met t at_ t.reg f.wait.demand ∨ (f.wait.user ∈ t.reg ∧ f.wait.user ∉ t.start ∧ (t.place x).Lt (t.place f.wait.user)) := by
  obtain ⟨user,ask,hard,pick,_⟩ := h.waits f mf
  obtain ⟨h1,h2,h3⟩ := here
  by_cases reg : f.wait.user ∈ t.reg ∧ f.wait.user ∉ t.start ∧ (t.place x).Lt (t.place f.wait.user)
  · exact .inr (.inr reg)
  have named : f.wait.user ∈ t.reg → f.wait.user ∉ t.start → ¬(t.place x).Lt (t.place f.wait.user) := fun a b c => reg ⟨a,b,c⟩
  rcases h.ahead _ user _ ask hard open_ x z offer with ⟨out,back⟩ | rest
  · rw [h.parts] at user
    rcases List.mem_append.mp user with m | m
    · exact (named m out (.inl back)).elim
    · have := h.past _ m
      omega
  · have seen : Seen t f.wait.user at_ := fun m => by
      refine (Classical.em _).imp id fun out lt => named m out ?_
      have low := Nat.mod_le at_.visit (t.size (t.place x).unit)
      unfold Due.Lt Place.time at lt
      dsimp only at lt
      by_cases u : (t.place f.wait.user).unit = (t.place x).unit
      · have mine := (spot right (P := fun b => b.required = true) (((right.named _).mp m).resolve_left out)).choose_spec.choose_spec.2.2.2.2.2
        have diff := apart right m out z u
        rw [u] at mine
        have small : at_.visit < t.size (t.place x).unit := by omega
        rw [Nat.mod_eq_of_lt small] at h2
        unfold Place.Lt; omega
      · unfold Place.Lt; omega
    rcases rest with met | ⟨g,mg,gu,gd,before⟩
    · exact .inr (.inl (met at_ ⟨h1,h2,h3⟩ since seen))
    refine .inl ?_
    have equal : ¬at_.Lt g.due := before at_ ⟨h1,h2,h3⟩ since seen
    have other := first g mg
    obtain ⟨_,_,_,gp,gz,_,g1,g2,g3⟩ := h.waits g mg
    have same : g.wait.provider = x := by
      refine same_place right gz z ?_
      unfold Due.Lt at equal other
      have u : (t.place g.wait.provider).unit = (t.place x).unit := by omega
      rw [u] at g2
      have v : g.due.visit = at_.visit := by omega
      rw [v,h2] at g2
      have r : (t.place g.wait.provider).row = (t.place x).row := by omega
      generalize t.place g.wait.provider = p at *
      generalize t.place x = q at *
      cases p; cases q; simp_all
    rw [pick,← gu,← gd,← gp,same]

/-- A name is still open when the replay loads a member for it. -/
private theorem Now.fresh {now : Due} {live ys : List Object} {e : Item} {queue : List Item} (h : Now t now live ys (e :: queue))
    (right : t.Ordered xs) (inside : ∀ o ∈ live, o ∈ t.reg ++ xs) (out : e.wait.provider ∉ live) (named : ¬Met t e.due t.reg e.wait.demand)
    (open_ : e.wait.demand.upgrade = true → ¬Met t e.due live e.wait.demand)
    (settled : e.wait.demand.upgrade = false → e.wait.user ∈ t.reg → e.wait.user ∉ t.start → (t.place e.wait.provider).Lt (t.place e.wait.user) →
      ¬Met t e.due live e.wait.demand)
    (granted : e.wait.demand.upgrade = false → t.several e.wait.demand.ref.key → ∀ m ∈ live, m ∉ t.reg → Provides e.wait.demand.ref.key m →
      (t.place e.wait.provider).Lt (t.place m)) : ¬Met t e.due live e.wait.demand := by
  obtain ⟨user,ask,hard,pick,lazy,offer,look⟩ := h.waits e (by simp)
  have mu := inside _ user
  cases plain : e.wait.demand.upgrade with
  | true => exact open_ plain
  | false =>
  intro served
  obtain ⟨o,mo,here,x,row,hit⟩ := id served
  rw [h.parts] at mo
  rcases List.mem_append.mp mo with m | m
  · exact named ⟨o,m,here,x,row,hit⟩
  · have has : Has o e.wait.demand := ⟨x,row,hit⟩
    by_cases many : t.several e.wait.demand.ref.key
    · obtain ⟨reg,start,m,ml,gives,before⟩ := ((h.late e (by simp) plain ⟨o,m,x,row,hit⟩).resolve_left out).resolve_left named
      refine settled plain reg start ?_ served
      have := granted plain many m (by rw [h.parts]; simp [ml]) (not_named right (h.members m ml)) gives
      unfold Place.Lt at this before ⊢
      omega
    · have := right.single _ mu _ ask hard (fun early => named (early.met right lazy offer look)) plain many o (h.members o m) ((has_of plain).mp has)
      rw [← pick] at this
      exact out (by rw [h.parts,← this]; simp [m])

/-- The state after a member is loaded. -/
private theorem Now.load {now : Due} {live ys : List Object} {e : Item} {queue more : List Item} 
    (h : Now t now live ys (e :: queue)) (right : t.Ordered xs) (inside : ∀ o ∈ live ++ [e.wait.provider], o ∈ t.reg ++ xs)
    (first : ∀ f ∈ queue, ¬f.due.Lt e.due) (out : e.wait.provider ∉ live) (named : ¬Met t e.due t.reg e.wait.demand)
    (undefined_ : e.wait.demand.upgrade = true → ¬Met t e.due live e.wait.demand)
    (settled : e.wait.demand.upgrade = false → e.wait.user ∈ t.reg → e.wait.user ∉ t.start → (t.place e.wait.provider).Lt (t.place e.wait.user) →
      ¬Met t e.due live e.wait.demand)
    (granted : e.wait.demand.upgrade = false → t.several e.wait.demand.ref.key → ∀ m ∈ live, m ∉ t.reg → Provides e.wait.demand.ref.key m →
      (t.place e.wait.provider).Lt (t.place m))
    (asks : ThenAll t (live ++ [e.wait.provider]) e.due e.wait.provider ((demands .gnu [e.wait.provider]).filter fun d => !d.ref.weak) more)
    (unit : e.due.unit = now.unit) (visit : e.due.visit = now.visit) :
    Now t ⟨now.unit,now.visit,e.due.sweep,e.due.row+1⟩ (live ++ [e.wait.provider]) (ys ++ [e.wait.provider]) (queue ++ more) := by
  have open_ := h.fresh right (fun o m => inside o (by simp [m])) out named undefined_ settled granted
  obtain ⟨user,wask,whard,wpick,wlazy,woffer,wat⟩ := h.waits e (by simp)
  have mu := inside _ (List.mem_append_left _ user)
  have mx := inside e.wait.provider (by simp)
  have xout : e.wait.provider ∉ t.start := right.lazy_start wlazy
  have grow : ∀ o ∈ live, o ∈ live ++ [e.wait.provider] := by simp +contextual
  have turn_ := h.turns e (by simp) open_
  obtain ⟨each,from_⟩ := asks.each
  have wout := not_named right wlazy
  have same_ : now.unit < e.due.unit ∨ (now.unit = e.due.unit ∧ now.visit ≤ e.due.visit) := .inr ⟨unit.symm,Nat.le_of_eq visit.symm⟩
  have back_ : e.due.unit < now.unit ∨ (e.due.unit = now.unit ∧ e.due.visit ≤ now.visit) := .inr ⟨unit,Nat.le_of_eq visit⟩
  -- What a new reference looks like.
  have new : ∀ f ∈ more, ∃ d ∈ demands .gnu [e.wait.provider], d.ref.weak = false ∧ ¬Met t e.due (live ++ [e.wait.provider]) d ∧ ¬Early t d ∧
      (∃ y, Lazy t.units y ∧ Offers .gnu d y) ∧ (t.place e.wait.provider).unit ≤ (t.place (t.pick e.wait.provider d)).unit ∧
      f = ⟨⟨e.wait.provider,d,t.pick e.wait.provider d⟩,e.due.next (t.size (t.place (t.pick e.wait.provider d)).unit) (t.place (t.pick e.wait.provider d))⟩ := by
    intro f m
    obtain ⟨d,md,ws,one,mf⟩ := from_ f m
    obtain ⟨ask,hard⟩ : d ∈ demands .gnu [e.wait.provider] ∧ d.ref.weak = false := by simpa using md
    cases one with
    | absent | defined | early | passed | hidden => cases mf
    | queued a late b c => exact ⟨d,ask,hard,a,late,b,c,List.mem_singleton.mp mf⟩
  refine ⟨by rw [h.parts]; simp,fun y m => ?_,fun f m => ?_,fun f m reg => ?_,fun f m missing => ?_,fun p mp d ask hard missing y z offer => ?_,
    fun y m => ?_,fun f m plain served => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact h.members y m
    · exact List.mem_singleton.mp m ▸ wlazy
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨a,rest⟩ := h.waits f (by simp [m])
      exact ⟨grow _ a,rest⟩
    · obtain ⟨d,ask,hard,miss,late,⟨y,z,offer⟩,up,rfl⟩ := new f m
      obtain ⟨a,b,_⟩ := right.sooner _ mx d ask hard late y z offer
      have small := (spot right (P := fun b => b.required = false) a).choose_spec.choose_spec.2.2.2.2.2
      exact ⟨by simp,ask,hard,rfl,a,b,(Due.next_at small (by rw [wat.1]; exact up)).1⟩
  · rcases List.mem_append.mp m with m | m
    · exact h.read f (by simp [m]) reg
    · obtain ⟨d,_,_,_,_,_,_,rfl⟩ := new f m
      exact (not_named right wlazy reg).elim
  · rcases List.mem_append.mp m with m | m
    · have old : ¬Met t f.due live f.wait.demand := fun s => missing (s.mono grow (.inr ⟨rfl,Nat.le_refl _⟩))
      have turn := h.turns f (by simp [m]) old
      obtain ⟨_,_,_,_,flazy,foffer,fat⟩ := h.waits f (by simp [m])
      rcases turn with later | ⟨same,later | ⟨here,turn⟩⟩
      · exact .inl later
      · exact .inr ⟨same,.inl later⟩
      refine .inr ⟨same,.inr ⟨here,?_⟩⟩
      have order := first f m
      have differ : f.wait.provider ≠ e.wait.provider := fun e' => by
        obtain ⟨x,row,hit⟩ := foffer.answers
        exact missing ⟨e.wait.provider,by simp,fun r => (wout r).elim,x,e' ▸ row,hit⟩
      have rows : f.due.row ≠ e.due.row := fun c => by
        have b := here.symm.trans visit.symm
        refine differ (same_place right flazy wlazy ?_)
        obtain ⟨f1,f2,f3⟩ := fat
        obtain ⟨e1,e2,e3⟩ := wat
        have u : (t.place f.wait.provider).unit = (t.place e.wait.provider).unit := by omega
        rw [u] at f2
        have s : (t.place f.wait.provider).shelf = (t.place e.wait.provider).shelf := by rw [← f2,← e2,b]
        have r : (t.place f.wait.provider).row = (t.place e.wait.provider).row := by omega
        generalize t.place f.wait.provider = p at *
        generalize t.place e.wait.provider = q at *
        cases p; cases q; simp_all
      simp [Due.Lt,unit,visit,← same,← here] at order
      dsimp only
      omega
    · obtain ⟨d,ask,hard,miss,late,⟨y,z,offer⟩,up,rfl⟩ := new f m
      obtain ⟨a,b,_⟩ := right.sooner _ mx d ask hard late y z offer
      have small := (spot right (P := fun b => b.required = false) a).choose_spec.choose_spec.2.2.2.2.2
      have differ : t.pick e.wait.provider d ≠ e.wait.provider := fun e' => by
        obtain ⟨x,row,hit⟩ := b.answers
        exact missing ⟨e.wait.provider,by simp,fun r => (wout r).elim,x,e' ▸ row,hit⟩
      obtain ⟨e1,e2,e3⟩ := wat
      dsimp only
      unfold Due.next
      split
      · rename_i u
        split
        · rename_i sh
          have rows : (t.place (t.pick e.wait.provider d)).row ≠ e.due.row := fun c => by
            refine differ (same_place right a wlazy ?_)
            have u' : (t.place (t.pick e.wait.provider d)).unit = (t.place e.wait.provider).unit := by omega
            rw [u',e2] at sh
            generalize t.place (t.pick e.wait.provider d) = p at *
            generalize t.place e.wait.provider = q at *
            cases p; cases q; simp_all
          dsimp only
          split <;> omega
        · rename_i sh
          obtain ⟨_,pos,_⟩ := turn small sh
          dsimp only
          omega
      · dsimp only
        omega
  · rcases List.mem_append.mp mp with mp | mp
    · refine (h.ahead p mp d ask hard (fun s => missing (s.mono grow (.inr ⟨rfl,Nat.le_refl _⟩))) y z offer).imp id ?_
      have after (at_ : Due) (b : ¬at_.Lt ⟨now.unit,now.visit,e.due.sweep,e.due.row+1⟩) : ¬at_.Lt now := fun l => b (by
        unfold Due.Lt at l ⊢
        dsimp only
        omega)
      rintro (h3 | ⟨f,m,h1,h2,h3⟩)
      · exact .inl fun at_ a b c => h3 at_ a (after at_ b) c
      rcases List.mem_cons.mp m with rfl | m
      · refine (missing ?_).elim
        obtain ⟨x,row,hit⟩ := woffer.answers
        exact ⟨f.wait.provider,by simp,fun r => (wout r).elim,x,row,h2 ▸ hit⟩
      · exact .inr ⟨f,by simp [m],h1,h2,fun at_ a b c => h3 at_ a (after at_ b) c⟩
    · cases List.mem_singleton.mp mp
      by_cases back : (t.place y).unit < (t.place e.wait.provider).unit
      · exact .inl ⟨xout,back⟩
      by_cases late : Early t d
      · exact .inr (.inl fun at_ reach _ _ => late.met right z offer reach)
      obtain ⟨ws,one,sub⟩ := each d (by simp [ask,hard])
      have next_ (up : (t.place e.wait.provider).unit ≤ (t.place (t.pick e.wait.provider d)).unit) (at_ : Due) (reach : at_.At (t.size (t.place y).unit) (t.place y))
          (since : ¬at_.Lt ⟨now.unit,now.visit,e.due.sweep,e.due.row+1⟩) :
          ¬at_.Lt (e.due.next (t.size (t.place (t.pick e.wait.provider d)).unit) (t.place (t.pick e.wait.provider d))) := by
        refine next_ok right mx xout ask hard late wat z offer (by omega) up ?_ reach
        unfold Due.Lt at since ⊢
        dsimp only at since
        omega
      cases one with
      | absent no => exact (no y z offer).elim
      | defined s => exact (missing (s.mono (fun _ m => m) back_)).elim
      | early e => exact (late e).elim
      | passed far =>
        obtain ⟨_,_,order⟩ := right.sooner _ mx d ask hard late y z offer
        refine (back ?_).elim
        rcases order with same | ⟨st,_⟩ | ⟨_,soon⟩
        · rw [same]; exact far
        · exact (xout st).elim
        · unfold Ahead at soon
          split at soon
          · omega
          · simp only [Sooner,Place.group,Place.Lt] at soon
            split at soon <;> split at soon <;> (try split at soon) <;> (try split at soon) <;> omega
      | hidden up met => exact .inr (.inl fun at_ reach since _ => met.mono (fun _ m => m) (Due.up (next_ up at_ reach since)))
      | queued _ _ _ up =>
        exact .inr (.inr ⟨_,List.mem_append_right _ (sub _ (List.mem_singleton.mpr rfl)),rfl,rfl,fun at_ reach since _ => next_ up at_ reach since⟩)
  · rcases List.mem_append.mp m with m | m
    · exact h.past y m
    · cases List.mem_singleton.mp m
      have := wat.1
      dsimp only; omega
  · rcases List.mem_append.mp m with m | m
    · have wide : (∃ m ∈ ys, Provides f.wait.demand.ref.key m ∧ (t.place m).Lt (t.place f.wait.user)) →
          ∃ m ∈ ys ++ [e.wait.provider], Provides f.wait.demand.ref.key m ∧ (t.place m).Lt (t.place f.wait.user) :=
        fun ⟨o,mo,rest⟩ => ⟨o,by simp [mo],rest⟩
      by_cases old : Served ys f.wait.demand
      · exact (h.late f (by simp [m]) plain old).imp (grow _) (Or.imp id fun ⟨a,b,c⟩ => ⟨a,b,wide c⟩)
      obtain ⟨o,mo,x,row,hit⟩ := served
      cases List.mem_singleton.mp ((List.mem_append.mp mo).resolve_left fun l => old ⟨o,l,x,row,hit⟩)
      have since : ¬e.due.Lt now := by unfold Due.Lt; omega
      by_cases met : Met t now live f.wait.demand
      · obtain ⟨o,mo,here,has⟩ := met
        rw [h.parts] at mo
        rcases List.mem_append.mp mo with r | r
        · refine .inr (.inl ⟨o,r,fun r => (here r).mono ?_,has⟩)
          have := Due.up (first f m)
          omega
        · exact (old ⟨o,r,has⟩).elim
      refine (h.sooner right (List.mem_cons_of_mem _ m) wlazy ((has_of plain).mp ⟨x,row,hit⟩) met wat since unit fun g mg => ?_).imp
        (fun same => by simp [same]) (Or.imp (fun s => s.mono (fun _ m => m) (Due.up (first f m))) fun ⟨a,b,c⟩ => ⟨a,b,_,by simp,⟨x,row,hit.1⟩,c⟩)
      rcases List.mem_cons.mp mg with rfl | mg
      · unfold Due.Lt; omega
      · exact first g mg
    · obtain ⟨d,_,_,miss,_,_,_,rfl⟩ := new f m
      obtain ⟨o,mo,has⟩ := served
      refine (miss ⟨o,?_,fun r => ?_,has⟩).elim
      · rw [h.parts]
        rcases List.mem_append.mp mo with m | m <;> simp_all
      · rcases List.mem_append.mp mo with m | m
        · exact (not_named right (h.members o m) r).elim
        · exact (wout (List.mem_singleton.mp m ▸ r)).elim

private theorem Replay.keeps {live queue result} (r : Replay t live queue result) : ∀ o ∈ live, o ∈ result := by
  induction r with
  | done => exact fun _ h => h
  | order _ _ ih | drop _ _ _ ih => exact ih
  | load _ _ _ _ _ _ _ _ ih => exact fun o h => ih o (by simp [h])

/-- One visit of an archive: the replay loads the members that a search of the reference loads, in its order. -/
private theorem visit_sync (right : t.Ordered xs) {live : List Object} {queue : List Item} {result : List Object}
    (run : Replay t live queue result) (inside : ∀ o ∈ result, o ∈ t.reg ++ xs) : ∀ {now : Due} {ys have_ : List Object} {u : List Shelf} {b : Shelf},
    Now t now live ys queue → Read t now.unit now.visit have_ ys → t.units[now.unit]? = some u → u[now.visit % u.length]? = some b →
    b.required = false → ∃ zs live' queue', Trace .gnu have_ (left_ b.rows have_ now.row) (have_ ++ zs) ∧ Replay t live' queue' result ∧
      Now t ⟨now.unit,now.visit+1,0,0⟩ live' (ys ++ zs) queue' ∧ Read t now.unit now.visit (have_ ++ zs) (ys ++ zs) := by
  -- The end of the visit: every reference left has a later turn.
  have finish {live queue} (run : Replay t live queue result) {now : Due} {ys have_ : List Object} {u : List Shelf} {b : Shelf}
      (h : Now t now live ys queue) (rd : Read t now.unit now.visit have_ ys) (hu : t.units[now.unit]? = some u)
      (hb : u[now.visit % u.length]? = some b) (kind : b.required = false)
      (late : ∀ e ∈ queue, now.unit < e.due.unit ∨ (now.unit = e.due.unit ∧ now.visit < e.due.visit)) :
      ∃ zs live' queue', Trace .gnu have_ (left_ b.rows have_ now.row) (have_ ++ zs) ∧ Replay t live' queue' result ∧
        Now t ⟨now.unit,now.visit+1,0,0⟩ live' (ys ++ zs) queue' ∧ Read t now.unit now.visit (have_ ++ zs) (ys ++ zs) := by
    have size : t.size now.unit = u.length := by simp [Table.size,hu]
    refine ⟨[],live,queue,?_,run,?_,by simpa using rd⟩
    · rw [List.append_nil]
      refine .stop fun d ask hard y my offer => Classical.byContradiction fun missing => ?_
      have my : y ∈ b.rows := by
        have := (List.mem_filter.mp my).1
        rcases List.mem_append.mp this with m | m
        · exact List.mem_of_mem_drop m
        · exact List.mem_of_mem_take m
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp my
      have at_ := right.placed _ _ _ _ i y hu hb (List.getElem?_eq_some_iff.mpr ⟨hi,e⟩)
      have z : Lazy t.units y := ⟨u,List.mem_of_getElem? hu,b,List.mem_of_getElem? hb,kind,my⟩
      obtain ⟨f,mf,before⟩ := h.waiting rd ask hard missing z offer (by rw [at_]) (by rw [at_,size])
      have := late f mf
      unfold turnOf Due.Lt at before
      dsimp only at before
      omega
    · rw [List.append_nil]
      refine h.weaken (fun at_ a b => a ?_) (.inr ⟨rfl,Nat.le_succ _⟩) fun e m open_ => ?_
      · unfold Due.Lt at b ⊢; dsimp only; omega
      · have := late e m
        have := h.turns e m open_
        dsimp only
        omega
  induction run with
  | @done live =>
    intro now ys have_ u b h rd hu hb kind
    exact finish .done h rd hu hb kind (by simp)
  | order same _ ih =>
    intro now ys have_ u b h rd hu hb kind
    exact ih inside finish (h.perm same) rd hu hb kind
  | drop _ gone rest ih =>
    intro now ys have_ u b h rd hu hb kind
    exact ih inside finish (h.drop right gone) rd hu hb kind
  | @load live e queue more result first out named undefined_ settled granted asks rest ih =>
    intro now ys have_ u b h rd hu hb kind
    have within : ∀ o ∈ live ++ [e.wait.provider], o ∈ t.reg ++ xs := fun o m => inside o (rest.keeps o m)
    have open_ := h.fresh right (fun o m => within o (by simp [m])) out named undefined_ settled granted
    have turn_ := h.turns e (by simp) open_
    by_cases here : e.due.unit = now.unit ∧ e.due.visit = now.visit
    · obtain ⟨unit,visit⟩ := here
      have next_ := h.load right within first out named undefined_ settled granted asks unit visit
      obtain ⟨user,wask,whard,_,z,offer,at_⟩ := h.waits e (by simp)
      have size : t.size now.unit = u.length := by simp [Table.size,hu]
      obtain ⟨e1,e2,e3⟩ := at_
      -- The provider is in this archive.
      obtain ⟨v,c,_,h1,h2,h3,_⟩ := spot right (P := fun b => b.required = false) z
      have pu : (t.place e.wait.provider).unit = now.unit := by omega
      rw [pu,size,visit] at e2
      rw [pu,hu] at h1; cases h1
      rw [← e2,hb] at h2; cases h2
      rw [← e3] at h3
      have rowsOnce : b.rows.Nodup := by
        have flat := (List.pairwise_flatMap.mp right.distinct.1).1
        exact flat b (List.mem_flatten.mpr ⟨u,List.mem_of_getElem? hu,List.mem_of_getElem? hb⟩)
      have sub : ∀ o ∈ have_, o ∈ live := fun o m => by rw [h.parts]; exact List.mem_append.mpr (rd.only o m)
      have fresh : e.wait.provider ∉ have_ := fun m => out (sub _ m)
      have placed : ∀ (r : Nat) o, b.rows[r]? = some o → (t.place o).row = r := fun r o ho => by rw [right.placed _ _ _ _ r o hu hb ho]
      have inLeft : e.wait.provider ∈ left_ b.rows have_ now.row := by
        classical
        refine List.mem_filter.mpr ⟨?_,by simpa using fresh⟩
        have := List.mem_of_getElem? h3
        rw [← List.take_append_drop now.row b.rows] at this
        rcases List.mem_append.mp this with m | m <;> simp [m]
      obtain ⟨front,back,split⟩ := List.append_of_mem inLeft
      have order := left_order placed have_ now
      rw [split] at order
      have mine : turnOf now (t.place e.wait.provider).row = e.due := by
        unfold turnOf
        rw [← e3]
        have sweep : (if now.row ≤ e.due.row then now.sweep else now.sweep + 1) = e.due.sweep := by split <;> omega
        rw [sweep,← unit,← visit]
      have known : e.wait.user ∈ have_ := by
        rw [h.parts] at user
        rcases List.mem_append.mp user with m | m
        · refine (rd.named _ m).mpr ((h.read e (by simp) m).imp id ?_)
          rw [unit,visit]; exact id
        · exact rd.members _ m
      have pull : Pull .gnu have_ (left_ b.rows have_ now.row) e.wait.provider := by
        rw [split]
        refine Pull.of_split ⟨e.wait.demand,demands_of.mpr ⟨_,known,wask⟩,whard,fun s => open_ (((rd.met h.parts).mp s).mono (fun _ m => m) (.inr ⟨unit.symm,Nat.le_of_eq visit.symm⟩)),offer⟩ fun y my d ask ok => ?_
        have before := (List.pairwise_append.mp order).2.2 y my e.wait.provider (by simp)
        rw [mine] at before
        have inRows : y ∈ b.rows := by
          have : y ∈ left_ b.rows have_ now.row := by rw [split]; simp [my]
          rcases List.mem_append.mp (List.mem_filter.mp this).1 with m | m
          · exact List.mem_of_mem_drop m
          · exact List.mem_of_mem_take m
        obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp inRows
        have py := right.placed _ _ _ _ i y hu hb (List.getElem?_eq_some_iff.mpr ⟨hi,ei⟩)
        have zy : Lazy t.units y := ⟨u,List.mem_of_getElem? hu,b,List.mem_of_getElem? hb,kind,inRows⟩
        obtain ⟨f,mf,later⟩ := h.waiting rd ask ok.1 ok.2.1 zy ok.2.2 (by rw [py]) (by rw [py,size])
        rcases List.mem_cons.mp mf with rfl | mf
        · exact later before
        · have := first f mf
          unfold Due.Lt at before later this
          omega
      have once : (front ++ e.wait.provider :: back).Nodup := by
        rw [← split]
        exact order_nodup rowsOnce
      have rem : remainder .gnu (left_ b.rows have_ now.row) e.wait.provider = left_ b.rows (have_ ++ [e.wait.provider]) (e.due.row+1) := by
        rw [split,remainder_at fun m => (List.nodup_append.mp once).2.2 _ m _ (by simp) rfl]
        exact left_next rowsOnce h3 split
      have rd' : Read t now.unit now.visit (have_ ++ [e.wait.provider]) (ys ++ [e.wait.provider]) := by
        refine ⟨fun y m => ?_,fun p mp => ?_,fun o m => ?_,fun y m => ?_⟩
        · rcases List.mem_append.mp m with m | m
          · simp [rd.members y m]
          · simp [List.mem_singleton.mp m]
        · rw [← rd.named p mp,List.mem_append]
          exact ⟨fun h => h.resolve_right fun m => not_named right z (List.mem_singleton.mp m ▸ mp),.inl⟩
        · rcases List.mem_append.mp m with m | m
          · exact (rd.only o m).imp id fun h => by simp [h]
          · exact .inr (by simp [List.mem_singleton.mp m])
        · rcases List.mem_append.mp m with m | m
          · exact rd.past y m
          · rw [List.mem_singleton.mp m,pu]; exact Nat.le_refl _
      obtain ⟨zs,live',queue',trace,run',now',rd''⟩ := ih inside finish (now := ⟨now.unit,now.visit,e.due.sweep,e.due.row+1⟩) next_ rd' hu hb kind
      refine ⟨e.wait.provider :: zs,live',queue',.step pull ?_,run',by simpa using now',by simpa using rd''⟩
      rw [rem]
      simpa using trace
    · refine finish (.load first out named undefined_ settled granted asks rest) h rd hu hb kind fun f mf => ?_
      have mine : now.unit < e.due.unit ∨ (now.unit = e.due.unit ∧ now.visit < e.due.visit) := by omega
      rcases List.mem_cons.mp mf with rfl | mf
      · exact mine
      · have := first f mf
        unfold Due.Lt at this
        omega

open Classical in
/-- Bald and the reference when the visits come to visit `n` of unit `u`. -/
private structure Step (t : Table) (u n : Nat) (have_ ys live : List Object) (queue : List Item) : Prop where
  now : Now t ⟨u,n,0,0⟩ live ys queue
  read : Read t u n have_ ys
  order : have_.filter (· ∉ t.reg) = ys

/-- One shelf in one pass. -/
private theorem shelf_sync (right : t.Ordered xs) {live : List Object} {queue : List Item} {result : List Object}
    (run : Replay t live queue result) (inside : ∀ o ∈ result, o ∈ t.reg ++ xs) {k n : Nat} {have_ ys : List Object} {u : List Shelf} {b : Shelf}
    (s : Step t k n have_ ys live queue) (hu : t.units[k]? = some u) (hb : u[n % u.length]? = some b) {first : Bool}
    (pass : first = true ↔ n < u.length) :
    ∃ ys' live' queue', Step t k (n+1) (look first have_ b) ys' live' queue' ∧ Replay t live' queue' result := by
  classical
  have size : t.size k = u.length := by simp [Table.size,hu]
  have mu := List.mem_of_getElem? hu
  have mb := List.mem_of_getElem? hb
  obtain ⟨small,_⟩ := List.getElem?_eq_some_iff.mp hb
  -- Every named file is on a shelf of the unit that `n` counts.
  have shelves : ∀ p ∈ t.reg, p ∉ t.start → (t.place p).unit = k → (t.place p).shelf < u.length ∧
      ((t.place p).shelf = n % u.length → b.required = true ∧ p ∈ b.rows) := by
    intro p mp out unit
    obtain ⟨v,c,kind,h1,h2,h3,_,h5⟩ := spot right (P := fun b => b.required = true) (((right.named p).mp mp).resolve_left out)
    rw [unit,size] at h5
    refine ⟨h5,fun e => ?_⟩
    rw [unit,hu] at h1; cases h1
    rw [e,hb] at h2; cases h2
    exact ⟨kind,List.mem_of_getElem? h3⟩
  cases kind : b.required with
  | false =>
    obtain ⟨zs,live',queue',trace,run',now',rd⟩ := visit_sync right run inside s.now s.read hu hb kind
    have same : look first have_ b = have_ ++ zs := by
      unfold look
      rw [ite_eq_right (by simp [kind])]
      refine (select_exact ⟨have_,_,.gnu⟩ _).mpr ?_
      have e : left_ b.rows have_ 0 = b.rows.filter (· ∉ have_) := by simp [left_]
      rw [← e]
      exact trace
    refine ⟨ys ++ zs,live',queue',⟨now',⟨by rw [same]; exact rd.members,fun p mp => ?_,by rw [same]; exact rd.only,rd.past⟩,?_⟩,run'⟩
    · rw [same,rd.named p mp]
      by_cases out : p ∈ t.start
      · simp [out]
      by_cases unit : (t.place p).unit = k
      · obtain ⟨a,c⟩ := shelves p mp out unit
        have : (t.place p).shelf ≠ n := fun e => by
          have := (c (by rw [e,Nat.mod_eq_of_lt (e ▸ a)])).1
          rw [kind] at this; cases this
        simp only [out,false_or]; omega
      · simp only [out,false_or]; omega
    · rw [same,List.filter_append,s.order]
      congr 1
      exact List.filter_eq_self.mpr fun o m => by simpa using not_named right (now'.members o (by simp [m]))
  | true =>
    have named : ∀ o ∈ b.rows, o ∈ t.reg := fun o m => (right.named o).mpr (.inr ⟨u,mu,b,mb,kind,m⟩)
    have now' : Now t ⟨k,n+1,0,0⟩ live ys queue := by
      refine s.now.weaken (fun at_ a b => a (by unfold Due.Lt at b ⊢; dsimp only at b ⊢; omega)) (.inr ⟨rfl,Nat.le_succ _⟩) fun e m open_ => ?_
      have turn_ := s.now.turns e m open_
      obtain ⟨_,_,_,_,z,_,at_⟩ := s.now.waits e m
      have other : e.due.unit = k → e.due.visit ≠ n := fun h1 h2 => by
        obtain ⟨v,c,kind',h3,h4,_⟩ := spot right (P := fun b => b.required = false) z
        obtain ⟨a1,a2,_⟩ := at_
        rw [← a1,h1] at h3 a2
        rw [hu] at h3; cases h3
        rw [← a2,h2,size,hb] at h4; cases h4
        rw [kind] at kind'; cases kind'
      dsimp only at turn_ ⊢
      omega
    have same : look first have_ b = have_ ++ (if first then b.rows else []) := by
      cases first <;> simp [look,kind]
    refine ⟨ys,live,queue,⟨now',⟨fun y m => ?_,fun p mp => ?_,fun o m => ?_,s.read.past⟩,?_⟩,run⟩
    · rw [same]; simp [s.read.members y m]
    · rw [same,List.mem_append,s.read.named p mp]
      by_cases out : p ∈ t.start
      · simp [out]
      have rows : p ∈ b.rows → (t.place p).unit = k ∧ (t.place p).shelf = n % u.length := fun m => by
        obtain ⟨r,hr,e⟩ := List.mem_iff_getElem.mp m
        have := right.placed _ _ _ _ r p hu hb (List.getElem?_eq_some_iff.mpr ⟨hr,e⟩)
        rw [this]; exact ⟨rfl,rfl⟩
      by_cases unit : (t.place p).unit = k
      · obtain ⟨a,c⟩ := shelves p mp out unit
        cases first with
        | false =>
          have : ¬n < u.length := fun h => by cases pass.mpr h
          simp only [Bool.false_eq_true,ite_false,List.not_mem_nil,or_false,out,false_or]
          omega
        | true =>
          have lt := pass.mp rfl
          rw [Nat.mod_eq_of_lt lt] at c rows
          simp only [ite_true,out,false_or]
          constructor
          · rintro (h | h)
            · omega
            · have := rows h; omega
          · intro h
            by_cases e : (t.place p).shelf = n
            · exact .inr (c e).2
            · exact .inl (by omega)
      · have : p ∉ (if first then b.rows else []) := fun m => by
          cases first
          · cases m
          · exact unit (rows (by simpa using m)).1
        simp only [this,or_false,out,false_or]
        omega
    · rw [same] at m
      rcases List.mem_append.mp m with m | m
      · exact s.read.only o m
      · cases first
        · cases m
        · exact .inl (named o (by simpa using m))
    · rw [same,List.filter_append,s.order]
      have : (if first then b.rows else []).filter (fun o => decide (o ∉ t.reg)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun o m => ?_
        cases first
        · cases m
        · simpa using named o (by simpa using m)
      rw [this,List.append_nil]

/-- One pass over a unit. -/
private theorem round_sync (right : t.Ordered xs) {result : List Object} (inside : ∀ o ∈ result, o ∈ t.reg ++ xs) {k p : Nat} {u : List Shelf}
    (hu : t.units[k]? = some u) {first : Bool} (pass : first = true ↔ p = 0) (todo : List Shelf) :
    ∀ (done : List Shelf) {have_ ys live : List Object} {queue : List Item}, u = done ++ todo → Replay t live queue result →
      Step t k (p * u.length + done.length) have_ ys live queue →
      ∃ ys' live' queue', Step t k ((p+1) * u.length) (round first have_ todo) ys' live' queue' ∧ Replay t live' queue' result := by
  induction todo with
  | nil =>
    intro done have_ ys live queue e run s
    refine ⟨ys,live,queue,?_,run⟩
    have : done.length = u.length := by rw [e]; simp
    rw [this] at s
    rw [Nat.add_mul,Nat.one_mul]
    exact s
  | cons b todo ih =>
    intro done have_ ys live queue e run s
    have len : done.length < u.length := by rw [e]; simp
    have hb : u[(p * u.length + done.length) % u.length]? = some b := by
      rw [Nat.mul_comm p,Nat.mul_add_mod,Nat.mod_eq_of_lt len,e]; simp
    have pass' : first = true ↔ p * u.length + done.length < u.length := by
      rw [pass]
      constructor
      · rintro rfl; omega
      · intro h
        refine Classical.byContradiction fun n => ?_
        have := Nat.mul_le_mul_right u.length (show 1 ≤ p by omega)
        omega
    obtain ⟨ys',live',queue',s',run'⟩ := shelf_sync right run inside s hu hb pass'
    exact ih (done ++ [b]) (by simp [e]) run' (by simpa [Nat.add_assoc] using s')

/-- All passes over a unit. -/
private theorem passes_sync (right : t.Ordered xs) {result : List Object} (inside : ∀ o ∈ result, o ∈ t.reg ++ xs) {k : Nat} {u : List Shelf}
    (hu : t.units[k]? = some u) {first : Bool} {have_ last : List Object} (passes : Passes u first have_ last) :
    ∀ {p : Nat} {ys live : List Object} {queue : List Item}, (first = true ↔ p = 0) → Replay t live queue result →
      Step t k (p * u.length) have_ ys live queue →
      ∃ n ys' live' queue', u.length ≤ n ∧ Step t k n last ys' live' queue' ∧ Replay t live' queue' result := by
  induction passes with
  | stop same =>
    intro p ys live queue pass run s
    obtain ⟨ys',live',queue',s',run'⟩ := round_sync right inside hu pass u [] rfl run s
    rw [same] at s'
    exact ⟨_,ys',live',queue',Nat.le_mul_of_pos_left _ (by omega),s',run'⟩
  | more _ ih =>
    intro p ys live queue pass run s
    obtain ⟨ys',live',queue',s',run'⟩ := round_sync right inside hu pass u [] rfl run s
    exact ih (p := p+1) (by simp) run' s'

/-- The reference leaves a unit when no archive in it has an open name, so the queue has none either. -/
private theorem Step.leave (right : t.Ordered xs) {k n : Nat} {u : List Shelf} {have_ ys live : List Object} {queue : List Item}
    (s : Step t k n have_ ys live queue) (hu : t.units[k]? = some u) (all : u.length ≤ n)
    (settled : ∀ b ∈ u, b.required = false → ∀ d ∈ demands .gnu have_, d.ref.weak = false → ∀ y ∈ b.rows, Offers .gnu d y → Served have_ d) :
    Step t (k+1) 0 have_ ys live queue := by
  have size : t.size k = u.length := by simp [Table.size,hu]
  have shelves : ∀ p ∈ t.reg, p ∉ t.start → (t.place p).unit = k → (t.place p).shelf < u.length := fun p mp out unit => by
    obtain ⟨_,_,_,_,_,_,_,h⟩ := spot right (P := fun b => b.required = true) (((right.named p).mp mp).resolve_left out)
    rwa [unit,size] at h
  refine ⟨s.now.weaken (fun at_ a b => a (by unfold Due.Lt at b ⊢; dsimp only at b ⊢; omega)) (.inl (Nat.lt_succ_self _)) fun e m open_ => ?_,
    ⟨s.read.members,fun p mp => ?_,s.read.only,fun y m => Nat.le_succ_of_le (s.read.past y m)⟩,s.order⟩
  · have turn_ := s.now.turns e m open_
    have later : e.due.unit ≠ k := fun here => by
      obtain ⟨user,ask,hard,_,z,offer,at_⟩ := s.now.waits e m
      obtain ⟨v,c,kind,h1,h2,h3,_⟩ := spot right (P := fun b => b.required = false) z
      rw [← at_.1,here,hu] at h1; cases h1
      have known : e.wait.user ∈ have_ := by
        rw [s.now.parts] at user
        rcases List.mem_append.mp user with r | y
        · refine (s.read.named _ r).mpr ?_
          rcases s.now.read e m r with h | h | h
          · exact .inl h
          · exact .inr (.inl (by omega))
          · by_cases out : e.wait.user ∈ t.start
            · exact .inl out
            · have := shelves _ r out (by omega)
              exact .inr (.inr (by omega))
        · exact s.read.members _ y
      have := settled c (List.mem_of_getElem? h2) kind _ (demands_of.mpr ⟨_,known,ask⟩) hard _ (List.mem_of_getElem? h3) offer
      refine open_ (((Read.met (now := ⟨k,n,0,0⟩) s.read s.now.parts).mp this).mono (fun _ m => m) ?_)
      dsimp only at turn_ ⊢
      omega
    dsimp only at turn_ ⊢
    omega
  · rw [s.read.named p mp]
    by_cases out : p ∈ t.start
    · simp [out]
    · have := shelves p mp out
      simp only [out,false_or]
      omega

/-- Nothing is loaded when every name is defined. -/
private theorem Replay.idle (right : t.Ordered xs) {live queue result} (run : Replay t live queue result) (inside : ∀ o ∈ result, o ∈ t.reg ++ xs) :
    ∀ {now ys}, Now t now live ys queue → (∀ e ∈ queue, Met t e.due live e.wait.demand) → result = live := by
  induction run with
  | done => exact fun _ _ => rfl
  | order same _ ih => exact fun h all => ih inside (h.perm same) fun e m => all e (same.mem_iff.mpr m)
  | drop _ gone rest ih =>
    exact fun h all => ih inside (h.drop right gone) fun e m => all e (by simp [m])
  | load _ out named undefined_ settled granted _ rest _ =>
    exact fun h all => (h.fresh right (fun o m => inside o (rest.keeps o (by simp [m]))) out named undefined_ settled granted (all _ (by simp))).elim

private theorem links_sync (right : t.Ordered xs) {result : List Object} (inside : ∀ o ∈ result, o ∈ t.reg ++ xs)
    {have_ last : List Object} {us : List (List Shelf)} (links : Links have_ us last) :
    ∀ {k : Nat} {ys live : List Object} {queue : List Item}, t.units.drop k = us → Replay t live queue result →
      Step t k 0 have_ ys live queue → ∃ k' ys' queue', t.units.length ≤ k' ∧ Step t k' 0 last ys' result queue' := by
  induction links with
  | done =>
    intro k ys live queue e run s
    have len := List.drop_eq_nil_iff.mp e
    refine ⟨k,ys,queue,len,?_⟩
    have := run.idle right inside s.now fun e m => Classical.byContradiction fun open_ => by
      have turn_ := s.now.turns e m open_
      obtain ⟨_,_,_,_,z,_,at_⟩ := s.now.waits e m
      obtain ⟨_,_,_,h,_⟩ := spot right (P := fun b => b.required = false) z
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
      have := at_.1
      dsimp only at turn_
      omega
    rwa [this]
  | @unit have_ u us mid last passes _ ih =>
    intro k ys live queue e run s
    have hu : t.units[k]? = some u := by
      have := congrArg (·[0]?) e
      simpa using this
    obtain ⟨n,ys',live',queue',all,s',run'⟩ := passes_sync right inside hu passes (p := 0) (by simp) run (by simpa using s)
    refine ih (k := k+1) ?_ run' (s'.leave right hu all passes.settled)
    rw [← List.drop_drop,e]; rfl
/-- When a reference of a named file has its turn. Files from before the command are read first. -/
noncomputable def Table.seed (t : Table) (p : Object) (d : Demand) : Due :=
  open Classical in
  if p ∈ t.start then (t.place (t.pick p d)).time else (t.place p).time.next (t.size (t.place (t.pick p d)).unit) (t.place (t.pick p d))

/-- The queue before the replay: the references of the named files that no named file serves before their turn, except those that come after
all archives with the name. -/
structure Seeds (t : Table) (queue : List Item) : Prop where
  all : ∀ p ∈ t.reg, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Early t d → ¬Met t (t.seed p d) t.reg d → (∃ y, Lazy t.units y ∧ Offers .gnu d y) →
    (p ∈ t.start ∨ (t.place p).unit ≤ (t.place (t.pick p d)).unit) → ⟨⟨p,d,t.pick p d⟩,t.seed p d⟩ ∈ queue
  only : ∀ e ∈ queue, ∃ p ∈ t.reg, ∃ d ∈ demands .gnu [p], d.ref.weak = false ∧ ¬Early t d ∧ (∃ y, Lazy t.units y ∧ Offers .gnu d y) ∧
    (p ∈ t.start ∨ (t.place p).unit ≤ (t.place (t.pick p d)).unit) ∧ e = ⟨⟨p,d,t.pick p d⟩,t.seed p d⟩

/-- A reference of a named file has its turn in a later visit than that file. -/
private theorem time_next {size : Nat} {p x : Place} (hx : x.shelf < size) (other : p.unit = x.unit → p.shelf < size ∧ p.shelf ≠ x.shelf)
    (up : p.unit ≤ x.unit) : (p.time.next size x).sweep = 0 ∧
      (p.unit < (p.time.next size x).unit ∨ (p.unit = (p.time.next size x).unit ∧ p.shelf < (p.time.next size x).visit)) := by
  by_cases u : x.unit = p.unit
  · obtain ⟨lt,ne⟩ := other u.symm
    have cur : x.shelf ≠ p.shelf % size := by rw [Nat.mod_eq_of_lt lt]; exact ne.symm
    have pos := (turn hx cur).2.1
    have e : p.time.next size x = ⟨x.unit,p.shelf + (x.shelf + size - p.shelf % size) % size,0,x.row⟩ := by
      unfold Due.next
      rw [ite_eq_left (show x.unit = p.time.unit from u),ite_eq_right (show x.shelf ≠ p.time.visit % size from cur)]; rfl
    rw [e]
    dsimp only
    exact ⟨rfl,.inr ⟨u.symm,by omega⟩⟩
  · have e : p.time.next size x = ⟨x.unit,x.shelf,0,x.row⟩ := ite_eq_right u
    rw [e]
    dsimp only
    exact ⟨rfl,.inl (by omega)⟩

private theorem Seeds.step (right : t.Ordered xs) {queue : List Item} (seeds : Seeds t queue) : Step t 0 0 t.start [] t.reg queue := by
  classical
  have small {y} (z : Lazy t.units y) := (spot right (P := fun b => b.required = false) z).choose_spec.choose_spec.2.2.2.2.2
  have turn_ {p d} (mp : p ∈ t.reg) (out : p ∉ t.start) (a : Lazy t.units (t.pick p d)) (up : (t.place p).unit ≤ (t.place (t.pick p d)).unit) :
      (t.seed p d).sweep = 0 ∧ ((t.place p).unit < (t.seed p d).unit ∨ ((t.place p).unit = (t.seed p d).unit ∧ (t.place p).shelf < (t.seed p d).visit)) := by
    rw [show t.seed p d = (t.place p).time.next (t.size (t.place (t.pick p d)).unit) (t.place (t.pick p d)) from ite_eq_right out]
    refine time_next (small a) (fun u => ⟨?_,apart right mp out a u⟩) up
    rw [← u]
    exact (spot right (P := fun b => b.required = true) (((right.named p).mp mp).resolve_left out)).choose_spec.choose_spec.2.2.2.2.2
  refine ⟨⟨by simp,by simp,fun e m => ?_,fun e m _ => ?_,fun e m _ => ?_,fun p mp d ask hard missing y z offer => ?_,by simp,fun e m _ served => ?_⟩,
    ⟨by simp,fun p mp => by simp,fun o m => .inl ((right.named o).mpr (.inl m)),by simp⟩,
    List.filter_eq_nil_iff.mpr fun o m => by simpa using (right.named o).mpr (.inl m)⟩
  · obtain ⟨p,mp,d,ask,hard,late,⟨y,z,offer⟩,up,rfl⟩ := seeds.only e m
    obtain ⟨a,b,_⟩ := right.sooner p (by simp [mp]) d ask hard late y z offer
    refine ⟨mp,ask,hard,rfl,a,b,?_⟩
    unfold Table.seed
    split
    · exact ⟨rfl,Nat.mod_eq_of_lt (small a),rfl⟩
    · rename_i out
      exact (Due.next_at (small a) (up.resolve_left out)).1
  · obtain ⟨p,mp,d,ask,hard,late,⟨y,z,offer⟩,up,rfl⟩ := seeds.only e m
    obtain ⟨a,b,_⟩ := right.sooner p (by simp [mp]) d ask hard late y z offer
    by_cases out : p ∈ t.start
    · exact .inl out
    exact .inr (turn_ mp out a (up.resolve_left out)).2
  · obtain ⟨p,mp,d,ask,hard,late,⟨y,z,offer⟩,up,rfl⟩ := seeds.only e m
    obtain ⟨a,b,_⟩ := right.sooner p (by simp [mp]) d ask hard late y z offer
    have flat : (t.seed p d).sweep = 0 := by
      by_cases s : p ∈ t.start
      · rw [show t.seed p d = (t.place (t.pick p d)).time from ite_eq_left s]; rfl
      · exact (turn_ mp s a (up.resolve_left s)).1
    dsimp only
    omega
  · by_cases back : p ∉ t.start ∧ (t.place y).unit < (t.place p).unit
    · exact .inl back
    by_cases late : Early t d
    · exact .inr (.inl fun at_ reach _ _ => late.met right z offer reach)
    have onward : p ∈ t.start ∨ (t.place p).unit ≤ (t.place (t.pick p d)).unit := by
      by_cases s : p ∈ t.start
      · exact .inl s
      refine .inr (Nat.le_of_not_lt fun passed => back ⟨s,?_⟩)
      obtain ⟨_,_,order⟩ := right.sooner p (by simp [mp]) d ask hard late y z offer
      by_cases eq : y = t.pick p d
      · rw [eq]; exact passed
      have soon := ((order.resolve_left eq).resolve_left fun h => s h.1).2
      unfold Ahead at soon
      split at soon
      · omega
      · simp only [Sooner,Place.group,Place.Lt] at soon
        split at soon <;> split at soon <;> (try split at soon) <;> (try split at soon) <;> omega
    suffices first : ∀ time : Due, time.At (t.size (t.place y).unit) (t.place y) → Seen t p time → ¬time.Lt (t.seed p d) by
      by_cases met : Met t (t.seed p d) t.reg d
      · exact .inr (.inl fun time reach _ seen => met.mono (fun _ m => m) (Due.up (first time reach seen)))
      · exact .inr (.inr ⟨_,seeds.all p mp d ask hard late met ⟨y,z,offer⟩ onward,rfl,rfl,fun time reach _ seen => first time reach seen⟩)
    intro time reach seen
    obtain ⟨zx,ox,order⟩ := right.sooner p (by simp [mp]) d ask hard late y z offer
    unfold Table.seed
    split
    · rename_i s
      by_cases eq : y = t.pick p d
      · rw [← eq]
        obtain ⟨r1,r2,r3⟩ := reach
        have low := Nat.mod_le time.visit (t.size (t.place y).unit)
        unfold Due.Lt Place.time
        dsimp only
        omega
      · have soon := ((order.resolve_left eq).resolve_right fun h => h.1 s).2
        unfold Ahead at soon
        by_cases shelf : (t.place (t.pick p d)).unit = (t.place y).unit ∧ (t.place (t.pick p d)).shelf = (t.place y).shelf
        · rw [ite_eq_left shelf] at soon
          obtain ⟨r1,r2,r3⟩ := reach
          have low := Nat.mod_le time.visit (t.size (t.place y).unit)
          simp only [Place.Turn] at soon
          unfold Due.Lt Place.time; dsimp only; omega
        · rw [ite_eq_right shelf] at soon
          exact Due.start_first soon reach fun u e => shelf ⟨u,e⟩
    · rename_i out
      obtain ⟨_,_,_,_,_,_,_,mine⟩ := spot right (P := fun b => b.required = true) (((right.named p).mp mp).resolve_left out)
      have diff := apart right mp out z
      have since := (seen mp).resolve_left out
      have up' : (t.place p).unit ≤ (t.place (t.pick p d)).unit := onward.resolve_left out
      refine next_ok right (by simp [mp]) out ask hard late ⟨rfl,Nat.mod_eq_of_lt mine,rfl⟩ z offer
        (Nat.le_of_not_lt fun h => back ⟨out,h⟩) up' ?_ reach
      obtain ⟨r1,r2,r3⟩ := reach
      have : (t.place p).unit = (t.place y).unit → time.visit ≠ (t.place p).shelf := fun u e => by
        rw [e,← u,Nat.mod_eq_of_lt mine] at r2
        exact diff u r2
      unfold Due.Lt Place.time at *
      dsimp only at *
      omega
  · obtain ⟨_,m,_⟩ := served
    cases m

/-- The replay loads the members that the reference loads, in the same order. -/
theorem Replay.exact (right : t.Ordered xs) {queue : List Item} (seeds : Seeds t queue) (run : Replay t t.reg queue (t.reg ++ xs))
    {linked : List Object} (links : Links t.start t.units linked) :
    (∀ o, o ∈ linked ↔ o ∈ t.reg ++ xs) ∧ open Classical in linked.filter (· ∉ t.reg) = xs := by
  classical
  obtain ⟨k,ys,_,all,s⟩ := links_sync right (fun _ h => h) links (k := 0) rfl run (seeds.step right)
  have same : xs = ys := List.append_cancel_left s.now.parts
  subst same
  refine ⟨fun o => ⟨fun m => List.mem_append.mpr (s.read.only o m),fun m => ?_⟩,Eq.trans (List.filter_congr fun _ _ => by simp) s.order⟩
  rcases List.mem_append.mp m with m | m
  · refine (s.read.named o m).mpr ?_
    by_cases out : o ∈ t.start
    · exact .inl out
    · obtain ⟨_,_,_,h,_⟩ := spot right (P := fun b => b.required = true) (((right.named o).mp m).resolve_left out)
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
      exact .inr (.inl (by omega))
  · exact s.read.members o m
end

/-! A link that needs the replay. `both` comes first in the queue, but the
visits reach `one` before it, and both have the second name. -/

private def file (slot : Nat) (defs uses : List Nat) : Object :=
  ⟨[],defs.map fun k => ⟨k,0,0,1,0,0,none⟩,[],some slot,[],[],[],uses.map fun k => ⟨k,false⟩,{}⟩

private def main := file 0 [] [1,2]
private def one := file 1 [2] []
private def both := file 2 [1,2] []
private def want (k : Nat) : Demand := ⟨main,⟨k,false⟩,false⟩
private def again : Table where
  start := []
  reg := [main]
  units := [[⟨true,[main]⟩],[⟨false,[one]⟩],[⟨false,[both]⟩]]
  place := fun o => ⟨o.fileSlot.getD 0,0,0⟩
  several := (· = 2)
  pick := fun _ d => if d.ref.key = 1 then both else one
private def queue : List Item := [⟨⟨main,want 1,both⟩,⟨2,0,0,0⟩⟩,⟨⟨main,want 2,one⟩,⟨1,0,0,0⟩⟩]

private theorem members {o : Object} (z : Lazy again.units o) : o = one ∨ o = both := by
  obtain ⟨u,mu,b,mb,kind,row⟩ := z
  simp only [again,List.mem_cons,List.not_mem_nil,or_false] at mu
  rcases mu with rfl | rfl | rfl <;> cases List.mem_singleton.mp mb
  · cases kind
  · exact .inl (List.mem_singleton.mp row)
  · exact .inr (List.mem_singleton.mp row)

private theorem lazy_one : Lazy again.units one := ⟨_,.tail _ (.head _),_,.head _,rfl,.head _⟩
private theorem lazy_both : Lazy again.units both := ⟨_,.tail _ (.tail _ (.head _)),_,.head _,rfl,.head _⟩

private theorem asks : ∀ p ∈ [main,one,both], ∀ d ∈ demands .gnu [p], p = main ∧ (d = want 1 ∨ d = want 2) := by decide

private theorem offers (k : Nat) (o : Object) : Offers .gnu (want k) o ↔ ∃ x ∈ o.defs, x.key = k :=
  ⟨fun h => let ⟨x,row,hit,_⟩ := h.answers; ⟨x,row,hit⟩,fun ⟨x,row,hit⟩ => ⟨.inl (by decide),x,row,⟨hit,.inl rfl⟩,.inl rfl⟩⟩

private theorem gives : ¬(∃ x ∈ one.defs, x.key = 1) ∧ (∃ x ∈ one.defs, x.key = 2) ∧ (∃ x ∈ both.defs, x.key = 1) ∧ ∃ x ∈ both.defs, x.key = 2 := by decide

theorem again_right : again.Right [one,both] where
  distinct := by decide
  named := fun o => by simp [again]
  placed := fun k u j b r o hu hb hr => by
    match k,hu with
    | 0,hu | 1,hu | 2,hu =>
      cases hu
      match j,hb with
      | 0,hb =>
        cases hb
        match r,hr with
        | 0,hr => cases hr; rfl
        | r+1,hr => simp at hr
      | j+1,hb => simp at hb
    | k+3,hu => simp [again] at hu
  plain := fun p mp d ask => by rcases (asks p mp d ask).2 with rfl | rfl <;> rfl
  lone := fun u mu b mb kind p mp d ask y my _ o ho _ => by
    simp only [again,List.mem_cons,List.not_mem_nil,or_false] at mu
    rcases mu with rfl | rfl | rfl <;> cases List.mem_singleton.mp mb <;>
      rw [List.mem_singleton.mp my,List.mem_singleton.mp ho]
  early := fun p mp d ask _ served => by
    obtain ⟨g,mg,x,row,_⟩ := served
    cases List.mem_singleton.mp mg
    cases row
  sooner := fun p mp d ask _ _ y z offer => by
    obtain ⟨rfl,which⟩ := asks p mp d ask
    have near : Sooner (some (again.place main)) (again.place one) (again.place both) := by simp [Sooner,Place.group,Place.Lt,again,main,one,both,file]
    rcases which with rfl | rfl
    · refine ⟨lazy_both,(offers 1 both).mpr gives.2.2.1,?_⟩
      rcases members z with rfl | rfl
      · exact (gives.1 ((offers 1 one).mp offer)).elim
      · exact .inl rfl
    · refine ⟨lazy_one,(offers 2 one).mpr gives.2.1,?_⟩
      rcases members z with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr ⟨by simp [again],near⟩)
  single := fun p mp d ask _ _ lone y z offer => by
    obtain ⟨rfl,rfl | rfl⟩ := asks p mp d ask
    · rcases members z with rfl | rfl
      · exact (gives.1 ((offers 1 one).mp offer)).elim
      · rfl
    · exact (lone rfl).elim

theorem again_seeds : Seeds again queue := by
  have unserved k : ¬Early again (want k) := by
    rintro ⟨o,mo,⟨x,row,_⟩,_⟩
    cases List.mem_singleton.mp mo
    cases row
  have out : main ∉ again.start := by simp [again]
  have d1 : again.seed main (want 1) = ⟨2,0,0,0⟩ := by
    rw [show again.seed main (want 1) = (again.place main).time.next (again.size (again.place both).unit) (again.place both) from ite_eq_right out]; decide
  have d2 : again.seed main (want 2) = ⟨1,0,0,0⟩ := by
    rw [show again.seed main (want 2) = (again.place main).time.next (again.size (again.place one).unit) (again.place one) from ite_eq_right out]; decide
  constructor
  · intro p mp d ask _ _ _ _ _
    obtain ⟨rfl,rfl | rfl⟩ := asks p (by rw [List.mem_singleton.mp mp]; simp) d ask
    · rw [d1]; exact .head _
    · rw [d2]; exact .tail _ (.head _)
  · intro e m
    simp only [queue,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨main,.head _,want 1,by decide,rfl,unserved 1,⟨both,lazy_both,(offers 1 both).mpr gives.2.2.1⟩,.inr (by decide),by rw [d1]; rfl⟩
    · exact ⟨main,.head _,want 2,by decide,rfl,unserved 2,⟨one,lazy_one,(offers 2 one).mpr gives.2.1⟩,.inr (by decide),by rw [d2]; rfl⟩

theorem again_replay : Replay again again.reg queue (again.reg ++ [one,both]) := by
  have named {now k} : ¬Met again now again.reg (want k) := by
    rintro ⟨o,mo,_,x,row,_⟩
    cases List.mem_singleton.mp mo
    cases row
  refine .order (.swap _ _ _) (.load (more := []) ?_ (by decide) named nofun (fun _ _ _ back => ?_) (fun _ _ m ml _ has => ?_) .nil
    (.load (more := []) (by simp) (by decide) named nofun (fun _ _ _ back => ?_) (fun _ many => by cases many) .nil .done))
  · intro f m
    cases List.mem_singleton.mp m
    simp [Due.Lt]
  · simp [Place.Lt,again,one,main,file] at back
  · cases List.mem_singleton.mp ml
    obtain ⟨x,row,_⟩ := has
    cases row
  · simp [Place.Lt,again,both,main,file] at back

/-! Two members of one archive have name 3. The scan has passed the first one
when it loads the member that wants the name, so it loads the other. -/

private def asks_ := file 0 [] [1]
private def before := file 1 [3] []
private def wants := file 2 [1] [3]
private def behind := file 3 [3] []
private def wait (o : Object) (k : Nat) : Demand := ⟨o,⟨k,false⟩,false⟩
private def twice : Table where
  start := []
  reg := [asks_]
  units := [[⟨true,[asks_]⟩],[⟨false,[before,wants,behind]⟩]]
  place := fun o => match o.fileSlot with
    | some 0 => ⟨0,0,0⟩
    | some n => ⟨1,0,n-1⟩
    | none => ⟨0,0,0⟩
  several := (· = 3)
  pick := fun _ d => if d.ref.key = 1 then wants else behind

private theorem rows_ {o : Object} (z : Lazy twice.units o) : o = before ∨ o = wants ∨ o = behind := by
  obtain ⟨u,mu,b,mb,kind,row⟩ := z
  simp only [twice,List.mem_cons,List.not_mem_nil,or_false] at mu
  rcases mu with rfl | rfl <;> cases List.mem_singleton.mp mb
  · cases kind
  · simpa using row

private theorem lazy_ : Lazy twice.units wants ∧ Lazy twice.units behind :=
  ⟨⟨_,.tail _ (.head _),_,.head _,rfl,.tail _ (.head _)⟩,⟨_,.tail _ (.head _),_,.head _,rfl,.tail _ (.tail _ (.head _))⟩⟩

private theorem asked_ : ∀ p ∈ [asks_,wants,behind], ∀ d ∈ demands .gnu [p], (p = asks_ ∧ d = wait asks_ 1) ∨ (p = wants ∧ d = wait wants 3) := by decide

private theorem offers_ (p : Object) (k : Nat) (o : Object) : Offers .gnu (wait p k) o ↔ ∃ x ∈ o.defs, x.key = k :=
  ⟨fun h => let ⟨x,row,hit,_⟩ := h.answers; ⟨x,row,hit⟩,fun ⟨x,row,hit⟩ => ⟨.inl (by decide),x,row,⟨hit,.inl rfl⟩,.inl rfl⟩⟩

private theorem gives_ : ¬(∃ x ∈ before.defs, x.key = 1) ∧ (∃ x ∈ wants.defs, x.key = 1) ∧ ¬(∃ x ∈ behind.defs, x.key = 1) ∧
    ¬(∃ x ∈ wants.defs, x.key = 3) ∧ ∃ x ∈ behind.defs, x.key = 3 := by decide

theorem twice_ordered : twice.Ordered [wants,behind] where
  distinct := by decide
  named := fun o => by simp [twice]
  placed := fun k u j b r o hu hb hr => by
    match k,hu with
    | 0,hu =>
      cases hu
      match j,hb with
      | 0,hb =>
        cases hb
        match r,hr with
        | 0,hr => cases hr; rfl
        | r+1,hr => simp at hr
      | j+1,hb => simp at hb
    | 1,hu =>
      cases hu
      match j,hb with
      | 0,hb =>
        cases hb
        match r,hr with
        | 0,hr | 1,hr | 2,hr => cases hr; rfl
        | r+3,hr => simp at hr
      | j+1,hb => simp at hb
    | k+2,hu => simp [twice] at hu
  sooner := fun p mp d ask _ _ y z offer => by
    rcases asked_ p mp d ask with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨lazy_.1,(offers_ _ 1 wants).mpr gives_.2.1,?_⟩
      rcases rows_ z with rfl | rfl | rfl
      · exact (gives_.1 ((offers_ _ 1 _).mp offer)).elim
      · exact .inl rfl
      · exact (gives_.2.2.1 ((offers_ _ 1 _).mp offer)).elim
    · refine ⟨lazy_.2,(offers_ _ 3 behind).mpr gives_.2.2.2.2,?_⟩
      rcases rows_ z with rfl | rfl | rfl
      · exact .inr (.inr ⟨by simp [twice],show Ahead (some ⟨1,0,1⟩) ⟨1,0,2⟩ ⟨1,0,0⟩ by simp [Ahead,Place.Turn]⟩)
      · exact (gives_.2.2.2.1 ((offers_ _ 3 _).mp offer)).elim
      · exact .inl rfl
  single := fun p mp d ask _ _ _ lone y z offer => by
    rcases asked_ p mp d ask with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases rows_ z with rfl | rfl | rfl
      · exact (gives_.1 ((offers_ _ 1 _).mp offer)).elim
      · rfl
      · exact (gives_.2.2.1 ((offers_ _ 1 _).mp offer)).elim
    · exact (lone rfl).elim

theorem twice_replay : Replay twice twice.reg [⟨⟨asks_,wait asks_ 1,wants⟩,⟨1,0,0,1⟩⟩] (twice.reg ++ [wants,behind]) := by
  have named {now o k} : ¬Met twice now twice.reg (wait o k) := by
    rintro ⟨g,mg,_,x,row,_⟩
    cases List.mem_singleton.mp mg
    cases row
  refine .load (more := [⟨⟨wants,wait wants 3,behind⟩,⟨1,0,0,2⟩⟩]) (by simp) (by decide) named nofun (fun _ _ _ back => ?_) (fun _ many => by cases many) ?_
    (.load (more := []) (by simp) (by decide) named nofun (fun _ named => ?_) (fun _ _ m ml _ has => ?_) .nil .done)
  · simp [Place.Lt,twice,wants,asks_,file] at back
  · exact .cons (ws := [_]) (.queued (by rintro ⟨o,mo,here,x,row,hit,_⟩; clear here; revert hit; revert x; revert o; decide)
      (by rintro ⟨g,mg,⟨x,row,_⟩,_⟩; cases List.mem_singleton.mp mg; cases row)
      ⟨behind,lazy_.2,(offers_ _ 3 behind).mpr gives_.2.2.2.2⟩ (by decide)) .nil
  · exact absurd (List.mem_singleton.mp named) (by decide)
  · have ml : m ∈ [asks_,wants] := ml
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ml
    rcases ml with rfl | rfl
    · obtain ⟨x,row,_⟩ := has
      cases row
    · exact (gives_.2.2.2.1 has).elim

/-! A COMMON symbol loads the strong definition of an archive. -/

private def tentative : Object := {file 0 [] [] with defs := [⟨1,0,8,1,8,1,some [1]⟩]}
private def strong := file 1 [1] []
private def raise : Demand := ⟨tentative,⟨1,false⟩,true⟩
private def common : Table where
  start := []
  reg := [tentative]
  units := [[⟨true,[tentative]⟩],[⟨false,[strong]⟩]]
  place := fun o => ⟨o.fileSlot.getD 0,0,0⟩
  several := fun _ => False
  pick := fun _ _ => strong

private theorem sole {o : Object} (z : Lazy common.units o) : o = strong := by
  obtain ⟨u,mu,b,mb,kind,row⟩ := z
  simp only [common,List.mem_cons,List.not_mem_nil,or_false] at mu
  rcases mu with rfl | rfl <;> cases List.mem_singleton.mp mb
  · cases kind
  · exact List.mem_singleton.mp row

private theorem raised : ∀ p ∈ [tentative,strong], ∀ d ∈ demands .gnu [p], p = tentative ∧ d = raise := by decide

private theorem raises : Offers .gnu raise strong :=
  ⟨.inl (by decide),_,.head _,⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inr (by decide))⟩

theorem common_ordered : common.Ordered [strong] where
  distinct := by decide
  named := fun o => by simp [common]
  placed := fun k u j b r o hu hb hr => by
    match k,hu with
    | 0,hu | 1,hu =>
      cases hu
      match j,hb with
      | 0,hb =>
        cases hb
        match r,hr with
        | 0,hr => cases hr; rfl
        | r+1,hr => simp at hr
      | j+1,hb => simp at hb
    | k+2,hu => simp [common] at hu
  sooner := fun p mp d ask _ _ y z offer => by
    obtain ⟨rfl,rfl⟩ := raised p mp d ask
    exact ⟨⟨_,.tail _ (.head _),_,.head _,rfl,.head _⟩,raises,.inl (sole z)⟩
  single := fun p mp d ask _ _ _ _ y z _ => sole z

theorem common_replay : Replay common common.reg [⟨⟨tentative,raise,strong⟩,⟨1,0,0,0⟩⟩] (common.reg ++ [strong]) := by
  have open_ {now} : ¬Met common now common.reg raise := by
    rintro ⟨g,mg,_,x,row,_,plain | ⟨_,none_⟩⟩
    · cases plain
    · cases List.mem_singleton.mp mg
      cases List.mem_singleton.mp row
      cases none_
  exact .load (more := []) (by simp) (by decide) open_ (fun _ => open_) nofun nofun .nil .done

/-! An archive offers two names, and a library behind it has both. The first file asks for one of them before the library is read, so
the archive gives its member. The last file asks for the other one when the library is there, so nothing more is loaded. -/

private def early_ := file 0 [] [1]
private def offers1 := file 1 [1] []
private def offers2 := file 2 [2] []
private def library := file 3 [1,2] []
private def last_ := file 4 [] [2]
private def need (o : Object) (k : Nat) : Demand := ⟨o,⟨k,false⟩,false⟩
private def between : Table where
  start := []
  reg := [early_,library,last_]
  units := [[⟨true,[early_]⟩],[⟨false,[offers1,offers2]⟩],[⟨true,[library]⟩],[⟨true,[last_]⟩]]
  place := fun o => match o.fileSlot with
    | some 1 => ⟨1,0,0⟩
    | some 2 => ⟨1,0,1⟩
    | some 3 => ⟨2,0,0⟩
    | some 4 => ⟨3,0,0⟩
    | _ => ⟨0,0,0⟩
  several := fun _ => False
  pick := fun _ d => if d.ref.key = 1 then offers1 else offers2

private theorem two {o : Object} (z : Lazy between.units o) : o = offers1 ∨ o = offers2 := by
  obtain ⟨u,mu,b,mb,kind,row⟩ := z
  simp only [between,List.mem_cons,List.not_mem_nil,or_false] at mu
  rcases mu with rfl | rfl | rfl | rfl <;> cases List.mem_singleton.mp mb <;> first | (cases kind; done) | exact by simpa using row

private theorem lazy12 : Lazy between.units offers1 ∧ Lazy between.units offers2 :=
  ⟨⟨_,.tail _ (.head _),_,.head _,rfl,.head _⟩,⟨_,.tail _ (.head _),_,.head _,rfl,.tail _ (.head _)⟩⟩

private theorem needs : ∀ p ∈ [early_,library,last_,offers1], ∀ d ∈ demands .gnu [p], (p = early_ ∧ d = need early_ 1) ∨ (p = last_ ∧ d = need last_ 2) := by decide

private theorem offered (p : Object) (k : Nat) (o : Object) : Offers .gnu (need p k) o ↔ ∃ x ∈ o.defs, x.key = k :=
  ⟨fun h => let ⟨x,row,hit,_⟩ := h.answers; ⟨x,row,hit⟩,fun ⟨x,row,hit⟩ => ⟨.inl (by decide),x,row,⟨hit,.inl rfl⟩,.inl rfl⟩⟩

private theorem has12 : (∃ x ∈ offers1.defs, x.key = 1) ∧ ¬(∃ x ∈ offers1.defs, x.key = 2) ∧ ¬(∃ x ∈ offers2.defs, x.key = 1) ∧ ∃ x ∈ offers2.defs, x.key = 2 := by decide

theorem between_ordered : between.Ordered [offers1] where
  distinct := by decide
  named := fun o => by simp [between]
  placed := fun k u j b r o hu hb hr => by
    match k,hu with
    | 0,hu | 2,hu | 3,hu =>
      cases hu
      match j,hb with
      | 0,hb =>
        cases hb
        match r,hr with
        | 0,hr => cases hr; rfl
        | r+1,hr => simp at hr
      | j+1,hb => simp at hb
    | 1,hu =>
      cases hu
      match j,hb with
      | 0,hb =>
        cases hb
        match r,hr with
        | 0,hr | 1,hr => cases hr; rfl
        | r+2,hr => simp at hr
      | j+1,hb => simp at hb
    | k+4,hu => simp [between] at hu
  sooner := fun p mp d ask _ _ y z offer => by
    rcases needs p (by simpa [between] using mp) d ask with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨lazy12.1,(offered _ 1 _).mpr has12.1,?_⟩
      rcases two z with rfl | rfl
      · exact .inl rfl
      · exact (has12.2.2.1 ((offered _ 1 _).mp offer)).elim
    · refine ⟨lazy12.2,(offered _ 2 _).mpr has12.2.2.2,?_⟩
      rcases two z with rfl | rfl
      · exact (has12.2.1 ((offered _ 2 _).mp offer)).elim
      · exact .inl rfl
  single := fun p mp d ask _ _ _ _ y z offer => by
    rcases needs p (by simpa [between] using mp) d ask with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases two z with rfl | rfl
      · rfl
      · exact (has12.2.2.1 ((offered _ 1 _).mp offer)).elim
    · rcases two z with rfl | rfl
      · exact (has12.2.1 ((offered _ 2 _).mp offer)).elim
      · rfl

/-- The first name is a named file's, but not before the archive that offers it. So the old assumption fails here. -/
theorem between_late : Served between.reg (need early_ 1) ∧ ¬Early between (need early_ 1) := by
  refine ⟨⟨library,by simp [between],_,.head _,rfl,.inl rfl⟩,?_⟩
  rintro ⟨g,mg,⟨x,row,hit,_⟩,which⟩
  have lt := (which.resolve_left (by simp [between])) offers1 lazy12.1 ((offered _ 1 _).mpr has12.1)
  simp only [between,List.mem_cons,List.not_mem_nil,or_false] at mg
  rcases mg with rfl | rfl | rfl
  · cases row
  · simp [Place.Lt,between,library,offers1,file] at lt
  · cases row

private theorem unread {now : Due} (first : now.unit ≤ 2) (visit : now.visit = 0) {k : Nat} {o : Object} : ¬Met between now between.reg (need o k) := by
  rintro ⟨g,mg,here,x,row,_⟩
  have here := here mg
  simp only [between,List.mem_cons,List.not_mem_nil,or_false] at mg
  rcases mg with rfl | rfl | rfl
  · cases row
  · simp only [Here,between,library,file,List.not_mem_nil,false_or] at here; omega
  · cases row

theorem between_seeds : Seeds between [⟨⟨early_,need early_ 1,offers1⟩,⟨1,0,0,0⟩⟩] := by
  have d1 : between.seed early_ (need early_ 1) = ⟨1,0,0,0⟩ := by
    rw [show between.seed early_ (need early_ 1) = (between.place early_).time.next (between.size (between.place offers1).unit) (between.place offers1) from
      ite_eq_right (by simp [between])]; decide
  constructor
  · intro p mp d ask _ _ _ _ up
    rcases needs p (by
      simp only [between,List.mem_cons,List.not_mem_nil,or_false] at mp ⊢
      rcases mp with h | h | h <;> simp [h]) d ask with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [d1]; exact .head _
    · exact absurd up (by decide)
  · intro e m
    cases List.mem_singleton.mp m
    exact ⟨early_,.head _,_,by decide,rfl,between_late.2,⟨offers1,lazy12.1,(offered _ 1 _).mpr has12.1⟩,.inr (by decide),by rw [d1]; rfl⟩

theorem between_replay : Replay between between.reg [⟨⟨early_,need early_ 1,offers1⟩,⟨1,0,0,0⟩⟩] (between.reg ++ [offers1]) := by
  refine .load (more := []) (by simp) (by decide) (unread (by decide) rfl) nofun (fun _ _ _ back => ?_) (fun _ many => by cases many) .nil .done
  simp [Place.Lt,between,early_,offers1,file] at back

#print axioms Replay.exact
#print axioms Table.Right.ordered
#print axioms twice_ordered
#print axioms twice_replay
#print axioms common_ordered
#print axioms between_ordered
#print axioms between_late
#print axioms between_seeds
#print axioms between_replay
#print axioms common_replay
#print axioms again_right
#print axioms again_seeds
#print axioms again_replay
end LinkResolve
