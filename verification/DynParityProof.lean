import DynParityGroup

/-! Source provenance, callback order, binding histories and byte
equations for mixed groups at both word widths and byte orders. -/
namespace Relr.Dynamic.Parity
open Portable Abi Elf Store

variable {cfg : Config} {exe : Source} {libs : List Source}
    {g : Group cfg exe libs} {h : List Runtime.Call}

private theorem inverse {α β : Type} {f : α → Except String β}
    {xs : List α} {ys : List β} {y : β} (ok : xs.mapM f = .ok ys) (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨len,each⟩ := Dir.mapped ok
  have hi : n < xs.length := len ▸ hn
  obtain ⟨z,hz,hf⟩ := each n _ (List.getElem?_eq_getElem hi)
  rw [List.getElem?_eq_getElem hn] at hz
  cases hz
  exact ⟨_,List.mem_iff_getElem.mpr ⟨n,hi,rfl⟩,hf⟩

theorem linked (g : Group cfg exe libs) :
    Discovery g.root.node (g.pool.map Image.node) (g.os.map (·.node.soname)) ∧
    ∀ o ∈ g.os, (∃ src ∈ exe :: libs, parseObject src = .ok o ∧ o.src = src) ∧
      compatible g.root o ∧ (∀ p ∈ g.os, separate o p) ∧
      ∀ req ∈ o.slots.render.requirements, ∃ d ∈ g.os,
        d.node.soname = req.1 ∧ req.2 ∈ d.slots.render.definitions := by
  obtain ⟨names,good⟩ := (Bool.and_eq_true _ _).mp g.good
  refine ⟨(of_decide_eq_true names).symm ▸ discover_sound g.discovery,?_⟩
  intro o ho
  refine ⟨?_,by simpa [List.all_eq_true,provides,List.any_eq_true,and_assoc]
    using List.all_eq_true.mp good o ho⟩
  rw [g.exact] at ho
  obtain ⟨_,_,hmem⟩ := List.mem_bind.mp ho
  rcases List.mem_cons.mp (List.mem_filter.mp hmem).1 with eq | mem
  · subst o
    exact ⟨exe,by simp,g.source,(parsed g.source).1⟩
  · obtain ⟨x,hx,ok⟩ := inverse g.files mem
    exact ⟨x,List.mem_cons_of_mem _ hx,ok,(parsed ok).1⟩

def Lowered (g : Group cfg exe libs) (h : List Runtime.Call) (o : Image) (j : Job) :=
  select cfg g.os g.ts.reduceOption o j.source = .ok j.intent ∧
  lower cfg g.os o j.source h j.intent = .ok j.cell.action ∧
  j.cell.site = o.src.bias+j.source.row.site

private theorem built {o : Image} {r : Request} {j : Job}
    (ok : build cfg g.os g.ts.reduceOption o h r = .ok j) :
    j.source = r ∧ Lowered g h o j := by
  unfold build at ok
  obtain ⟨i,sel,ok⟩ := Dir.bound ok
  obtain ⟨a,low,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨rfl,sel,low,rfl⟩

def Physical (o : Image) (r : Request) :=
  ∃ t, span o.src o.hdr r.plt = .ok t ∧ r.ordinal < t.size / stride o.hdr.arch ∧
    r = decode o r.plt t r.ordinal

private theorem physical {o : Image} {j : Request} {rs : List Request} {p : Bool}
    (ok : requests o p = .ok rs) (mem : j ∈ rs) : Physical o j := by
  unfold requests at ok
  obtain ⟨t,ht,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,ht,List.mem_range.mp hi,rfl⟩

/-- Trace every write back to a reachable image, source file, complete
REL or RELA entry, including its symbol ordinal, and lowering decision. -/
theorem wire_exact (s : Snapshot g h) {j : Job} (mem : j ∈ s.jobs.join) :
    ∃ o ∈ g.os, (∃ src ∈ exe :: libs, parseObject src = .ok o ∧ o.src = src) ∧
      Physical o j.source ∧ Lowered g h o j := by
  obtain ⟨xs,hm,hj⟩ := List.mem_join.mp mem
  obtain ⟨o,ho,hb⟩ := inverse s.source hm
  unfold batch at hb
  obtain ⟨rs,hr,hb⟩ := Dir.bound hb
  obtain ⟨r,mem',hr'⟩ := inverse hb hj
  obtain ⟨eq,low⟩ := built hr'
  refine ⟨o,ho,((linked g).2 o ho).1,?_,low⟩
  rw [eq]
  unfold inputRows at hr
  obtain ⟨_,ordinary,hr⟩ := Dir.bound hr
  obtain ⟨_,plt,hr⟩ := Dir.bound hr
  cases hr
  rcases List.mem_append.mp mem' with h|h
  · exact physical ordinary h
  · exact physical plt h

def Actual (s : Snapshot g h) (j : Job) :=
  read s.mem j.cell.site j.cell.size =
    Runtime.content s.provider [] j.cell

theorem actual (s : Snapshot g h) {j : Job} (hj : j ∈ s.jobs.join) : Actual s j :=
  Runtime.scheduled s.disjoint (List.Perm.refl _) _ _ _ _ (List.mem_map_of_mem Job.cell hj)

/-- Conversely every physical relocation produces the corresponding
job, including both sides of the ordinary/PLT table boundary. -/
theorem effects (s : Snapshot g h) (o : Image) (ho : o ∈ g.os) :
    ∃ rs js, inputRows o = .ok rs ∧ js ∈ s.jobs ∧ rs.length = js.length ∧
      ∀ (i : Nat) r, rs[i]? = some r →
        ∃ j, js[i]? = some j ∧ j.source = r ∧ Lowered g h o j ∧ Actual s j := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ho
  obtain ⟨js,hjs,ok⟩ := (Dir.mapped s.source).2 _ _ hk
  unfold batch at ok
  obtain ⟨rs,raw,ok⟩ := Dir.bound ok
  have mem := List.mem_iff_getElem?.mpr ⟨k,hjs⟩
  obtain ⟨len,each⟩ := Dir.mapped ok
  refine ⟨rs,js,raw,mem,len.symm,?_⟩
  intro i r hi
  obtain ⟨j,hj,build⟩ := each i r hi
  exact ⟨_,hj,(built build).1,(built build).2,actual s
    (List.mem_join.mpr ⟨js,mem,List.mem_iff_getElem?.mpr ⟨i,hj⟩⟩)⟩

theorem frame (s : Snapshot g h) (q : Nat)
    (outside : ∀ j ∈ s.jobs.join, q < j.cell.site ∨ j.cell.site+j.cell.size ≤ q) :
    s.mem q = mapped g.os q := by
  apply Store.frame
  intro w hw
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  simpa only [Runtime.write,Runtime.content_size] using outside j hj

private theorem passed {b : Bool} {e : String} {u : Unit} (test : need b e = .ok u) : b := by
  cases b
  · cases test
  · rfl

private theorem copy_winner {o : Image} {ref x : Runtime.Entry} {r : Request}
    (sel : select cfg g.os g.ts.reduceOption o r = .ok (.copy ref x)) :
    g.os.head?.map (·.node.soname) = some o.node.soname ∧
    entry o r.index = some ref ∧ ref.raw.value = r.row.site ∧
    x ∈ exports g.os.tail ∧
    SelectedWith cfg.weak ((exports g.os.tail).map Runtime.Entry.sym) ref.sym x.sym := by
  unfold select at sel
  split at sel <;> try contradiction
  obtain ⟨_,_,sel⟩ := Dir.bound sel
  split at sel
  · obtain ⟨_,_,sel⟩ := Dir.bound sel
    split at sel
    · cases sel
    split at sel <;> cases sel
  split at sel
  · obtain ⟨_,_,sel⟩ := Dir.bound sel
    split at sel <;> cases sel
  split at sel <;> try contradiction
  rename_i ref' index
  split at sel
  · obtain ⟨_,check,sel⟩ := Dir.bound sel
    obtain ⟨_,got,sel⟩ := Dir.bound sel
    split at sel <;> try contradiction
    obtain ⟨_,_,sel⟩ := Dir.bound sel
    cases sel
    have hc := passed check
    simp only [Bool.and_eq_true,beq_iff_eq] at hc
    exact ⟨hc.1.1.1.1.1,index,hc.1.1.2,(Runtime.chosen got).1,(Runtime.chosen got).2⟩
  · obtain ⟨_,_,sel⟩ := Dir.bound sel
    split at sel
    · split at sel <;> try contradiction
      split at sel <;> try contradiction
      obtain ⟨_,_,sel⟩ := Dir.bound sel
      cases sel
    obtain ⟨_,_,sel⟩ := Dir.bound sel
    dsimp only at sel
    split at sel
    · cases sel
    obtain ⟨_,_,sel⟩ := Dir.bound sel
    split at sel <;> cases sel

theorem copy_exact (s : Snapshot g h) {j : Job} (hj : j ∈ s.jobs.join)
    {ref x : Runtime.Entry} (op : j.intent = .copy ref x) :
    (∃ o ∈ g.os, g.os.head?.map (·.node.soname) = some o.node.soname ∧
      entry o j.source.index = some ref ∧ ref.raw.value = j.source.row.site) ∧
    x ∈ exports g.os.tail ∧
    SelectedWith cfg.weak ((exports g.os.tail).map Runtime.Entry.sym) ref.sym x.sym ∧
    read s.mem j.cell.site (min ref.size x.size) =
      read s.provider x.sym.addr (min ref.size x.size) := by
  obtain ⟨o,ho,_,_,sel,low,_⟩ := wire_exact s hj
  rw [op] at sel low
  obtain ⟨main,idx,offset,win⟩ := copy_winner sel
  have act := (Except.ok.inj low).symm
  exact ⟨⟨o,ho,main,idx,offset⟩,win.1,win.2,by
    simpa only [Actual,Runtime.content,Runtime.Cell.size,act] using actual s hj⟩


theorem frozen (a : Snapshot g h) {h' : List Runtime.Call} (b : Snapshot g h') :
    a.provider = b.provider := by
  unfold Snapshot.provider
  rw [Except.ok.inj (a.atLoad.symm.trans b.atLoad)]

theorem tls_exact (s : Snapshot g []) (ok : Runtime.valid (installed s))
    {n : NameBytes} {m : Module} (mem : (n,m) ∈ g.ts.reduceOption) :
    read (tlsMemory s) m.place.base (template s.mem m).length =
      read s.mem m.image m.fileSize ++ List.replicate (m.size-m.fileSize) 0 := by
  exact Runtime.effect ok s.mem [] ⟨m.place.base,.data (template s.mem m)⟩
    (List.mem_map.mpr ⟨(n,m),mem,rfl⟩)

private theorem actual_word (s : Snapshot g h) {j : Job} (hj : j ∈ s.jobs.join)
    {t : Target} {v : Nat} (op : j.cell.action = .data (encode t v)) :
    word t s.mem j.cell.site = v % limit t := by
  have bytes := actual s hj
  simp only [Actual,Runtime.Cell.size,op,encoded_width,Runtime.content] at bytes
  rw [Abi.word,bytes,decoded_word]

theorem tpoff_exact (s : Snapshot g h) {j : Job} (hj : j ∈ s.jobs.join)
    {c : Codes} {m : Module} {v : Nat} (op : j.intent = .tls c m v)
    (raw : j.source.row.raw = c.tpoff)
    (no : c.tpoff ≠ c.moduleId ∧ c.tpoff ≠ c.dtpoff) :
    ∃ o ∈ g.os, v < m.size ∧ ∀ (_ : cfg.tp < limit o.hdr.arch)
      (_ : m.place.base + v < limit o.hdr.arch),
      (cfg.tp + word o.hdr.arch s.mem j.cell.site) % limit o.hdr.arch = m.place.base + v := by
  obtain ⟨o,ho,_,_,_,low,_⟩ := wire_exact s hj
  rw [op,lower] at low
  obtain ⟨b,hb,low⟩ := Dir.bound low
  simp only [tlsValues,raw,beq_iff_eq,no.1,no.2,if_false,if_true] at hb
  obtain ⟨_,valid,hb⟩ := Dir.bound hb
  cases hb
  refine ⟨o,ho,of_decide_eq_true (passed valid),?_⟩
  intro lo hi
  rw [actual_word s hj (Except.ok.inj low).symm,Nat.add_mod_mod]
  exact displacement _ _ _ lo hi

theorem demand_exact (cfg : Config) (o : Image) (pre post : List Runtime.Call)
    (e : Runtime.Call) (no : Runtime.first e.site pre = none) :
    demand cfg o (pre ++ e :: post) e.site =
      if eager cfg o then some cfg.answer
      else if cfg.policy == .noCache then none
      else some e.answer := by
  unfold Runtime.first at no
  simp [demand,Runtime.first,List.find?_append,no]

theorem jump_bound (s : Snapshot g h) {j : Job} (hj : j ∈ s.jobs.join)
    {o : Image} (decision : Lowered g h o j) (regular : o.hdr.arch.wordJump)
    {p : Ifunc.Plan} (op : j.intent = .call (some p))
    {answer : Ifunc.Returns} (bound : demand cfg o h j.cell.site = some answer) :
    word o.hdr.arch s.mem j.cell.site = p.value answer j.cell.site % limit o.hdr.arch := by
  obtain ⟨_,low,site⟩ := decision
  rw [op,lower] at low
  unfold jump at low
  rw [site] at bound
  simp only [bound,regular,Bool.not_true,Bool.false_eq_true,if_false] at low
  obtain ⟨_,dest,low⟩ := Dir.bound low
  cases dest
  obtain ⟨_,_,low⟩ := Dir.bound low
  obtain ⟨_,_,low⟩ := Dir.bound low
  simpa only [Nat.mod_mod,site] using actual_word s hj (Except.ok.inj low).symm

theorem array_exact {o : Image} {m : File} {key size p n : Nat} {xs : List Nat}
    (a : o.hdr.dir.ts.lookup key = some p) (b : o.hdr.dir.ts.lookup size = some n)
    (ok : array o m key size = .ok xs) :
    xs.length = n / o.hdr.arch.width ∧ ∀ i < xs.length,
      xs[i]? = some (word o.hdr.arch m (o.src.bias+p+i*o.hdr.arch.width)) := by
  simp only [array,a,b] at ok
  split at ok <;> try contradiction
  cases ok
  simp
  intro i hi
  exact ⟨i,by rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem_range],rfl⟩

theorem schedule_exact (s : Snapshot g h) {os : List Lifecycle.Item}
    (ok : schedule s = .ok os) :
    Lifetime.PrecedesOrCycle (g.os.map Image.node) [] os ∧
    (∀ i ∈ os, ∃ o ∈ g.os, hooks o s.mem = .ok i) ∧
    (∀ i ∈ os, ∀ a ∈ Lifecycle.events i, callable s a) ∧
    ∃ items, g.os.mapM (fun o => hooks o s.mem) = .ok items ∧ os.Perm items.reverse := by
  unfold schedule at ok
  obtain ⟨items,got,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,checked,ok⟩ := Dir.bound ok
  split at ok <;> try contradiction
  rename_i xs arrange
  cases ok
  obtain ⟨perm,order⟩ := Lifetime.arrange_exact arrange
  have source : ∀ i ∈ os, i ∈ items :=
    fun _ h => List.mem_reverse.mp (perm.mem_iff.mp h)
  refine ⟨order,fun i hi => inverse got (source i hi),?_,items,got,perm⟩
  intro i hi
  exact List.all_eq_true.mp (List.all_eq_true.mp (passed checked) i (source i hi))


private theorem mapped_pair {α β : Type} {f : α → Except String β}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (ok : xs.mapM f = .ok ys) (pair : (x,y) ∈ xs.zip ys) : f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp at pair
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,ab,ok⟩ := Dir.bound ok
    obtain ⟨bs,mapped,ok⟩ := Dir.bound ok
    cases ok
    rcases List.mem_cons.mp pair with h|h
    · cases h
      exact ab
    · exact ih mapped h

theorem invoke_exact {s : Snapshot g h} {e : Runtime.Call} {v : Nat}
    {next : Snapshot g (h ++ [e])} (ok : invoke s e = .ok (v,next)) :
    ∃ o ∈ g.os, ∃ j ∈ s.jobs.join, ∃ p, Lowered g h o j ∧ j.intent = .call (some p) ∧
      j.cell.site = e.site ∧ dispatch cfg o h e p = v := by
  unfold invoke at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i dest matchDest
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  have mem := List.mem_bind.mp (matchDest.symm ▸ List.mem_singleton_self v)
  obtain ⟨⟨o,js⟩,pair,found⟩ := mem
  obtain ⟨j,hj,hit⟩ := List.mem_filterMap.mp found
  split at hit <;> try contradiction
  rename_i p intent
  split at hit <;> try contradiction
  cases hit
  obtain ⟨ho,hjs⟩ := List.of_mem_zip pair
  have hb := mapped_pair s.source pair
  unfold batch at hb
  obtain ⟨_,_,hb⟩ := Dir.bound hb
  obtain ⟨_,_,b⟩ := inverse hb hj
  exact ⟨o,ho,j,List.mem_join.mpr ⟨js,hjs,hj⟩,p,(built b).2,intent,eq_of_beq (by assumption),rfl⟩

theorem repeated (cfg : Config) (o : Image) (pre post : List Runtime.Call)
    (e other : Runtime.Call) (p : Ifunc.Plan)
    (no : Runtime.first e.site pre = none) (same : other.site = e.site) :
    dispatch cfg o (pre ++ e :: post) other p =
      p.value (if eager cfg o then cfg.answer else if cfg.policy == .noCache
        then other.answer else e.answer) e.site % limit o.hdr.arch := by
  rw [dispatch,same,demand_exact _ _ _ _ _ no]
  by_cases h : eager cfg o <;> by_cases k : cfg.policy == .noCache <;> simp [h,k]

variable {h' : List Runtime.Call}

/-- An arbitrarily long trace on other sites cannot change a job, even
a relocated provider's COPY payload, descriptor or executable PLT stub. -/
theorem stable (s : Snapshot g h) (t : Snapshot g h') {j : Job}
    (hj : j ∈ s.jobs.join)
    (same : ∀ o ∈ g.os, demand cfg o h j.cell.site = demand cfg o h' j.cell.site) :
    j ∈ t.jobs.join ∧
    read s.mem j.cell.site j.cell.size = read t.mem j.cell.site j.cell.size := by
  obtain ⟨xs,hx,hj'⟩ := List.mem_join.mp hj
  obtain ⟨o,ho,hb⟩ := inverse s.source hx
  unfold batch at hb
  obtain ⟨rs,hr,hb⟩ := Dir.bound hb
  obtain ⟨r,mem,raw⟩ := inverse hb hj'
  have equal : build cfg g.os g.ts.reduceOption o h' r = .ok j := by
    obtain ⟨eq,_,_,site⟩ := built (g := g) raw
    have d := same o ho
    rw [site,eq] at d
    have step : ∀ i, lower cfg g.os o r h' i = lower cfg g.os o r h i := by
      intro i
      cases i <;> try rfl
      simp only [lower,jump,d]
    simpa only [build,step] using raw
  have post : j ∈ t.jobs.join := by
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ho
    obtain ⟨ys,hy,batch'⟩ := (Dir.mapped t.source).2 _ _ hk
    unfold batch at batch'
    obtain ⟨rs',hr',jobs⟩ := Dir.bound batch'
    cases Except.ok.inj (hr.symm.trans hr')
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨j',hj',eq⟩ := (Dir.mapped jobs).2 _ _ hi
    cases Except.ok.inj (equal.symm.trans eq)
    exact List.mem_join.mpr ⟨ys,List.mem_iff_getElem?.mpr ⟨k,hy⟩,List.mem_iff_getElem?.mpr ⟨i,hj'⟩⟩
  refine ⟨post,?_⟩
  have a := actual s hj
  have b := actual t post
  unfold Actual at a b
  rw [a,b,frozen s t]

private theorem equal_at {f k : File} {p n q : Nat} (eq : read f p n = read k p n)
    (lo : p ≤ q) (hi : q < p+n) : f q = k q := by
  let i := q-p
  have a : i < (read f p n).length := by rw [read_length]; omega
  have b : i < (read k p n).length := by rw [read_length]; omega
  have hit : (read f p n)[i]'a = (read k p n)[i]'b := by simp [eq]
  rw [read_at,read_at,show p+i=q by omega] at hit
  exact hit

def Away (s : Snapshot g h) (e : Runtime.Call) (q : Nat) : Prop :=
  ∀ j ∈ s.jobs.join, j.cell.site = e.site → q < e.site ∨ e.site+j.cell.size ≤ q

theorem demand_other (cfg : Config) (o : Image) (h : List Runtime.Call) (e : Runtime.Call)
    {p : Nat} (ne : p ≠ e.site) : demand cfg o h p = demand cfg o (h ++ [e]) p := by
  simp [demand,Runtime.first,List.find?_append,Ne.symm ne]

/-- Byte-level frame across a demand. The footprints are allowed to
have different lengths, in particular for special PLT entries. -/
theorem call_frame (s : Snapshot g h) {e : Runtime.Call} (t : Snapshot g (h ++ [e]))
    {q : Nat} (before : Away s e q) (after : Away t e q) : s.mem q = t.mem q := by
  by_cases a : ∀ j ∈ s.jobs.join, q < j.cell.site ∨ j.cell.site+j.cell.size ≤ q
  · by_cases b : ∀ j ∈ t.jobs.join, q < j.cell.site ∨ j.cell.site+j.cell.size ≤ q
    · rw [frame s q a,frame t q b]
    · simp only [Classical.not_forall,Classical.not_imp,not_or] at b
      obtain ⟨j,hj,lo,hi⟩ := b
      have ne : j.cell.site ≠ e.site := by
        intro eq
        have := after j hj eq
        omega
      have mem := (stable t s hj (fun o _ => (demand_other cfg o h e ne).symm)).1
      have := a j mem
      omega
  · simp only [Classical.not_forall,Classical.not_imp,not_or] at a
    obtain ⟨j,hj,lo,hi⟩ := a
    have ne : j.cell.site ≠ e.site := by
      intro eq
      have := before j hj eq
      omega
    exact equal_at (stable s t hj (fun o _ => demand_other cfg o h e ne)).2 (by omega) (by omega)

theorem gd_pair (s : Snapshot g h) {i d : Job} (hi : i ∈ s.jobs.join) (hd : d ∈ s.jobs.join)
    {o : Image} (di : Lowered g h o i) (dd : Lowered g h o d)
    {c : Codes} {m : Module} {x y : Nat} (a : i.intent = .tls c m x)
    (b : d.intent = .tls c m y) (u : i.source.row.raw = c.moduleId)
    (v : d.source.row.raw = c.dtpoff) (ne : c.dtpoff ≠ c.moduleId)
    (bias : c.dtvBias < limit o.hdr.arch) (fit : y < limit o.hdr.arch) :
    word o.hdr.arch s.mem i.cell.site = m.place.id % limit o.hdr.arch ∧
    (c.dtvBias + word o.hdr.arch s.mem d.cell.site) % limit o.hdr.arch = y := by
  have left := di.2.1
  have right := dd.2.1
  rw [a,lower] at left
  rw [b,lower] at right
  obtain ⟨_,iv,left⟩ := Dir.bound left
  obtain ⟨_,dv,right⟩ := Dir.bound right
  simp only [u,tlsValues,beq_iff_eq,if_true] at iv
  simp only [v,tlsValues,beq_iff_eq,ne,if_false,if_true] at dv
  obtain ⟨_,_,dv⟩ := Dir.bound dv
  cases iv
  cases dv
  refine ⟨actual_word s hi (Except.ok.inj left).symm,?_⟩
  rw [actual_word s hd (Except.ok.inj right).symm,Nat.add_mod_mod]
  exact displacement _ _ _ bias fit

theorem tls_descriptor (s : Snapshot g h) {j : Job} (hj : j ∈ s.jobs.join)
    {o : Image} (decision : Lowered g h o j)
    {c : Codes} {m : Module} {v : Nat} (a : j.intent = .tls c m v)
    (raw : j.source.row.raw = c.descriptor)
    (ne : c.descriptor ≠ c.moduleId ∧ c.descriptor ≠ c.dtpoff ∧ c.descriptor ≠ c.tpoff) :
    read s.mem j.cell.site (o.hdr.arch.width+o.hdr.arch.width) =
      descriptorBytes o.hdr.arch c cfg.descriptor (tprel o.hdr.arch cfg.tp (m.place.base+v)) := by
  have low := decision.2.1
  rw [a,lower] at low
  obtain ⟨_,val,low⟩ := Dir.bound low
  simp only [raw,tlsValues,beq_iff_eq,ne.1,ne.2.1,ne.2.2,if_false] at val
  obtain ⟨_,_,val⟩ := Dir.bound val
  obtain ⟨_,_,val⟩ := Dir.bound val
  cases val
  have bytes := actual s hj
  simp only [Actual,Runtime.Cell.size,(Except.ok.inj low).symm,Runtime.content] at bytes
  unfold descriptorBytes at bytes ⊢
  split <;> rename_i h <;> simpa [h] using bytes

/-- A single admission covers all reachable records, TLS modules,
constructor targets and repeated reference-counted activation histories. -/
theorem prepared (p : Ready cfg exe libs) {ops : List Lifecycle.Change}
    {n final : Nat} {calls : List Nat} (ok : Lifecycle.run p.events ops n = some (final,calls)) :
    (∀ j ∈ p.initial.jobs.join, Actual p.initial j ∧
      ∃ o ∈ p.graph.os, Physical o j.source ∧ Lowered p.graph [] o j) ∧
    (∀ pair ∈ p.graph.ts.reduceOption,
      read (tlsMemory p.initial) pair.2.place.base (template p.initial.mem pair.2).length =
        template p.initial.mem pair.2) ∧
    Lifetime.PrecedesOrCycle (p.graph.os.map Image.node) [] p.events.items ∧
    (∀ i ∈ p.events.items, ∀ a ∈ Lifecycle.events i, callable p.initial a) ∧
    n + ops.count .acquire = final + ops.count .release ∧
    ∃ k, Lifecycle.active p.events n ++ calls =
      Lifecycle.periods p.events k ++ Lifecycle.active p.events final := by
  obtain ⟨order,_,allowed,_⟩ := schedule_exact p.initial p.planned
  refine ⟨?_,fun _ mem => tls_exact p.initial p.safe mem,order,allowed,Lifecycle.history_exact ok⟩
  intro j hj
  obtain ⟨o,ho,_,physical,low⟩ := wire_exact p.initial hj
  exact ⟨actual p.initial hj,o,ho,physical,low⟩


theorem suffix (s : Snapshot g h) {j : Job} (hj : j ∈ s.jobs.join)
    {ref x : Runtime.Entry} (op : j.intent = .copy ref x)
    {i : Nat} (lo : x.size ≤ i) (hi : i < ref.size) :
    s.mem (j.cell.site+i) = mapped g.os (j.cell.site+i) := by
  obtain ⟨_,_,_,_,_,low,_⟩ := wire_exact s hj
  rw [op] at low
  have act := (Except.ok.inj low).symm
  have cp : j.cell ∈ cells s.jobs := List.mem_map_of_mem _ hj
  apply frame
  intro k hk
  have other : k.cell ∈ cells s.jobs := List.mem_map_of_mem _ hk
  have nd := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp s.disjoint).1
  have sep := List.all_eq_true.mp (List.all_eq_true.mp s.reserves _ cp) _ other
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at sep
  rcases sep with (same|before)|after
  · rw [← Runtime.uniqueCell nd cp other same,Runtime.Cell.size,act]
    simp
    omega
  · simp only [Runtime.reservation,act] at before
    omega
  · have bound : k.cell.size ≤ Runtime.reservation k.cell := by
      unfold Runtime.Cell.size Runtime.reservation
      cases eq : k.cell.action <;> simp [Runtime.Cell.size,eq] <;> omega
    omega

theorem call_selection {o : Image} {j : Job} (decision : Lowered g h o j)
    {p : Option Ifunc.Plan} (op : j.intent = .call p) :
    j.source.row.raw = o.hdr.arch.jump ∧ ∃ ref winner,
      entry o j.source.index = some ref ∧ lookup cfg g.os ref = .ok winner ∧
      p = (winner.map plan).or (if ref.sym.weak then some ⟨.direct 0,0⟩ else none) := by
  have sel := decision.1
  rw [op] at sel
  unfold select at sel
  split at sel <;> try contradiction
  obtain ⟨_,_,sel⟩ := Dir.bound sel
  split at sel
  · obtain ⟨_,_,sel⟩ := Dir.bound sel
    split at sel
    · cases sel
    split at sel <;> cases sel
  split at sel
  · obtain ⟨_,_,sel⟩ := Dir.bound sel
    split at sel <;> cases sel
  split at sel <;> try contradiction
  rename_i ref index
  split at sel
  · obtain ⟨_,_,sel⟩ := Dir.bound sel
    obtain ⟨_,_,sel⟩ := Dir.bound sel
    split at sel <;> try contradiction
    obtain ⟨_,_,sel⟩ := Dir.bound sel
    cases sel
  obtain ⟨winner,got,sel⟩ := Dir.bound sel
  split at sel
  · split at sel <;> try contradiction
    split at sel <;> try contradiction
    obtain ⟨_,_,sel⟩ := Dir.bound sel
    cases sel
  obtain ⟨_,_,sel⟩ := Dir.bound sel
  dsimp only at sel
  split at sel
  · cases sel
    exact ⟨eq_of_beq (by assumption),ref,winner,index,got,rfl⟩
  obtain ⟨_,_,sel⟩ := Dir.bound sel
  split at sel <;> cases sel

theorem route {ref x : Runtime.Entry} {os : List Image}
    (ok : lookup cfg os ref = .ok (some x)) (ans : Ifunc.Returns) (site : Nat) :
    (ref = x ∨ (x ∈ exports os ∧
      SelectedWith cfg.weak ((exports os).map Runtime.Entry.sym) ref.sym x.sym)) ∧
    (plan x).value ans site =
      if x.raw.info % 16 = 10 then ans site x.sym.addr else x.sym.addr := by
  constructor
  · unfold lookup at ok
    split at ok
    · obtain ⟨_,_,ok⟩ := Dir.bound ok
      cases ok
      exact .inl rfl
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    exact .inr (Runtime.chosen ok)
  · by_cases h : x.raw.info % 16 = 10 <;> simp [plan,Ifunc.Plan.value,h]

end Relr.Dynamic.Parity
