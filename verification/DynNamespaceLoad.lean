import DynNamespace

/-! Admission, promotion and rollback. Every newly mapped object comes
from the group's discovery order. All other images are left intact. -/
namespace Relr.Dynamic.Namespace

variable {c : Catalog} {st next : State c} {f : Frame c} {g : Group c}
    {key : NameBytes} {flags : Flags} {now boot : Bool} {added : List (Frame c)}

def New (st : State c) (g : Group c) (now : Bool) (f : Frame c) :=
  f.generation = st.serial+1 ∧ f.initial = searchOrder st.globals (st.opening g) ∧
  f.now = now ∧ f.locals = st.opening g ∧ f.calls = [] ∧
  f.unique = st.register g now ∧ f.image = launch (c.config.policy now) f.symbols f.obj ∧
  f.origin = g

theorem prepared (ok : st.prepare g now key = .ok f) : f.key = key ∧ New st g now f := by
  unfold State.prepare at ok
  obtain ⟨⟨home,named⟩,_,ok⟩ := Dir.bound ok
  unfold Frame.start at ok
  dsimp only at ok
  split at ok
  · split at ok <;> try contradiction
    cases ok
    exact ⟨named,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> contradiction

theorem mapped {keys : Names}
    (ok : keys.mapM (st.prepare g now) = .ok added) :
    added.map Frame.key = keys ∧ ∀ x ∈ added, New st g now x := by
  induction keys generalizing added with
  | nil => cases ok; simp
  | cons k keys ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x,hx,ok⟩ := Dir.bound ok
    obtain ⟨xs,hxs,ok⟩ := Dir.bound ok
    cases ok
    obtain ⟨eq,good⟩ := ih hxs
    obtain ⟨named,fresh⟩ := prepared hx
    exact ⟨by simp [eq,named],by simpa using And.intro fresh good⟩

theorem promoted (old more : Names) :
    old <+: promote old more ∧ ∀ k, k ∈ promote old more ↔ k ∈ old ∨ k ∈ more := by
  refine ⟨List.prefix_append _ _,fun k => ?_⟩
  by_cases hit : k ∈ old <;> simp [promote,hit]

theorem reused (st : State c) (g : Group c) :
    (st.reused g).map Frame.key = st.keys ∧
    (∀ x ∈ st.frames, x ∈ st.reused g ∨ x.attach g ∈ st.reused g) ∧
    ∀ y ∈ st.reused g, ∃ x ∈ st.frames, y = x ∨ y = x.attach g := by
  unfold State.reused
  split
  · exact ⟨rfl,fun _ h => .inl h,fun _ h => ⟨_,h,.inl rfl⟩⟩
  · refine ⟨?_,fun _ h => .inr (List.mem_map_of_mem h),?_⟩
    · rw [List.map_map]
      exact List.map_congr_left fun x _ => (x.attached g).2.2.1
    · intro y h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact ⟨x,hx,.inr rfl⟩

structure Added (st : State c) (g : Group c) (fs : List (Frame c)) (flags : Flags)
    (boot : Bool) (next : State c) : Prop where
  result : next = st.add g flags boot fs
  order : fs.map Frame.key = st.fresh g
  born : ∀ x ∈ fs, New st g flags.now x
  noLoad : flags.noLoad → g.key ∈ st.keys
  admitted : st.admits g boot
  openable : st.openable g boot

theorem loaded (ok : st.load key flags boot = .ok next) :
    ∃ g : Group c, g.key = key ∧ ∃ fs, Added st g fs flags boot next := by
  unfold State.load at ok
  split at ok <;> try contradiction
  rename_i yes
  obtain ⟨⟨g,named⟩,_,ok⟩ := Dir.bound ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i allowed
  split at ok <;> try contradiction
  rename_i loadable
  obtain ⟨fs,read,ok⟩ := Dir.bound ok
  cases ok
  obtain ⟨eq,all⟩ := mapped read
  exact ⟨g,named,fs,rfl,eq,all,by simpa [named] using yes,by simpa using allowed,
    by simpa using loadable⟩

theorem Added.executable (h : Added st g added flags boot next)
    {o : Dso} (present : o ∈ c.files) (fresh : o.node.soname ∉ st.keys)
    (linked : Reach g.root.node (c.others g.root) o.node.soname) (pie : o.dir.pie) :
    boot = true ∧ o = g.root := by
  have mem : o ∈ c.objects (st.fresh g) :=
    c.inScope.mpr ⟨present,by simp [State.fresh,g.exact.exact,linked,fresh]⟩
  have valid := List.all_eq_true.mp h.admitted o mem
  simp [pie] at valid
  exact ⟨valid.1,Catalog.uniqueObject present g.present valid.2⟩

theorem Added.noOpen (h : Added st g added flags boot next)
    {o : Dso} (present : o ∈ c.files) (linked : Reach g.root.node (c.others g.root) o.node.soname)
    (protectedFile : o.dir.noOpen) : boot = true ∨ o.node.soname ∈ st.keys := by
  by_cases fresh : o.node.soname ∈ st.keys
  · exact .inr fresh
  have mem : o ∈ c.objects (st.fresh g) :=
    c.inScope.mpr ⟨present,by simp [State.fresh,g.exact.exact,linked,fresh]⟩
  rcases Bool.or_eq_true_iff.mp h.openable with started|others
  · exact .inl started
  have valid := List.all_eq_true.mp others o mem
  simp [protectedFile] at valid

theorem Added.keys (h : Added st g added flags boot next) :
    next.keys = promote st.keys g.order := by
  rw [h.result]
  simp only [State.keys,State.add,List.map_append,h.order,(reused st g).1]
  rfl

theorem Added.globalOrder (h : Added st g added flags boot next) :
    next.globals = (if flags.publish then promote st.globals (st.exposed g).search else st.globals) ∧
    st.globals <+: next.globals ∧
    ∀ k, k ∈ next.globals ↔ k ∈ st.globals ∨ flags.publish ∧
      (st.exposed g).Visible k := by
  rw [h.result]
  have more := promoted st.globals (st.exposed g).search
  cases b : flags.publish
  · simp [State.add,b]
  · simp [State.add,b,more.1,more.2,Group.visible]

/-- A first global load publishes the full dependency closure. -/
theorem Added.firstGlobal (h : Added st g added flags boot next)
    (publish : flags.publish) (fresh : st.get g.key = none) :
    next.globals = promote st.globals g.order ∧
    ∀ k, k ∈ next.globals ↔ k ∈ st.globals ∨ Reach g.root.node (c.others g.root) k := by
  have order : next.globals = promote st.globals g.order := by
    rw [h.globalOrder.1,ite_eq_left publish,State.exposed,fresh]
    rfl
  refine ⟨order,fun k => ?_⟩
  rw [order,(promoted _ _).2,g.exact.exact]

/-- Promoting an already resident group uses exactly the list a
direct handle will search, even after a close replaced the list. -/
theorem Added.promotion (h : Added st g added flags boot next)
    (publish : flags.publish) (hit : st.get g.key = some f) :
    next.globals = promote st.globals f.own.search := by
  have eq : f.key = g.key := by simpa using List.find?_some hit
  have root := Catalog.uniqueObject f.home.present g.present eq
  have ord : f.home.order = g.order := by
    have disc := f.home.discovered
    rw [root,g.discovered] at disc
    exact (Except.ok.inj disc).symm
  rw [h.globalOrder.1,ite_eq_left publish,State.exposed,hit]
  simp [Frame.own,Group.search,Group.key,root,ord]

theorem Added.reference (h : Added st g added flags boot next) :
    next.handles = (if boot then st.handles else g.key::st.handles) ∧
    ∀ k, k ∈ next.permanent ↔ k ∈ st.permanent ∨
      ((boot ∨ flags.noDelete) ∧ k = g.key) ∨
      (∃ y ∈ added, y.obj.dir.noDelete ∧ y.key = k) ∨ k ∈ next.unique.map Symbol.owner := by
  rw [h.result]
  refine ⟨rfl,fun k => ?_⟩
  simp only [State.add]
  rw [(promoted _ _).2]
  cases boot <;> cases flags.noDelete <;>
    simp [(promoted st.permanent [g.key]).2,fileRoots,or_assoc,and_assoc]

theorem Added.noDelete (h : Added st g added flags boot next)
    (mapped : f ∈ added) (sticky : f.obj.dir.noDelete) : f.key ∈ next.permanent :=
  (h.reference.2 f.key).mpr (.inr (.inr (.inl ⟨f,mapped,sticky,rfl⟩)))

theorem Added.unique (h : Added st g added flags boot next) (name : NameBytes) :
    Unique.find next.unique name = (Unique.find st.unique name).or
      (Unique.find (st.newTargets g flags.now) name) := by
  rw [h.result]
  exact Unique.extend_find _ _ _

theorem Added.pinned (h : Added st g added flags boot next) {name : NameBytes} {s : Symbol}
    (hit : Unique.find next.unique name = some s) : s.owner ∈ next.permanent :=
  (h.reference.2 _).mpr (.inr (.inr (.inr (List.mem_map_of_mem (List.mem_of_find?_eq_some hit)))))

theorem Added.noRebind (h : Added st g added flags boot next)
    (resident : f ∈ st.frames) :
    ∃ y ∈ next.frames, y.key = f.key ∧ y.generation = f.generation ∧
      y.image = f.image ∧ y.calls = f.calls := by
  rw [h.result]
  rcases (reused st g).2.1 f resident with here|there
  · exact ⟨f,List.mem_append_left _ here,rfl,rfl,rfl,rfl⟩
  · obtain ⟨image,gen,same,history,_⟩ := f.attached g
    exact ⟨_,List.mem_append_left _ there,same,gen,image,history⟩

theorem Added.created (h : Added st g added flags boot next) :
    ∀ k, k ∉ st.keys ∧ Reach g.root.node (c.others g.root) k ↔
      ∃ x ∈ added, x.key = k ∧ New st g flags.now x := by
  intro k
  rw [← g.exact.exact]
  have fresh : k ∉ st.keys ∧ k ∈ g.order ↔ k ∈ added.map Frame.key := by
    rw [h.order]
    simp [State.fresh,and_comm]
  rw [fresh,List.mem_map]
  exact ⟨fun ⟨x,mem,eq⟩ => ⟨x,mem,eq,h.born x mem⟩,fun ⟨x,mem,eq,_⟩ => ⟨x,mem,eq⟩⟩

theorem rollback {e : String} (bad : st.load key flags = .error e) :
    advance st (.load key flags) = .ok (.failed e,st) := by simp [advance,bad]


/-- A resident root implies that its entire dependency group is already
mapped. No direct handles on the individual dependencies are required. -/
theorem Valid.groupLive (v : Valid st) (present : g.key ∈ st.keys) :
    g.order ⊆ st.keys := by
  intro k mem
  have reachable := (g.exact.exact _).mp mem
  clear mem
  induction reachable with
  | start => exact present
  | @edge node k lib _ needed ih =>
    have file : ∃ o ∈ c.files, o.node = node := by
      rcases List.mem_cons.mp lib with rfl | other
      · exact ⟨g.root,g.present,rfl⟩
      · obtain ⟨o,mem,eq⟩ := List.mem_map.mp other
        exact ⟨o,(List.mem_filter.mp mem).1,eq⟩
    obtain ⟨o,member,rfl⟩ := file
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp ih
    have same := Catalog.uniqueObject x.home.present member eq
    apply (v.listed.2.2.2 x hx).2.2.1
    rw [← same] at needed
    exact List.mem_append_left _ (List.mem_append_left _ needed)

theorem Added.reopen (h : Added st g added flags boot next)
    (v : Valid st) (present : g.key ∈ st.keys) :
    added = [] ∧ next.keys = st.keys := by
  have stopped : st.fresh g = [] := by
    simp [State.fresh,List.filter_eq_nil_iff]
    exact fun _ mem => v.groupLive present mem
  have eq := h.order.trans stopped
  refine ⟨List.map_eq_nil_iff.mp eq,?_⟩
  rw [h.keys]
  change st.keys ++ st.fresh g = st.keys
  simp [stopped]

theorem Added.isolated (h : Added st g added flags boot next)
    (privateGroup : flags.publish = false) (mem : f ∈ st.frames) (away : f.key ∉ g.order) :
    f ∈ next.frames ∧ f.scope next.globals = f.scope st.globals := by
  refine ⟨?_,by rw [h.globalOrder.1,privateGroup]; rfl⟩
  rw [h.result]
  apply List.mem_append_left
  rcases (reused st g).2.1 _ mem with prior|attach
  · exact prior
  · simpa [Frame.attach,away] using attach

end Relr.Dynamic.Namespace
