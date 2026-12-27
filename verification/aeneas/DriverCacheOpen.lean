import InputCacheState

/-! Normal returns of the extracted Unix cache opening code. The path
callbacks, namespace, storage and load implementations remain arbitrary. -/
namespace DriverCacheOpen
open Aeneas Aeneas.Std Result bald_input_cache_state
open bald_env bald_cache_session_config bald_cache_metadata_types
open bald_input_cache_format bald_input_storage std.path

private theorem step {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m <;> simp_all [Result.ok.injEq]

variable {σ : Type} [Foreign σ] [Calls σ]

theorem constructed {p out : PathBuf (σ := σ)} {keys : bald_input_name.NameHashKeys (σ := σ)}
    {row : Option (Loaded (σ := σ))} {args : ArgumentIdentity (σ := σ)} {inc : Bool}
    {c : CacheSession (σ := σ)} (h : CacheSession.new p out keys row args inc = ok c) :
    c.configuration.path = p ∧ c.configuration.output_path = out ∧
    c.configuration.name_hash_keys = keys ∧ c.configuration.loaded = row ∧
    c.configuration.arguments = args ∧ c.configuration.incremental = inc ∧
    c.configuration.recovery = none ∧
    core.sync.atomic.AtomicBoolAlign1U8.new false = ok c.status.inputs_only := by
  unfold CacheSession.new at h
  iterate 5 obtain ⟨_,_,h⟩ := step h
  obtain ⟨cfg,hcfg,h⟩ := step h
  unfold Configuration.new at hcfg
  iterate 3 obtain ⟨_,_,hcfg⟩ := step hcfg
  cases Result.ok_injective hcfg
  iterate 10 obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,flag,h⟩ := step h
  iterate 4 obtain ⟨_,_,h⟩ := step h
  cases Result.ok_injective h
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,flag⟩

#print axioms constructed

variable {store : LinkStorage (σ := σ)} {mode : CacheMode (σ := σ)} {out : Path (σ := σ)}
  {a b d : Std.U64} {inc : Bool} {buf : PathBuf (σ := σ)} {p : Path (σ := σ)}

def Selected (mode : CacheMode (σ := σ)) (out : Path (σ := σ)) (buf : PathBuf (σ := σ)) : Prop :=
  match mode with
  | .Disabled => False
  | .Default => bald_default_cache.default_cache_path out = ok (some buf)
  | .Path path => PathBuf.Insts.CoreCloneClone.clone path = ok buf

theorem disabled : open_for_output store .Disabled out a b d inc = ok none := by rfl

theorem noDefault (h : bald_default_cache.default_cache_path out = ok none) :
    open_for_output store .Default out a b d inc = ok none := by
  simp [open_for_output,h]

/-- Every session identifies the path actually prepared, bound and read.
The bound identity (not the original one) goes into the configuration. -/
theorem opened {c : CacheSession (σ := σ)}
    (h : open_for_output store mode out a b d inc = ok (some c)) :
    Selected mode out c.configuration.path ∧ c.configuration.incremental = inc ∧
    Path.to_path_buf out = ok c.configuration.output_path ∧
    ∃ path id, PathBuf.Insts.CoreOpsDerefDerefPath.deref c.configuration.path = ok path ∧
      bald_default_cache.prepare_cache_directory path out = ok () ∧
      ArgumentIdentity.new (core.cmp.impls.OrdU64.max a 1#u64)
        (core.cmp.impls.OrdU64.max b 1#u64) d = ok id ∧
      bald_input_cache_io.namespace.bind path id = ok (some c.configuration.arguments) ∧
      load store path = ok c.configuration.loaded := by
  cases mode with
  | Disabled => simp [disabled,Result.ok.injEq] at h
  | Default | Path _ =>
    unfold open_for_output at h
    obtain ⟨path,sel,h⟩ := step h
    try
      cases path <;> simp [Result.ok.injEq] at h
    obtain ⟨_,_,h⟩ := step h
    obtain ⟨p,hp,h⟩ := step h
    obtain ⟨u,prep,h⟩ := step h
    iterate 2
      obtain ⟨_,mx,h⟩ := step h
      cases Result.ok_injective mx
    obtain ⟨_,ident,h⟩ := step h
    obtain ⟨arg,ns,h⟩ := step h
    cases arg <;> simp [Result.ok.injEq] at h
    obtain ⟨row,read,h⟩ := step h
    iterate 3 obtain ⟨_,_,h⟩ := step h
    obtain ⟨_,output,h⟩ := step h
    obtain ⟨_,made,h⟩ := step h
    cases Option.some.inj (Result.ok_injective h)
    obtain ⟨hp',ho,_,hr,ha,hi,_⟩ := constructed made
    rw [hp',ho,hr,ha]
    exact ⟨sel,hi,output,p,_,hp,prep,ident,ns,read⟩

#print axioms disabled
#print axioms noDefault
#print axioms opened

/-- Directory preparation has a unit result. A failed namespace binding
after that step exits before any premise about load is needed. -/
theorem noNamespace {id : ArgumentIdentity (σ := σ)}
    (pick : Selected mode out buf)
    (start : bald_input_cache_io.link_begins (σ := σ) = ok ())
    (view : PathBuf.Insts.CoreOpsDerefDerefPath.deref buf = ok p)
    (prep : bald_default_cache.prepare_cache_directory p out = ok ())
    (identity : ArgumentIdentity.new (core.cmp.impls.OrdU64.max a 1#u64)
      (core.cmp.impls.OrdU64.max b 1#u64) d = ok id)
    (miss : bald_input_cache_io.namespace.bind p id = ok none) :
    open_for_output store mode out a b d inc = ok none := by
  cases mode <;> simp [Selected] at pick <;>
    simp [open_for_output,pick,start,view,prep,lift,identity,miss]

#print axioms noNamespace
end DriverCacheOpen
