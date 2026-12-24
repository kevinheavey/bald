import LinkDispatchGraph

/-! Reviewed MIR event sites and correlated switch choices. The replay
reads edges directly from rustc and compares against the generated tables. -/
namespace LinkDispatch.Graph

structure Labels where
  sites : List (Nat × String × Event)
  arms : List (Nat × String × Event)

def modeLabels : Labels := ⟨
  [(4, " = commit_null(", .commitNull),
   (12, "::Some(move _26)", .success),
   (22, "::None", .decline),
   (23, "::Some(move _44)", .failure),
   (26, " = patch_output_beside(", .patch),
   (27, "::and_then", .publishOnOk),
   (30, "OutputTransaction::discard(", .discard),
   (41, " = commit_patch(", .commitPatch),
   (47, "::Some(move _85)", .success),
   (53, "::None", .decline),
   (80, "::None", .decline)],
  [(0, "0", .full),
   (0, "1", .nullLink),
   (0, "2", .patchLink),
   (5, "0", .ok),
   (5, "1", .err),
   (14, "0", .other),
   (14, "otherwise", .missing),
   (32, "0", .ok),
   (32, "1", .err)]⟩

def publishLabels : Labels := ⟨
  [(0, "OutputTransaction::publish(", .publish),
   (1, "::map::<", .mapDirty)],
  []⟩

def completeLabels : Labels := ⟨
  [(6, "OutputTransaction::discard(", .discard),
   (19, "::Some(move _33)", .success),
   (26, "::recover(", .recover),
   (27, "::None", .decline),
   (29, " = run(", .replace),
   (32, "::Some(move _50)", .success),
   (46, "complete_fast_relink_mode(", .mode),
   (49, "::recover(", .recover),
   (50, "::None", .decline),
   (51, "::and_then", .andThen),
   (52, "::Some(move _77)", .propagate),
   (96, "::apply(", .lazy)],
  [(0, "1", .hasLazy),
   (0, "0", .noLazy),
   (4, "0", .ok),
   (4, "1", .err),
   (28, "1", .hasReplace),
   (28, "0", .noReplace),
   (30, "0", .ok),
   (30, "1", .err),
   (47, "1", .some),
   (47, "0", .none)]⟩

def postLabels : Labels := ⟨
  [(22, "::context::<", .requireMap),
   (26, " = replay(", .replay),
   (27, "::from_residual(", .failure),
   (31, "::from_residual(", .failure),
   (34, "::Ok(const ())", .success)],
  [(21, "0", .noMap),
   (21, "1", .mapFile),
   (24, "0", .ok),
   (24, "1", .err),
   (29, "0", .ok),
   (29, "1", .err)]⟩

def innerLabels : Labels := ⟨
  [(30, "FastRelinkCheck::PrecreatedPostPool", .precreated),
   (31, "FastRelinkCheck::BootstrapPool", .bootstrap),
   (32, "_0 = link_full_two_stage", .twoStage),
   (33, " = fast_relink(", .fast),
   (35, "_0 = move _51;", .propagate),
   (53, "FastRelinkCheck::AlreadyCompleted", .completed),
   (85, "::from_residual(", .failure),
   (94, "::from_residual(", .failure),
   (101, "_0 = Par::install", .singleStage),
   (105, "::call_mut(", .singleStage),
   (106, "_0 = Par::scope", .singleStage)],
  [(34, "0", .none),
   (34, "1", .some)]⟩

def fullLabels : Labels := ⟨
  [(26, "::from_residual(", .failure),
   (27, " = expand_inputs", .expand),
   (31, "::from_residual(", .failure),
   (36, "::from_residual(", .failure),
   (40, " = apply_expanded_scripts(", .scripts),
   (44, "::from_residual(", .failure),
   (49, " = append_implied_inputs(", .implied),
   (53, "::from_residual(", .failure),
   (60, "::from_residual(", .failure),
   (62, "_0 = Par::install", .expanded),
   (63, "::call_once(", .expanded)],
  []⟩

def expandedLabels : Labels := ⟨
  [(0, " = prepare_link_expanded(", .prepare),
   (4, "_12 = finish_link_expanded(", .finish),
   (7, "_0 = Result::<(), anyhow::Error>::map_err::<anyhow::Error, {closure", .locate),
   (5, "::from_residual(", .failure)],
  [(2, "0", .ok),
   (2, "1", .err)]⟩

def outerLabels : Labels := ⟨
  [(14, " = link_inner", .inner),
   (15, "::with_kind(", .classify),
   (39, "_0 = move _26;", .propagate)],
  []⟩

def fastLabels : Labels := ⟨
  [(2, "::call(", .cached),
   (3, "Par::install", .cached),
   (6, "_0 = bald_elf_relink::complete(", .complete)],
  []⟩

def stagedLabels : Labels := ⟨
  [(9, "::from_residual(", .failure),
   (22, "::Err(copy _35)", .failure),
   (24, " = fast_relink(", .fast),
   (31, "_0 = move _44;", .propagate),
   (40, "::from_residual(", .failure),
   (46, " = fast_relink(", .fast),
   (53, "_0 = move _75;", .propagate),
   (64, "::from_residual(", .failure),
   (65, "Par::install::<(Option<CompactArena", .expand),
   (69, "::from_residual(", .failure),
   (74, "::from_residual(", .failure),
   (77, " = apply_expanded_scripts(", .scripts),
   (81, "::from_residual(", .failure),
   (94, " = append_implied_inputs(", .implied),
   (98, "::from_residual(", .failure),
   (103, "::Err(copy _166)", .failure),
   (113, "::from_residual(", .failure),
   (120, "::from_residual(", .failure),
   (124, "_0 = Par::install", .expanded)],
  [(26, "0", .none),
   (26, "1", .some),
   (47, "0", .none),
   (47, "1", .some)]⟩

structure DebugRegion where
  name : String := "link_expanded"
  sites : List (Nat × String × Overlap.Step)
  arms : List (Nat × String × Overlap.Step) := []
  start : Nat := 0
  stop : List Nat := []
  iteration : Bool := false
  table : List Overlap.Row

def debugRegions : List DebugRegion :=
  [{sites := [(5, "::set_overlap_debug(copy _15, const false)", .clear),
              (8, "::next(", .next), (17, "::is_empty(", .endInputs)],
    arms := [(3, "otherwise", .enabled), (3, "0", .disabled)],
    stop := [8, 17], table := Overlap.start},
   {sites := [(8, "::next(", .next), (16, "::extend::", .collect), (17, "::is_empty(", .endInputs)],
    arms := [(11, "0", .obj), (11, "otherwise", .other), (12, "1", .compressed), (12, "0", .plain)],
    start := 8, stop := [17], iteration := true, table := Overlap.input},
   {sites := [(21, "::with_arena::", .arena), (23, "::is_empty(", .inspect)],
    arms := [(18, "otherwise", .empty), (18, "0", .nonempty)],
    start := 17, stop := [23], table := Overlap.allocate},
   {sites := [(25, "::call_once(", .run), (26, "_48 = Par::in_place_scope", .scoped),
              (29, " = validate_debug(", .validate), (32, "::from_residual(", .overrideError),
              (34, "_0 = move _48", .propagate)],
    arms := [(24, "otherwise", .empty), (24, "0", .nonempty), (28, "otherwise", .err),
             (28, "0", .ok), (31, "0", .ok), (31, "1", .err)],
    start := 23, table := Overlap.route},
   {name := "link_expanded::{closure#3}",
    sites := [(0, "::spawn::", .spawn), (1, "::call_once(", .run)], table := Overlap.scope},
   {name := "link_expanded::{closure#3}::{closure#0}",
    sites := [(0, "Par::iter::", .iter), (1, "::with_max_len(move _6, const 1_usize)", .limit),
              (2, "::for_each", .forEach)], table := Overlap.worker},
   {name := "link_expanded::{closure#3}::{closure#0}::{closure#0}",
    sites := [(0, "::section_bytes(", .decode)], table := Overlap.decode}]

end LinkDispatch.Graph
