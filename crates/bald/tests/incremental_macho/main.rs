//! Incremental links and relinks of Mach-O outputs, and their TBD stub caches.

mod archive_constructor_selection;
mod binding_safety;
mod binding_tables;
mod codegen_units;
mod data_growth;
mod data_in_code;
mod dead_code_patches;
mod dylib_changes;
mod export_list_patches;
mod image_uuid_policy;
mod init_offsets_patches;
mod input_identity;
mod input_policy;
mod interior_addresses;
mod large_byte_edits;
mod large_signed_patches;
mod layout_geometry;
mod lto_patches;
mod negative_search_probes;
mod optional_libraries;
mod output_claims;
mod output_sites;
mod patch_generations;
mod pc_capture;
mod pc_forms;
mod plain_after_placement;
mod reexport_discovery;
mod released_imports;
mod resolved_tbd_cache;
mod roots_and_requirements;
mod selector_stubs;
mod self_addresses;
mod slot_forms;
mod small_byte_edits;
mod spaced_attempts;
mod static_patches;
mod symbol_table_patches;
mod tbd_stub_cache;
mod unloaded_input_selection;
mod unplaced_input_safety;
mod unseen_functions;
mod unwind_info_patches;
#[cfg(unix)]
mod weak_copy_ranks;
mod windows_release;

fn dylib_command(arm: bool, install: &str) -> std::process::Command {
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_bald"));
    command.args([
        "--no-fork",
        "--threads=1",
        "--incremental",
        "--stats",
        "-arch",
        if arm { "arm64" } else { "x86_64" },
        "-dylib",
        "-platform_version",
        "macos",
        "11",
        "11",
        "-install_name",
        install,
    ]);
    command
}

fn link_dylib(
    t: &bald_test_support_macho::macho::Md,
    arm: bool,
    install: &str,
    inputs: &[&str],
    fresh: bool,
    context: &str,
) -> (std::path::PathBuf, String) {
    let output = t.path(if fresh { "fresh.dylib" } else { "out.dylib" });
    let result = dylib_command(arm, install)
        .args(inputs.iter().map(|name| t.path(name)))
        .arg("-o")
        .arg(&output)
        .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
        .output()
        .unwrap();
    bald_test_support_macho::macho::assert_success(&result, context);
    (output, String::from_utf8_lossy(&result.stderr).into_owned())
}

/// Keep the fresh output separate so the test can inspect both images.
#[track_caller]
fn link_edit(t: &bald_test_support_macho::macho::Md, command: &mut std::process::Command, cold: bool) -> String {
    use bald_test_support_drivers::CheckedCommand;
    let output = command
        .arg("-o")
        .arg(t.path(if cold { "fresh/out" } else { "out" }))
        .env("BALD_CACHE", if cold { "0".into() } else { t.path("cache").into_os_string() })
        .checked_output();
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn stage_input(
    t: &bald_test_support_macho::macho::Md,
    object: std::path::PathBuf,
    archive: bool,
    name: &str,
) -> std::path::PathBuf {
    if !archive {
        return object;
    }
    let _ = std::fs::remove_file(t.path(name));
    t.archive(name, &[&object])
}
