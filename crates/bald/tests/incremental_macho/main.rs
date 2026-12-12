//! Incremental links and relinks of Mach-O outputs, and their TBD stub caches.

mod archive_constructor_selection;
mod binding_safety;
mod binding_tables;
mod data_growth;
mod data_in_code;
mod export_list_patches;
mod image_uuid_policy;
mod init_offsets_patches;
mod input_identity;
mod input_policy;
mod interior_addresses;
mod large_byte_edits;
mod large_signed_patches;
mod layout_geometry;
mod negative_search_probes;
mod output_sites;
mod patch_generations;
mod pc_capture;
mod pc_forms;
mod plain_after_placement;
mod reexport_discovery;
mod resolved_tbd_cache;
mod roots_and_requirements;
mod self_addresses;
mod signature_page_reuse;
mod slot_forms;
mod small_byte_edits;
mod spaced_attempts;
mod tbd_stub_cache;
mod unloaded_input_selection;
mod unplaced_input_safety;
mod unwind_info_patches;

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
