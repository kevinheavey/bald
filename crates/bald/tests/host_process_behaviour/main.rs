//! bald run inside a host process or as one: the library API, signals, umask, allocator startup, exit paths and file names.

mod allocator_startup;
mod cache_path_names_a_foreign_file;
mod closed_stderr_reports;
mod dangling_symlink_output;
mod embedded_library_api;
mod full_file_system;
mod in_process_links;
mod native_cached_and_reproduced_links;
mod native_filename_bytes;
mod native_links;
mod native_pe_identities;
mod native_report_protection;
mod native_search_and_report_paths;
mod output_destination_identities;
mod output_interrupt_registration;
mod output_path_is_a_directory;
mod quick_exit_mapped_inputs;
mod refused_threads;
mod replaced_outputs;
mod reproducer_replays_the_same_image;
mod shortened_inputs;
mod symlinked_input_named_as_output;
mod unseekable_inputs;
mod verbose_open_order_is_stable;
