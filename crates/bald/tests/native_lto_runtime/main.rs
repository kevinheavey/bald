//! The native LTO runtime: the worker, the libLTO C API, bundles, setup, caches, MSYS2 and builds without LTO.

mod capi_without_helper;
mod coff_comdats;
mod liblto_c_api;
mod llvm_diagnostics;
mod msys2_sdk;
mod offline_bundle;
mod optimization_and_retention;
mod runtime_cache_environment;
mod runtime_setup;
mod source_install_without_lto;
mod support;
mod thin_capi_weak_override;
mod thin_odr_variable;
mod thinlto_cache_placement;
mod thinlto_warnings;
mod worker_adapter;
