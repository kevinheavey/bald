#!/bin/bash
# For stream 157, not for main: `got::write`, cut down to what still makes Aeneas stop with an internal error in 20 seconds.
# Usage: ./repro-157.sh ~/aeneas NEW_DIRECTORY
i=()
for x in 'bald_parallel_write::image::ImageMut' 'bald_parallel_write::SharedMut' 'bald_output_apply_types::RelocationLayout' 'bald_output_apply_types::DynamicLayout' 'bald_got_types::_' 'bald_got_key::_' bald_elf_types::_ bald_layout_merge_types::OutputSection bald_elf_byteorder::write bald_layout_types::GlobalSet bald_resolve_types::Resolution bald_resolve_types::Global bald_resolve_types::Definition bald_resolve_types::_::value bald_id::_ bald_input_types::_ bald_elf_abi::_ bald_reloc_scan::GF_BASE_REL bald_reloc_scan::GF_INTERPOSABLE bald_layout_types::_::contains bald_resolve_types::GlobalValues bald_resolve_types::_::get bald_output_apply_types::UnappliedPlaces bald_aarch64_memtag::relocations::Tags; do i+=(--include "$x"); done
scripts/check-crates-aeneas.py --format elf --try --labels "${i[@]}" --keep "$2" "$1" output-content-tables crate::got::write
