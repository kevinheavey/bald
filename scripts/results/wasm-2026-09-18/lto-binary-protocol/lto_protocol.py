"""Protocol-2 fixture encoder for worker/package tests (production uses Rust)."""
import struct


def encode(request):
    out = bytearray(b'BLDLTO2\0')
    def u32(n):
        out.extend(struct.pack('<I', n))
    def blob(value):
        value = value.encode() if isinstance(value, str) else bytes(value)
        u32(len(value)); out.extend(value)
    def strings(values):
        u32(len(values))
        for value in values:
            blob(value)
    flags = sum((1 << i) for i, key in enumerate([
        'io_ranges', 'process_lifetime', 'pic', 'disable_verify',
        'debug_pass_manager', 'index_only', 'emit_indexes', 'emit_imports',
    ]) if request.get(key))
    if request.get('native_resolutions') is not None:
        flags |= 256
    for value in [flags, request.get('opt', 2), request.get('cgo', 2),
                  request.get('threads', 2), request.get('partitions', 1)]:
        u32(value)
    for key in ['output', 'temps', 'linked_objects', 'cache', 'cache_policy',
                'old_prefix', 'new_prefix', 'native_prefix', 'suffix_replace']:
        blob(request.get(key) or '')
    for key in ['llvm_args', 'skipped', 'native_resolutions']:
        strings(request.get(key) or [])
    modules = request.get('modules', [])
    u32(len(modules))
    for module in modules:
        blob(module.get('path', '')); blob(module.get('identifier', ''))
        ranged = 'offset' in module or 'size' in module
        out.append(ranged)
        if ranged:
            out.extend(struct.pack('<QQ', module['offset'], module['size']))
        symbols = module['symbols']
        if isinstance(symbols, dict):
            out.append(0); u32(len(symbols))
            for name, bits in sorted(symbols.items()):
                blob(name); out.append(bits)
        else:
            out.append(1); blob(symbols)
    return bytes(out)


def ranges(data):
    assert data[:8] == b'BLDRNG2\0'
    count, = struct.unpack_from('<I', data, 8)
    assert len(data) == 12 + count * 16
    return [struct.unpack_from('<QQ', data, 12 + i * 16) for i in range(count)]
