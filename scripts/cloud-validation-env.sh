# Additional test settings, sourced after cloud-bench-env.sh.
# Omit line tables from thousands of ci-test binaries on the cloud disk.
export CARGO_PROFILE_CI_TEST_DEBUG=${CARGO_PROFILE_CI_TEST_DEBUG:-0}
export BALD_TEST_LLVM22_BIN=/workspace/tooling/llvm/usr/lib/llvm-22/bin
if [ -x /usr/bin/ld.bfd ]; then export BALD_REFERENCE_GNU_LD=/usr/bin/ld.bfd; fi
if [ -f /lib/x86_64-linux-gnu/libctf.so.0 ]; then
    export BALD_REFERENCE_LIBCTF=/lib/x86_64-linux-gnu/libctf.so.0
fi
if [ -x "$BALD_REFERENCE/mold/target/release/mold" ]; then
    export BALD_MOLD="$BALD_REFERENCE/mold/target/release/mold"
fi
if [ -x /workspace/tooling/valgrind/usr/bin/valgrind ]; then
    export VALGRIND_LIB=/workspace/tooling/valgrind/usr/libexec/valgrind
fi
for bald_path in /workspace/tooling/valgrind/usr/bin /workspace/tooling/validation/usr/bin; do
    if [ -d "$bald_path" ]; then
        case ":$PATH:" in *":$bald_path:"*) ;; *) PATH="$PATH:$bald_path" ;; esac
    fi
done
unset bald_path
if [ -f /workspace/tooling/validation/.complete ]; then
    export BALD_TEST_SYSROOT_PREFIX=/workspace/tooling/validation
    # Wine needs MinGW's zlib1.dll for user32.dll after prefix creation.
    bald_dlls='Z:\workspace\tooling\validation\usr\x86_64-w64-mingw32\lib'
    case ";${WINEPATH:-};" in *";$bald_dlls;"*) ;; *) export WINEPATH="${WINEPATH:+$WINEPATH;}$bald_dlls" ;; esac
    unset bald_dlls
    export BALD_TEST_I386_RUNNER=$BALD_TEST_SYSROOT_PREFIX/usr/multilib/qemu-i386
    bald_multilib=$BALD_TEST_SYSROOT_PREFIX/usr/multilib
    case ":$PATH:" in *":$bald_multilib:"*) ;; *) PATH="$bald_multilib:$PATH" ;; esac
    unset bald_multilib
    export BALD_REFERENCE_MINGW_LD=$BALD_TEST_SYSROOT_PREFIX/usr/bin/x86_64-w64-mingw32-ld
    # Bitcode producers, the helper and the dynamically loaded libLTO must agree.
    bald_sdk=$BALD_TEST_SYSROOT_PREFIX/usr/lib/llvm-18
    export LLVM_CONFIG=$bald_sdk/bin/llvm-config
    export CXX=$bald_sdk/bin/clang++
    case ":$PATH:" in *":$bald_sdk/bin:"*) ;; *) PATH="$bald_sdk/bin:$PATH" ;; esac
    case ":$LD_LIBRARY_PATH:" in *":$bald_sdk/lib:"*) ;; *) LD_LIBRARY_PATH="$bald_sdk/lib:$LD_LIBRARY_PATH" ;; esac
    unset bald_sdk
    export BALD_TEST_NEWER_LLVM=/workspace/tooling/llvm/usr/lib/llvm-22
    bald_lib=$BALD_TEST_SYSROOT_PREFIX/usr/lib/x86_64-linux-gnu
    case ":$LD_LIBRARY_PATH:" in *":$bald_lib:"*) ;; *) LD_LIBRARY_PATH="$LD_LIBRARY_PATH:$bald_lib" ;; esac
    unset bald_lib
fi
