# Use the pinned benchmark SDK even when called from a validation shell.
# Remove only the LLVM 18 entries added by cloud-validation-env.sh.
bald_sdk=/workspace/tooling/validation/usr/lib/llvm-18
case ":$PATH:" in
    *":$bald_sdk/bin:"*) PATH="${PATH%%"$bald_sdk/bin:"*}${PATH#*"$bald_sdk/bin:"}" ;;
esac
case ":${LD_LIBRARY_PATH:-}:" in
    *":$bald_sdk/lib:"*) LD_LIBRARY_PATH="${LD_LIBRARY_PATH%%"$bald_sdk/lib:"*}${LD_LIBRARY_PATH#*"$bald_sdk/lib:"}" ;;
esac
unset bald_sdk
export BALD_REFERENCE=/workspace/reference
export RUSTUP_HOME=/workspace/tooling/rustup
export CARGO_HOME=/workspace/tooling/cargo
export UV_PYTHON_INSTALL_DIR=/workspace/tooling/python
export UV_PYTHON_BIN_DIR=/workspace/tooling/bin
export UV_CACHE_DIR=/workspace/tooling/uv-cache
export XDG_CACHE_HOME=/workspace/tooling/cache
for bald_tool_path in /workspace/tooling/llvm/usr/lib/llvm-22/bin /workspace/tooling/cargo/bin /workspace/tooling/bin; do
    case ":$PATH:" in *":$bald_tool_path:"*) ;; *) PATH="$bald_tool_path:$PATH" ;; esac
done
export PATH
unset bald_tool_path
export LLVM_CONFIG=/workspace/tooling/llvm/usr/lib/llvm-22/bin/llvm-config
export CXX=/workspace/tooling/llvm/usr/lib/llvm-22/bin/clang++
for bald_library_path in /workspace/tooling/llvm/usr/lib/llvm-22/lib /workspace/tooling/llvm/usr/lib/x86_64-linux-gnu; do
    case ":${LD_LIBRARY_PATH:-}:" in *":$bald_library_path:"*) ;; *) LD_LIBRARY_PATH="$bald_library_path${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" ;; esac
done
export LD_LIBRARY_PATH
unset bald_library_path
