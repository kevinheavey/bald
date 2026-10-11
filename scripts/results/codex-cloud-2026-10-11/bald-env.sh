# Source this file before working in /workspace/bald.
export RUSTUP_HOME=/workspace/tooling/rustup
export CARGO_HOME=/workspace/tooling/cargo
export UV_PYTHON_INSTALL_DIR=/workspace/tooling/python
export UV_PYTHON_BIN_DIR=/workspace/tooling/bin
export UV_CACHE_DIR=/workspace/tooling/uv-cache
export XDG_CACHE_HOME=/workspace/tooling/cache
export PATH="/workspace/tooling/bin:/workspace/tooling/cargo/bin:/workspace/tooling/llvm/usr/lib/llvm-22/bin:$PATH"
export LLVM_CONFIG=/workspace/tooling/llvm/usr/lib/llvm-22/bin/llvm-config
export CXX=/workspace/tooling/llvm/usr/lib/llvm-22/bin/clang++
export LD_LIBRARY_PATH="/workspace/tooling/llvm/usr/lib/x86_64-linux-gnu:/workspace/tooling/llvm/usr/lib/llvm-22/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
