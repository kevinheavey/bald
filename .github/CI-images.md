# Linux validation images

Linux deep validation uses the digest in `.github/workflows/deep-validation.yml`.
Select **bootstrap** when dispatching to install the packages in the pinned
Ubuntu container instead. Forks take this path automatically.

The **Linux CI images** workflow builds both amd64 stages on main when the
Docker inputs, pinned Ubuntu action, Rust toolchain or publisher change.
The base includes the common Ubuntu packages and Rust. The validation
stage installs Wine, cross compilers and QEMU, LLVM, and MinGW in separate
layers. Both MinGW architectures use Ubuntu's default Win32 thread model.
The bootstrap path combines the same four package lists. The repository checkout,
uv-managed Python, Node and reference binutils stay in the job.

## Refreshing the pin

1. Change the shared inputs under `.github/actions/pinned-ubuntu/`, the
   validation lists under `.github/ci-images/*-packages`, or `rust-toolchain.toml`.
2. Wait for **Linux CI images** on main. Check that the two clean runners
   pulled the published digests and passed their offline tests. Compare
   the validation pull time with setup on a bootstrap run.
3. Copy the full `validation` reference from the publish job summary into
   `.github/workflows/deep-validation.yml`. Run
   `uv run --script scripts/check-ci-pins.py` and dispatch deep validation.
   The workflow checks the installed inputs against the checkout. Use
   **bootstrap** while waiting for a new digest.

## Local check on amd64 Linux

Run from the repository root with Docker BuildKit and a public CA bundle.

```sh
docker build -f .github/ci-images/Dockerfile --target validation \
  --secret id=ca,src=/etc/ssl/certs/ca-certificates.crt -t bald-ci-validation .
docker run --rm -i --network none -e HOME=/github/home bald-ci-validation \
  bash -s -- validation < .github/ci-images/smoke.sh
```
